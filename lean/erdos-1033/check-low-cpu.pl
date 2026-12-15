#!/usr/bin/env perl
use strict;
use warnings;
use POSIX qw(:sys_wait_h setsid);
use Time::HiRes qw(sleep clock_gettime CLOCK_MONOTONIC);

# Run a single worker. Stop its entire process group between 30 ms slices.
@ARGV or die "usage: perl check-low-cpu.pl COMMAND [ARG ...]\n";

# Detect online CPU count BEFORE setting OMP_NUM_THREADS=1 (GNU nproc honors OMP_NUM_THREADS).
my $ncpu = 1;
if ($^O eq 'darwin') {
    my $n = `sysctl -n hw.ncpu 2>/dev/null`;
    $ncpu = int($n) if defined($n) && $n =~ /^\s*([1-9]\d*)\s*$/;
} elsif (my $n = `nproc 2>/dev/null` || `getconf _NPROCESSORS_ONLN 2>/dev/null`) {
    $ncpu = int($n) if $n =~ /^\s*([1-9]\d*)\s*$/;
}

$ENV{ELAN_TOOLCHAIN} = 'leanprover/lean4:v4.36.0';
$ENV{LEAN_NUM_THREADS} = 1;
$ENV{OMP_NUM_THREADS} = 1;
$ENV{OPENBLAS_NUM_THREADS} = 1;
$ENV{LAKE_NO_CACHE} = 1;

my $timeout = defined($ENV{LOW_CPU_TIMEOUT}) && $ENV{LOW_CPU_TIMEOUT} ne ''
    ? $ENV{LOW_CPU_TIMEOUT} : 900;
$timeout =~ /^[1-9]\d*$/ or die "LOW_CPU_TIMEOUT must be a positive integer\n";
my $verify_cpu = (defined($ENV{VERIFY_CPU}) && $ENV{VERIFY_CPU} eq '1') ? 1 : 0;

my @t0 = times;
my $start = clock_gettime(CLOCK_MONOTONIC);
pipe(my $ready_r, my $ready_w) or die "pipe: $!";
my $sigset = POSIX::SigSet->new(POSIX::SIGINT, POSIX::SIGTERM);
POSIX::sigprocmask(POSIX::SIG_BLOCK, $sigset) or die "sigprocmask: $!";
my $pid = fork // die "fork: $!";
if (!$pid) {
    close $ready_r;
    setsid() != -1 or die "setsid: $!";
    POSIX::sigprocmask(POSIX::SIG_UNBLOCK, $sigset);
    close $ready_w;
    exec 'nice', '-n', '10', @ARGV or die "exec: $!";
}
close $ready_w;
my $dummy;
sysread($ready_r, $dummy, 1);
close $ready_r;
my $cleanup = sub {
    kill 'CONT', -$pid;
    kill 'TERM', -$pid;
    for (1..20) {
        waitpid($pid, WNOHANG);
        last unless kill 0, -$pid;
        sleep 0.05;
    }
    kill 'KILL', -$pid;
    waitpid($pid, 0);
};
local $SIG{TERM} = local $SIG{INT} = sub { $cleanup->(); exit 1 };
POSIX::sigprocmask(POSIX::SIG_UNBLOCK, $sigset);
my $until = $start + $timeout;
while (1) {
    sleep 0.03;
    if (waitpid($pid, WNOHANG) == $pid) {
        my $status = $?;
        my $exit_code = ($status & 127) ? 128 + ($status & 127) : $status >> 8;
        if ($verify_cpu) {
            my @t1 = times;
            my $cpu_s = ($t1[0]-$t0[0]) + ($t1[1]-$t0[1]) + ($t1[2]-$t0[2]) + ($t1[3]-$t0[3]);
            my $elapsed = clock_gettime(CLOCK_MONOTONIC) - $start;
            if ($elapsed > 0) {
                my $cpu = 100 * $cpu_s / $elapsed;
                my $sys_cpu = $cpu / $ncpu;
                printf STDERR "wall %.2fs; worker CPU (reaped) %.1f%% (%.1f%% of %d cores)\n",
                    $elapsed, $cpu, $sys_cpu, $ncpu;
                if ($exit_code == 0 && $elapsed >= 1 && $sys_cpu >= 50) {
                    $cleanup->();
                    die "CPU budget exceeded\n";
                }
            }
        }
        $cleanup->() if kill 0, -$pid;
        exit $exit_code;
    }
    if (clock_gettime(CLOCK_MONOTONIC) > $until) { $cleanup->(); die "wall time limit exceeded\n" }
    kill 'STOP', -$pid;
    sleep 0.07;
    kill 'CONT', -$pid;
}
