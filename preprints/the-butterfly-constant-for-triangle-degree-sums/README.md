# The Butterfly Constant for Triangle Degree Sums

## Files

- `paper.pdf`: current manuscript.
- `paper.tex`: complete LaTeX source.

The source uses TikZ for its figures and has no external figure files.

## Build

With Tectonic:

```bash
mkdir -p build
tectonic --outdir build paper.tex
```

Or with standard TeX Live (`pdflatex`, two passes for cross-references):

```bash
mkdir -p build
pdflatex -output-directory=build paper.tex
pdflatex -output-directory=build paper.tex
```

The generated PDF is `build/paper.pdf`; this leaves the checked-in manuscript
unchanged.

## Citation

```bibtex
@misc{White2026ButterflyConstant,
  author = {Stephen White},
  title = {The Butterfly Constant for Triangle Degree Sums},
  year = {2026},
  month = dec,
  doi = {10.5281/zenodo.25171123},
  url = {https://github.com/stephenwhite-research/math},
  note = {A formally verified solution to Erd{\H{o}}s Problem 1033}
}
```

ORCID: [0009-0004-5128-9390](https://orcid.org/0009-0004-5128-9390)

The manuscript includes a disclosure of artificial-intelligence assistance.

## License and links

Copyright on `paper.pdf` and `paper.tex` is retained by the author pending
publication licensing (not covered by the root Apache-2.0 license); see
[`../../LICENSE-SCOPE.md`](../../LICENSE-SCOPE.md). For the formal proof, see
[`../../lean/erdos-1033/`](../../lean/erdos-1033/).
