import band0_low.Kernel
import band0_low.CenterModel

/-! Band 0 `low` role `center` chunk 09 (49 nodes, 25 leaves). -/

set_option autoImplicit false

namespace Erdos1033.Band0Low.CenterChunk09

open Erdos1033.Band0Low.Kernel
open Erdos1033.Band0Low.CenterModel

def startBox : Box :=
.node
  (.node
      (.node (some (⟨3612270, 3940000⟩)) (some (⟨10406565, 16666670⟩)) (some (⟨50000000, 72000000⟩)) (some (⟨1503652, 4096063⟩)) (some (⟨5775644, 8927563⟩)) (some (⟨4577826, 8427193⟩)) (some (⟨62439, 166667⟩)) (some (⟨2258379, 100000000⟩)))
      (.node (some (⟨0, 100000000⟩)) (some (⟨0, 561394⟩)) (some (⟨0, 14064852⟩)) (some (⟨375913, 656667⟩)) (some (⟨28000000, 50000000⟩)) (some (⟨751826, 2048032⟩)) (some (⟨1617180, 4463782⟩)) (some (⟨4210701, 40780305⟩)))
      (.node (some (⟨375913, 3640688⟩)) (some (⟨7455225, 16351474⟩)) (some (⟨(-4087874), 19429640⟩)) (some (⟨(-668428), 3177033⟩)) (some (⟨41963937, 44884078⟩)) (some (⟨20981968, 32316537⟩)) (some (⟨1011748, 16854386⟩)) (some (⟨0, 44000000⟩)))
      (.node (some (⟨0, 29333340⟩)) (some (⟨10891566, 16963626⟩)) (some (⟨(-16330777), 26674704⟩)) (some (⟨(-2770292), 4524998⟩)) (some (⟨20939202, 30722689⟩)) (some (⟨2179051, 5120450⟩)) (some (⟨10239898, 16604231⟩)) (some (⟨0, 7305862⟩)))
      (.node (some (⟨0, 66646457⟩)) (some (⟨1456918, 30097118⟩)) (some (⟨4266000, 277561167⟩)) (some (⟨6900000, 50000010⟩)) (some (⟨7340425, 100000020⟩)) (some (⟨(-20), 92659575⟩)) (some (⟨(-10), 46329788⟩)) (some (⟨(-18370050), 33426717⟩)))
      (.node (some (⟨(-5821506), 10592994⟩)) (some (⟨3773270, 22440100⟩)) (some (⟨226396, 11220050⟩)) (some (⟨7707540, 63380300⟩)) (some (⟨177273, 10563386⟩)) (some (⟨(-16392440), 20652650⟩)) (some (⟨(-6052241), 3497110⟩)) (some (⟨102662, 3388065⟩)))
      (.node (some (⟨(-191906), 3053274⟩)) (some (⟨14690, 18526417⟩)) (some (⟨1238, 1561257⟩)) (some (⟨1812705, 15875772⟩)) (some (⟨1238, 539444⟩)) (some (⟨(-8735502), 24850688⟩)) (some (⟨(-3611717), 4098542⟩)) (some (⟨2258379, 100000000⟩)))
      (.node (some (⟨190318, 8427193⟩)) (some (⟨0, 8427193⟩)) (some (⟨0, 16491870⟩)) (some (⟨0, 88000000⟩)) (some (⟨0, 293920⟩)) (some (⟨(-48091968), 245199596⟩)) (some (⟨(-24045984), 122599798⟩)) (some (⟨(-48091968), 245199596⟩))))
  (.node
      (.node (some (⟨0, 100000000⟩)) (some (⟨0, 33333340⟩)) (some (⟨7416560, 49919500⟩)) (some (⟨444993, 24959750⟩)) (some (⟨0, 6356482⟩)) (some (⟨0, 1727289⟩)) (some (⟨0, 3381025⟩)) (some (⟨0, 561394⟩)))
      (.node (some (⟨0, 861263⟩)) (some (⟨(-10938414), 6738856⟩)) (some (⟨(-9625805), 5930194⟩)) (some (⟨0, 47000000⟩)) (some (⟨0, 783333334⟩)) (some (⟨(-28745340), 310763174⟩)) (some (⟨(-25295900), 273471594⟩)) (some (⟨(-25295900), 1056804928⟩)))
      (.node (some (⟨(-193808513), 193809570⟩)) (some (⟨56000000, 100000000⟩)) (some (⟨(-1582868), 3933203⟩)) (some (⟨(-886406), 3933203⟩)) (some (⟨0, 4576668⟩)) (some (⟨(-69253385), 55876722⟩)) (some (⟨(-26598922), 21461198⟩)) (some (⟨(-28900340), 32998340⟩)))
      (.node (some (⟨(-11808593), 13483023⟩)) (some (⟨(-16808593), 13483023⟩)) (some (⟨(-14791562), 11865061⟩)) (some (⟨(-4381466), 8039988⟩)) (some (⟨(-20583601), 19205787⟩)) (some (⟨0, 14666670⟩)) (some (⟨(-52191513), 52524119⟩)) (some (⟨(-21325296), 21461198⟩)))
      (.node (some (⟨1926885, 29788788⟩)) (some (⟨(-20629745), 16644999⟩)) (some (⟨500, 52923⟩)) (some (⟨(-5937914), 6791779⟩)) (some (⟨(-5225365), 5976766⟩)) (some (⟨20646463, 33270901⟩)) (some (⟨0, 29321900⟩)) (some (⟨(-66846743), 52524119⟩)))
      (.node (some (⟨(-27313379), 21461198⟩)) (some (⟨(-1173008), 1330183⟩)) (some (⟨0, 5593705⟩)) (some (⟨0, 1431956⟩)) (some (⟨0, 247014⟩)) (some (⟨0, 13970680⟩)) (some (⟨0, 639392⟩)) (some (⟨11551288, 17862406⟩)))
      (.node (some (⟨(-651837), 4541968⟩)) (some (⟨(-120592), 840274⟩)) (some (⟨(-840270), 8177385⟩)) (some (⟨80500, 17390094⟩)) (some (⟨1806135, 3703600⟩)) (some (⟨(-8184018), 8896502⟩)) (some (⟨(-16368036), 17793004⟩)) (some (⟨22288896, 66235536⟩)))
      (.node (some (⟨1337333, 33117768⟩)) (some (⟨0, 132000000⟩)) (some (⟨0, 440880⟩)) (some (⟨0, 2299811⟩)) (some (⟨100000000, 144000000⟩)) (some (⟨(-259454), 6809729⟩)) (some (⟨(-259454), 9806010⟩)) (some (⟨(-69694265), 55876722⟩))))
  (.node
      (.node (some (⟨(-26768256), 21461198⟩)) (some (⟨(-165183), 3264775⟩)) (some (⟨(-46251), 1632388⟩)) (some (⟨572054, 11841416⟩)) (some (⟨0, 1773232⟩)) (some (⟨0, 7236421⟩)) (some (⟨(-2689736), 2689750⟩)) (some (⟨0, 27887464⟩)))
      (.node (some (⟨1372720, 16461350⟩)) (some (⟨(-4006500), 4603013⟩)) (some (⟨(-656668), 7973756⟩)) (some (⟨1926885, 29788882⟩)) (some (⟨(-20629810), 16645051⟩)) (some (⟨(-34477508), 34477696⟩)) (some (⟨(-17238754), 17238848⟩)) (some (⟨(-32276816), 32276992⟩)))
      (.node (some (⟨(-5379471), 5379500⟩)) (some (⟨41878404, 61467218⟩)) (some (⟨(-9211528), 10453154⟩)) (some (⟨(-32824430), 68368700⟩)) (some (⟨(-54817), 114176⟩)) (some (⟨(-14266345), 10567330⟩)) (some (⟨(-12554384), 9299251⟩)) (some (⟨0, 3836972⟩)))
      (.node (some (⟨(-1303674), 9083886⟩)) (some (⟨0, 166667⟩)) (some (⟨0, 166667⟩)) (some (⟨728459, 8593860⟩)) (some (⟨0, 3781299⟩)) (some (⟨0, 246893834⟩)) (some (⟨146060000, 146387730⟩)) (some (⟨8763600, 73193865⟩)))
      (.node (some (⟨0, 0⟩)) (some (⟨0, 0⟩)) (some (⟨(-38533700), 22316500⟩)) (some (⟨(-6422285), 3719418⟩)) (some (⟨(-1454782), 4138552⟩)) (some (⟨0, 3000000⟩)) (some (⟨0, 2748779⟩)) (some (⟨0, 14666670⟩)))
      (.node (some (⟨(-10560837), 5174200⟩)) (some (⟨(-1548924), 758883⟩)) (some (⟨0, 4541943⟩)) (some (⟨(-4541943), 15307067⟩)) (some (⟨(-136259), 459213⟩)) (some (⟨39000, 501000⟩)) (some (⟨(-72814), 82629⟩)) (some (⟨(-12400670), 33146340⟩)))
      (.node (some (⟨(-3500531), 1715058⟩)) (some (⟨(-3082629), 5072814⟩)) (some (⟨(-513371), 844810⟩)) (some (⟨0, 44000000⟩)) (some (⟨0, 7242994⟩)) (some (⟨(-4006501), 4603013⟩)) (some (⟨25000000, 51840000⟩)) (some (⟨28000000, 94000000⟩)))
      (.node (some (⟨26595744, 185142858⟩)) (some (⟨(-13768116), 2939333334⟩)) (some (⟨(-371610214), 426937873⟩)) (some (⟨(-31884058), 1466666667⟩)) (some (⟨(-185425827), 213033187⟩)) (some (⟨0, 82720000⟩)) (some (⟨0, 138143⟩)) (some (⟨0, 8400000⟩))))
  (.node
      (.node (some (⟨0, 7392000⟩)) (some (⟨42484793, 48320419⟩)) (some (⟨2454654, 34209800⟩)) (some (⟨322000, 280561167⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 33333340⟩)) (some (⟨(-315736), 166667⟩)) (some (⟨(-642000), 334000⟩)))
      (.node (some (⟨86809900, 96307230⟩)) (some (⟨5208594, 48153615⟩)) (some (⟨0, 140000000⟩)) (some (⟨(-542499766), 147255223⟩)) (some (⟨(-89472697), 78845126⟩)) (some (⟨0, 2500000⟩)) (some (⟨(-457429564), 392546100⟩)) (some (⟨(-75442349), 66481304⟩)))
      (.node (some (⟨(-22908406), 80981444⟩)) (some (⟨(-11769576), 13356003⟩)) (some (⟨97739581, 103902937⟩)) (some (⟨5395175, 52468161⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 8427193⟩)) (some (⟨0, 8427193⟩)))
      (.node (some (⟨(-154000), 166667⟩)) (some (⟨(-154000), 167000⟩)) (some (⟨0, 16607871⟩)) (some (⟨0, 8593860⟩)) (some (⟨0, 16653670⟩)) (some (⟨0, 16833670⟩)) (some (⟨0, 2805613⟩)) (some (⟨0, 2775613⟩)))
      (.node (some (⟨0, 1398909⟩)) (some (⟨3434, 2803424⟩)) (some (⟨0, 200000000⟩)) (some (⟨0, 5606848⟩)) (some (⟨0, 1414029⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 16666670⟩)) (some (⟨100000000, 200000000⟩)))
      (.node (some (⟨3434, 5606848⟩)) (some (⟨0, 16491870⟩)) (some (⟨0, 167000⟩)) (some (⟨(-25647), 27812⟩)) (some (⟨124878, 500001⟩)) (some (⟨41, 83501⟩)) (some (⟨(-128000), 8901000⟩)) (some (⟨(-1293642), 1468013⟩)))
      (.node (some (⟨(-8351018), 8883502⟩)) (some (⟨(-1390751), 1479430⟩)) (some (⟨0, 27834⟩)) (some (⟨0, 27834⟩)) (some (⟨4439999, 71138499⟩)) (some (⟨577, 118802⟩)) (some (⟨(-128000), 501000⟩)) (some (⟨(-642), 2511⟩)))
      (.node (some (⟨0, 334000⟩)) (some (⟨0, 1674⟩)) (some (⟨0, 28273⟩)) (some (⟨(-10600732), 21143653⟩)) (some (⟨(-6052241), 3523943⟩)) (some (⟨(-17329767), 9396514⟩)) (some (⟨(-2917236), 4487327⟩)) (some (⟨0, 28273⟩))))
  (.node
      (.node (some (⟨(-17128670), 25701000⟩)) (some (⟨(-28605), 42921⟩)) (some (⟨(-19646767), 21143653⟩)) (some (⟨(-3274462), 3523943⟩)) (some (⟨(-8735502), 25017688⟩)) (some (⟨(-1454782), 4166364⟩)) (some (⟨(-462000), 8901000⟩)) (some (⟨(-14533670), 16659670⟩)))
      (.node (some (⟨(-1293642), 1482878⟩)) (some (⟨(-29067340), 32985340⟩)) (some (⟨(-48543), 55086⟩)) (some (⟨(-15938414), 6791779⟩)) (some (⟨(-14025805), 5976766⟩)) (some (⟨0, 8390557⟩)) (some (⟨0, 22485⟩)) (some (⟨(-28900340), 33332340⟩)))
      (.node (some (⟨(-11808593), 13619495⟩)) (some (⟨(-16808593), 13619495⟩)) (some (⟨(-14791562), 11985156⟩)) (some (⟨2300000, 17000670⟩)) (some (⟨0, 14960590⟩)) (some (⟨(-52485433), 52524119⟩)) (some (⟨(-21445391), 21461198⟩)) (some (⟨0, 27411⟩)))
      (.node (some (⟨(-5968541), 6822406⟩)) (some (⟨(-5252317), 6003718⟩)) (some (⟨0, 440001⟩)) (some (⟨(-46980515), 68563518⟩)) (some (⟨(-23490258), 34281759⟩)) (some (⟨(-48091968), 245346556⟩)) (some (⟨(-25285340), 29049980⟩)) (some (⟨(-104228), 166667⟩)))
      (.node (some (⟨(-135520), 146960⟩)) (some (⟨0, 17034⟩)) (some (⟨(-14275223), 10635566⟩)) (some (⟨(-12562197), 9359299⟩)) (some (⟨(-14533670), 16826670⟩)) (some (⟨(-9211528), 10664845⟩)) (some (⟨(-219464), 114176⟩)) (some (⟨(-14430992), 10779021⟩)))
      (.node (some (⟨(-12699273), 9485539⟩)) (some (⟨(-53390365), 59936305⟩)) (some (⟨(-16919514), 18993935⟩)) (some (⟨(-4677931), 35956536⟩)) (some (⟨(-233897), 1797827⟩)) (some (⟨(-10631660), 81719400⟩)) (some (⟨(-11876828), 13614183⟩)) (some (⟨(-154000), 501000⟩)))
      (.node (some (⟨(-62924), 204708⟩)) (some (⟨(-16939752), 13818891⟩)) (some (⟨(-14906982), 12160625⟩)) (some (⟨0, 4400000⟩)) (some (⟨(-47522479), 52448156⟩)) (some (⟨(-15059969), 16620926⟩)) (some (⟨(-537769936), 151840023⟩)) (some (⟨0, 253573⟩)))
      (.node (some (⟨0, 2500000⟩)) (some (⟨(-460599164), 393827600⟩)) (some (⟨(-769201), 657693⟩)) (some (⟨(-2984666), 57473604⟩)) (some (⟨(-4985), 95981⟩)) (some (⟨(-18326003), 28575802⟩)) (some (⟨0, 28575802⟩)) (some (⟨0, 2777779⟩))))
  (.node
      (.node (some (⟨0, 668000⟩)) (some (⟨(-4487327), 5695015⟩)) (some (⟨(-29976), 38043⟩)) (some (⟨0, 95444⟩)) (some (⟨322000, 33333340⟩)) (some (⟨(-52980107), 21143653⟩)) (some (⟨(-17660040), 7047886⟩)) (some (⟨(-7143330), 22660040⟩)))
      (.node (some (⟨(-1202485), 3814517⟩)) (some (⟨(-18085102), 33853188⟩)) (some (⟨(-3044387), 5698734⟩)) (some (⟨(-5698734), 5822166⟩)) (some (⟨(-38068), 38893⟩)) (some (⟨0, 50000000⟩)) (some (⟨0, 50000000⟩)) (some (⟨(-406560), 440880⟩)))
      (.node (some (⟨0, 4756020⟩)) (some (⟨0, 8223205⟩)) (some (⟨0, 12979225⟩)) (some (⟨0, 9345042⟩)) (some (⟨0, 589667⟩)) (some (⟨0, 259454⟩)) (some (⟨(-8943075), 16103413⟩)) (some (⟨(-8943075), 16103413⟩)))
      (.node (some (⟨(-5938414), 6791779⟩)) (some (⟨(-10451609), 11953532⟩)) (some (⟨(-28296726), 22831061⟩)) (some (⟨(-12700517), 12700448⟩)) (some (⟨(-40997243), 35531509⟩)) (some (⟨(-38537409), 33399619⟩)) (some (⟨0, 146667⟩)) (some (⟨0, 24122⟩)))
      (.node (some (⟨(-28350629), 22884964⟩)) (some (⟨(-26649592), 21511867⟩)) (some (⟨0, 621888⟩)) (some (⟨0, 22000000⟩)) (some (⟨379565, 4877465⟩)) (some (⟨(-210231), 4905738⟩)) (some (⟨(-46251), 1079892⟩)) (some (⟨10968357, 25427197⟩)))
      (.node (some (⟨21936714, 96027458⟩)) (some (⟨0, 94000000⟩)) (some (⟨(-43100000), 50000010⟩)) (some (⟨(-37928000), 44000009⟩)) (some (⟨10968357, 48013729⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 88000000⟩)) (some (⟨(-50000000), 94000000⟩)))
      (.node (some (⟨(-4541943), 8538853⟩)) (some (⟨0, 73334⟩)) (some (⟨(-98091968), 94651842⟩)) (some (⟨(-267373), 277091⟩)) (some (⟨(-1303674), 9083886⟩)) (some (⟨(-72440100), 46226730⟩)) (some (⟨(-130582), 204629⟩)) (some (⟨(-651837), 4541943⟩)))
      (.node (some (⟨(-48096772), 42693648⟩)) (some (⟨(-120602), 135864⟩)) (some (⟨(-160500), 83500⟩)) (some (⟨0, 100000000⟩)) (some (⟨(-1464174), 9167386⟩)) (some (⟨(-1288474), 8067300⟩)) (some (⟨(-283636), 147562⟩)) (some (⟨(-732087), 4583693⟩))))
  (.node
      (.node (some (⟨(-96466918), 75656672⟩)) (some (⟨(-213715), 272500⟩)) (some (⟨(-179365), 128144⟩)) (some (⟨25092987, 46795151⟩)) (some (⟨0, 1795517⟩)) (some (⟨(-4467565), 743566⟩)) (some (⟨(-2233783), 371783⟩)) (some (⟨0, 100000000⟩)))
      (.node (some (⟨(-50000000), 100000000⟩)) (some (⟨(-4541943), 9083886⟩)) (some (⟨(-1147234), 7993820⟩)) (some (⟨(-3996910), 7993820⟩)) (some (⟨(-366413), 732825⟩)) (some (⟨0, 100000000⟩)) (some (⟨(-4199512), 698953⟩)) (some (⟨0, 100000000⟩)))
      (.node (some (⟨(-573617), 3996910⟩)) (some (⟨(-58522), 366413⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 100000000⟩)) (some (⟨(-1147234), 7993820⟩)) (some (⟨(-117044), 732825⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 100000000⟩)))
      (.node (some (⟨0, 100000000⟩)) (some (⟨12500000, 23500000⟩)) (some (⟨(-344081), 2154336⟩)) (some (⟨(-1376324), 8617343⟩)) (some (⟨112500000, 211500000⟩)) (some (⟨(-3096729), 19389022⟩)) (some (⟨200000000, 376000000⟩)) (some (⟨(-5505295), 34469372⟩)))
      (.node (some (⟨(-9809386), 1798174⟩)) (some (⟨(-9220823), 1690284⟩)) (some (⟨(-37953544), 6524696⟩)) (some (⟨(-35676332), 6133215⟩)) (some (⟨(-84432474), 14179566⟩)) (some (⟨(-79366526), 13328793⟩)) (some (⟨(-149246176), 24762784⟩)) (some (⟨(-140291406), 23277017⟩)))
      (.node (some (⟨0, 200000000⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 50000000⟩)) (some (⟨(-46980516), 43375100⟩)) (some (⟨(-23490258), 40772594⟩)) (some (⟨0, 261908⟩)) (some (⟨0, 261908⟩)) (some (⟨0, 73334⟩)))
      (.node (some (⟨0, 73334⟩)) (some (⟨0, 73334⟩)) (some (⟨50166154, 94413334⟩)) (some (⟨0, 94413334⟩)) (some (⟨38820200, 99148221⟩)) (some (⟨(-55593134), 48982067⟩)) (some (⟨(-92841), 81801⟩)) (some (⟨0, 4700000⟩)))
      (.node (some (⟨1504984, 23603334⟩)) (some (⟨0, 23603334⟩)) (some (⟨(-49550804), 271214180⟩)) (some (⟨(-46577756), 254941330⟩)) (some (⟨(-70181090), 253436346⟩)) (some (⟨(-117203), 423239⟩)) (some (⟨12541538, 44374267⟩)) (some (⟨0, 44374267⟩))))
  (.node
      (.node (some (⟨(-42325160), 37570411⟩)) (some (⟨(-79850003), 90094530⟩)) (some (⟨(-289204), 256319⟩)) (some (⟨231226, 15845150⟩)) (some (⟨0, 523816⟩)) (some (⟨0, 31690300⟩)) (some (⟨(-9169550), 9169600⟩)) (some (⟨(-18339100), 18339200⟩)))
      (.node (some (⟨0, 5110019⟩)) (some (⟨0, 26768⟩)) (some (⟨0, 100000000⟩)) (some (⟨(-81297582), 98450325⟩)) (some (⟨(-1354959700), 1640838750⟩)) (some (⟨50080500, 59250100⟩)) (some (⟨0, 166667⟩)) (some (⟨(-9110075), 16103413⟩)))
      (.node (some (⟨(-9110075), 16103413⟩)) none none none none none none none)
      .empty
      .empty
      .empty
      .empty
      .empty)

noncomputable def tree : SplitTree :=
  .split [.evalOp 136, .evalOp 155] 2 61000000
    (
      .split [.evalOp 12, .evalOp 14, .evalOp 22, .evalOp 23, .evalOp 112, .evalOp 121, .evalOp 122, .evalOp 156] 1 13536617
        (
          .split (List.flatten [[.evalOp 11, .rowTighten 21 6, .rowTighten 55 70, .rowTighten 97 1, .rowTighten 101 2, .evalOp 11, .evalOp 12, .evalOp 13, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 20 6, .rowTighten 87 13, .rowTighten 97 1, .rowTighten 101 2, .backMul 13 false, .evalOp 11, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .evalOp 30, .evalOp 71, .rowTighten 20 6, .rowTighten 39 51, .rowTighten 87 13, .rowTighten 97 1, .rowTighten 97 4, .rowTighten 101 2, .rowTighten 108 57, .rowTighten 116 72, .rowTighten 116 9, .rowTighten 126 111, .backMul 13 false, .backMul 57 true, .backMul 72 true, .evalOp 11, .evalOp 12, .evalOp 13, .evalOp 14, .evalOp 18, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .evalOp 30, .evalOp 51, .evalOp 69, .evalOp 73, .rowTighten 87 13, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false], [.evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .evalOp 12, .evalOp 14, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .evalOp 112, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 20, .evalOp 21, .rowTighten 101 2]]) 3 2819850
            (
              .split (List.flatten [[.evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .evalOp 68, .evalOp 69, .evalOp 73, .rowTighten 101 2, .evalOp 12, .evalOp 13, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21], [.evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 14, .evalOp 18, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .evalOp 112, .rowTighten 101 2, .backMul 13 false]]) 5 6502509
                (
                  .split [.evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .evalOp 51, .evalOp 57, .rowTighten 101 2, .backMul 13 false, .backMul 57 true, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .evalOp 12, .evalOp 13, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .evalOp 12, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 20, .evalOp 21, .evalOp 22, .rowTighten 101 2, .evalOp 23, .evalOp 24, .rowTighten 101 2, .evalOp 21, .evalOp 22, .rowTighten 101 2, .evalOp 12, .evalOp 14, .evalOp 23] 2 56436280
                    (
                      .leaf (.farkas [.evalOp 12, .evalOp 14, .evalOp 18, .evalOp 22, .evalOp 23, .evalOp 24, .evalOp 112, .rowTighten 101 2, .evalOp 12, .evalOp 14, .evalOp 18, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2] [(.stat 1, 182), (.stat 7, 373), (.stat 8, 98), (.stat 10, 52), (.stat 20, 386), (.stat 38, 653), (.stat 52, 148), (.stat 55, 153), (.stat 56, 1137), (.stat 87, 2499), (.stat 101, 173), (.stat 108, 1191), (.stat 109, 613), (.stat 116, 1137), (.stat 117, 8836), (.stat 126, 262), (.stat 128, 1915), (.stat 130, 13228), (.stat 487, 4392), (.facet 11 .ll, 17637), (.facet 69 .ll, 100), (.facet 72 .ll, 1137), (.facet 21 .uu, 173), (.facet 24 .uu, 173), (.facet 58 .uu, 613), (.facet 69 .uu, 1038), (.facet 74 .uu, 8836), (.facet 22 .lu, 39), (.facet 57 .lu, 1191), (.facet 13 .ul, 2499), (.facet 14 .ul, 1542), (.facet 71 .ul, 1137), (.facet 113 .ul, 13228), (.facet 114 .ul, 13228)])
                    )
                    (
                      .split [.evalOp 12, .evalOp 13, .evalOp 14, .evalOp 22, .evalOp 23, .backMul 13 false, .evalOp 20] 1 12074280
                        (
                          .leaf (.farkas [] [(.stat 1, 33), (.stat 8, 49), (.stat 10, 6), (.stat 20, 413), (.stat 38, 438), (.stat 87, 1899), (.stat 101, 80), (.stat 108, 851), (.stat 109, 438), (.facet 24 .ll, 80), (.facet 11 .uu, 2429), (.facet 21 .uu, 80), (.facet 58 .uu, 438), (.facet 13 .lu, 1899), (.facet 22 .lu, 17), (.facet 57 .lu, 851)])
                        )
                        (
                          .leaf (.farkas [.evalOp 11, .evalOp 18, .evalOp 30, .evalOp 51, .rowTighten 20 6, .rowTighten 39 51, .rowTighten 87 13, .rowTighten 97 4, .rowTighten 108 57, .backMul 13 false, .backMul 57 true, .evalOp 14, .evalOp 18, .evalOp 30, .evalOp 68, .evalOp 69, .evalOp 71, .evalOp 72, .evalOp 73, .evalOp 112, .rowTighten 116 71, .backMul 71 true] [(.stat 1, 10), (.stat 7, 30), (.stat 10, 3), (.stat 20, 18), (.stat 38, 57), (.stat 52, 25), (.stat 55, 34), (.stat 56, 250), (.stat 108, 108), (.stat 109, 56), (.stat 116, 250), (.stat 117, 1241), (.stat 126, 34), (.stat 128, 143), (.stat 130, 1241), (.stat 161, 149), (.facet 11 .ll, 1455), (.facet 69 .ll, 250), (.facet 72 .ll, 250), (.facet 74 .ll, 258), (.facet 58 .uu, 56), (.facet 74 .uu, 983), (.facet 13 .lu, 149), (.facet 14 .lu, 113), (.facet 57 .lu, 108), (.facet 113 .lu, 1241), (.facet 114 .lu, 583), (.facet 71 .ul, 250), (.facet 114 .ul, 658)])
                        )
                    )
                )
                (
                  .leaf (.farkas [] [(.stat 1, 19), (.stat 7, 38), (.stat 20, 42), (.stat 38, 114), (.stat 87, 405), (.stat 108, 156), (.stat 109, 114), (.stat 126, 46), (.stat 128, 171), (.stat 130, 1483), (.stat 487, 1483), (.facet 11 .ll, 2155), (.facet 58 .uu, 114), (.facet 13 .lu, 9), (.facet 14 .lu, 133), (.facet 57 .lu, 156), (.facet 113 .lu, 1483), (.facet 114 .lu, 311), (.facet 13 .ul, 396), (.facet 114 .ul, 1172)])
                )
            )
            (
              .leaf (.farkas [] [(.stat 1, 7), (.stat 7, 36), (.stat 10, 6), (.stat 20, 19), (.stat 38, 89), (.stat 52, 49), (.stat 55, 38), (.stat 56, 284), (.stat 108, 146), (.stat 109, 75), (.stat 116, 284), (.stat 117, 1290), (.stat 126, 41), (.stat 128, 149), (.stat 130, 1290), (.facet 11 .uu, 1142), (.facet 58 .uu, 75), (.facet 69 .uu, 284), (.facet 72 .uu, 284), (.facet 74 .uu, 1290), (.facet 14 .lu, 81), (.facet 57 .lu, 146), (.facet 113 .lu, 1290), (.facet 114 .lu, 1290), (.facet 14 .ul, 32), (.facet 71 .ul, 284)])
            )
        )
        (
          .split [.evalOp 11, .evalOp 15, .evalOp 16, .evalOp 18, .evalOp 30, .evalOp 51, .rowTighten 20 6, .rowTighten 39 51, .rowTighten 40 53, .rowTighten 87 13, .rowTighten 95 16, .rowTighten 97 4, .rowTighten 108 57, .rowTighten 126 111, .rowTighten 258 230, .backMul 13 false, .backMul 16 true, .backMul 57 true, .backMul 230 true, .evalOp 14, .evalOp 17, .evalOp 18, .evalOp 20, .evalOp 30, .evalOp 69, .evalOp 71, .evalOp 73, .evalOp 112, .evalOp 113, .evalOp 193, .rowTighten 107 56, .backMul 56 true] 4 7342213
            (
              .split [.evalOp 14, .evalOp 16, .evalOp 17, .evalOp 18, .evalOp 53, .evalOp 68, .evalOp 72, .evalOp 111, .evalOp 112, .evalOp 113, .evalOp 162, .rowTighten 94 19, .rowTighten 116 71, .rowTighten 116 9, .backMul 16 true, .backMul 71 true] 5 6502509
                (
                  .split [.evalOp 51, .evalOp 56, .evalOp 57, .evalOp 69, .evalOp 73, .backMul 56 true, .backMul 57 true, .rowTighten 43 8] 3 3025989
                    (
                      .split [.evalOp 17, .evalOp 68, .evalOp 69, .evalOp 73, .evalOp 114, .rowTighten 115 9, .rowTighten 130 19, .backMul 19 true] 2 55500000
                        (
                          .leaf (.farkas [.evalOp 12, .evalOp 14, .evalOp 15, .evalOp 16, .evalOp 18, .evalOp 22, .evalOp 114, .rowTighten 3 1, .rowTighten 39 51, .rowTighten 94 19, .rowTighten 130 19, .backMul 19 true, .evalOp 11, .evalOp 18, .evalOp 112, .evalOp 114, .rowTighten 108 57, .rowTighten 130 19, .backMul 19 true, .backMul 57 true] [(.stat 1, 18), (.stat 7, 34), (.stat 8, 1), (.stat 38, 65), (.stat 101, 1), (.stat 108, 165), (.stat 109, 65), (.stat 126, 33), (.stat 128, 255), (.stat 130, 1736), (.stat 161, 57), (.stat 487, 1736), (.facet 11 .ll, 1839), (.facet 24 .ll, 1), (.facet 21 .uu, 1), (.facet 58 .uu, 65), (.facet 13 .lu, 67), (.facet 57 .lu, 165), (.facet 114 .lu, 1736), (.facet 14 .ul, 221), (.facet 113 .ul, 1736)])
                        )
                        (
                          .leaf (.farkas [.evalOp 12, .evalOp 13, .evalOp 14, .evalOp 18, .evalOp 112, .evalOp 113, .backMul 13 false, .evalOp 68, .evalOp 69, .evalOp 72, .evalOp 73, .rowTighten 116 71, .backMul 71 true] [(.stat 1, 116), (.stat 7, 347), (.stat 10, 29), (.stat 19, 42), (.stat 20, 724), (.stat 38, 537), (.stat 52, 143), (.stat 55, 168), (.stat 56, 1253), (.stat 94, 10045), (.stat 108, 1386), (.stat 109, 528), (.stat 116, 1253), (.stat 126, 398), (.stat 128, 1924), (.stat 130, 15742), (.stat 486, 5697), (.facet 11 .ll, 15236), (.facet 69 .ll, 1253), (.facet 72 .ll, 1253), (.facet 58 .uu, 528), (.facet 74 .uu, 5697), (.facet 57 .lu, 1386), (.facet 71 .lu, 1253), (.facet 113 .lu, 12383), (.facet 114 .lu, 15627), (.facet 14 .ul, 1577), (.facet 113 .ul, 3358), (.facet 114 .ul, 115)])
                        )
                    )
                    (
                      .leaf (.farkas [] [(.stat 1, 102), (.stat 7, 401), (.stat 10, 49), (.stat 19, 187), (.stat 38, 288), (.stat 52, 351), (.stat 55, 739), (.stat 56, 1426), (.stat 108, 453), (.stat 116, 5526), (.stat 126, 294), (.stat 128, 1784), (.stat 130, 13250), (.stat 205, 10), (.stat 235, 285), (.stat 240, 13), (.stat 242, 285), (.stat 245, 285), (.stat 257, 10), (.stat 486, 6482), (.stat 487, 6767), (.facet 11 .ll, 12849), (.facet 69 .ll, 1426), (.facet 72 .ll, 5526), (.facet 58 .uu, 285), (.facet 74 .uu, 6482), (.facet 217 .uu, 285), (.facet 57 .lu, 453), (.facet 71 .lu, 5526), (.facet 113 .lu, 5174), (.facet 114 .lu, 13250), (.facet 214 .lu, 285), (.facet 230 .lu, 10), (.facet 14 .ul, 1383), (.facet 113 .ul, 8076)])
                    )
                )
                (
                  .leaf (.farkas [] [(.stat 1, 17), (.stat 7, 33), (.stat 19, 4), (.stat 38, 70), (.stat 40, 1), (.stat 52, 8), (.stat 55, 16), (.stat 87, 25), (.stat 108, 130), (.stat 109, 70), (.stat 116, 120), (.stat 126, 27), (.stat 128, 249), (.stat 130, 1696), (.stat 176, 6), (.stat 487, 1696), (.facet 11 .ll, 1745), (.facet 72 .ll, 120), (.facet 164 .ll, 6), (.facet 58 .uu, 70), (.facet 13 .lu, 13), (.facet 57 .lu, 130), (.facet 71 .lu, 120), (.facet 114 .lu, 1696), (.facet 163 .lu, 6), (.facet 13 .ul, 12), (.facet 14 .ul, 216), (.facet 113 .ul, 1696)])
                )
            )
            (
              .split [.evalOp 14, .evalOp 17, .evalOp 18, .evalOp 19, .evalOp 111, .evalOp 112, .evalOp 193, .rowTighten 108 57, .rowTighten 242 214, .backMul 57 true, .backMul 214 true] 5 6502509
                (
                  .split [.evalOp 22, .evalOp 24, .evalOp 51, .evalOp 57, .evalOp 155, .evalOp 156, .evalOp 214, .backMul 57 true, .backMul 214 true] 3 3025989
                    (
                      .split [.evalOp 17, .evalOp 20, .evalOp 114, .evalOp 193, .rowTighten 130 19, .backMul 19 true] 2 55500000
                        (
                          .leaf (.farkas [.evalOp 12, .evalOp 14, .evalOp 18, .evalOp 19, .evalOp 23, .evalOp 112, .evalOp 114, .evalOp 121, .evalOp 156, .evalOp 157, .rowTighten 130 19, .backMul 19 true] [(.stat 1, 220), (.stat 7, 323), (.stat 9, 55), (.stat 11, 4), (.stat 20, 1643), (.stat 38, 626), (.stat 87, 907), (.stat 97, 664), (.stat 108, 1642), (.stat 109, 626), (.stat 126, 655), (.stat 128, 2425), (.stat 130, 16514), (.stat 156, 110), (.stat 207, 55), (.stat 212, 110), (.stat 487, 16514), (.facet 11 .ll, 17719), (.facet 156 .ll, 221), (.facet 58 .uu, 626), (.facet 13 .lu, 907), (.facet 14 .lu, 2102), (.facet 21 .lu, 110), (.facet 57 .lu, 1642), (.facet 113 .lu, 16514), (.facet 114 .lu, 16514), (.facet 122 .lu, 110), (.facet 157 .lu, 221), (.facet 24 .ul, 110), (.facet 194 .ul, 110)])
                        )
                        (
                          .leaf (.farkas [.evalOp 12, .evalOp 13, .evalOp 14, .evalOp 18, .evalOp 23, .evalOp 112, .evalOp 156, .evalOp 157, .backMul 13 false, .evalOp 20, .evalOp 193] [(.stat 1, 21), (.stat 7, 37), (.stat 9, 5), (.stat 10, 1), (.stat 20, 128), (.stat 38, 80), (.stat 87, 65), (.stat 108, 201), (.stat 109, 77), (.stat 126, 58), (.stat 128, 245), (.stat 130, 1667), (.stat 156, 9), (.stat 164, 4), (.stat 207, 4), (.stat 212, 9), (.stat 242, 9), (.stat 261, 4), (.stat 487, 1667), (.facet 11 .ll, 1732), (.facet 22 .ll, 4), (.facet 156 .ll, 8), (.facet 58 .uu, 77), (.facet 156 .uu, 12), (.facet 233 .uu, 4), (.facet 13 .lu, 65), (.facet 14 .lu, 208), (.facet 21 .lu, 9), (.facet 24 .lu, 9), (.facet 57 .lu, 201), (.facet 113 .lu, 1667), (.facet 114 .lu, 1667), (.facet 122 .lu, 9), (.facet 157 .lu, 20), (.facet 194 .lu, 9), (.facet 214 .lu, 9)])
                        )
                    )
                    (
                      .leaf (.farkas [] [(.stat 1, 16), (.stat 11, 1), (.stat 38, 53), (.stat 108, 132), (.stat 109, 50), (.stat 131, 34), (.stat 156, 34), (.stat 164, 3), (.stat 207, 13), (.stat 212, 34), (.stat 242, 7), (.stat 261, 3), (.facet 115 .ll, 34), (.facet 116 .ll, 34), (.facet 156 .ll, 55), (.facet 22 .uu, 3), (.facet 58 .uu, 50), (.facet 156 .uu, 12), (.facet 233 .uu, 3), (.facet 11 .lu, 125), (.facet 24 .lu, 7), (.facet 57 .lu, 132), (.facet 122 .lu, 34), (.facet 157 .lu, 67), (.facet 194 .lu, 34), (.facet 214 .lu, 7), (.facet 24 .ul, 26)])
                    )
                )
                (
                  .split [.evalOp 22, .evalOp 51, .evalOp 155, .rowTighten 108 57, .backMul 57 true] 3 3025989
                    (
                      .split [.evalOp 17, .evalOp 20, .evalOp 114, .evalOp 193, .rowTighten 130 19, .backMul 19 true] 2 55500000
                        (
                          .leaf (.farkas [.evalOp 12, .evalOp 14, .evalOp 18, .evalOp 23, .evalOp 121] [(.stat 1, 221), (.stat 7, 325), (.stat 9, 56), (.stat 11, 4), (.stat 20, 1654), (.stat 38, 630), (.stat 94, 16626), (.stat 97, 1344), (.stat 108, 977), (.stat 109, 630), (.stat 126, 659), (.stat 128, 2441), (.stat 130, 16626), (.stat 156, 111), (.stat 161, 913), (.stat 207, 56), (.stat 212, 111), (.facet 11 .ll, 17839), (.facet 156 .ll, 222), (.facet 58 .uu, 630), (.facet 13 .lu, 913), (.facet 14 .lu, 2116), (.facet 21 .lu, 111), (.facet 57 .lu, 977), (.facet 113 .lu, 16626), (.facet 114 .lu, 16626), (.facet 122 .lu, 111), (.facet 157 .lu, 222), (.facet 24 .ul, 111), (.facet 194 .ul, 111)])
                        )
                        (
                          .leaf (.farkas [] [(.stat 1, 28), (.stat 7, 29), (.stat 9, 10), (.stat 10, 1), (.stat 20, 67), (.stat 38, 131), (.stat 108, 192), (.stat 109, 124), (.stat 126, 58), (.stat 128, 216), (.stat 130, 1468), (.stat 156, 18), (.stat 161, 295), (.stat 164, 7), (.stat 207, 7), (.stat 212, 18), (.stat 242, 11), (.stat 261, 7), (.stat 487, 1468), (.facet 11 .ll, 1946), (.facet 22 .ll, 7), (.facet 156 .ll, 4), (.facet 58 .uu, 124), (.facet 156 .uu, 32), (.facet 233 .uu, 7), (.facet 13 .lu, 295), (.facet 14 .lu, 187), (.facet 21 .lu, 18), (.facet 24 .lu, 18), (.facet 57 .lu, 192), (.facet 113 .lu, 1468), (.facet 114 .lu, 1468), (.facet 122 .lu, 18), (.facet 157 .lu, 35), (.facet 194 .lu, 18), (.facet 214 .lu, 11)])
                        )
                    )
                    (
                      .leaf (.farkas [] [(.stat 1, 2), (.stat 9, 2), (.stat 38, 8), (.stat 108, 12), (.stat 109, 8), (.stat 156, 4), (.stat 207, 1), (.stat 212, 4), (.facet 156 .ll, 6), (.facet 58 .uu, 8), (.facet 156 .uu, 1), (.facet 11 .lu, 13), (.facet 21 .lu, 4), (.facet 24 .lu, 1), (.facet 57 .lu, 12), (.facet 157 .lu, 7), (.facet 194 .lu, 4), (.facet 24 .ul, 3)])
                    )
                )
            )
        )
    )
    (
      .split [.evalOp 12, .evalOp 13, .evalOp 22, .evalOp 23, .evalOp 59, .evalOp 121, .evalOp 156, .evalOp 157, .backMul 13 false] 1 13536617
        (
          .split [.evalOp 11, .evalOp 15, .evalOp 30, .evalOp 70, .evalOp 71, .rowTighten 21 6, .rowTighten 55 70, .rowTighten 97 1, .rowTighten 97 4, .rowTighten 116 72, .rowTighten 204 153, .rowTighten 205 154, .rowTighten 236 216, .backMul 72 true, .evalOp 11, .evalOp 30, .evalOp 68, .evalOp 71, .evalOp 72, .rowTighten 20 6, .rowTighten 87 13, .rowTighten 97 1, .rowTighten 97 4, .rowTighten 116 71, .rowTighten 116 72, .backMul 13 false, .backMul 71 true, .backMul 72 true, .evalOp 11, .evalOp 30, .evalOp 68, .evalOp 71, .evalOp 72, .rowTighten 20 6, .rowTighten 39 51, .rowTighten 87 13, .rowTighten 97 1, .rowTighten 97 4, .rowTighten 108 57, .rowTighten 116 72, .rowTighten 116 9, .rowTighten 126 111, .rowTighten 242 214, .backMul 13 false, .backMul 57 true, .backMul 72 true, .backMul 214 true, .evalOp 11, .evalOp 14, .evalOp 15, .evalOp 18, .evalOp 30, .evalOp 31, .evalOp 32, .evalOp 51, .evalOp 68, .evalOp 69, .evalOp 73, .evalOp 112, .rowTighten 87 13, .rowTighten 258 230, .backMul 13 false, .evalOp 17, .evalOp 68, .evalOp 69, .evalOp 72, .rowTighten 107 56, .rowTighten 116 71, .rowTighten 116 9, .rowTighten 257 230, .backMul 56 true, .backMul 71 true, .rowTighten 43 8] 5 6502509
            (
              .split [.evalOp 51, .evalOp 56, .evalOp 57, .evalOp 69, .evalOp 214, .backMul 56 true, .backMul 57 true, .backMul 214 true, .backMul 230 true, .rowTighten 43 8] 3 3030934
                (
                  .split [.evalOp 13, .evalOp 17, .evalOp 68, .evalOp 69, .evalOp 73, .rowTighten 258 230, .backMul 230 true] 2 66500000
                    (
                      .split [.evalOp 12, .evalOp 14, .evalOp 23] 1 12074280
                        (
                          .leaf (.farkas [] [(.stat 38, 4), (.stat 87, 21), (.stat 108, 8), (.stat 109, 4), (.facet 11 .uu, 30), (.facet 58 .uu, 4), (.facet 13 .lu, 21), (.facet 57 .lu, 8)])
                        )
                        (
                          .leaf (.farkas [.evalOp 11, .evalOp 18, .evalOp 30, .evalOp 51, .rowTighten 20 6, .rowTighten 39 51, .rowTighten 87 13, .rowTighten 97 4, .rowTighten 242 214, .backMul 13 false, .backMul 214 true, .evalOp 14, .evalOp 18, .evalOp 30, .evalOp 68, .evalOp 69, .evalOp 71, .evalOp 72, .evalOp 73, .evalOp 74, .evalOp 112, .evalOp 114, .rowTighten 107 56, .rowTighten 116 71, .backMul 56 true, .backMul 71 true] [(.stat 1, 94), (.stat 7, 267), (.stat 10, 20), (.stat 19, 10), (.stat 38, 684), (.stat 52, 520), (.stat 55, 455), (.stat 56, 3373), (.stat 87, 1391), (.stat 107, 2), (.stat 108, 967), (.stat 109, 460), (.stat 116, 3380), (.stat 117, 11731), (.stat 126, 280), (.stat 128, 1355), (.stat 130, 11731), (.stat 235, 81), (.stat 240, 4), (.stat 242, 81), (.stat 245, 81), (.facet 11 .ll, 13555), (.facet 74 .ll, 4531), (.facet 58 .uu, 541), (.facet 69 .uu, 3373), (.facet 72 .uu, 3380), (.facet 74 .uu, 7201), (.facet 217 .uu, 81), (.facet 13 .lu, 1391), (.facet 14 .lu, 1089), (.facet 57 .lu, 967), (.facet 113 .lu, 11731), (.facet 114 .lu, 11206), (.facet 214 .lu, 81), (.facet 56 .ul, 2), (.facet 71 .ul, 3380), (.facet 114 .ul, 526)])
                        )
                    )
                    (
                      .leaf (.farkas [] [(.stat 1, 243), (.stat 3, 164), (.stat 4, 220), (.stat 6, 79), (.stat 10, 31), (.stat 19, 4), (.stat 20, 617), (.stat 38, 823), (.stat 52, 571), (.stat 55, 519), (.stat 56, 3604), (.stat 87, 6672), (.stat 108, 613), (.stat 116, 3850), (.stat 117, 8190), (.stat 126, 131), (.stat 128, 619), (.stat 130, 5359), (.stat 205, 20), (.stat 235, 671), (.stat 240, 31), (.stat 242, 671), (.stat 245, 671), (.stat 257, 20), (.stat 259, 1), (.facet 11 .ll, 19720), (.facet 19 .ll, 2831), (.facet 58 .uu, 671), (.facet 69 .uu, 3604), (.facet 72 .uu, 3850), (.facet 74 .uu, 8190), (.facet 217 .uu, 671), (.facet 14 .lu, 698), (.facet 16 .lu, 2831), (.facet 57 .lu, 613), (.facet 113 .lu, 5359), (.facet 214 .lu, 671), (.facet 230 .lu, 20), (.facet 13 .ul, 6672), (.facet 71 .ul, 3850), (.facet 114 .ul, 5359)])
                    )
                )
                (
                  .leaf (.farkas [] [(.stat 1, 73), (.stat 7, 338), (.stat 10, 55), (.stat 18, 17), (.stat 20, 146), (.stat 38, 796), (.stat 43, 1), (.stat 52, 756), (.stat 55, 661), (.stat 56, 4907), (.stat 107, 12), (.stat 108, 507), (.stat 116, 4907), (.stat 117, 11152), (.stat 126, 272), (.stat 128, 1288), (.stat 130, 11152), (.stat 230, 3), (.stat 232, 7), (.stat 235, 557), (.stat 240, 25), (.stat 242, 557), (.stat 245, 557), (.facet 11 .ll, 9826), (.facet 31 .uu, 50), (.facet 58 .uu, 557), (.facet 69 .uu, 4907), (.facet 72 .uu, 4907), (.facet 74 .uu, 11152), (.facet 217 .uu, 557), (.facet 13 .lu, 7), (.facet 14 .lu, 950), (.facet 57 .lu, 504), (.facet 113 .lu, 11152), (.facet 114 .lu, 11152), (.facet 214 .lu, 557), (.facet 32 .ul, 50), (.facet 56 .ul, 12), (.facet 57 .ul, 3), (.facet 71 .ul, 4907), (.facet 211 .ul, 7)])
                )
            )
            (
              .leaf (.farkas [.evalOp 51, .evalOp 72, .rowTighten 109 58, .rowTighten 116 71, .rowTighten 116 9, .rowTighten 242 214, .backMul 71 true, .backMul 72 true, .backMul 214 true, .evalOp 69, .evalOp 73, .rowTighten 52 3] [(.stat 1, 16), (.stat 7, 32), (.stat 38, 113), (.stat 52, 46), (.stat 55, 40), (.stat 56, 296), (.stat 87, 582), (.stat 107, 1), (.stat 108, 66), (.stat 109, 59), (.stat 116, 296), (.stat 117, 902), (.stat 126, 22), (.stat 128, 104), (.stat 130, 902), (.stat 235, 43), (.stat 240, 3), (.stat 242, 43), (.stat 245, 43), (.facet 11 .ll, 1886), (.facet 74 .ll, 458), (.facet 58 .uu, 103), (.facet 69 .uu, 296), (.facet 72 .uu, 296), (.facet 74 .uu, 444), (.facet 217 .uu, 43), (.facet 13 .lu, 582), (.facet 14 .lu, 72), (.facet 57 .lu, 66), (.facet 113 .lu, 902), (.facet 214 .lu, 43), (.facet 56 .ul, 1), (.facet 71 .ul, 296), (.facet 114 .ul, 902)])
            )
        )
        (
          .split [.evalOp 11, .evalOp 30, .evalOp 31, .evalOp 32, .evalOp 34, .evalOp 51, .rowTighten 20 6, .rowTighten 39 51, .rowTighten 40 53, .rowTighten 87 13, .rowTighten 97 4, .rowTighten 108 57, .rowTighten 113 34, .rowTighten 242 214, .rowTighten 306 287, .backMul 13 false, .backDiv 34 false, .backMul 57 true, .backMul 214 true, .evalOp 14, .evalOp 20, .evalOp 30, .evalOp 69, .evalOp 71, .evalOp 73, .evalOp 112, .evalOp 193, .rowTighten 1 2, .rowTighten 7 18, .rowTighten 11 23, .rowTighten 45 59, .rowTighten 138 121, .evalOp 22] 4 7342213
            (
              .split [.evalOp 14, .evalOp 18, .evalOp 53, .evalOp 68, .evalOp 69, .evalOp 72, .evalOp 111, .evalOp 112, .evalOp 162, .evalOp 193, .evalOp 210, .rowTighten 116 71, .rowTighten 116 9, .backMul 71 true, .evalOp 73] 5 6502509
                (
                  .split [.evalOp 22, .evalOp 51, .evalOp 53, .evalOp 69, .evalOp 136, .evalOp 214, .evalOp 215] 3 3301823
                    (
                      .split [.evalOp 13, .evalOp 20, .evalOp 21, .evalOp 68, .evalOp 151, .evalOp 170, .evalOp 210, .rowTighten 87 11, .rowTighten 99 1, .rowTighten 202 192, .backMul 192 true, .evalOp 18, .evalOp 30, .evalOp 51, .evalOp 69, .evalOp 70, .evalOp 71, .evalOp 73, .rowTighten 21 6, .rowTighten 38 51, .rowTighten 55 70, .rowTighten 204 153, .rowTighten 205 154, .rowTighten 243 215, .backMul 71 true, .backMul 215 true, .evalOp 30, .evalOp 34, .evalOp 69, .evalOp 71, .evalOp 155, .rowTighten 116 9, .backDiv 34 false, .evalOp 14, .evalOp 73, .rowTighten 1 2, .rowTighten 11 23, .rowTighten 45 59, .evalOp 22, .evalOp 31] 2 65268756
                        (
                          .leaf (.farkas [.evalOp 12, .evalOp 14, .evalOp 18, .evalOp 23, .evalOp 112] [(.stat 1, 9), (.stat 7, 31), (.stat 10, 3), (.stat 19, 10), (.stat 20, 15), (.stat 38, 39), (.stat 52, 39), (.stat 55, 47), (.stat 56, 344), (.stat 116, 344), (.stat 117, 1235), (.stat 126, 29), (.stat 128, 143), (.stat 130, 1235), (.stat 161, 34), (.stat 205, 33), (.stat 242, 90), (.stat 261, 35), (.facet 11 .ll, 1243), (.facet 69 .ll, 344), (.facet 72 .ll, 344), (.facet 74 .ll, 394), (.facet 234 .ll, 35), (.facet 74 .uu, 841), (.facet 233 .uu, 35), (.facet 13 .lu, 34), (.facet 71 .lu, 305), (.facet 113 .lu, 1235), (.facet 114 .lu, 1235), (.facet 214 .lu, 90), (.facet 14 .ul, 112), (.facet 71 .ul, 39)])
                        )
                        (
                          .leaf (.farkas [.evalOp 12, .evalOp 13, .evalOp 14, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 31, .evalOp 32, .evalOp 34, .evalOp 59, .evalOp 112, .evalOp 151, .evalOp 170, .rowTighten 87 11, .rowTighten 99 1, .rowTighten 148 136, .rowTighten 202 192, .rowTighten 242 214, .backMul 13 false, .backDiv 34 true, .backMul 71 true, .backMul 192 true, .backMul 214 true, .evalOp 18, .evalOp 20, .evalOp 30, .evalOp 51, .evalOp 68, .evalOp 69, .evalOp 70, .evalOp 71, .evalOp 72, .evalOp 73, .evalOp 210, .evalOp 211, .rowTighten 21 6, .rowTighten 38 51, .rowTighten 55 70, .rowTighten 116 71, .rowTighten 204 153, .rowTighten 205 154, .rowTighten 232 32, .rowTighten 243 215, .rowTighten 307 287, .backMul 71 true, .backMul 215 true] [(.stat 1, 36), (.stat 7, 37), (.stat 9, 1), (.stat 10, 6), (.stat 18, 22), (.stat 38, 45), (.stat 45, 3), (.stat 52, 46), (.stat 55, 54), (.stat 56, 403), (.stat 116, 403), (.stat 117, 1318), (.stat 126, 27), (.stat 128, 152), (.stat 130, 1318), (.stat 148, 18), (.stat 161, 6), (.stat 164, 1), (.stat 202, 17), (.stat 230, 6), (.stat 232, 17), (.stat 242, 98), (.stat 243, 5), (.stat 248, 4), (.stat 249, 4), (.stat 250, 4), (.stat 261, 37), (.stat 307, 9), (.stat 325, 30), (.facet 22 .ll, 14), (.facet 31 .ll, 100), (.facet 69 .ll, 403), (.facet 72 .ll, 403), (.facet 74 .ll, 1318), (.facet 192 .ll, 17), (.facet 220 .ll, 4), (.facet 221 .ll, 4), (.facet 234 .ll, 12), (.facet 233 .uu, 37), (.facet 234 .uu, 25), (.facet 13 .lu, 23), (.facet 14 .lu, 115), (.facet 21 .lu, 30), (.facet 32 .lu, 100), (.facet 71 .lu, 403), (.facet 113 .lu, 1318), (.facet 114 .lu, 1318), (.facet 214 .lu, 98), (.facet 215 .lu, 5), (.facet 286 .lu, 30), (.facet 288 .lu, 30), (.facet 24 .ul, 30), (.facet 170 .ul, 17), (.facet 211 .ul, 17)])
                        )
                    )
                    (
                      .leaf (.farkas [.evalOp 20, .evalOp 68, .evalOp 69, .evalOp 72, .evalOp 162, .rowTighten 116 9, .evalOp 73] [(.stat 1, 4), (.stat 7, 31), (.stat 10, 1), (.stat 19, 1), (.stat 21, 29), (.stat 38, 8), (.stat 40, 97), (.stat 45, 2), (.stat 52, 36), (.stat 55, 46), (.stat 56, 290), (.stat 116, 346), (.stat 117, 930), (.stat 126, 22), (.stat 128, 107), (.stat 130, 930), (.stat 148, 21), (.stat 175, 33), (.stat 176, 722), (.stat 307, 6), (.stat 325, 27), (.facet 11 .ll, 891), (.facet 22 .ll, 17), (.facet 69 .ll, 290), (.facet 72 .ll, 346), (.facet 74 .ll, 431), (.facet 164 .ll, 722), (.facet 74 .uu, 499), (.facet 14 .lu, 77), (.facet 21 .lu, 27), (.facet 24 .lu, 27), (.facet 71 .lu, 346), (.facet 113 .lu, 930), (.facet 114 .lu, 930), (.facet 163 .lu, 722), (.facet 288 .lu, 27), (.facet 286 .ul, 27)])
                    )
                )
                (
                  .leaf (.farkas [] [(.stat 1, 2513), (.stat 7, 2045), (.stat 9, 49), (.stat 10, 446), (.stat 19, 878), (.stat 21, 9890), (.stat 38, 276), (.stat 40, 4641), (.stat 52, 6088), (.stat 55, 10695), (.stat 56, 17938), (.stat 87, 13700), (.stat 116, 79991), (.stat 117, 81538), (.stat 126, 1936), (.stat 128, 9419), (.stat 130, 81538), (.stat 156, 81), (.stat 164, 45), (.stat 175, 2257), (.stat 176, 34711), (.stat 207, 31), (.stat 212, 81), (.stat 230, 358), (.stat 231, 1175), (.stat 242, 84), (.stat 261, 45), (.facet 11 .ll, 108056), (.facet 22 .ll, 29), (.facet 31 .ll, 6024), (.facet 69 .ll, 17938), (.facet 72 .ll, 79991), (.facet 74 .ll, 81538), (.facet 156 .ll, 207), (.facet 164 .ll, 34711), (.facet 233 .uu, 45), (.facet 13 .lu, 16049), (.facet 14 .lu, 7374), (.facet 21 .lu, 81), (.facet 32 .lu, 6024), (.facet 71 .lu, 79991), (.facet 113 .lu, 81538), (.facet 114 .lu, 81538), (.facet 157 .lu, 207), (.facet 163 .lu, 34711), (.facet 211 .lu, 1175), (.facet 214 .lu, 84), (.facet 24 .ul, 81), (.facet 122 .ul, 81), (.facet 194 .ul, 81)])
                )
            )
            (
              .leaf (.farkas [] [(.stat 1, 18), (.stat 11, 2), (.stat 38, 57), (.stat 87, 69), (.stat 108, 114), (.stat 109, 44), (.stat 156, 35), (.stat 164, 14), (.stat 207, 13), (.stat 212, 35), (.stat 242, 36), (.stat 261, 14), (.facet 22 .ll, 12), (.facet 156 .ll, 62), (.facet 58 .uu, 44), (.facet 233 .uu, 14), (.facet 13 .lu, 69), (.facet 21 .lu, 35), (.facet 57 .lu, 114), (.facet 122 .lu, 35), (.facet 157 .lu, 62), (.facet 214 .lu, 36), (.facet 24 .ul, 35), (.facet 194 .ul, 35)])
            )
        )
    )

theorem counts : tree.count = (49, 25) := by decide +kernel

theorem check : verifySplitTree model startBox tree = true := by decide +kernel

theorem refutes : Refutes model startBox :=
  refutes_of_verifySplitTree check

end Erdos1033.Band0Low.CenterChunk09
