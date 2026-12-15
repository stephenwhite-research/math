import band0_low.Kernel
import band0_low.EmptyModel

/-! Band 0 `low` role `empty` chunk 09 (39 nodes, 20 leaves). -/

set_option autoImplicit false

namespace Erdos1033.Band0Low.EmptyChunk09

open Erdos1033.Band0Low.Kernel
open Erdos1033.Band0Low.EmptyModel

def startBox : Box :=
.node
  (.node
      (.node (some (⟨3612270, 3940000⟩)) (some (⟨10406565, 16666670⟩)) (some (⟨50000000, 72000000⟩)) (some (⟨1503652, 4096063⟩)) (some (⟨5775644, 8927563⟩)) (some (⟨4577826, 8427193⟩)) (some (⟨62439, 166667⟩)) (some (⟨2258379, 100000000⟩)))
      (.node (some (⟨0, 100000000⟩)) (some (⟨0, 561394⟩)) (some (⟨0, 14064852⟩)) (some (⟨375913, 656667⟩)) (some (⟨28000000, 50000000⟩)) (some (⟨751826, 2048032⟩)) (some (⟨1617180, 4463782⟩)) (some (⟨4210701, 40780305⟩)))
      (.node (some (⟨375913, 3640688⟩)) (some (⟨7455225, 16351474⟩)) (some (⟨(-4087874), 19429640⟩)) (some (⟨(-668428), 3177033⟩)) (some (⟨41963937, 44884078⟩)) (some (⟨20981968, 32316537⟩)) (some (⟨285166, 16854386⟩)) (some (⟨0, 44000000⟩)))
      (.node (some (⟨0, 29309052⟩)) (some (⟨10891566, 16963626⟩)) (some (⟨(-16330777), 26674704⟩)) (some (⟨(-2764210), 4524998⟩)) (some (⟨20939202, 30722689⟩)) (some (⟨2179051, 5120450⟩)) (some (⟨10239898, 16604231⟩)) (some (⟨0, 7305862⟩)))
      (.node (some (⟨0, 26098086⟩)) (some (⟨1456918, 30097118⟩)) (some (⟨4266000, 48301706⟩)) (some (⟨6900000, 50000010⟩)) (some (⟨7340425, 100000020⟩)) (some (⟨(-20), 92659575⟩)) (some (⟨(-10), 46329788⟩)) (some (⟨(-18370050), 33426717⟩)))
      (.node (some (⟨(-5821506), 10592994⟩)) (some (⟨3773270, 22440100⟩)) (some (⟨226396, 11220050⟩)) (some (⟨7707540, 63380300⟩)) (some (⟨177273, 10563386⟩)) (some (⟨(-16392440), 20652650⟩)) (some (⟨(-6052241), 3497110⟩)) (some (⟨102662, 3388065⟩)))
      (.node (some (⟨(-191906), 3053274⟩)) (some (⟨14690, 18526417⟩)) (some (⟨1238, 1561257⟩)) (some (⟨1812705, 15875772⟩)) (some (⟨1238, 539444⟩)) (some (⟨(-8735502), 24850688⟩)) (some (⟨(-3611717), 4098542⟩)) (some (⟨2258379, 100000000⟩)))
      (.node (some (⟨190318, 8427193⟩)) (some (⟨0, 16666670⟩)) (some (⟨(-14533670), 16492670⟩)) (some (⟨0, 88000000⟩)) (some (⟨0, 293920⟩)) (some (⟨(-48091968), 245199596⟩)) (some (⟨(-24045984), 122599798⟩)) (some (⟨(-48091968), 245199596⟩))))
  (.node
      (.node (some (⟨0, 100000000⟩)) (some (⟨0, 33333340⟩)) (some (⟨7416560, 49919500⟩)) (some (⟨444993, 24959750⟩)) (some (⟨0, 6356482⟩)) (some (⟨0, 1727289⟩)) (some (⟨0, 3381025⟩)) (some (⟨0, 561394⟩)))
      (.node (some (⟨0, 861263⟩)) (some (⟨(-10938414), 6738856⟩)) (some (⟨(-9625805), 5930194⟩)) (some (⟨0, 47000000⟩)) (some (⟨0, 783333334⟩)) (some (⟨(-28745340), 310763174⟩)) (some (⟨(-25295900), 273471594⟩)) (some (⟨(-25295900), 1056804928⟩)))
      (.node (some (⟨(-193808513), 193809570⟩)) (some (⟨56000000, 100000000⟩)) (some (⟨(-1582868), 3933203⟩)) (some (⟨(-886406), 3933203⟩)) (some (⟨0, 4576668⟩)) (some (⟨(-68646622), 50649628⟩)) (some (⟨(-12041906), 8884895⟩)) (some (⟨(-28900340), 32998340⟩)))
      (.node (some (⟨(-11808593), 13483023⟩)) (some (⟨(-16808593), 13483023⟩)) (some (⟨(-14791562), 11865061⟩)) (some (⟨(-4381466), 8039988⟩)) (some (⟨(-20583601), 19205787⟩)) (some (⟨0, 14666670⟩)) (some (⟨(-52191513), 52524119⟩)) (some (⟨(-21325296), 21461198⟩)))
      (.node (some (⟨1926885, 29788788⟩)) (some (⟨(-20629745), 16644999⟩)) (some (⟨500, 52923⟩)) (some (⟨(-5937914), 6791779⟩)) (some (⟨(-5225365), 5976766⟩)) (some (⟨20646463, 33270901⟩)) (some (⟨0, 29321900⟩)) (some (⟨(-66846743), 52524119⟩)))
      (.node (some (⟨(-27313379), 21461198⟩)) (some (⟨(-1173008), 1330183⟩)) (some (⟨0, 5593705⟩)) (some (⟨0, 1431956⟩)) (some (⟨0, 247014⟩)) (some (⟨0, 13970680⟩)) (some (⟨0, 639392⟩)) (some (⟨11551288, 17855126⟩)))
      (.node (some (⟨(-651837), 4541968⟩)) (some (⟨(-120592), 840274⟩)) (some (⟨(-840270), 8177385⟩)) (some (⟨80500, 17390094⟩)) (some (⟨1806135, 3703600⟩)) (some (⟨(-8184018), 8896502⟩)) (some (⟨(-16368036), 17793004⟩)) (some (⟨22288896, 66235536⟩)))
      (.node (some (⟨1337333, 33117768⟩)) (some (⟨0, 132000000⟩)) (some (⟨0, 440880⟩)) (some (⟨0, 2299811⟩)) (some (⟨100000000, 144000000⟩)) (some (⟨(-247014), 6809729⟩)) (some (⟨(-247014), 9806010⟩)) (some (⟨(-69694265), 55876722⟩))))
  (.node
      (.node (some (⟨(-26768256), 21461198⟩)) (some (⟨(-142965), 3264775⟩)) (some (⟨(-40030), 1632388⟩)) (some (⟨572054, 11841416⟩)) (some (⟨0, 1773232⟩)) (some (⟨0, 7236421⟩)) (some (⟨0, 609828⟩)) (some (⟨0, 27887464⟩)))
      (.node (some (⟨1372720, 16461350⟩)) (some (⟨(-4006500), 4603013⟩)) (some (⟨(-573585), 7651403⟩)) (some (⟨3861516, 29016490⟩)) (some (⟨(-19918841), 14696745⟩)) (some (⟨(-9974160), 33125743⟩)) (some (⟨(-3334035), 11072849⟩)) (some (⟨(-9337512), 31011334⟩)))
      (.node (some (⟨(-1554964), 5164278⟩)) (some (⟨41878404, 61467218⟩)) (some (⟨(-9211528), 10453154⟩)) (some (⟨35849652, 63626429⟩)) (some (⟨(-54817), 114176⟩)) (some (⟨(-14266345), 10567330⟩)) (some (⟨(-12554384), 9299251⟩)) (some (⟨0, 3836972⟩)))
      (.node (some (⟨(-1303674), 9083886⟩)) (some (⟨0, 166667⟩)) (some (⟨0, 3707965⟩)) (some (⟨0, 244444500⟩)) (some (⟨146060000, 146387730⟩)) (some (⟨8763600, 73193865⟩)) (some (⟨0, 0⟩)) (some (⟨0, 0⟩)))
      (.node (some (⟨(-38533700), 22316500⟩)) (some (⟨(-6422285), 3719418⟩)) (some (⟨(-1454782), 4138552⟩)) (some (⟨0, 3000000⟩)) (some (⟨0, 2748779⟩)) (some (⟨(-10560837), 5174200⟩)) (some (⟨(-1548924), 758883⟩)) (some (⟨0, 4541943⟩)))
      (.node (some (⟨(-4541943), 15307067⟩)) (some (⟨(-136259), 459213⟩)) (some (⟨176397, 501000⟩)) (some (⟨(-72814), 82629⟩)) (some (⟨(-12400670), 33146340⟩)) (some (⟨(-3500531), 1715058⟩)) (some (⟨(-3082629), 5072814⟩)) (some (⟨(-513371), 844810⟩)))
      (.node (some (⟨0, 44000000⟩)) (some (⟨0, 7242994⟩)) (some (⟨(-4006501), 4603013⟩)) (some (⟨25000000, 51840000⟩)) (some (⟨28000000, 94000000⟩)) (some (⟨26595744, 185142858⟩)) (some (⟨(-13768116), 2939333334⟩)) (some (⟨(-371610214), 426937873⟩)))
      (.node (some (⟨(-31884058), 1466666667⟩)) (some (⟨(-185425827), 213033187⟩)) (some (⟨0, 82720000⟩)) (some (⟨0, 138143⟩)) (some (⟨0, 8400000⟩)) (some (⟨0, 7392000⟩)) (some (⟨42484793, 48320419⟩)) (some (⟨2454654, 34209800⟩))))
  (.node
      (.node (some (⟨0, 100000000⟩)) (some (⟨0, 33333340⟩)) (some (⟨(-149069), 166667⟩)) (some (⟨(-308000), 334000⟩)) (some (⟨86809900, 96307230⟩)) (some (⟨5208594, 48153615⟩)) (some (⟨0, 140000000⟩)) (some (⟨(-537601098), 147255223⟩)))
      (.node (some (⟨(-88664776), 78133170⟩)) (some (⟨0, 2500000⟩)) (some (⟨(-451862898), 392546100⟩)) (some (⟨(-74524257), 65672263⟩)) (some (⟨(-22574406), 80981444⟩)) (some (⟨(-11769576), 13356003⟩)) (some (⟨97739581, 103902937⟩)) (some (⟨5395175, 52468161⟩)))
      (.node (some (⟨0, 100000000⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 8427193⟩)) (some (⟨0, 16666670⟩)) (some (⟨(-154000), 167000⟩)) (some (⟨0, 16666670⟩)) (some (⟨0, 8427193⟩)) (some (⟨0, 16653670⟩)))
      (.node (some (⟨0, 2777779⟩)) (some (⟨0, 2775613⟩)) (some (⟨0, 1398909⟩)) (some (⟨3434, 2775613⟩)) (some (⟨0, 200000000⟩)) (some (⟨0, 5551226⟩)) (some (⟨0, 1400001⟩)) (some (⟨0, 100000000⟩)))
      (.node (some (⟨0, 16666670⟩)) (some (⟨100000000, 200000000⟩)) (some (⟨3434, 5551226⟩)) (some (⟨0, 16491870⟩)) (some (⟨(-25647), 27812⟩)) (some (⟨117598, 500001⟩)) (some (⟨41, 83501⟩)) (some (⟨176397, 8901000⟩)))
      (.node (some (⟨(-1293642), 1468013⟩)) (some (⟨(-8351018), 8883502⟩)) (some (⟨(-1390751), 1479430⟩)) (some (⟨4439999, 71138499⟩)) (some (⟨577, 118802⟩)) (some (⟨15, 2511⟩)) (some (⟨0, 0⟩)) (some (⟨(-36313437), 21143653⟩)))
      (.node (some (⟨(-6052241), 3523943⟩)) (some (⟨(-17329767), 26656853⟩)) (some (⟨(-2888296), 4442810⟩)) (some (⟨(-19646767), 21143653⟩)) (some (⟨(-3274462), 3523943⟩)) (some (⟨(-8735502), 25017688⟩)) (some (⟨(-1454782), 4166364⟩)) (some (⟨(-15938414), 6738856⟩)))
      (.node (some (⟨(-14025805), 5930194⟩)) (some (⟨0, 13490451⟩)) (some (⟨0, 22485⟩)) (some (⟨(-28900340), 33332340⟩)) (some (⟨(-11808593), 13619495⟩)) (some (⟨(-16808593), 13619495⟩)) (some (⟨(-14791562), 11985156⟩)) (some (⟨2300000, 17000670⟩))))
  (.node
      (.node (some (⟨0, 14960590⟩)) (some (⟨(-52485433), 52524119⟩)) (some (⟨(-21445391), 21461198⟩)) (some (⟨0, 27411⟩)) (some (⟨(-5968541), 6822406⟩)) (some (⟨(-5252317), 6003718⟩)) (some (⟨0, 220001⟩)) (some (⟨(-25432334), 26583690⟩)))
      (.node (some (⟨(-12716167), 13291845⟩)) (some (⟨(-48091968), 245346556⟩)) (some (⟨(-25285340), 29049980⟩)) (some (⟨0, 146960⟩)) (some (⟨0, 17034⟩)) (some (⟨(-14275223), 10635566⟩)) (some (⟨(-12562197), 9359299⟩)) (some (⟨(-14245193), 16658537⟩)))
      (.node (some (⟨(-8794586), 10284517⟩)) (some (⟨(-101059), 110182⟩)) (some (⟨(-11293188), 10394699⟩)) (some (⟨(-9938006), 9147336⟩)) (some (⟨0, 37175153⟩)) (some (⟨0, 7792698⟩)) (some (⟨(-4135363), 16422182⟩)) (some (⟨0, 0⟩)))
      (.node (some (⟨(-9398552), 37323140⟩)) (some (⟨(-1549997), 6155284⟩)) (some (⟨58799, 500001⟩)) (some (⟨(-23497), 93309⟩)) (some (⟨(-3971037), 6248593⟩)) (some (⟨(-3494513), 5498762⟩)) (some (⟨0, 0⟩)) (some (⟨0, 22349959⟩)))
      (.node (some (⟨0, 4685024⟩)) (some (⟨0, 2500000⟩)) (some (⟨0, 50000000⟩)) (some (⟨0, 50000000⟩)) (some (⟨0, 4756020⟩)) (some (⟨0, 8223205⟩)) (some (⟨0, 12979225⟩)) (some (⟨0, 9345042⟩)))
      (.node (some (⟨0, 561394⟩)) (some (⟨0, 247014⟩)) (some (⟨(-8943075), 16103413⟩)) (some (⟨(-8943075), 16103413⟩)) (some (⟨0, 5416650⟩)) (some (⟨(-28296726), 22831061⟩)) (some (⟨(-12700517), 12700448⟩)) (some (⟨(-40997243), 35531509⟩)))
      (.node (some (⟨(-38537409), 33399619⟩)) (some (⟨(-26598923), 21461198⟩)) (some (⟨0, 22000000⟩)) (some (⟨379565, 4877465⟩)) (some (⟨(-181952), 4877465⟩)) (some (⟨(-40030), 1073670⟩)) (some (⟨10968357, 25427197⟩)) (some (⟨21936714, 96027458⟩)))
      (.node (some (⟨0, 94000000⟩)) (some (⟨(-43100000), 50000010⟩)) (some (⟨(-37928000), 44000009⟩)) (some (⟨10968357, 48013729⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 88000000⟩)) (some (⟨(-50000000), 94000000⟩)) (some (⟨(-4541943), 8538853⟩))))
  (.node
      (.node (some (⟨0, 73334⟩)) (some (⟨(-98091968), 94651842⟩)) (some (⟨(-144156), 139101⟩)) (some (⟨(-1303674), 9083886⟩)) (some (⟨(-72440100), 46226730⟩)) (some (⟨(-106458), 98171⟩)) (some (⟨(-651837), 4541943⟩)) (some (⟨(-48096772), 42693648⟩)))
      (.node (some (⟨(-70684), 65181⟩)) (some (⟨(-77000), 83500⟩)) (some (⟨0, 100000000⟩)) (some (⟨(-1380674), 9167386⟩)) (some (⟨(-1214994), 8067300⟩)) (some (⟨(-136075), 147562⟩)) (some (⟨(-690337), 4583693⟩)) (some (⟨(-96466918), 75656672⟩)))
      (.node (some (⟨(-141768), 130732⟩)) (some (⟨(-86051), 93315⟩)) (some (⟨25092987, 46795151⟩)) (some (⟨0, 1795517⟩)) (some (⟨(-4374251), 708737⟩)) (some (⟨(-2187126), 354369⟩)) (some (⟨0, 100000000⟩)) (some (⟨(-50000000), 100000000⟩)))
      (.node (some (⟨(-4541943), 9083886⟩)) (some (⟨(-1147234), 7993820⟩)) (some (⟨(-3996910), 7993820⟩)) (some (⟨(-366413), 732825⟩)) (some (⟨0, 100000000⟩)) (some (⟨(-4111796), 666213⟩)) (some (⟨0, 100000000⟩)) (some (⟨(-573617), 3996910⟩)))
      (.node (some (⟨(-55185), 366413⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 100000000⟩)) (some (⟨(-1147234), 7993820⟩)) (some (⟨(-110369), 732825⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 100000000⟩)))
      (.node (some (⟨12500000, 23500000⟩)) (some (⟨(-324459), 2154336⟩)) (some (⟨(-1297834), 8617343⟩)) (some (⟨112500000, 162000000⟩)) (some (⟨(-2920126), 19389022⟩)) (some (⟨200000000, 376000000⟩)) (some (⟨(-5191335), 34469372⟩)) (some (⟨(-9475386), 1714674⟩)))
      (.node (some (⟨(-8906863), 1611794⟩)) (some (⟨(-37285544), 6190696⟩)) (some (⟨(-35048412), 5819255⟩)) (some (⟨(-83430474), 13428066⟩)) (some (⟨(-78424646), 12622383⟩)) (some (⟨(-147910176), 23426784⟩)) (some (⟨(-139035566), 22021177⟩)) (some (⟨0, 200000000⟩)))
      (.node (some (⟨0, 100000000⟩)) (some (⟨0, 50000000⟩)) (some (⟨(-25432334), 22000485⟩)) (some (⟨(-12716167), 15840350⟩)) (some (⟨0, 0⟩)) (some (⟨0, 261908⟩)) (some (⟨0, 0⟩)) (some (⟨0, 73334⟩))))
  (.node
      (.node (some (⟨50166154, 94413334⟩)) (some (⟨0, 94413334⟩)) (some (⟨38820200, 99148221⟩)) (some (⟨0, 4700000⟩)) (some (⟨1504984, 23603334⟩)) (some (⟨0, 23603334⟩)) (some (⟨(-49550804), 271214180⟩)) (some (⟨(-46577756), 254941330⟩)))
      (.node (some (⟨12541538, 44374267⟩)) (some (⟨0, 44374267⟩)) (some (⟨(-42325160), 37570411⟩)) (some (⟨(-79850003), 90094530⟩)) (some (⟨(-138746), 150458⟩)) (some (⟨231226, 15845150⟩)) (some (⟨0, 261908⟩)) (some (⟨0, 31690300⟩)))
      (.node (some (⟨(-9169550), 9169600⟩)) (some (⟨(-18339100), 18339200⟩)) (some (⟨0, 5110019⟩)) (some (⟨0, 13384⟩)) none none none none)
      .empty
      .empty
      .empty
      .empty
      .empty)
  .empty

noncomputable def tree : SplitTree :=
  .split [.evalOp 136] 2 61000000
    (
      .split [.evalOp 12, .evalOp 14, .evalOp 22, .evalOp 23, .evalOp 59, .evalOp 112, .evalOp 121] 1 13536617
        (
          .split (List.flatten [[.evalOp 11, .evalOp 112, .rowTighten 21 6, .rowTighten 55 70, .rowTighten 97 1, .rowTighten 101 2, .evalOp 11, .evalOp 12, .evalOp 13, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 20 6, .rowTighten 87 13, .rowTighten 97 1, .rowTighten 101 2, .backMul 13 false, .evalOp 11, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .evalOp 30, .evalOp 71, .rowTighten 20 6, .rowTighten 39 51, .rowTighten 87 13, .rowTighten 97 1, .rowTighten 97 4, .rowTighten 101 2, .rowTighten 116 72, .rowTighten 116 9, .rowTighten 126 111, .rowTighten 235 210, .rowTighten 273 247, .backMul 13 false, .backMul 72 true, .backMul 210 true, .evalOp 11, .evalOp 12, .evalOp 13, .evalOp 14, .evalOp 18, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .evalOp 30, .evalOp 51, .evalOp 69, .evalOp 247, .rowTighten 87 13, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24], [.rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .evalOp 12, .evalOp 14, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .evalOp 112, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 20, .evalOp 21, .rowTighten 101 2]]) 3 2819850
            (
              .split (List.flatten [[.evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .evalOp 68, .evalOp 69, .evalOp 247, .rowTighten 101 2, .evalOp 12, .evalOp 13, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21], [.evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 12, .evalOp 13, .evalOp 14, .evalOp 18, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .evalOp 112, .evalOp 151, .rowTighten 101 2, .backMul 13 false]]) 5 6502509
                (
                  .split [.evalOp 12, .evalOp 13, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .evalOp 51, .evalOp 210, .rowTighten 101 2, .backMul 13 false, .backMul 210 true, .evalOp 20, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .evalOp 12, .evalOp 13, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .evalOp 12, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 24, .rowTighten 101 2, .backMul 13 false, .evalOp 20, .evalOp 21, .evalOp 22, .rowTighten 101 2, .evalOp 23, .evalOp 24, .rowTighten 101 2, .evalOp 21, .evalOp 22, .rowTighten 101 2, .evalOp 12, .evalOp 14, .evalOp 23] 2 56436280
                    (
                      .leaf (.farkas [.evalOp 12, .evalOp 14, .evalOp 18, .evalOp 22, .evalOp 23, .evalOp 24, .evalOp 112, .rowTighten 101 2, .evalOp 12, .evalOp 13, .evalOp 14, .evalOp 18, .evalOp 23, .backMul 13 false] [(.stat 1, 18), (.stat 7, 35), (.stat 20, 157), (.stat 38, 81), (.stat 87, 95), (.stat 94, 1669), (.stat 101, 1), (.stat 116, 1), (.stat 126, 33), (.stat 128, 243), (.stat 130, 1677), (.stat 235, 157), (.stat 254, 81), (.stat 273, 1), (.stat 299, 8), (.facet 11 .ll, 1836), (.facet 24 .ll, 1), (.facet 72 .ll, 1), (.facet 21 .uu, 1), (.facet 69 .uu, 1), (.facet 227 .uu, 81), (.facet 248 .uu, 8), (.facet 114 .lu, 998), (.facet 210 .lu, 157), (.facet 13 .ul, 95), (.facet 14 .ul, 208), (.facet 71 .ul, 1), (.facet 113 .ul, 1677), (.facet 114 .ul, 679)])
                    )
                    (
                      .leaf (.farkas [.evalOp 12, .evalOp 13, .evalOp 14, .evalOp 18, .evalOp 23, .evalOp 112, .backMul 13 false, .evalOp 114] [(.stat 1, 100), (.stat 7, 281), (.stat 10, 20), (.stat 20, 795), (.stat 38, 703), (.stat 52, 356), (.stat 55, 312), (.stat 87, 2055), (.stat 116, 2312), (.stat 126, 333), (.stat 128, 1390), (.stat 130, 12035), (.stat 235, 1195), (.stat 254, 615), (.stat 273, 2312), (.stat 299, 12035), (.facet 11 .ll, 15134), (.facet 248 .ll, 3677), (.facet 69 .uu, 2312), (.facet 72 .uu, 2312), (.facet 227 .uu, 615), (.facet 248 .uu, 8358), (.facet 13 .lu, 2055), (.facet 14 .lu, 1110), (.facet 113 .lu, 12035), (.facet 114 .lu, 5537), (.facet 210 .lu, 1195), (.facet 71 .ul, 2312), (.facet 114 .ul, 6499)])
                    )
                )
                (
                  .leaf (.farkas [] [(.stat 1, 15), (.stat 7, 29), (.stat 18, 26), (.stat 20, 93), (.stat 38, 66), (.stat 94, 1128), (.stat 126, 35), (.stat 128, 130), (.stat 130, 1128), (.stat 161, 334), (.stat 200, 695), (.stat 235, 145), (.stat 236, 26), (.stat 241, 26), (.stat 242, 26), (.stat 243, 26), (.stat 254, 66), (.facet 11 .ll, 1687), (.facet 189 .ll, 695), (.facet 215 .uu, 26), (.facet 227 .uu, 66), (.facet 13 .lu, 50), (.facet 14 .lu, 101), (.facet 113 .lu, 1128), (.facet 114 .lu, 205), (.facet 210 .lu, 145), (.facet 13 .ul, 285), (.facet 114 .ul, 923), (.facet 167 .ul, 695)])
                )
            )
            (
              .leaf (.farkas [] [(.stat 1, 7), (.stat 7, 36), (.stat 10, 6), (.stat 20, 94), (.stat 38, 89), (.stat 52, 49), (.stat 55, 38), (.stat 116, 282), (.stat 126, 41), (.stat 128, 148), (.stat 130, 1280), (.stat 235, 145), (.stat 254, 75), (.stat 273, 282), (.stat 299, 1280), (.facet 11 .uu, 1134), (.facet 69 .uu, 282), (.facet 72 .uu, 282), (.facet 227 .uu, 75), (.facet 248 .uu, 1280), (.facet 14 .lu, 80), (.facet 113 .lu, 1280), (.facet 114 .lu, 1280), (.facet 210 .lu, 145), (.facet 14 .ul, 31), (.facet 71 .ul, 282)])
            )
        )
        (
          .split [.evalOp 11, .evalOp 15, .evalOp 16, .evalOp 18, .evalOp 30, .evalOp 51, .evalOp 219, .rowTighten 20 6, .rowTighten 39 51, .rowTighten 40 53, .rowTighten 87 13, .rowTighten 95 16, .rowTighten 97 4, .rowTighten 126 111, .rowTighten 235 210, .rowTighten 244 213, .rowTighten 250 224, .rowTighten 251 224, .backMul 13 false, .backMul 16 true, .backMul 210 true, .backMul 224 true, .evalOp 14, .evalOp 18, .evalOp 20, .evalOp 30, .evalOp 69, .evalOp 71, .evalOp 112, .evalOp 190, .evalOp 247, .rowTighten 250 224] 4 7342213
            (
              .split [.evalOp 14, .evalOp 16, .evalOp 17, .evalOp 18, .evalOp 68, .evalOp 72, .evalOp 111, .evalOp 112, .evalOp 113, .evalOp 160, .rowTighten 94 19, .rowTighten 116 9, .backMul 16 true] 5 6502509
                (
                  .split [.evalOp 51, .evalOp 69, .evalOp 210, .evalOp 247, .rowTighten 245 214, .backMul 210 true, .backMul 224 true, .evalOp 225] 3 3025989
                    (
                      .split [.evalOp 17, .evalOp 68, .evalOp 69, .evalOp 114, .evalOp 247, .rowTighten 130 19, .backMul 19 true] 2 55500000
                        (
                          .leaf (.farkas [.evalOp 12, .evalOp 14, .evalOp 15, .evalOp 16, .evalOp 18, .evalOp 22, .evalOp 114, .rowTighten 3 1, .rowTighten 39 51, .rowTighten 94 19, .rowTighten 130 19, .backMul 19 true, .evalOp 11, .evalOp 18, .evalOp 112, .evalOp 114, .rowTighten 130 19, .rowTighten 235 210, .backMul 19 true, .backMul 210 true] [(.stat 1, 18), (.stat 7, 34), (.stat 8, 1), (.stat 38, 65), (.stat 87, 57), (.stat 94, 1736), (.stat 101, 1), (.stat 126, 33), (.stat 128, 255), (.stat 130, 1736), (.stat 235, 165), (.stat 254, 65), (.facet 11 .ll, 1839), (.facet 24 .ll, 1), (.facet 21 .uu, 1), (.facet 227 .uu, 65), (.facet 13 .lu, 67), (.facet 114 .lu, 1736), (.facet 210 .lu, 165), (.facet 14 .ul, 221), (.facet 113 .ul, 1736)])
                        )
                        (
                          .leaf (.farkas [.evalOp 12, .evalOp 13, .evalOp 14, .evalOp 18, .evalOp 112, .evalOp 113, .backMul 13 false, .evalOp 68] [(.stat 1, 115), (.stat 7, 345), (.stat 10, 29), (.stat 19, 42), (.stat 20, 1247), (.stat 38, 535), (.stat 52, 143), (.stat 55, 167), (.stat 94, 9957), (.stat 116, 1253), (.stat 126, 398), (.stat 128, 1906), (.stat 130, 15651), (.stat 235, 1380), (.stat 254, 526), (.stat 273, 1253), (.stat 299, 5694), (.facet 11 .ll, 15138), (.facet 69 .ll, 1253), (.facet 72 .ll, 1253), (.facet 227 .uu, 526), (.facet 248 .uu, 5694), (.facet 71 .lu, 1253), (.facet 113 .lu, 12524), (.facet 114 .lu, 15576), (.facet 210 .lu, 1380), (.facet 14 .ul, 1561), (.facet 113 .ul, 3126), (.facet 114 .ul, 75)])
                        )
                    )
                    (
                      .leaf (.farkas [] [(.stat 1, 9), (.stat 7, 44), (.stat 10, 6), (.stat 19, 8), (.stat 38, 51), (.stat 52, 24), (.stat 55, 31), (.stat 94, 610), (.stat 116, 234), (.stat 126, 46), (.stat 128, 168), (.stat 130, 1457), (.stat 235, 133), (.stat 253, 1), (.stat 254, 51), (.stat 273, 186), (.stat 299, 847), (.facet 11 .ll, 1366), (.facet 69 .ll, 186), (.facet 72 .ll, 234), (.facet 219 .ll, 1), (.facet 226 .ll, 1), (.facet 227 .uu, 51), (.facet 248 .uu, 847), (.facet 71 .lu, 234), (.facet 113 .lu, 1457), (.facet 114 .lu, 1457), (.facet 210 .lu, 133), (.facet 216 .lu, 1), (.facet 217 .lu, 1), (.facet 14 .ul, 124)])
                    )
                )
                (
                  .leaf (.farkas [] [(.stat 1, 17), (.stat 7, 34), (.stat 19, 2), (.stat 38, 75), (.stat 52, 3), (.stat 55, 7), (.stat 94, 1757), (.stat 116, 54), (.stat 126, 28), (.stat 128, 258), (.stat 130, 1757), (.stat 174, 3), (.stat 235, 139), (.stat 254, 75), (.facet 11 .ll, 1706), (.facet 72 .ll, 54), (.facet 162 .ll, 3), (.facet 227 .uu, 75), (.facet 71 .lu, 54), (.facet 114 .lu, 1757), (.facet 161 .lu, 3), (.facet 210 .lu, 139), (.facet 13 .ul, 19), (.facet 14 .ul, 224), (.facet 113 .ul, 1757)])
                )
            )
            (
              .split [.evalOp 14, .evalOp 18, .evalOp 111, .evalOp 112, .evalOp 190, .rowTighten 235 210, .backMul 210 true] 5 6502509
                (
                  .leaf (.farkas [.evalOp 22, .evalOp 154, .evalOp 210, .backMul 210 true] [(.stat 1, 2310), (.stat 7, 3167), (.stat 9, 736), (.stat 11, 38), (.stat 20, 21441), (.stat 38, 8545), (.stat 87, 8307), (.stat 94, 161934), (.stat 126, 6421), (.stat 128, 23779), (.stat 130, 161934), (.stat 138, 1), (.stat 156, 1472), (.stat 205, 736), (.stat 210, 1472), (.stat 235, 22413), (.stat 254, 8545), (.facet 11 .ll, 171147), (.facet 154 .ll, 2582), (.facet 22 .uu, 80), (.facet 154 .uu, 363), (.facet 227 .uu, 8545), (.facet 13 .lu, 8307), (.facet 14 .lu, 20612), (.facet 21 .lu, 1472), (.facet 24 .lu, 221), (.facet 113 .lu, 161934), (.facet 114 .lu, 161934), (.facet 122 .lu, 1472), (.facet 155 .lu, 2944), (.facet 210 .lu, 22413), (.facet 24 .ul, 1251), (.facet 191 .ul, 1472)])
                )
                (
                  .leaf (.farkas [] [(.stat 1, 234), (.stat 7, 295), (.stat 9, 105), (.stat 11, 20), (.stat 20, 2095), (.stat 38, 1134), (.stat 45, 11), (.stat 87, 2225), (.stat 94, 15062), (.stat 126, 597), (.stat 128, 2212), (.stat 130, 15062), (.stat 156, 117), (.stat 205, 58), (.stat 210, 117), (.stat 235, 2095), (.stat 254, 1134), (.stat 304, 94), (.facet 11 .ll, 18528), (.facet 154 .ll, 233), (.facet 227 .uu, 1134), (.facet 13 .lu, 2225), (.facet 14 .lu, 1917), (.facet 21 .lu, 211), (.facet 113 .lu, 15062), (.facet 114 .lu, 15062), (.facet 155 .lu, 233), (.facet 210 .lu, 2095), (.facet 266 .lu, 94), (.facet 24 .ul, 211), (.facet 122 .ul, 117), (.facet 191 .ul, 117), (.facet 267 .ul, 94)])
                )
            )
        )
    )
    (
      .split [.evalOp 12, .evalOp 13, .evalOp 14, .evalOp 22, .evalOp 23, .evalOp 154, .evalOp 155, .backMul 13 false] 1 13536617
        (
          .split [.evalOp 11, .evalOp 15, .evalOp 16, .evalOp 30, .evalOp 70, .evalOp 71, .evalOp 112, .rowTighten 21 6, .rowTighten 55 70, .rowTighten 97 1, .rowTighten 97 4, .rowTighten 116 72, .backMul 72 true, .evalOp 11, .evalOp 30, .evalOp 68, .evalOp 71, .evalOp 72, .rowTighten 20 6, .rowTighten 87 13, .rowTighten 97 1, .rowTighten 97 4, .rowTighten 116 71, .rowTighten 116 72, .backMul 13 false, .backMul 71 true, .backMul 72 true, .evalOp 11, .evalOp 30, .evalOp 68, .evalOp 71, .evalOp 72, .rowTighten 20 6, .rowTighten 39 51, .rowTighten 87 13, .rowTighten 97 1, .rowTighten 97 4, .rowTighten 116 72, .rowTighten 116 9, .rowTighten 126 111, .rowTighten 235 210, .backMul 13 false, .backMul 72 true, .backMul 210 true, .evalOp 11, .evalOp 14, .evalOp 15, .evalOp 18, .evalOp 30, .evalOp 31, .evalOp 32, .evalOp 51, .evalOp 68, .evalOp 69, .evalOp 112, .evalOp 247, .rowTighten 87 13, .backMul 13 false, .evalOp 17, .evalOp 19, .evalOp 68, .evalOp 69, .evalOp 72, .evalOp 206, .rowTighten 116 71, .rowTighten 116 9, .rowTighten 273 247, .backMul 71 true] 5 6502509
            (
              .split [.evalOp 51, .evalOp 69, .evalOp 210, .evalOp 247, .backMul 210 true] 3 3030934
                (
                  .split [.evalOp 13, .evalOp 17, .evalOp 68, .evalOp 69, .evalOp 247] 2 66500000
                    (
                      .split [.evalOp 12, .evalOp 14, .evalOp 23, .evalOp 112] 1 12074280
                        (
                          .leaf (.farkas [] [(.stat 38, 4), (.stat 161, 21), (.stat 235, 8), (.stat 254, 4), (.facet 11 .uu, 30), (.facet 227 .uu, 4), (.facet 13 .lu, 21), (.facet 210 .lu, 8)])
                        )
                        (
                          .leaf (.farkas [.evalOp 11, .evalOp 18, .evalOp 30, .evalOp 51, .rowTighten 20 6, .rowTighten 39 51, .rowTighten 87 13, .rowTighten 97 4, .backMul 13 false, .evalOp 14, .evalOp 18, .evalOp 30, .evalOp 68, .evalOp 69, .evalOp 71, .evalOp 72, .evalOp 112, .evalOp 247, .rowTighten 116 71, .rowTighten 116 9, .rowTighten 273 247, .backMul 71 true] [(.stat 1, 9), (.stat 7, 27), (.stat 10, 2), (.stat 19, 1), (.stat 20, 47), (.stat 38, 68), (.stat 52, 52), (.stat 55, 45), (.stat 87, 135), (.stat 116, 335), (.stat 126, 28), (.stat 128, 136), (.stat 130, 1173), (.stat 235, 105), (.stat 254, 54), (.stat 273, 335), (.stat 299, 1173), (.facet 11 .ll, 1348), (.facet 248 .ll, 471), (.facet 69 .uu, 335), (.facet 72 .uu, 335), (.facet 227 .uu, 54), (.facet 248 .uu, 702), (.facet 13 .lu, 135), (.facet 14 .lu, 109), (.facet 113 .lu, 1173), (.facet 114 .lu, 1131), (.facet 210 .lu, 105), (.facet 71 .ul, 335), (.facet 114 .ul, 42)])
                        )
                    )
                    (
                      .leaf (.farkas [] [(.stat 1, 243), (.stat 3, 167), (.stat 4, 224), (.stat 6, 78), (.stat 10, 32), (.stat 19, 4), (.stat 20, 682), (.stat 38, 844), (.stat 52, 572), (.stat 55, 500), (.stat 87, 6654), (.stat 116, 3713), (.stat 126, 135), (.stat 128, 641), (.stat 130, 5548), (.stat 235, 1335), (.stat 254, 687), (.stat 273, 3713), (.stat 299, 8438), (.facet 11 .ll, 19942), (.facet 19 .ll, 2890), (.facet 69 .uu, 3713), (.facet 72 .uu, 3713), (.facet 227 .uu, 687), (.facet 248 .uu, 8438), (.facet 14 .lu, 719), (.facet 16 .lu, 2890), (.facet 113 .lu, 5548), (.facet 210 .lu, 1335), (.facet 13 .ul, 6654), (.facet 71 .ul, 3713), (.facet 114 .ul, 5548)])
                    )
                )
                (
                  .leaf (.farkas [] [(.stat 1, 7), (.stat 7, 34), (.stat 10, 6), (.stat 18, 2), (.stat 20, 15), (.stat 38, 80), (.stat 52, 76), (.stat 55, 67), (.stat 116, 496), (.stat 126, 28), (.stat 128, 130), (.stat 130, 1128), (.stat 229, 1), (.stat 235, 108), (.stat 254, 56), (.stat 273, 496), (.stat 299, 1128), (.facet 11 .ll, 997), (.facet 31 .uu, 5), (.facet 69 .uu, 496), (.facet 72 .uu, 496), (.facet 227 .uu, 56), (.facet 248 .uu, 1128), (.facet 13 .lu, 1), (.facet 14 .lu, 96), (.facet 113 .lu, 1128), (.facet 114 .lu, 1128), (.facet 210 .lu, 108), (.facet 32 .ul, 5), (.facet 71 .ul, 496), (.facet 207 .ul, 1)])
                )
            )
            (
              .leaf (.farkas [] [(.stat 1, 16), (.stat 3, 25), (.stat 4, 33), (.stat 6, 23), (.stat 11, 1), (.stat 18, 131), (.stat 38, 7), (.stat 52, 25), (.stat 55, 19), (.stat 87, 439), (.stat 116, 143), (.stat 126, 5), (.stat 128, 26), (.stat 130, 225), (.stat 161, 233), (.stat 200, 597), (.stat 235, 272), (.stat 236, 131), (.stat 241, 131), (.stat 242, 131), (.stat 243, 131), (.stat 273, 143), (.stat 299, 652), (.facet 19 .ll, 428), (.facet 189 .ll, 597), (.facet 248 .ll, 652), (.facet 11 .uu, 1752), (.facet 69 .uu, 143), (.facet 72 .uu, 143), (.facet 215 .uu, 131), (.facet 13 .lu, 672), (.facet 14 .lu, 49), (.facet 16 .lu, 428), (.facet 113 .lu, 225), (.facet 210 .lu, 272), (.facet 71 .ul, 143), (.facet 114 .ul, 225), (.facet 167 .ul, 597)])
            )
        )
        (
          .split [.evalOp 11, .evalOp 30, .evalOp 31, .evalOp 32, .evalOp 34, .evalOp 51, .evalOp 151, .evalOp 167, .evalOp 219, .rowTighten 20 6, .rowTighten 39 51, .rowTighten 87 13, .rowTighten 97 4, .rowTighten 113 34, .rowTighten 200 189, .rowTighten 235 210, .rowTighten 244 213, .rowTighten 250 224, .rowTighten 251 224, .backMul 13 false, .backDiv 34 false, .backMul 189 true, .backMul 210 true, .backMul 224 true, .evalOp 14, .evalOp 20, .evalOp 30, .evalOp 69, .evalOp 71, .evalOp 190, .evalOp 247, .rowTighten 1 2, .rowTighten 7 18, .rowTighten 11 23, .rowTighten 45 59, .rowTighten 138 121, .evalOp 22, .evalOp 154, .evalOp 155] 4 7342213
            (
              .split [.evalOp 14, .evalOp 18, .evalOp 68, .evalOp 69, .evalOp 72, .evalOp 111, .evalOp 112, .evalOp 190, .evalOp 206, .evalOp 207, .rowTighten 116 71, .rowTighten 116 9, .rowTighten 229 32, .rowTighten 273 247, .backMul 71 true] 5 6502509
                (
                  .split [.evalOp 22, .evalOp 51, .evalOp 69, .evalOp 136, .evalOp 210, .evalOp 219, .rowTighten 245 214, .backMul 210 true, .evalOp 215, .rowTighten 241 213] 3 3301823
                    (
                      .split [.evalOp 13, .evalOp 20, .evalOp 21, .evalOp 68, .evalOp 206, .rowTighten 87 11, .rowTighten 99 1, .evalOp 30, .evalOp 51, .evalOp 69, .evalOp 70, .evalOp 71, .evalOp 247, .rowTighten 21 6, .rowTighten 38 51, .rowTighten 55 70, .rowTighten 203 153, .rowTighten 250 224, .rowTighten 251 224, .backMul 71 true, .backMul 224 true, .evalOp 30, .evalOp 34, .evalOp 69, .evalOp 71, .evalOp 219, .rowTighten 116 9, .rowTighten 273 247, .backDiv 34 false, .evalOp 14, .rowTighten 1 2, .rowTighten 11 23, .rowTighten 138 121, .evalOp 22, .evalOp 31] 2 65268756
                        (
                          .leaf (.farkas [.evalOp 12, .evalOp 14, .evalOp 18, .evalOp 23] [(.stat 1, 9), (.stat 7, 31), (.stat 10, 3), (.stat 19, 10), (.stat 20, 49), (.stat 38, 40), (.stat 52, 39), (.stat 55, 47), (.stat 87, 35), (.stat 116, 345), (.stat 126, 29), (.stat 128, 143), (.stat 130, 1239), (.stat 235, 90), (.stat 254, 35), (.stat 273, 345), (.stat 299, 1239), (.facet 11 .ll, 1248), (.facet 69 .ll, 345), (.facet 72 .ll, 345), (.facet 248 .ll, 395), (.facet 227 .uu, 35), (.facet 248 .uu, 844), (.facet 13 .lu, 35), (.facet 71 .lu, 313), (.facet 113 .lu, 1239), (.facet 114 .lu, 1239), (.facet 210 .lu, 90), (.facet 14 .ul, 112), (.facet 71 .ul, 32)])
                        )
                        (
                          .leaf (.farkas [.evalOp 12, .evalOp 13, .evalOp 14, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 31, .evalOp 32, .evalOp 34, .evalOp 59, .evalOp 112, .evalOp 121, .evalOp 151, .evalOp 167, .rowTighten 87 11, .rowTighten 99 1, .rowTighten 127 112, .rowTighten 148 136, .rowTighten 200 189, .rowTighten 235 210, .rowTighten 250 224, .backMul 13 false, .backDiv 34 true, .backMul 71 true, .backMul 189 true, .backMul 210 true, .backMul 224 true, .evalOp 18, .evalOp 20, .evalOp 30, .evalOp 51, .evalOp 68, .evalOp 69, .evalOp 70, .evalOp 71, .evalOp 72, .evalOp 206, .evalOp 225, .evalOp 247, .rowTighten 21 6, .rowTighten 38 51, .rowTighten 55 70, .rowTighten 116 9, .rowTighten 203 153, .rowTighten 236 211, .rowTighten 242 214, .rowTighten 243 213, .rowTighten 250 224, .rowTighten 251 224, .rowTighten 273 247, .backMul 224 true] [(.stat 1, 28), (.stat 7, 35), (.stat 9, 10), (.stat 10, 6), (.stat 18, 27), (.stat 21, 2), (.stat 45, 2), (.stat 52, 44), (.stat 55, 51), (.stat 116, 383), (.stat 126, 26), (.stat 128, 145), (.stat 130, 1254), (.stat 148, 2), (.stat 156, 12), (.stat 161, 50), (.stat 200, 143), (.stat 228, 4), (.stat 229, 12), (.stat 235, 130), (.stat 236, 44), (.stat 241, 45), (.stat 242, 44), (.stat 243, 45), (.stat 250, 1), (.stat 253, 10), (.stat 273, 383), (.stat 299, 1254), (.stat 304, 3), (.facet 22 .ll, 7), (.facet 31 .ll, 69), (.facet 69 .ll, 383), (.facet 72 .ll, 383), (.facet 189 .ll, 143), (.facet 215 .ll, 45), (.facet 226 .ll, 10), (.facet 248 .ll, 1254), (.facet 13 .lu, 74), (.facet 14 .lu, 110), (.facet 21 .lu, 15), (.facet 32 .lu, 69), (.facet 71 .lu, 383), (.facet 113 .lu, 1254), (.facet 114 .lu, 1254), (.facet 210 .lu, 130), (.facet 216 .lu, 10), (.facet 217 .lu, 10), (.facet 224 .lu, 1), (.facet 266 .lu, 3), (.facet 24 .ul, 15), (.facet 109 .ul, 12), (.facet 122 .ul, 12), (.facet 167 .ul, 143), (.facet 207 .ul, 12), (.facet 267 .ul, 3)])
                        )
                    )
                    (
                      .leaf (.farkas [.evalOp 20, .evalOp 68, .evalOp 69, .evalOp 72, .rowTighten 116 71, .rowTighten 116 9, .rowTighten 236 211, .rowTighten 242 214, .rowTighten 250 224, .rowTighten 273 247, .backMul 71 true, .backMul 224 true, .evalOp 225] [(.stat 1, 46), (.stat 7, 322), (.stat 19, 191), (.stat 21, 172), (.stat 38, 84), (.stat 45, 24), (.stat 52, 491), (.stat 55, 845), (.stat 116, 6318), (.stat 126, 231), (.stat 128, 1125), (.stat 130, 9742), (.stat 148, 271), (.stat 235, 422), (.stat 241, 144), (.stat 243, 220), (.stat 248, 10), (.stat 250, 220), (.stat 253, 1643), (.stat 273, 2933), (.stat 299, 9742), (.stat 304, 347), (.facet 11 .ll, 9406), (.facet 22 .ll, 222), (.facet 69 .ll, 2933), (.facet 72 .ll, 6318), (.facet 215 .ll, 144), (.facet 219 .ll, 2124), (.facet 226 .ll, 1643), (.facet 248 .ll, 5123), (.facet 248 .uu, 4619), (.facet 14 .lu, 804), (.facet 21 .lu, 347), (.facet 24 .lu, 347), (.facet 71 .lu, 6318), (.facet 113 .lu, 9742), (.facet 114 .lu, 9742), (.facet 210 .lu, 422), (.facet 216 .lu, 1643), (.facet 217 .lu, 1643), (.facet 224 .lu, 220), (.facet 266 .ul, 347), (.facet 267 .ul, 347)])
                    )
                )
                (
                  .leaf (.farkas [] [(.stat 1, 316), (.stat 7, 247), (.stat 9, 39), (.stat 10, 49), (.stat 18, 204), (.stat 20, 194), (.stat 38, 28), (.stat 52, 248), (.stat 55, 290), (.stat 87, 278), (.stat 116, 2170), (.stat 126, 234), (.stat 128, 1139), (.stat 130, 9862), (.stat 156, 63), (.stat 161, 1326), (.stat 200, 3401), (.stat 205, 25), (.stat 210, 63), (.stat 228, 40), (.stat 229, 132), (.stat 235, 1538), (.stat 236, 748), (.stat 241, 748), (.stat 242, 748), (.stat 243, 748), (.stat 273, 2170), (.stat 299, 9862), (.facet 11 .ll, 13055), (.facet 22 .ll, 23), (.facet 31 .ll, 679), (.facet 69 .ll, 2170), (.facet 72 .ll, 2170), (.facet 154 .ll, 162), (.facet 189 .ll, 3401), (.facet 215 .ll, 748), (.facet 248 .ll, 9862), (.facet 13 .lu, 1869), (.facet 14 .lu, 892), (.facet 21 .lu, 63), (.facet 32 .lu, 679), (.facet 71 .lu, 2170), (.facet 113 .lu, 9862), (.facet 114 .lu, 9862), (.facet 122 .lu, 63), (.facet 155 .lu, 162), (.facet 207 .lu, 132), (.facet 210 .lu, 1538), (.facet 24 .ul, 63), (.facet 167 .ul, 3401), (.facet 191 .ul, 63)])
                )
            )
            (
              .leaf (.farkas [] [(.stat 1, 19), (.stat 11, 2), (.stat 38, 58), (.stat 87, 70), (.stat 156, 35), (.stat 205, 14), (.stat 210, 35), (.stat 235, 152), (.stat 254, 58), (.facet 22 .ll, 13), (.facet 154 .ll, 63), (.facet 227 .uu, 58), (.facet 13 .lu, 70), (.facet 21 .lu, 35), (.facet 122 .lu, 35), (.facet 155 .lu, 63), (.facet 210 .lu, 152), (.facet 24 .ul, 35), (.facet 191 .ul, 35)])
            )
        )
    )

theorem counts : tree.count = (39, 20) := by decide +kernel

theorem check : verifySplitTree model startBox tree = true := by decide +kernel

theorem refutes : Refutes model startBox :=
  refutes_of_verifySplitTree check

end Erdos1033.Band0Low.EmptyChunk09
