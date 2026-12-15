import band0_low.Kernel
import band0_low.OnceModel

/-! Band 0 `low` role `once` chunk 09 (15 nodes, 8 leaves). -/

set_option autoImplicit false

namespace Erdos1033.Band0Low.OnceChunk09

open Erdos1033.Band0Low.Kernel
open Erdos1033.Band0Low.OnceModel

def startBox : Box :=
.node
  (.node
      (.node (some (⟨3612270, 3940000⟩)) (some (⟨2933084, 16666670⟩)) (some (⟨50000000, 94000000⟩)) (some (⟨423796, 7768315⟩)) (some (⟨1627874, 8972404⟩)) (some (⟨8427193, 16649072⟩)) (some (⟨17598, 166667⟩)) (some (⟨0, 100000000⟩)))
      (.node (some (⟨0, 100000000⟩)) (some (⟨0, 2004778⟩)) (some (⟨0, 27111199⟩)) (some (⟨105949, 656667⟩)) (some (⟨6000000, 50000000⟩)) (some (⟨211898, 3884158⟩)) (some (⟨97671, 4486203⟩)) (some (⟨1180831, 85200877⟩)))
      (.node (some (⟨105949, 7644568⟩)) (some (⟨(-4512591), 17521026⟩)) (some (⟨(-4541973), 44201837⟩)) (some (⟨(-8106220), 8106264⟩)) (some (⟨38291685, 45963946⟩)) (some (⟨19145842, 43206110⟩)) (some (⟨171276, 33333340⟩)) (some (⟨0, 88000000⟩)))
      (.node (some (⟨0, 29333340⟩)) (some (⟨5663916, 20680720⟩)) (some (⟨(-38700600), 50510830⟩)) (some (⟨(-8003563), 10446004⟩)) (some (⟨8495856, 30857215⟩)) (some (⟨249186, 5142871⟩)) (some (⟨2766374, 16649073⟩)) (some (⟨0, 14655230⟩)))
      (.node (some (⟨0, 95838570⟩)) (some (⟨322000, 277777834⟩)) (some (⟨4266000, 277561167⟩)) (some (⟨6900000, 50000010⟩)) (some (⟨7340425, 100000020⟩)) (some (⟨(-20), 92659575⟩)) (some (⟨(-10), 46329788⟩)) (some (⟨(-18370050), 33426717⟩)))
      (.node (some (⟨(-5821506), 10592994⟩)) (some (⟨3773270, 22440100⟩)) (some (⟨226396, 11220050⟩)) (some (⟨7707540, 63380300⟩)) (some (⟨177273, 10563386⟩)) (some (⟨(-36313437), 20982653⟩)) (some (⟨(-6052241), 3497110⟩)) (some (⟨(-1152334), 18333936⟩)))
      (.node (some (⟨(-191906), 3053274⟩)) (some (⟨(-54073788), 21561402⟩)) (some (⟨(-9012300), 3593568⟩)) (some (⟨0, 16491870⟩)) (some (⟨(-2664594), 3023756⟩)) (some (⟨(-8735502), 24850688⟩)) (some (⟨(-3611717), 4098542⟩)) (some (⟨(-100000000), 100000000⟩)))
      (.node (some (⟨(-16666670), 16666670⟩)) (some (⟨0, 16666670⟩)) (some (⟨(-14533670), 16492670⟩)) (some (⟨0, 176000000⟩)) (some (⟨0, 293920⟩)) (some (⟨(-48091968), 245199596⟩)) (some (⟨(-24045984), 122599798⟩)) (some (⟨(-48091968), 245199596⟩))))
  (.node
      (.node (some (⟨0, 100000000⟩)) (some (⟨0, 33333340⟩)) (some (⟨7416560, 49919500⟩)) (some (⟨444993, 24959750⟩)) (some (⟨(-4512567), 17848768⟩)) (some (⟨0, 6738856⟩)) (some (⟨(-7382339), 7528807⟩)) (some (⟨(-1229092), 1253477⟩)))
      (.node (some (⟨(-751301), 2971655⟩)) (some (⟨(-10938414), 6738856⟩)) (some (⟨(-9625805), 5930194⟩)) (some (⟨0, 47000000⟩)) (some (⟨0, 783333334⟩)) (some (⟨(-28745340), 310763174⟩)) (some (⟨(-25295900), 273471594⟩)) (some (⟨(-25295900), 1056804928⟩)))
      (.node (some (⟨(-193808513), 193809570⟩)) (some (⟨12000000, 100000000⟩)) (some (⟨(-8762932), 16079976⟩)) (some (⟨(-8762932), 16079976⟩)) (some (⟨(-4996881), 38408118⟩)) (some (⟨(-69253385), 55876722⟩)) (some (⟨(-26598922), 21461198⟩)) (some (⟨(-28900340), 32998340⟩)))
      (.node (some (⟨(-11808593), 13483023⟩)) (some (⟨(-16808593), 13483023⟩)) (some (⟨(-14791562), 11865061⟩)) (some (⟨(-4381466), 8039988⟩)) (some (⟨(-37524843), 52524119⟩)) (some (⟨0, 14666670⟩)) (some (⟨(-52191513), 52524119⟩)) (some (⟨(-21325296), 21461198⟩)))
      (.node (some (⟨1926885, 29788788⟩)) (some (⟨(-20629745), 16644999⟩)) (some (⟨500, 52923⟩)) (some (⟨(-5937914), 6791779⟩)) (some (⟨(-5225365), 5976766⟩)) (some (⟨4433000, 33320340⟩)) (some (⟨0, 29321900⟩)) (some (⟨(-66846743), 52524119⟩)))
      (.node (some (⟨(-27313379), 21461198⟩)) (some (⟨(-1173008), 1330183⟩)) (some (⟨(-9355861), 71913072⟩)) (some (⟨(-10451609), 11860386⟩)) (some (⟨0, 4400000⟩)) (some (⟨0, 29025692⟩)) (some (⟨(-9824513), 11148763⟩)) (some (⟨161000, 18500200⟩)))
      (.node (some (⟨(-651837), 4541968⟩)) (some (⟨(-120592), 840274⟩)) (some (⟨(-840270), 8177385⟩)) (some (⟨80500, 17390094⟩)) (some (⟨1806135, 3703600⟩)) (some (⟨(-8184018), 8896502⟩)) (some (⟨(-16368036), 17793004⟩)) (some (⟨22288896, 66235536⟩)))
      (.node (some (⟨1337333, 33117768⟩)) (some (⟨0, 264000000⟩)) (some (⟨0, 440880⟩)) (some (⟨(-1223421), 4750172⟩)) (some (⟨100000000, 188000000⟩)) (some (⟨(-6006038), 15906442⟩)) (some (⟨(-6006038), 29904111⟩)) (some (⟨(-69694265), 55876722⟩))))
  (.node
      (.node (some (⟨(-26768256), 21461198⟩)) (some (⟨(-656668), 7973756⟩)) (some (⟨(-328334), 3986878⟩)) (some (⟨(-17238754), 17238848⟩)) (some (⟨(-8619377), 8619424⟩)) (some (⟨(-16138408), 16138496⟩)) (some (⟨(-2689736), 2689750⟩)) (some (⟨0, 27887464⟩)))
      (.node (some (⟨(-14366670), 16505670⟩)) (some (⟨(-4006500), 4603013⟩)) (some (⟨(-656668), 7973756⟩)) (some (⟨1926885, 29788882⟩)) (some (⟨(-20629810), 16645051⟩)) (some (⟨(-34477508), 34477696⟩)) (some (⟨(-17238754), 17238848⟩)) (some (⟨(-32276816), 32276992⟩)))
      (.node (some (⟨(-5379471), 5379500⟩)) (some (⟨7707540, 63380600⟩)) (some (⟨(-9211528), 10453154⟩)) (some (⟨(-32824430), 68368700⟩)) (some (⟨(-54817), 114176⟩)) (some (⟨(-14266345), 10567330⟩)) (some (⟨(-12554384), 9299251⟩)) (some (⟨0, 3836972⟩)))
      (.node (some (⟨(-1303674), 9083886⟩)) (some (⟨0, 166667⟩)) (some (⟨0, 14666670⟩)) (some (⟨0, 244444500⟩)) (some (⟨146060000, 146387730⟩)) (some (⟨8763600, 73193865⟩)) (some (⟨322000, 33333340⟩)) (some (⟨644000, 555555667⟩)))
      (.node (some (⟨161000, 31333340⟩)) (some (⟨322000, 522222334⟩)) (some (⟨(-38559700), 21982500⟩)) (some (⟨(-6426618), 3663751⟩)) (some (⟨(-1454782), 4138552⟩)) (some (⟨0, 3000000⟩)) (some (⟨0, 2748779⟩)) (some (⟨(-10565170), 5118533⟩)))
      (.node (some (⟨(-1549559), 750719⟩)) (some (⟨0, 4541943⟩)) (some (⟨(-4541943), 15307067⟩)) (some (⟨(-136259), 459213⟩)) (some (⟨39000, 501000⟩)) (some (⟨(-72814), 82629⟩)) (some (⟨(-12400670), 33146340⟩)) (some (⟨(-3501968), 1696607⟩)))
      (.node (some (⟨(-3082629), 5072814⟩)) (some (⟨(-513371), 844810⟩)) (some (⟨0, 88000000⟩)) (some (⟨(-12642670), 14524990⟩)) (some (⟨(-4006501), 4603013⟩)) (some (⟨25000000, 88360000⟩)) (some (⟨6000000, 138000000⟩)) (some (⟨18115942, 1472666667⟩)))
      (.node (some (⟨(-13768116), 2939333334⟩)) (some (⟨(-371610214), 426937873⟩)) (some (⟨(-31884058), 1466666667⟩)) (some (⟨(-185425827), 213033187⟩)) (some (⟨0, 82720000⟩)) (some (⟨0, 138143⟩)) (some (⟨0, 8400000⟩)) (some (⟨0, 7392000⟩))))
  (.node
      (.node (some (⟨40910900, 68419600⟩)) (some (⟨2454654, 34209800⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 33333340⟩)) (some (⟨13829, 334000⟩)) (some (⟨86809900, 96307230⟩)) (some (⟨5208594, 48153615⟩)) (some (⟨0, 140000000⟩)))
      (.node (some (⟨(-537601098), 147255223⟩)) (some (⟨(-88664776), 78133170⟩)) (some (⟨0, 2500000⟩)) (some (⟨(-451862898), 392546100⟩)) (some (⟨(-74524257), 65672263⟩)) (some (⟨(-22574406), 80981444⟩)) (some (⟨(-11769576), 13356003⟩)) (some (⟨77640400, 105476830⟩)))
      (.node (some (⟨4658424, 52738415⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 16666670⟩)) (some (⟨0, 16666670⟩)) (some (⟨(-149069), 166667⟩)) (some (⟨(-154000), 167000⟩)) (some (⟨0, 16666670⟩)))
      (.node (some (⟨0, 16666670⟩)) (some (⟨0, 16653670⟩)) (some (⟨0, 2777779⟩)) (some (⟨0, 2775613⟩)) (some (⟨0, 1398909⟩)) (some (⟨3434, 2775613⟩)) (some (⟨0, 200000000⟩)) (some (⟨0, 5551226⟩)))
      (.node (some (⟨0, 1400001⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 16666670⟩)) (some (⟨100000000, 200000000⟩)) (some (⟨3434, 5551226⟩)) (some (⟨0, 16491870⟩)) (some (⟨(-25647), 27812⟩)) (some (⟨35196, 500001⟩)))
      (.node (some (⟨41, 83501⟩)) (some (⟨39000, 8901000⟩)) (some (⟨(-1293642), 1468013⟩)) (some (⟨(-8351018), 8883502⟩)) (some (⟨(-1390751), 1479430⟩)) (some (⟨4439999, 71138499⟩)) (some (⟨577, 118802⟩)) (some (⟨15, 2511⟩)))
      (.node (some (⟨0, 0⟩)) (some (⟨(-36313437), 21143653⟩)) (some (⟨(-6052241), 3523943⟩)) (some (⟨(-16995767), 26669853⟩)) (some (⟨(-2832629), 4444977⟩)) (some (⟨(-19646767), 21143653⟩)) (some (⟨(-3274462), 3523943⟩)) (some (⟨(-8735502), 25017688⟩)))
      (.node (some (⟨(-1454782), 4166364⟩)) (some (⟨(-15938414), 6738856⟩)) (some (⟨(-14025805), 5930194⟩)) (some (⟨(-14033792), 107869608⟩)) (some (⟨(-23437), 180143⟩)) (some (⟨(-28900340), 33332340⟩)) (some (⟨(-11808593), 13619495⟩)) (some (⟨(-16808593), 13619495⟩))))
  (.node
      (.node (some (⟨(-14791562), 11985156⟩)) (some (⟨2300000, 17000670⟩)) (some (⟨0, 14960590⟩)) (some (⟨(-52485433), 52524119⟩)) (some (⟨(-21445391), 21461198⟩)) (some (⟨(-30627), 30627⟩)) (some (⟨(-5968541), 6822406⟩)) (some (⟨(-5252317), 6003718⟩)))
      (.node (some (⟨0, 440001⟩)) (some (⟨(-46980693), 96837674⟩)) (some (⟨(-23490347), 48418837⟩)) (some (⟨(-48091968), 245346556⟩)) (some (⟨(-25285340), 29049980⟩)) (some (⟨0, 146960⟩)) (some (⟨(-8878), 68236⟩)) (some (⟨(-14275223), 10635566⟩)))
      (.node (some (⟨(-12562197), 9359299⟩)) (some (⟨(-14533670), 16659670⟩)) (some (⟨(-9211528), 10558999⟩)) (some (⟨(-105288), 114176⟩)) (some (⟨(-14316816), 10673175⟩)) (some (⟨(-12598799), 9392394⟩)) (some (⟨(-53297220), 59835831⟩)) (some (⟨(-16889996), 18962095⟩)))
      (.node (some (⟨(-4677931), 35956536⟩)) (some (⟨(-233897), 1797827⟩)) (some (⟨(-10631660), 81719400⟩)) (some (⟨(-11876828), 13477711⟩)) (some (⟨13000, 501000⟩)) (some (⟨(-26633), 204708⟩)) (some (⟨(-16903461), 13682419⟩)) (some (⟨(-14875046), 12040529⟩)))
      (.node (some (⟨0, 0⟩)) (some (⟨(-47402383), 52416220⟩)) (some (⟨(-15021910), 16610805⟩)) (some (⟨0, 2500000⟩)) (some (⟨0, 50000000⟩)) (some (⟨0, 50000000⟩)) (some (⟨(-2256284), 8924384⟩)) (some (⟨(-2256296), 8760513⟩)))
      (.node (some (⟨(-4512580), 17684897⟩)) (some (⟨(-4241826), 16623804⟩)) (some (⟨0, 2004778⟩)) (some (⟨0, 1764212⟩)) (some (⟨(-8943075), 16103413⟩)) (some (⟨(-8943075), 16103413⟩)) (some (⟨(-10451609), 11860387⟩)) (some (⟨(-28296726), 22831061⟩)))
      (.node (some (⟨(-12700517), 12700448⟩)) (some (⟨(-40997243), 35531509⟩)) (some (⟨(-38537409), 33399619⟩)) (some (⟨(-26598923), 21461198⟩)) (some (⟨0, 44000000⟩)) (some (⟨(-4605764), 5226577⟩)) (some (⟨(-14605764), 5226577⟩)) (some (⟨(-6426537), 2299694⟩)))
      (.node (some (⟨2971732, 50000000⟩)) (some (⟨5943464, 100000000⟩)) (some (⟨0, 94000000⟩)) (some (⟨(-43100000), 50000010⟩)) (some (⟨(-37928000), 44000009⟩)) (some (⟨2971732, 50000000⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 88000000⟩))))
  (.node
      (.node (some (⟨(-50000000), 94000000⟩)) (some (⟨(-4541943), 8538853⟩)) (some (⟨(-98091968), 94651842⟩)) (some (⟨(-144156), 139101⟩)) (some (⟨(-1303674), 9083886⟩)) (some (⟨(-72440100), 46226730⟩)) (some (⟨(-106458), 67935⟩)) (some (⟨(-651837), 4541943⟩)))
      (.node (some (⟨(-48096772), 42693648⟩)) (some (⟨(-70684), 62743⟩)) (some (⟨780, 83500⟩)) (some (⟨0, 100000000⟩)) (some (⟨(-1302894), 9167386⟩)) (some (⟨(-1146547), 8067300⟩)) (some (⟨3250, 147562⟩)) (some (⟨(-651447), 4583693⟩)))
      (.node (some (⟨(-96466918), 75656672⟩)) (some (⟨(-141768), 111186⟩)) (some (⟨(-66667), 93315⟩)) (some (⟨25092987, 46795151⟩)) (some (⟨0, 1795517⟩)) (some (⟨(-4354867), 708737⟩)) (some (⟨(-2177434), 354369⟩)) (some (⟨0, 100000000⟩)))
      (.node (some (⟨(-50000000), 100000000⟩)) (some (⟨(-4541943), 9083886⟩)) (some (⟨0, 3376536⟩)) (some (⟨(-3996910), 7993820⟩)) (some (⟨0, 732825⟩)) (some (⟨0, 100000000⟩)) (some (⟨(-4093575), 666213⟩)) (some (⟨0, 100000000⟩)))
      (.node (some (⟨(-573617), 3996910⟩)) (some (⟨(-52586), 366413⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 100000000⟩)) (some (⟨(-1147234), 7993820⟩)) (some (⟨(-105172), 732825⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 100000000⟩)))
      (.node (some (⟨0, 100000000⟩)) (some (⟨12500000, 23500000⟩)) (some (⟨(-306181), 2154336⟩)) (some (⟨(-1224721), 8617343⟩)) (some (⟨112500000, 211500000⟩)) (some (⟨(-2755621), 19389022⟩)) (some (⟨200000000, 376000000⟩)) (some (⟨(-4898882), 34469372⟩)))
      (.node (some (⟨(-9141386), 1636894⟩)) (some (⟨(-8592903), 1538681⟩)) (some (⟨(-36617544), 5879576⟩)) (some (⟨(-34420492), 5526802⟩)) (some (⟨(-82428474), 12728046⟩)) (some (⟨(-77482766), 11964364⟩)) (some (⟨(-146574176), 22182304⟩)) (some (⟨(-137779726), 20851366⟩)))
      (.node (some (⟨0, 200000000⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 50000000⟩)) (some (⟨(-46980694), 45211430⟩)) (some (⟨(-23490347), 42498745⟩)) (some (⟨0, 0⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 0⟩))))
  (.node
      (.node (some (⟨0, 146667⟩)) (some (⟨0, 50000000⟩)) (some (⟨50166154, 94413334⟩)) (some (⟨0, 94413334⟩)) (some (⟨38820200, 99148221⟩)) (some (⟨0, 4700000⟩)) (some (⟨1504984, 23603334⟩)) (some (⟨0, 23603334⟩)))
      (.node (some (⟨(-49550804), 271214180⟩)) (some (⟨(-46577756), 254941330⟩)) (some (⟨12541538, 44374267⟩)) (some (⟨0, 44374267⟩)) (some (⟨(-42325160), 37570411⟩)) (some (⟨(-79850003), 90094530⟩)) (some (⟨(-138746), 150458⟩)) (some (⟨231226, 15845150⟩)))
      (.node (some (⟨0, 200000000⟩)) (some (⟨0, 31690300⟩)) (some (⟨(-9169550), 9169600⟩)) (some (⟨(-18339100), 18339200⟩)) (some (⟨(-2657915), 20429850⟩)) (some (⟨(-5315830), 40859700⟩)) none none)
      .empty
      .empty
      .empty
      .empty
      .empty)
  .empty

noncomputable def tree : SplitTree :=
  .split (List.flatten [[.evalOp 11, .evalOp 30, .evalOp 49, .evalOp 50, .evalOp 51, .evalOp 53, .evalOp 54, .evalOp 136, .evalOp 211, .rowTighten 39 1, .rowTighten 81 3, .rowTighten 106 50, .rowTighten 254 3, .rowTighten 340 312, .rowTighten 343 317, .backMul 50 true, .backMul 317 false, .evalOp 11, .evalOp 13, .evalOp 30, .evalOp 34, .rowTighten 20 6, .rowTighten 39 1, .rowTighten 39 5, .rowTighten 87 13, .rowTighten 88 3, .rowTighten 96 4, .rowTighten 113 34, .rowTighten 235 211, .rowTighten 254 3, .backMul 13 false, .backDiv 34 false, .backMul 211 true, .evalOp 11, .evalOp 13, .evalOp 30, .evalOp 34, .evalOp 211, .rowTighten 20 6, .rowTighten 39 5, .rowTighten 87 13, .rowTighten 96 4, .rowTighten 113 34, .rowTighten 235 211, .rowTighten 254 1, .rowTighten 254 3, .backMul 13 false, .backDiv 34 false, .backMul 211 true, .evalOp 11, .evalOp 13, .evalOp 30, .evalOp 34, .evalOp 211, .rowTighten 20 6, .rowTighten 39 5, .rowTighten 87 13, .rowTighten 96 4, .rowTighten 113 34, .rowTighten 235 211, .rowTighten 254 1, .rowTighten 254 3, .backMul 13 false, .backDiv 34 false, .backMul 211 true, .evalOp 11, .evalOp 13, .evalOp 30, .evalOp 34, .evalOp 211, .rowTighten 20 6, .rowTighten 39 5, .rowTighten 87 13, .rowTighten 96 4, .rowTighten 113 34, .rowTighten 235 211, .rowTighten 254 1, .rowTighten 254 3, .backMul 13 false, .backDiv 34 false, .backMul 211 true, .evalOp 11, .evalOp 13, .evalOp 30, .evalOp 34, .evalOp 211, .rowTighten 20 6, .rowTighten 39 5, .rowTighten 87 13, .rowTighten 96 4, .rowTighten 113 34, .rowTighten 235 211, .rowTighten 254 1, .rowTighten 254 3, .backMul 13 false, .backDiv 34 false, .backMul 211 true, .evalOp 11, .evalOp 13, .evalOp 30, .evalOp 34, .evalOp 211, .rowTighten 20 6, .rowTighten 39 5, .rowTighten 87 13, .rowTighten 96 4, .rowTighten 113 34, .rowTighten 235 211, .rowTighten 254 1, .rowTighten 254 3, .backMul 13 false, .backDiv 34 false, .backMul 211 true, .evalOp 11, .evalOp 13, .evalOp 30, .evalOp 34, .evalOp 211, .rowTighten 20 6, .rowTighten 39 5], [.rowTighten 87 13, .rowTighten 96 4, .rowTighten 113 34, .rowTighten 235 211, .rowTighten 254 1, .rowTighten 254 3, .backMul 13 false, .backDiv 34 false, .backMul 211 true, .evalOp 11, .evalOp 13, .evalOp 30, .evalOp 34, .evalOp 211, .rowTighten 20 6, .rowTighten 39 5, .rowTighten 87 13, .rowTighten 96 4, .rowTighten 113 34, .rowTighten 235 211, .rowTighten 254 1, .rowTighten 254 3, .backMul 13 false, .backDiv 34 false, .backMul 211 true, .evalOp 11, .evalOp 13, .evalOp 30, .evalOp 34, .evalOp 211, .rowTighten 20 6, .rowTighten 39 5, .rowTighten 87 13, .rowTighten 96 4, .rowTighten 113 34, .rowTighten 235 211, .rowTighten 254 1, .rowTighten 254 3, .backMul 13 false, .backDiv 34 false, .backMul 211 true, .evalOp 11, .evalOp 13, .evalOp 30, .evalOp 34, .evalOp 211, .rowTighten 20 6, .rowTighten 39 5, .rowTighten 87 13, .rowTighten 96 4, .rowTighten 113 34, .rowTighten 235 211, .rowTighten 254 1, .backMul 13 false, .backDiv 34 false, .backMul 211 true, .evalOp 11, .evalOp 30, .evalOp 34, .evalOp 211, .rowTighten 20 6, .rowTighten 39 5, .rowTighten 87 13, .rowTighten 96 4, .rowTighten 113 34, .rowTighten 235 211, .rowTighten 254 1, .rowTighten 254 3, .backMul 13 false, .backDiv 34 false, .backMul 211 true, .evalOp 11, .evalOp 13, .evalOp 30, .evalOp 34, .evalOp 211, .rowTighten 87 13, .rowTighten 96 4, .rowTighten 113 34, .rowTighten 254 1, .backMul 13 false, .backDiv 34 false, .evalOp 11, .evalOp 30, .evalOp 34, .rowTighten 1 2, .rowTighten 20 6, .rowTighten 39 5, .rowTighten 39 51, .rowTighten 87 13, .rowTighten 96 4, .rowTighten 97 4, .rowTighten 113 34, .rowTighten 235 211, .rowTighten 254 1, .rowTighten 341 312, .backMul 13 false, .backDiv 34 false, .backMul 211 true, .evalOp 22, .evalOp 30, .evalOp 34, .evalOp 211, .rowTighten 96 4, .rowTighten 113 34, .rowTighten 254 1, .backDiv 34 false, .evalOp 11, .evalOp 30, .evalOp 34, .rowTighten 87 13, .backMul 13 false, .evalOp 20, .evalOp 207, .rowTighten 96 4, .rowTighten 113 34, .rowTighten 235 211, .rowTighten 254 1, .rowTighten 340 312, .rowTighten 343 317], [.backDiv 34 false, .backMul 211 true, .backMul 317 true, .evalOp 30, .evalOp 34, .evalOp 70, .backDiv 34 false, .rowTighten 1 2, .rowTighten 11 23, .rowTighten 45 59, .rowTighten 140 124, .evalOp 31, .evalOp 160]]) 3 4072573
    (
      .split [.evalOp 13, .evalOp 20, .evalOp 207] 5 12518593
        (
          .split [.evalOp 154, .evalOp 160, .evalOp 211] 4 5751148
            (
              .split [.evalOp 14, .evalOp 111] 2 65170936
                (
                  .split [.evalOp 12, .evalOp 14, .evalOp 23, .evalOp 31, .evalOp 32, .evalOp 112, .evalOp 154, .evalOp 155] 1 13056412
                    (
                      .leaf (.farkas [] [(.stat 0, 44), (.stat 11, 25), (.stat 19, 82), (.stat 87, 95), (.stat 96, 5), (.stat 225, 16), (.stat 227, 47), (.facet 32 .ll, 269), (.facet 154 .ll, 3), (.facet 208 .ll, 47), (.facet 11 .ul, 93), (.facet 31 .ul, 269), (.facet 155 .ul, 3)])
                    )
                    (
                      .leaf (.farkas [.evalOp 11, .evalOp 18, .evalOp 30, .evalOp 53, .evalOp 112, .rowTighten 20 6, .rowTighten 39 51, .rowTighten 40 53, .rowTighten 54 70, .rowTighten 87 13, .backMul 13 false, .evalOp 30, .evalOp 68, .evalOp 71, .evalOp 162, .rowTighten 96 4, .rowTighten 225 207] [(.stat 1, 15), (.stat 7, 30), (.stat 10, 3), (.stat 19, 13), (.stat 38, 7), (.stat 40, 45), (.stat 52, 38), (.stat 55, 65), (.stat 94, 1385), (.stat 116, 454), (.stat 126, 3), (.stat 128, 159), (.stat 130, 1385), (.stat 168, 7), (.stat 173, 29), (.stat 174, 346), (.stat 225, 2), (.stat 227, 7), (.stat 235, 7), (.stat 254, 7), (.facet 11 .ll, 1370), (.facet 13 .ll, 14), (.facet 72 .ll, 454), (.facet 154 .ll, 40), (.facet 164 .ll, 346), (.facet 208 .ll, 7), (.facet 229 .uu, 7), (.facet 71 .lu, 276), (.facet 114 .lu, 1220), (.facet 157 .lu, 7), (.facet 163 .lu, 346), (.facet 211 .lu, 7), (.facet 14 .ul, 130), (.facet 71 .ul, 177), (.facet 113 .ul, 1385), (.facet 114 .ul, 165), (.facet 155 .ul, 40)])
                    )
                )
                (
                  .leaf (.farkas [.evalOp 12, .evalOp 13, .evalOp 21, .evalOp 23, .evalOp 31, .evalOp 32, .evalOp 34, .evalOp 124, .evalOp 154, .evalOp 155, .evalOp 157, .evalOp 160, .evalOp 161, .rowTighten 99 1, .rowTighten 170 34, .backMul 13 false, .backDiv 34 true, .backDiv 34 false, .evalOp 11, .evalOp 30, .evalOp 51, .evalOp 207, .rowTighten 1 2, .rowTighten 37 1, .rowTighten 96 4, .rowTighten 99 1, .rowTighten 168 32, .rowTighten 170 34, .rowTighten 235 211, .rowTighten 254 1, .backDiv 34 false, .backMul 211 true] [(.stat 0, 1), (.stat 10, 10), (.stat 19, 21), (.stat 38, 2), (.stat 87, 103), (.stat 96, 6), (.stat 165, 6), (.stat 168, 43), (.stat 225, 19), (.stat 227, 54), (.stat 254, 6), (.facet 154 .ll, 245), (.facet 229 .ll, 6), (.facet 32 .uu, 68), (.facet 208 .uu, 54), (.facet 31 .lu, 68), (.facet 155 .lu, 245), (.facet 157 .lu, 43)])
                )
            )
            (
              .split [.evalOp 111, .evalOp 207, .rowTighten 84 1, .rowTighten 113 34, .backDiv 34 false, .evalOp 11, .evalOp 30, .evalOp 34, .rowTighten 20 6, .rowTighten 39 51, .rowTighten 87 13, .rowTighten 97 4, .rowTighten 113 34, .backMul 13 false, .backDiv 34 false, .evalOp 14, .evalOp 20, .evalOp 30, .rowTighten 1 2, .rowTighten 11 23, .evalOp 31, .evalOp 154] 2 63413949
                (
                  .split [.evalOp 12, .evalOp 14, .evalOp 23, .evalOp 31, .evalOp 32, .evalOp 112, .evalOp 154, .evalOp 155] 1 13514549
                    (
                      .leaf (.farkas [] [(.stat 0, 37), (.stat 11, 22), (.stat 19, 62), (.stat 38, 17), (.stat 87, 139), (.stat 165, 1), (.stat 168, 2), (.stat 225, 16), (.stat 227, 44), (.stat 235, 17), (.stat 254, 17), (.facet 32 .ll, 229), (.facet 154 .ll, 11), (.facet 208 .ll, 44), (.facet 229 .uu, 17), (.facet 11 .lu, 15), (.facet 157 .lu, 2), (.facet 211 .lu, 17), (.facet 13 .ul, 51), (.facet 31 .ul, 229), (.facet 155 .ul, 11)])
                    )
                    (
                      .leaf (.farkas [.evalOp 11, .evalOp 18, .evalOp 30, .rowTighten 20 6, .rowTighten 39 51, .rowTighten 87 13, .rowTighten 97 4, .rowTighten 235 211, .backMul 13 false, .backMul 211 true, .evalOp 14, .evalOp 18, .evalOp 30, .evalOp 31, .evalOp 32, .evalOp 112] [(.stat 1, 39), (.stat 7, 21), (.stat 10, 21), (.stat 19, 128), (.stat 38, 15), (.stat 87, 122), (.stat 94, 1075), (.stat 126, 43), (.stat 128, 124), (.stat 130, 1075), (.stat 165, 90), (.stat 168, 246), (.stat 225, 122), (.stat 227, 334), (.stat 235, 14), (.stat 254, 15), (.facet 11 .ll, 127), (.facet 13 .ll, 546), (.facet 32 .ll, 479), (.facet 154 .ll, 1013), (.facet 208 .ll, 334), (.facet 229 .uu, 15), (.facet 14 .lu, 103), (.facet 113 .lu, 1075), (.facet 114 .lu, 1075), (.facet 155 .lu, 911), (.facet 157 .lu, 246), (.facet 211 .lu, 14), (.facet 31 .ul, 479), (.facet 155 .ul, 101)])
                    )
                )
                (
                  .leaf (.farkas [.evalOp 12, .evalOp 13, .evalOp 21, .evalOp 23, .evalOp 31, .evalOp 32, .evalOp 154, .evalOp 155, .rowTighten 99 1, .backMul 13 false, .evalOp 11, .evalOp 30, .evalOp 31, .evalOp 32, .evalOp 51, .rowTighten 97 4, .rowTighten 99 1, .rowTighten 226 207, .rowTighten 235 211, .rowTighten 254 1, .backMul 211 true] [(.stat 1, 1), (.stat 10, 10), (.stat 19, 15), (.stat 38, 17), (.stat 87, 110), (.stat 165, 2), (.stat 168, 42), (.stat 225, 19), (.stat 227, 52), (.stat 235, 15), (.stat 254, 17), (.facet 154 .ll, 228), (.facet 32 .uu, 57), (.facet 208 .uu, 52), (.facet 229 .uu, 17), (.facet 13 .lu, 6), (.facet 31 .lu, 57), (.facet 155 .lu, 228), (.facet 157 .lu, 42), (.facet 211 .lu, 15)])
                )
            )
        )
        (
          .leaf (.farkas [.evalOp 160, .evalOp 161, .rowTighten 39 1, .rowTighten 340 312, .rowTighten 343 317, .rowTighten 345 313, .backMul 317 false, .evalOp 11, .evalOp 30, .evalOp 34, .rowTighten 20 6, .rowTighten 39 1, .rowTighten 87 13, .rowTighten 170 34, .backMul 13 false, .backDiv 34 false, .evalOp 11, .evalOp 30, .evalOp 34, .rowTighten 20 6, .rowTighten 37 1, .rowTighten 87 13, .rowTighten 170 34, .rowTighten 254 1, .backMul 13 false, .backDiv 34 false, .evalOp 11, .evalOp 30, .evalOp 34, .rowTighten 20 6, .rowTighten 87 13, .rowTighten 96 4, .rowTighten 97 4, .rowTighten 170 34, .rowTighten 254 1, .backMul 13 false, .backDiv 34 false, .evalOp 11, .evalOp 14, .evalOp 30, .evalOp 34, .evalOp 112, .rowTighten 1 2, .rowTighten 7 18, .rowTighten 11 23, .rowTighten 20 6, .rowTighten 39 51, .rowTighten 87 13, .rowTighten 96 4, .rowTighten 97 4, .rowTighten 125 111, .rowTighten 126 111, .rowTighten 170 34, .rowTighten 226 207, .rowTighten 254 1, .backMul 13 false, .backDiv 34 false] [(.stat 1, 196), (.stat 7, 222), (.stat 10, 126), (.stat 20, 729), (.stat 38, 2241), (.stat 87, 5892), (.stat 94, 12018), (.stat 126, 480), (.stat 128, 734), (.stat 130, 12018), (.stat 168, 762), (.stat 225, 487), (.stat 227, 974), (.stat 235, 729), (.stat 254, 2241), (.facet 11 .ll, 17783), (.facet 32 .ll, 1540), (.facet 154 .ll, 3047), (.facet 208 .uu, 974), (.facet 229 .uu, 2241), (.facet 13 .lu, 3943), (.facet 14 .lu, 511), (.facet 31 .lu, 1540), (.facet 113 .lu, 12018), (.facet 114 .lu, 12018), (.facet 155 .lu, 3047), (.facet 157 .lu, 762), (.facet 211 .lu, 729)])
        )
    )
    (
      .leaf (.farkas [] [(.stat 1, 12), (.stat 10, 11), (.stat 38, 48), (.stat 96, 21), (.stat 131, 1), (.stat 168, 35), (.stat 225, 18), (.stat 227, 35), (.stat 235, 47), (.stat 254, 48), (.stat 304, 1), (.facet 13 .ll, 70), (.facet 115 .ll, 1), (.facet 116 .ll, 1), (.facet 154 .ll, 140), (.facet 208 .uu, 35), (.facet 229 .uu, 48), (.facet 11 .lu, 199), (.facet 155 .lu, 140), (.facet 157 .lu, 35), (.facet 211 .lu, 47), (.facet 268 .lu, 1), (.facet 269 .lu, 1), (.facet 24 .ul, 1)])
    )

theorem counts : tree.count = (15, 8) := by decide +kernel

theorem check : verifySplitTree model startBox tree = true := by decide +kernel

theorem refutes : Refutes model startBox :=
  refutes_of_verifySplitTree check

end Erdos1033.Band0Low.OnceChunk09
