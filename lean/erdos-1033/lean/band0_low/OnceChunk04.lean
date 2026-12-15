import band0_low.Kernel
import band0_low.OnceModel

/-! Band 0 `low` role `once` chunk 04 (11 nodes, 6 leaves). -/

set_option autoImplicit false

namespace Erdos1033.Band0Low.OnceChunk04

open Erdos1033.Band0Low.Kernel
open Erdos1033.Band0Low.OnceModel

def startBox : Box :=
.node
  (.node
      (.node (some (⟨3612270, 3940000⟩)) (some (⟨13233291, 16666670⟩)) (some (⟨61000000, 72000000⟩)) (some (⟨1815379, 4096063⟩)) (some (⟨3019469, 5775644⟩)) (some (⟨685993, 4556593⟩)) (some (⟨58799, 166667⟩)) (some (⟨0, 100000000⟩)))
      (.node (some (⟨3543458, 100000000⟩)) (some (⟨0, 1009193⟩)) (some (⟨0, 14974830⟩)) (some (⟨353999, 656667⟩)) (some (⟨28000000, 39000000⟩)) (some (⟨707998, 1597465⟩)) (some (⟨845451, 2252502⟩)) (some (⟨10999990, 42600261⟩)))
      (.node (some (⟨423971, 2460440⟩)) (some (⟨1942875, 9735909⟩)) (some (⟨3601492, 21111347⟩)) (some (⟨69972, 2055382⟩)) (some (⟨41963937, 44572351⟩)) (some (⟨25598001, 32092093⟩)) (some (⟨952768, 7469825⟩)) (some (⟨22000000, 44000000⟩)))
      (.node (some (⟨0, 29333340⟩)) (some (⟨6940354, 16967266⟩)) (some (⟨(-17325781), 26674704⟩)) (some (⟨(-2939712), 4525968⟩)) (some (⟨12670677, 21266932⟩)) (some (⟨1124297, 5122270⟩)) (some (⟨9633246, 16607871⟩)) (some (⟨2119314, 7307464⟩)))
      (.node (some (⟨5434138, 26098086⟩)) (some (⟨322000, 277777834⟩)) (some (⟨4266000, 277561167⟩)) (some (⟨6900000, 50000010⟩)) (some (⟨7340425, 100000020⟩)) (some (⟨(-20), 92659575⟩)) (some (⟨(-10), 46329788⟩)) (some (⟨(-18370050), 33426717⟩)))
      (.node (some (⟨(-5821506), 10592994⟩)) (some (⟨3773270, 22440100⟩)) (some (⟨226396, 11220050⟩)) (some (⟨7707540, 63380300⟩)) (some (⟨177273, 10563386⟩)) (some (⟨(-36313437), 20982653⟩)) (some (⟨(-6052241), 3497110⟩)) (some (⟨502045, 3388065⟩)))
      (.node (some (⟨(-191906), 3053274⟩)) (some (⟨559343, 17727651⟩)) (some (⟨25487, 807777⟩)) (some (⟨5076653, 15921878⟩)) (some (⟨25487, 539444⟩)) (some (⟨(-5625124), 5244949⟩)) (some (⟨(-3611717), 4098542⟩)) (some (⟨12308406, 100000000⟩)))
      (.node (some (⟨560844, 4556593⟩)) (some (⟨0, 16666670⟩)) (some (⟨(-14533670), 16492670⟩)) (some (⟨44000000, 88000000⟩)) (some (⟨0, 293920⟩)) (some (⟨(-48091968), 245199596⟩)) (some (⟨(-24045984), 122599798⟩)) (some (⟨(-48091968), 245199596⟩))))
  (.node
      (.node (some (⟨0, 100000000⟩)) (some (⟨0, 33333340⟩)) (some (⟨7416560, 49919500⟩)) (some (⟨444993, 24959750⟩)) (some (⟨1467384, 9112657⟩)) (some (⟨0, 1727289⟩)) (some (⟨60609, 6137200⟩)) (some (⟨10066, 1019259⟩)))
      (.node (some (⟨10066, 433425⟩)) (some (⟨(-10938414), 6738856⟩)) (some (⟨(-9625805), 5930194⟩)) (some (⟨0, 47000000⟩)) (some (⟨0, 783333334⟩)) (some (⟨(-28745340), 310763174⟩)) (some (⟨(-25295900), 273471594⟩)) (some (⟨(-25295900), 1056804928⟩)))
      (.node (some (⟨(-193808513), 193809570⟩)) (some (⟨56000000, 78000000⟩)) (some (⟨(-3770937), 4126929⟩)) (some (⟨(-3770937), 4126929⟩)) (some (⟨895104, 6561114⟩)) (some (⟨(-69253385), 55876722⟩)) (some (⟨(-26598922), 21461198⟩)) (some (⟨(-28900340), 32998340⟩)))
      (.node (some (⟨(-11808593), 13483023⟩)) (some (⟨(-16808593), 13483023⟩)) (some (⟨(-14791562), 11865061⟩)) (some (⟨(-4381466), 8039988⟩)) (some (⟨(-37524843), 52524119⟩)) (some (⟨0, 14666670⟩)) (some (⟨(-52191513), 52524119⟩)) (some (⟨(-21325296), 21461198⟩)))
      (.node (some (⟨1926885, 29788788⟩)) (some (⟨(-20629745), 16644999⟩)) (some (⟨500, 52923⟩)) (some (⟨(-5937914), 6791779⟩)) (some (⟨(-5225365), 5976766⟩)) (some (⟨19433159, 33315742⟩)) (some (⟨0, 29321900⟩)) (some (⟨(-66846743), 52524119⟩)))
      (.node (some (⟨(-27313379), 21461198⟩)) (some (⟨(-1173008), 1330183⟩)) (some (⟨645648, 8019139⟩)) (some (⟨0, 1431956⟩)) (some (⟨0, 477659⟩)) (some (⟨0, 14011253⟩)) (some (⟨(-9824513), 11148763⟩)) (some (⟨5240172, 11551288⟩)))
      (.node (some (⟨76957, 1898503⟩)) (some (⟨(-120592), 840274⟩)) (some (⟨(-840270), 8177385⟩)) (some (⟨80500, 17390094⟩)) (some (⟨1806135, 3703600⟩)) (some (⟨(-8184018), 8896502⟩)) (some (⟨(-16368036), 17793004⟩)) (some (⟨22288896, 66235536⟩)))
      (.node (some (⟨1337333, 33117768⟩)) (some (⟨66000000, 132000000⟩)) (some (⟨0, 440880⟩)) (some (⟨0, 2462822⟩)) (some (⟨100000000, 144000000⟩)) (some (⟨(-477659), 7867273⟩)) (some (⟨(-477659), 11328874⟩)) (some (⟨(-69694265), 55876722⟩))))
  (.node
      (.node (some (⟨(-26768256), 21461198⟩)) (some (⟨(-213804), 2106441⟩)) (some (⟨(-59865), 821512⟩)) (some (⟨572054, 11841416⟩)) (some (⟨0, 1773232⟩)) (some (⟨427432, 4283800⟩)) (some (⟨2932, 195196⟩)) (some (⟨0, 27887464⟩)))
      (.node (some (⟨5243320, 15980677⟩)) (some (⟨(-4006500), 4603013⟩)) (some (⟨(-656668), 7973756⟩)) (some (⟨1926885, 29788882⟩)) (some (⟨(-20629810), 16645051⟩)) (some (⟨(-34477508), 34477696⟩)) (some (⟨(-17238754), 17238848⟩)) (some (⟨(-32276816), 32276992⟩)))
      (.node (some (⟨(-5379471), 5379500⟩)) (some (⟨22945056, 42533864⟩)) (some (⟨(-9211528), 10453154⟩)) (some (⟨(-32824430), 68368700⟩)) (some (⟨(-54817), 114176⟩)) (some (⟨(-14266345), 10567330⟩)) (some (⟨(-12554384), 9299251⟩)) (some (⟨0, 889467⟩)))
      (.node (some (⟨(-1303674), 9083886⟩)) (some (⟨0, 166667⟩)) (some (⟨150918, 2004901⟩)) (some (⟨0, 13242733⟩)) (some (⟨146060000, 146387730⟩)) (some (⟨8763600, 73193865⟩)) (some (⟨322000, 33333340⟩)) (some (⟨644000, 555555667⟩)))
      (.node (some (⟨161000, 31333340⟩)) (some (⟨322000, 522222334⟩)) (some (⟨687256, 15998052⟩)) (some (⟨1974, 728967⟩)) (some (⟨(-934214), 871075⟩)) (some (⟨0, 725496⟩)) (some (⟨34825, 725496⟩)) (some (⟨0, 1663181⟩)))
      (.node (some (⟨0, 33346⟩)) (some (⟨0, 346893⟩)) (some (⟨1772421, 7307464⟩)) (some (⟨0, 53016⟩)) (some (⟨39000, 501000⟩)) (some (⟨(-72814), 82629⟩)) (some (⟨(-12400670), 33146340⟩)) (some (⟨(-3501968), 1696607⟩)))
      (.node (some (⟨(-3082629), 5072814⟩)) (some (⟨(-513371), 844810⟩)) (some (⟨0, 88000000⟩)) (some (⟨(-12642670), 14524990⟩)) (some (⟨(-4006501), 4603013⟩)) (some (⟨25000000, 88360000⟩)) (some (⟨6000000, 138000000⟩)) (some (⟨18115942, 1472666667⟩)))
      (.node (some (⟨(-13768116), 2939333334⟩)) (some (⟨(-371610214), 426937873⟩)) (some (⟨(-31884058), 1466666667⟩)) (some (⟨(-185425827), 213033187⟩)) (some (⟨0, 82720000⟩)) (some (⟨0, 138143⟩)) (some (⟨0, 1576787⟩)) (some (⟨0, 346893⟩))))
  (.node
      (.node (some (⟨40910900, 68419600⟩)) (some (⟨2454654, 34209800⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 33333340⟩)) (some (⟨13829, 334000⟩)) (some (⟨86809900, 96307230⟩)) (some (⟨5208594, 48153615⟩)) (some (⟨0, 140000000⟩)))
      (.node (some (⟨(-537601098), 147255223⟩)) (some (⟨(-88664776), 78133170⟩)) (some (⟨0, 2500000⟩)) (some (⟨(-451862898), 392546100⟩)) (some (⟨(-74524257), 65672263⟩)) (some (⟨(-22574406), 80981444⟩)) (some (⟨(-11769576), 13356003⟩)) (some (⟨94584023, 100347995⟩)))
      (.node (some (⟨4658424, 52738415⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 4556593⟩)) (some (⟨0, 4556593⟩)) (some (⟨0, 166667⟩)) (some (⟨0, 166667⟩)) (some (⟨0, 16666670⟩)))
      (.node (some (⟨0, 4556593⟩)) (some (⟨0, 16653670⟩)) (some (⟨0, 2777779⟩)) (some (⟨0, 2775613⟩)) (some (⟨0, 1398909⟩)) (some (⟨3434, 2775613⟩)) (some (⟨0, 200000000⟩)) (some (⟨0, 5551226⟩)))
      (.node (some (⟨0, 1400001⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 16666670⟩)) (some (⟨100000000, 200000000⟩)) (some (⟨3434, 5551226⟩)) (some (⟨0, 16491870⟩)) (some (⟨(-25647), 27812⟩)) (some (⟨117598, 500001⟩)))
      (.node (some (⟨41, 83501⟩)) (some (⟨39000, 8901000⟩)) (some (⟨(-1293642), 1468013⟩)) (some (⟨(-8351018), 8883502⟩)) (some (⟨(-1390751), 1479430⟩)) (some (⟨4439999, 71138499⟩)) (some (⟨577, 118802⟩)) (some (⟨15, 2511⟩)))
      (.node (some (⟨0, 0⟩)) (some (⟨(-36313437), 21143653⟩)) (some (⟨(-6052241), 3523943⟩)) (some (⟨(-16995767), 26669853⟩)) (some (⟨(-2832629), 4444977⟩)) (some (⟨(-19646767), 21143653⟩)) (some (⟨(-3274462), 3523943⟩)) (some (⟨(-8735502), 25017688⟩)))
      (.node (some (⟨(-1454782), 4166364⟩)) (some (⟨(-15938414), 6738856⟩)) (some (⟨(-14025805), 5930194⟩)) (some (⟨0, 13490451⟩)) (some (⟨0, 22485⟩)) (some (⟨(-28900340), 33332340⟩)) (some (⟨(-11808593), 13619495⟩)) (some (⟨(-16808593), 13619495⟩))))
  (.node
      (.node (some (⟨(-14791562), 11985156⟩)) (some (⟨2300000, 17000670⟩)) (some (⟨0, 14960590⟩)) (some (⟨(-52485433), 52524119⟩)) (some (⟨(-21445391), 21461198⟩)) (some (⟨(-30627), 30627⟩)) (some (⟨(-5968541), 6822406⟩)) (some (⟨(-5252317), 6003718⟩)))
      (.node (some (⟨25871, 220001⟩)) (some (⟨(-17738625), 20741135⟩)) (some (⟨(-6918064), 8089043⟩)) (some (⟨(-48091968), 245346556⟩)) (some (⟨(-25285340), 29049980⟩)) (some (⟨0, 146960⟩)) (some (⟨0, 17034⟩)) (some (⟨(-14275223), 10635566⟩)))
      (.node (some (⟨(-12562197), 9359299⟩)) (some (⟨(-14533670), 16659670⟩)) (some (⟨(-9211528), 10558999⟩)) (some (⟨(-105288), 114176⟩)) (some (⟨(-14316816), 10673175⟩)) (some (⟨(-12598799), 9392394⟩)) (some (⟨(-53297220), 59835831⟩)) (some (⟨(-16889996), 18962095⟩)))
      (.node (some (⟨(-4677931), 35956536⟩)) (some (⟨(-233897), 1797827⟩)) (some (⟨(-10631660), 81719400⟩)) (some (⟨(-11876828), 13477711⟩)) (some (⟨13000, 501000⟩)) (some (⟨(-26633), 204708⟩)) (some (⟨(-16903461), 13682419⟩)) (some (⟨(-14875046), 12040529⟩)))
      (.node (some (⟨0, 0⟩)) (some (⟨(-47402383), 52416220⟩)) (some (⟨(-15021910), 16610805⟩)) (some (⟨0, 2500000⟩)) (some (⟨0, 50000000⟩)) (some (⟨0, 50000000⟩)) (some (⟨0, 4756020⟩)) (some (⟨0, 8223205⟩)))
      (.node (some (⟨0, 12979225⟩)) (some (⟨0, 9345042⟩)) (some (⟨0, 1085588⟩)) (some (⟨0, 477659⟩)) (some (⟨(-8943075), 16103413⟩)) (some (⟨(-8943075), 16103413⟩)) (some (⟨(-10451609), 11860387⟩)) (some (⟨(-28296726), 22831061⟩)))
      (.node (some (⟨(-12700517), 12700448⟩)) (some (⟨(-40997243), 35531509⟩)) (some (⟨(-38537409), 33399619⟩)) (some (⟨(-26598923), 21461198⟩)) (some (⟨6160000, 17160000⟩)) (some (⟨643246, 3386095⟩)) (some (⟨(-365947), 3386095⟩)) (some (⟨(-62797), 581054⟩)))
      (.node (some (⟨10319239, 21556597⟩)) (some (⟨26459587, 92156858⟩)) (some (⟨0, 94000000⟩)) (some (⟨(-43100000), 50000010⟩)) (some (⟨(-37928000), 44000009⟩)) (some (⟨10319239, 35941175⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 88000000⟩))))
  (.node
      (.node (some (⟨(-50000000), 94000000⟩)) (some (⟨(-4541943), 8538853⟩)) (some (⟨(-98091968), 94651842⟩)) (some (⟨(-144156), 139101⟩)) (some (⟨(-1303674), 9083886⟩)) (some (⟨(-72440100), 46226730⟩)) (some (⟨(-106458), 67935⟩)) (some (⟨(-651837), 4541943⟩)))
      (.node (some (⟨(-48096772), 42693648⟩)) (some (⟨(-70684), 62743⟩)) (some (⟨780, 83500⟩)) (some (⟨0, 100000000⟩)) (some (⟨(-1302894), 9167386⟩)) (some (⟨(-1146547), 8067300⟩)) (some (⟨3250, 147562⟩)) (some (⟨(-651447), 4583693⟩)))
      (.node (some (⟨(-96466918), 75656672⟩)) (some (⟨(-141768), 111186⟩)) (some (⟨(-66667), 93315⟩)) (some (⟨25092987, 46795151⟩)) (some (⟨0, 1795517⟩)) (some (⟨(-4354867), 708737⟩)) (some (⟨(-2177434), 354369⟩)) (some (⟨0, 100000000⟩)))
      (.node (some (⟨4902990, 81837619⟩)) (some (⟨(-4541943), 9083886⟩)) (some (⟨0, 391366⟩)) (some (⟨0, 320285⟩)) (some (⟨0, 732825⟩)) (some (⟨0, 100000000⟩)) (some (⟨(-4093575), 666213⟩)) (some (⟨0, 100000000⟩)))
      (.node (some (⟨(-573617), 3996910⟩)) (some (⟨(-52586), 366413⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 100000000⟩)) (some (⟨(-1147234), 7993820⟩)) (some (⟨(-105172), 732825⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 100000000⟩)))
      (.node (some (⟨0, 100000000⟩)) (some (⟨12500000, 23500000⟩)) (some (⟨(-306181), 2154336⟩)) (some (⟨(-1224721), 8617343⟩)) (some (⟨112500000, 162000000⟩)) (some (⟨(-2755621), 19389022⟩)) (some (⟨200000000, 376000000⟩)) (some (⟨(-4898882), 34469372⟩)))
      (.node (some (⟨(-9141386), 1636894⟩)) (some (⟨(-8592903), 1538681⟩)) (some (⟨(-36617544), 5879576⟩)) (some (⟨(-34420492), 5526802⟩)) (some (⟨(-82428474), 12728046⟩)) (some (⟨(-77482766), 11964364⟩)) (some (⟨(-146574176), 22182304⟩)) (some (⟨(-137779726), 20851366⟩)))
      (.node (some (⟨0, 200000000⟩)) (some (⟨0, 100000000⟩)) (some (⟨0, 50000000⟩)) (some (⟨(-11341089), 22000485⟩)) (some (⟨(-6918064), 15840350⟩)) (some (⟨0, 0⟩)) (some (⟨0, 261908⟩)) (some (⟨0, 0⟩))))
  (.node
      (.node (some (⟨0, 73334⟩)) (some (⟨0, 73334⟩)) (some (⟨50166154, 94413334⟩)) (some (⟨0, 94413334⟩)) (some (⟨38820200, 99148221⟩)) (some (⟨0, 4700000⟩)) (some (⟨1504984, 23603334⟩)) (some (⟨0, 23603334⟩)))
      (.node (some (⟨(-49550804), 271214180⟩)) (some (⟨(-46577756), 254941330⟩)) (some (⟨12541538, 44374267⟩)) (some (⟨0, 44374267⟩)) (some (⟨(-42325160), 37570411⟩)) (some (⟨(-79850003), 90094530⟩)) (some (⟨(-138746), 150458⟩)) (some (⟨231226, 15845150⟩)))
      (.node (some (⟨0, 261908⟩)) (some (⟨0, 31690300⟩)) (some (⟨(-9169550), 9169600⟩)) (some (⟨(-18339100), 18339200⟩)) (some (⟨0, 5110019⟩)) (some (⟨0, 13384⟩)) none none)
      .empty
      .empty
      .empty
      .empty
      .empty)
  .empty

noncomputable def tree : SplitTree :=
  .split [.evalOp 11, .evalOp 15, .evalOp 16, .evalOp 18, .evalOp 19, .evalOp 30, .evalOp 31, .evalOp 32, .evalOp 34, .evalOp 51, .evalOp 112, .evalOp 129, .evalOp 130, .evalOp 136, .evalOp 151, .evalOp 169, .evalOp 309, .evalOp 310, .evalOp 311, .rowTighten 20 6, .rowTighten 54 70, .rowTighten 85 5, .rowTighten 87 13, .rowTighten 94 16, .rowTighten 113 34, .rowTighten 200 191, .backMul 13 false, .backDiv 34 false, .backMul 191 true, .evalOp 17, .evalOp 20, .evalOp 30, .evalOp 68, .evalOp 71, .evalOp 72, .evalOp 133, .evalOp 134, .evalOp 207, .rowTighten 1 2, .rowTighten 3 15, .rowTighten 11 23, .rowTighten 96 4, .rowTighten 113 34, .rowTighten 116 9, .rowTighten 125 111, .rowTighten 225 207, .rowTighten 236 212, .rowTighten 242 216, .rowTighten 245 5, .rowTighten 335 130, .backDiv 34 false, .backMul 130 true, .evalOp 14, .evalOp 16, .evalOp 17, .evalOp 18, .evalOp 19, .evalOp 28, .evalOp 51, .evalOp 68, .evalOp 129, .evalOp 130, .evalOp 133, .evalOp 134, .evalOp 308, .evalOp 309, .evalOp 310, .evalOp 311, .rowTighten 1 2, .rowTighten 3 15, .rowTighten 11 23, .rowTighten 94 16, .rowTighten 335 130, .backMul 130 true, .evalOp 16, .evalOp 31, .evalOp 32, .evalOp 129, .evalOp 130, .evalOp 133, .evalOp 196, .evalOp 308] 5 3027626
    (
      .leaf (.farkas [] [(.stat 0, 34), (.stat 11, 199), (.stat 19, 660), (.stat 161, 8442), (.stat 200, 21646), (.stat 225, 84), (.stat 227, 217), (.stat 236, 4762), (.facet 11 .ll, 638), (.facet 32 .ll, 1526), (.facet 191 .ll, 21646), (.facet 208 .uu, 217), (.facet 13 .lu, 11994), (.facet 212 .lu, 4762), (.facet 31 .ul, 1526), (.facet 169 .ul, 21646)])
    )
    (
      .split [.evalOp 33, .evalOp 72, .evalOp 134, .rowTighten 209 1, .evalOp 11, .evalOp 30, .evalOp 70, .evalOp 71, .rowTighten 21 6, .rowTighten 38 51, .rowTighten 116 9, .rowTighten 209 1, .evalOp 11, .evalOp 30, .evalOp 34, .evalOp 51, .evalOp 69, .evalOp 70, .evalOp 71, .evalOp 309, .evalOp 310, .evalOp 311, .rowTighten 21 6, .rowTighten 38 51, .rowTighten 116 9, .rowTighten 209 1, .rowTighten 328 310, .rowTighten 335 130, .backDiv 34 false, .backMul 130 true, .evalOp 15, .evalOp 30, .evalOp 34, .evalOp 308, .evalOp 311, .rowTighten 1 2, .rowTighten 3 15, .rowTighten 146 16, .rowTighten 335 130, .backDiv 34 false, .backMul 130 true, .evalOp 16, .evalOp 129, .evalOp 130, .rowTighten 1 2, .rowTighten 11 23, .evalOp 133, .evalOp 308] 3 3273728
        (
          .split [.evalOp 13, .evalOp 17, .evalOp 20, .evalOp 21, .evalOp 68, .evalOp 133, .evalOp 134, .evalOp 151, .evalOp 169, .rowTighten 87 11, .rowTighten 99 1, .rowTighten 200 191, .backMul 13 true, .backMul 191 true, .evalOp 14, .evalOp 15, .evalOp 18, .evalOp 19, .evalOp 30, .evalOp 51, .evalOp 69, .evalOp 70, .evalOp 71, .evalOp 112, .evalOp 114, .evalOp 249, .evalOp 308, .evalOp 309, .evalOp 310, .evalOp 311, .rowTighten 1 2, .rowTighten 3 15, .rowTighten 7 18, .rowTighten 11 23, .rowTighten 21 6, .rowTighten 38 51, .rowTighten 55 70, .rowTighten 94 16, .rowTighten 116 9, .rowTighten 335 130, .backMul 130 true, .evalOp 16, .evalOp 30, .evalOp 31, .evalOp 32, .evalOp 69, .evalOp 71, .evalOp 129, .evalOp 130, .evalOp 133, .evalOp 249, .evalOp 250, .evalOp 308, .rowTighten 116 9, .rowTighten 273 249] 4 4715564
            (
              .leaf (.farkas [] [(.stat 1, 40), (.stat 7, 376), (.stat 10, 74), (.stat 19, 263), (.stat 21, 517), (.stat 38, 135), (.stat 52, 645), (.stat 55, 645), (.stat 116, 4933), (.stat 126, 238), (.stat 128, 979), (.stat 130, 13389), (.stat 161, 358), (.stat 200, 918), (.stat 236, 202), (.stat 273, 4933), (.stat 299, 13389), (.facet 69 .ll, 4933), (.facet 191 .ll, 918), (.facet 250 .ll, 3245), (.facet 72 .uu, 4933), (.facet 250 .uu, 10145), (.facet 71 .lu, 4933), (.facet 113 .lu, 13389), (.facet 114 .lu, 7559), (.facet 212 .lu, 202), (.facet 13 .ul, 358), (.facet 14 .ul, 603), (.facet 114 .ul, 5831), (.facet 169 .ul, 918)])
            )
            (
              .split [.evalOp 14, .evalOp 17, .evalOp 18, .evalOp 19, .evalOp 28, .evalOp 68, .evalOp 69, .evalOp 70, .evalOp 71, .evalOp 133, .evalOp 134, .evalOp 207, .evalOp 249, .evalOp 309, .rowTighten 94 16, .rowTighten 116 9, .rowTighten 328 310, .backMul 16 true, .evalOp 311, .rowTighten 335 130, .backMul 130 true] 2 65898237
                (
                  .leaf (.farkas [.evalOp 12, .evalOp 14, .evalOp 15, .evalOp 16, .evalOp 18, .evalOp 23, .evalOp 112, .evalOp 129, .evalOp 130, .evalOp 308, .evalOp 311, .rowTighten 335 130, .backMul 130 true, .rowTighten 146 16, .backMul 16 true] [(.stat 0, 5), (.stat 3, 26), (.stat 4, 55), (.stat 6, 11), (.stat 10, 5), (.stat 19, 35), (.stat 21, 37), (.stat 38, 12), (.stat 52, 52), (.stat 55, 59), (.stat 116, 454), (.stat 126, 9), (.stat 128, 112), (.stat 130, 969), (.stat 225, 3), (.stat 227, 8), (.stat 273, 454), (.stat 299, 1426), (.facet 11 .ll, 384), (.facet 13 .ll, 16), (.facet 32 .ll, 48), (.facet 69 .ll, 454), (.facet 72 .ll, 454), (.facet 208 .ll, 8), (.facet 19 .uu, 457), (.facet 250 .uu, 1426), (.facet 71 .lu, 454), (.facet 114 .lu, 144), (.facet 14 .ul, 123), (.facet 16 .ul, 457), (.facet 31 .ul, 48), (.facet 113 .ul, 969), (.facet 114 .ul, 825)])
                )
                (
                  .leaf (.farkas [.evalOp 12, .evalOp 13, .evalOp 14, .evalOp 21, .evalOp 23, .evalOp 112, .rowTighten 87 11, .rowTighten 99 1, .rowTighten 127 112, .backMul 13 false, .evalOp 15, .evalOp 17, .evalOp 18, .evalOp 30, .evalOp 51, .evalOp 68, .evalOp 69, .evalOp 70, .evalOp 71, .evalOp 72, .evalOp 249, .rowTighten 21 6, .rowTighten 38 51, .rowTighten 55 70, .rowTighten 116 9, .rowTighten 273 249] [(.stat 1, 6), (.stat 3, 3), (.stat 4, 8), (.stat 7, 38), (.stat 10, 8), (.stat 19, 19), (.stat 21, 71), (.stat 38, 19), (.stat 52, 63), (.stat 55, 71), (.stat 116, 545), (.stat 128, 150), (.stat 130, 1301), (.stat 273, 545), (.stat 299, 1352), (.facet 69 .ll, 545), (.facet 72 .ll, 545), (.facet 250 .ll, 181), (.facet 19 .uu, 51), (.facet 250 .uu, 1171), (.facet 71 .lu, 545), (.facet 14 .ul, 112), (.facet 16 .ul, 51), (.facet 113 .ul, 1301), (.facet 114 .ul, 1301)])
                )
            )
        )
        (
          .split [.evalOp 17, .evalOp 20, .evalOp 68, .evalOp 72, .evalOp 133, .evalOp 207, .rowTighten 96 4, .rowTighten 113 34, .rowTighten 116 9, .rowTighten 125 111, .rowTighten 209 1, .backDiv 34 false, .evalOp 11, .evalOp 14, .evalOp 17, .evalOp 18, .evalOp 19, .evalOp 28, .evalOp 30, .evalOp 51, .evalOp 68, .evalOp 70, .evalOp 71, .evalOp 133, .evalOp 134, .evalOp 308, .evalOp 309, .evalOp 310, .evalOp 311, .rowTighten 1 2, .rowTighten 3 15, .rowTighten 11 23, .rowTighten 21 6, .rowTighten 38 51, .rowTighten 94 16, .rowTighten 116 9, .rowTighten 209 1, .rowTighten 335 130, .backMul 16 true, .backMul 130 true, .evalOp 11, .evalOp 16, .evalOp 30, .evalOp 34, .evalOp 51, .evalOp 70, .evalOp 71, .evalOp 129, .evalOp 130, .evalOp 196, .evalOp 308, .evalOp 309, .evalOp 310, .evalOp 311, .rowTighten 21 6, .rowTighten 38 51, .rowTighten 116 9, .rowTighten 209 1, .rowTighten 335 130, .backDiv 34 false, .backMul 130 true, .evalOp 11, .evalOp 30, .evalOp 31, .evalOp 32, .evalOp 34, .evalOp 51, .evalOp 69, .evalOp 70, .evalOp 71, .evalOp 308, .evalOp 309, .evalOp 310, .evalOp 311, .rowTighten 1 2, .rowTighten 3 15, .rowTighten 11 23, .rowTighten 21 6, .rowTighten 38 51, .rowTighten 116 9, .rowTighten 146 16, .rowTighten 209 1, .rowTighten 328 310, .rowTighten 335 130, .backMul 16 true, .backDiv 34 false, .backMul 130 true, .evalOp 16, .evalOp 30, .evalOp 34, .evalOp 129, .evalOp 130, .evalOp 196, .evalOp 308, .evalOp 311, .rowTighten 1 2, .rowTighten 3 15, .rowTighten 146 16, .rowTighten 209 1, .rowTighten 335 130, .backMul 16 true, .backDiv 34 false, .backMul 130 true, .evalOp 14, .evalOp 16, .evalOp 22, .evalOp 30, .evalOp 51, .evalOp 70, .evalOp 71, .evalOp 309, .evalOp 310, .rowTighten 1 2, .rowTighten 11 23, .rowTighten 45 59, .rowTighten 116 9, .rowTighten 146 16, .rowTighten 328 310, .backMul 16 true] 2 66044800
            (
              .leaf (.farkas [.evalOp 12, .evalOp 14, .evalOp 15, .evalOp 16, .evalOp 22, .evalOp 23, .evalOp 59, .evalOp 121, .evalOp 129, .evalOp 130, .evalOp 196, .evalOp 308, .evalOp 311, .rowTighten 209 1, .rowTighten 335 130, .backMul 130 true, .evalOp 11, .evalOp 18, .evalOp 30, .evalOp 31, .evalOp 32, .evalOp 51, .evalOp 69, .evalOp 70, .evalOp 71, .evalOp 112, .evalOp 136, .evalOp 249, .rowTighten 21 6, .rowTighten 38 51, .rowTighten 55 70, .rowTighten 116 9, .rowTighten 146 16, .rowTighten 273 249, .backMul 16 true] [(.stat 0, 30), (.stat 3, 21), (.stat 4, 44), (.stat 9, 47), (.stat 11, 9), (.stat 19, 62), (.stat 21, 39), (.stat 45, 7), (.stat 52, 47), (.stat 55, 58), (.stat 116, 409), (.stat 126, 8), (.stat 128, 106), (.stat 130, 914), (.stat 148, 32), (.stat 156, 28), (.stat 161, 13), (.stat 200, 38), (.stat 225, 10), (.stat 227, 25), (.stat 236, 12), (.stat 273, 409), (.stat 299, 1276), (.stat 304, 50), (.facet 11 .ll, 352), (.facet 13 .ll, 37), (.facet 32 .ll, 147), (.facet 69 .ll, 409), (.facet 72 .ll, 409), (.facet 19 .uu, 362), (.facet 22 .uu, 38), (.facet 191 .uu, 38), (.facet 208 .uu, 25), (.facet 250 .uu, 1276), (.facet 21 .lu, 78), (.facet 24 .lu, 78), (.facet 71 .lu, 283), (.facet 109 .lu, 28), (.facet 114 .lu, 914), (.facet 122 .lu, 28), (.facet 169 .lu, 38), (.facet 212 .lu, 12), (.facet 269 .lu, 50), (.facet 14 .ul, 106), (.facet 16 .ul, 362), (.facet 31 .ul, 147), (.facet 71 .ul, 126), (.facet 113 .ul, 914), (.facet 268 .ul, 50)])
            )
            (
              .leaf (.farkas [.evalOp 12, .evalOp 13, .evalOp 14, .evalOp 21, .evalOp 22, .evalOp 23, .evalOp 112, .evalOp 151, .evalOp 169, .rowTighten 99 1, .rowTighten 200 191, .backMul 191 true, .evalOp 11, .evalOp 15, .evalOp 18, .evalOp 30, .evalOp 51, .evalOp 70, .evalOp 71, .evalOp 112, .rowTighten 21 6, .rowTighten 38 51, .rowTighten 55 70, .rowTighten 116 9, .rowTighten 236 212, .rowTighten 242 216, .rowTighten 245 5, .rowTighten 273 249] [(.stat 1, 74), (.stat 3, 390), (.stat 4, 1013), (.stat 6, 346), (.stat 9, 800), (.stat 11, 78), (.stat 19, 167), (.stat 21, 965), (.stat 38, 187), (.stat 45, 105), (.stat 52, 493), (.stat 55, 556), (.stat 116, 4256), (.stat 126, 45), (.stat 128, 752), (.stat 130, 6514), (.stat 148, 1022), (.stat 161, 338), (.stat 200, 995), (.stat 236, 319), (.stat 273, 4256), (.stat 299, 13264), (.stat 304, 1211), (.facet 22 .ll, 703), (.facet 69 .ll, 4256), (.facet 72 .ll, 4256), (.facet 191 .ll, 995), (.facet 250 .ll, 13264), (.facet 19 .uu, 6750), (.facet 13 .lu, 338), (.facet 21 .lu, 1211), (.facet 24 .lu, 746), (.facet 71 .lu, 4256), (.facet 114 .lu, 6514), (.facet 212 .lu, 319), (.facet 14 .ul, 1098), (.facet 16 .ul, 6750), (.facet 24 .ul, 465), (.facet 113 .ul, 6514), (.facet 169 .ul, 995), (.facet 268 .ul, 1211), (.facet 269 .ul, 1211)])
            )
        )
    )

theorem counts : tree.count = (11, 6) := by decide +kernel

theorem check : verifySplitTree model startBox tree = true := by decide +kernel

theorem refutes : Refutes model startBox :=
  refutes_of_verifySplitTree check

end Erdos1033.Band0Low.OnceChunk04
