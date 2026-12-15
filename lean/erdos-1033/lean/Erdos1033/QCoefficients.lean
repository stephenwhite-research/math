import Erdos1033.QPolys

namespace Erdos1033.QHalf
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [OrderedRing K]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def hNum (b : K) : Fin 4 → K
  | 0 => (((((48*b+(0))*b+(-900))*b+(2436))*b+(-2448))*b+(864))
  | 1 => (((((-1728*b+(12600))*b+(-31752))*b+(29016))*b+(864))*b+(-10080))
  | 2 => (((((10368*b+(-128736))*b+(610848))*b+(-1399680))*b+(1558656))*b+(-677376))
  | 3 => (((((41472*b+(-463968))*b+(2063232))*b+(-4561920))*b+(5018112))*b+(-2198016))

def cNum (b : K) : Fin 5 → K
  | 0 => (((((((384*b+(-944))*b+(-6624))*b+(37200))*b+(-78272))*b+(84096))*b+(-46080))*b+(10240))
  | 1 => (((((((-30528*b+(280896))*b+(-1015296))*b+(1755264))*b+(-1253376))*b+(-253056))*b+(858624))*b+(-342528))
  | 2 => ((((((((41472*b+(-20736))*b+(-3459456))*b+(24440832))*b+(-77903424))*b+(136435968))*b+(-134258688))*b+(68484096))*b+(-13630464))
  | 3 => ((((((((-995328*b+(12960000))*b+(-66134016))*b+(150812928))*b+(-54908928))*b+(-485554176))*b+(1112776704))*b+(-1021538304))*b+(357433344))
  | 4 => ((((((((5971968*b+(-107744256))*b+(848164608))*b+(-3805470720))*b+(10644950016))*b+(-19012091904))*b+(21174276096))*b+(-13446217728))*b+(3727835136))

theorem hNumExpansion (b u : K) : 4*hh b u = hNum b 0+u*(hNum b 1+u*(hNum b 2+u*(hNum b 3))) := by
  dsimp only [hNum, hh, zz, fc, gap, ln, ee, mc, ss, den]; grind only

theorem cNumExpansion (b u : K) : 16*pp b u = cNum b 0+u*(cNum b 1+u*(cNum b 2+u*(cNum b 3+u*(cNum b 4)))) := by
  dsimp only [cNum, pp, fc, gap, v1, v0, zz, zd, ln, gg, ee, mc, ss, den]; grind only

theorem constantFactor (b : K) : pp b 0 =
    (b-1)^2*(3*b-4)*(b^2+4*b-8)*(8*b^2-25*b+20) := by
  dsimp only [pp, fc, gap, v1, v0, zz, zd, ln, gg, ee, mc, ss, den]; grind only

private theorem band0sign0 (b : K) (bl : (263/182) ≤ b) (bu : b ≤ (727/500)) :
    1*hNum b 0 < (0)*(den b)^3 := by
  let x := ((45500)*b+(-65750))/407
  let tab : List (List Int) := [[103441113281250000000],[-80047424531250000000],[16802080897078125000],[-892650521802187500],[-27062296821986250],[-33503740856421]]
  let scaled : List (List Int) := [[1155221417758229517480468750000000],[-2196468605830399049531250000000],[1132781894697678391546875000],[-147866666286010557187500],[-11014354806548403750],[-33503740856421]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 407*x = (45500)*b+(-65750) := by dsimp [x]; grind only
  have hom (z : K) : 11167913618807*Box.poly tab z 0 = Box.poly scaled (407*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((45500)*b+(-65750)) 0 = 136115958824914763923744140625000000*
      ((0)*(den b)^3-1*hNum b 0) := by
    dsimp only [scaled,Box.poly,Box.row,den,hNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band0sign1 (b : K) (bl : (263/182) ≤ b) (bu : b ≤ (727/500)) :
    1*hNum b 2 < (0)*(den b)^3 := by
  let x := ((45500)*b+(-65750))/407
  let tab : List (List Int) := [[894698115789550781250000],[-167627810308148437500000],[6295200514545937500000],[-90754513810642687500],[524998268499832875],[-904601003123367]]
  let scaled : List (List Int) := [[9991911272047086371466581542968750000],[-4599638588774366964226898437500000],[424417023703846140381562500000],[-15033394458219150541687500],[213674295279431980125],[-904601003123367]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 407*x = (45500)*b+(-65750) := by dsimp [x]; grind only
  have hom (z : K) : 11167913618807*Box.poly tab z 0 = Box.poly scaled (407*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((45500)*b+(-65750)) 0 = 17014494853114345490468017578125000*
      ((0)*(den b)^3-1*hNum b 2) := by
    dsimp only [scaled,Box.poly,Box.row,den,hNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band0sign2 (b : K) (bl : (263/182) ≤ b) (bu : b ≤ (727/500)) :
    1*hNum b 3 < (0)*(den b)^3 := by
  let x := ((45500)*b+(-65750))/407
  let tab : List (List Int) := [[13141008816789550781250000],[-857358687197460937500000],[21837344917269234375000],[-269778467607251625000],[1602777391590511125],[-3618404012493468]]
  let scaled : List (List Int) := [[146757651329886885325173581542968750000],[-23525571889324360490166210937500000],[1472255079717697681828640625000],[-44688533380673624429625000],[652330398377338027875],[-3618404012493468]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 407*x = (45500)*b+(-65750) := by dsimp [x]; grind only
  have hom (z : K) : 11167913618807*Box.poly tab z 0 = Box.poly scaled (407*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((45500)*b+(-65750)) 0 = 17014494853114345490468017578125000*
      ((0)*(den b)^3-1*hNum b 3) := by
    dsimp only [scaled,Box.poly,Box.row,den,hNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

theorem coefficientBand0 (b : K) (bl : (263/182) ≤ b) (bu : b ≤ (727/500)) :
    (1*hNum b 0 < (0)*(den b)^3) ∧
    (1*hNum b 2 < (0)*(den b)^3) ∧
    (1*hNum b 3 < (0)*(den b)^3) :=
  ⟨band0sign0 b bl bu, band0sign1 b bl bu, band0sign2 b bl bu⟩

private theorem band1sign0 (b : K) (bl : (727/500) ≤ b) (bu : b ≤ (7303/5000)) :
    1*hNum b 0 < (0)*(den b)^3 := by
  let x := ((5000)*b+(-7270))/33
  let tab : List (List Int) := [[629391027900000],[-582077137950000],[121799215890000],[-6444833769000],[-129324685050],[-117406179]]
  let scaled : List (List Int) := [[24631465227540464700000],[-690297501514801950000],[4377098421438930000],[-7018423974441000],[-4267714606650],[-117406179]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 33*x = (5000)*b+(-7270) := by dsimp [x]; grind only
  have hom (z : K) : 39135393*Box.poly tab z 0 = Box.poly scaled (33*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((5000)*b+(-7270)) 0 = 7643631445312500000000000*
      ((0)*(den b)^3-1*hNum b 0) := by
    dsimp only [scaled,Box.poly,Box.row,den,hNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band1sign1 (b : K) (bl : (727/500) ≤ b) (bu : b ≤ (7303/5000)) :
    1000*hNum b 1 < (92)*(den b)^3 := by
  let x := ((-5000)*b+(7303))/33
  let tab : List (List Int) := [[1806378398985186],[48689000241092145],[5763342502758060],[70439092011090],[1814459130],[-1056655611]]
  let scaled : List (List Int) := [[70693328550996055288098],[57741307854916237690545],[207117239521616402220],[76708171200077010],[59877151290],[-1056655611]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 33*x = (-5000)*b+(7303) := by dsimp [x]; grind only
  have hom (z : K) : 39135393*Box.poly tab z 0 = Box.poly scaled (33*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((-5000)*b+(7303)) 0 = 1910907861328125000000*
      ((92)*(den b)^3-1000*hNum b 1) := by
    dsimp only [scaled,Box.poly,Box.row,den,hNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band1sign2 (b : K) (bl : (727/500) ≤ b) (bu : b ≤ (7303/5000)) :
    1*hNum b 2 < (-12)*(den b)^3 := by
  let x := ((-5000)*b+(7303))/33
  let tab : List (List Int) := [[34951026577032567],[1368317812356983565],[46413439486517070],[542668116401730],[2456083898235],[3169966833]]
  let scaled : List (List Int) := [[1367822160845614283343831],[1622716828348206306388365],[1667959774826963944590],[590965578761483970],[81050768641755],[3169966833]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 33*x = (-5000)*b+(7303) := by dsimp [x]; grind only
  have hom (z : K) : 39135393*Box.poly tab z 0 = Box.poly scaled (33*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((-5000)*b+(7303)) 0 = 955453930664062500000000*
      ((-12)*(den b)^3-1*hNum b 2) := by
    dsimp only [scaled,Box.poly,Box.row,den,hNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band1sign3 (b : K) (bl : (727/500) ≤ b) (bu : b ≤ (7303/5000)) :
    1*hNum b 3 < (-220)*(den b)^3 := by
  let x := ((5000)*b+(-7270))/33
  let tab : List (List Int) := [[4174343141500350000],[-1391105525109300000],[50376487596435000],[-680979125376000],[3763134869175],[-6339933666]]
  let scaled : List (List Int) := [[163364559359470806887550000],[-1649741255443146165300000],[1810379834753084595000],[-741586267534464000],[124183450682775],[-6339933666]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 33*x = (5000)*b+(-7270) := by dsimp [x]; grind only
  have hom (z : K) : 39135393*Box.poly tab z 0 = Box.poly scaled (33*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((5000)*b+(-7270)) 0 = 477726965332031250000000*
      ((-220)*(den b)^3-1*hNum b 3) := by
    dsimp only [scaled,Box.poly,Box.row,den,hNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band1sign4 (b : K) (bl : (727/500) ≤ b) (bu : b ≤ (7303/5000)) :
    1000000*cNum b 0 < (-144)*(den b)^4 := by
  let x := ((5000)*b+(-7270))/33
  let tab : List (List Int) := [[18541725464180285000000],[-16393867812045702000000],[-1192211140538023650000],[-13677986980315350000],[-488001335708452500],[-16730192657613600],[-149545533470355],[-127855328931]]
  let scaled : List (List Int) := [[790219469390356332320108445000000],[-21172155167277136497119238000000],[-46657651523933786986044450000],[-16221011997682560187350000],[-17537304001354657492500],[-18219179804141210400],[-4935002604521715],[-127855328931]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 33*x = (5000)*b+(-7270) := by dsimp [x]; grind only
  have hom (z : K) : 42618442977*Box.poly tab z 0 = Box.poly scaled (33*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((5000)*b+(-7270)) 0 = 26012233262329101562500000000*
      ((-144)*(den b)^4-1000000*cNum b 0) := by
    dsimp only [scaled,Box.poly,Box.row,den,cNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band1sign5 (b : K) (bl : (727/500) ≤ b) (bu : b ≤ (7303/5000)) :
    5000*cNum b 1 < (16)*(den b)^4 := by
  let x := ((5000)*b+(-7270))/33
  let tab : List (List Int) := [[105629745354170310000000],[1965552914585052243000000],[-52309997831939670900000],[5538210301448238150000],[6180161271630885000],[-1221548703260975100],[3008513377824570],[20328997300029]]
  let scaled : List (List Int) := [[4501775279051738025881412870000000],[2538448630561187898026104467000000],[-2047172322982106972962163700000],[6567879898903796035086150000],[222096455618599114245000],[-1330266537851201883900],[99280941468210810],[20328997300029]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 33*x = (5000)*b+(-7270) := by dsimp [x]; grind only
  have hom (z : K) : 42618442977*Box.poly tab z 0 = Box.poly scaled (33*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((5000)*b+(-7270)) 0 = 10404893304931640625000000000000*
      ((16)*(den b)^4-5000*cNum b 1) := by
    dsimp only [scaled,Box.poly,Box.row,den,cNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band1sign6 (b : K) (bl : (727/500) ≤ b) (bu : b ≤ (7303/5000)) :
    25*cNum b 2 < (-64)*(den b)^4 := by
  let x := ((5000)*b+(-7270))/33
  let tab : List (List Int) := [[12555981843686675748900000000],[44617794807001730293980000000],[-6814581702611966813178000000],[171818320185858229032600000],[-1192203253607930071200000],[-4575806118857859534000],[76653270403608868200],[-192143545424085420],[-113919098077521]]
  let scaled : List (List Int) := [[17658841075438461289353052875684900000000],[1901540943741689962874320076378460000000],[-8800813991056838775310394095482000000],[6724177485073394835474810811800000],[-1413858874721970037967575200000],[-164440744493394898073358000],[83475411469530057469800],[-6340736998994818860],[-113919098077521]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 33*x = (5000)*b+(-7270) := by dsimp [x]; grind only
  have hom (z : K) : 1406408618241*Box.poly tab z 0 = Box.poly scaled (33*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((5000)*b+(-7270)) 0 = 42920184882843017578125000000000000000*
      ((-64)*(den b)^4-25*cNum b 2) := by
    dsimp only [scaled,Box.poly,Box.row,den,cNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band1sign7 (b : K) (bl : (727/500) ≤ b) (bu : b ≤ (7303/5000)) :
    1*cNum b 3 < (304)*(den b)^4 := by
  let x := ((5000)*b+(-7270))/33
  let tab : List (List Int) := [[293693102472132262112850000000],[767782442913649855436745000000],[-41648648867819377503619500000],[897526454396170905835650000],[-9703731321798545450925000],[52783959601809657391500],[-108056018242753965450],[-143831491557573105],[683514588465126]]
  let scaled : List (List Int) := [[413052510434743955967131003710496850000000],[32721692262057144098875210212989865000000],[-53787895964916840923443765813795500000],[35125050520690726095044156160450000],[-11507858752878652819706426925000],[1896897156210233657678335500],[-117673003866359068375050],[-4746439221399912465],[683514588465126]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 33*x = (5000)*b+(-7270) := by dsimp [x]; grind only
  have hom (z : K) : 1406408618241*Box.poly tab z 0 = Box.poly scaled (33*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((5000)*b+(-7270)) 0 = 268251155517768859863281250000000000000*
      ((304)*(den b)^4-1*cNum b 3) := by
    dsimp only [scaled,Box.poly,Box.row,den,cNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band1sign8 (b : K) (bl : (727/500) ≤ b) (bu : b ≤ (7303/5000)) :
    1*cNum b 4 < (5280)*(den b)^4 := by
  let x := ((5000)*b+(-7270))/33
  let tab : List (List Int) := [[111851543613991750077600000000],[743090197944740863912695000000],[-43340271683196590704602000000],[1036582458975811547449650000],[-13174065626390091022050000],[96459273358352818006500],[-414050500325025511200],[995704698605750595],[-1025271882697689]]
  let scaled : List (List Int) := [[157308974902277084701010820525501600000000],[31669347227875581105704908963893015000000],[-55972572646606112424996623893338000000],[40567061908924762403380200462450000],[-15623401081714163134960558050000],[3466456906679125220699590500],[-450900994853952781696800],[32858255053989769635],[-1025271882697689]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 33*x = (5000)*b+(-7270) := by dsimp [x]; grind only
  have hom (z : K) : 1406408618241*Box.poly tab z 0 = Box.poly scaled (33*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((5000)*b+(-7270)) 0 = 67062788879442214965820312500000000000*
      ((5280)*(den b)^4-1*cNum b 4) := by
    dsimp only [scaled,Box.poly,Box.row,den,cNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

theorem coefficientBand1 (b : K) (bl : (727/500) ≤ b) (bu : b ≤ (7303/5000)) :
    (1*hNum b 0 < (0)*(den b)^3) ∧
    (1000*hNum b 1 < (92)*(den b)^3) ∧
    (1*hNum b 2 < (-12)*(den b)^3) ∧
    (1*hNum b 3 < (-220)*(den b)^3) ∧
    (1000000*cNum b 0 < (-144)*(den b)^4) ∧
    (5000*cNum b 1 < (16)*(den b)^4) ∧
    (25*cNum b 2 < (-64)*(den b)^4) ∧
    (1*cNum b 3 < (304)*(den b)^4) ∧
    (1*cNum b 4 < (5280)*(den b)^4) :=
  ⟨band1sign0 b bl bu, band1sign1 b bl bu, band1sign2 b bl bu, band1sign3 b bl bu, band1sign4 b bl bu, band1sign5 b bl bu, band1sign6 b bl bu, band1sign7 b bl bu, band1sign8 b bl bu⟩

private theorem band2sign0 (b : K) (bl : (7303/5000) ≤ b) (bu : b ≤ (183/125)) :
    1*hNum b 0 < (0)*(den b)^3 := by
  let x := ((-5000)*b+(7320))/17
  let tab : List (List Int) := [[3968870400000],[133515388800000],[24075133440000],[988603686000],[-9170605800],[4259571]]
  let scaled : List (List Int) := [[5635228419532800000],[11151338787964800000],[118281130590720000],[285706465254000],[-155900298600],[4259571]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 17*x = (-5000)*b+(7320) := by dsimp [x]; grind only
  have hom (z : K) : 1419857*Box.poly tab z 0 = Box.poly scaled (17*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((-5000)*b+(7320)) 0 = 277315820312500000000000*
      ((0)*(den b)^3-1*hNum b 0) := by
    dsimp only [scaled,Box.poly,Box.row,den,hNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band2sign1 (b : K) (bl : (7303/5000) ≤ b) (bu : b ≤ (183/125)) :
    1000*hNum b 1 < (108)*(den b)^3 := by
  let x := ((5000)*b+(-7303))/17
  let tab : List (List Int) := [[28289953277535186],[-25583013995061105],[1532638781976060],[-9636464173410],[127787130],[38336139]]
  let scaled : List (List Int) := [[40167688190781276588402],[-2136718911881498550705],[7529854335848382780],[-2784938146115490],[2172381210],[38336139]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 17*x = (5000)*b+(-7303) := by dsimp [x]; grind only
  have hom (z : K) : 1419857*Box.poly tab z 0 = Box.poly scaled (17*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((5000)*b+(-7303)) 0 = 69328955078125000000*
      ((108)*(den b)^3-1000*hNum b 1) := by
    dsimp only [scaled,Box.poly,Box.row,den,hNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band2sign2 (b : K) (bl : (7303/5000) ≤ b) (bu : b ≤ (183/125)) :
    4*hNum b 2 < (-44)*(den b)^3 := by
  let x := ((5000)*b+(-7303))/17
  let tab : List (List Int) := [[862562741531720067],[-720541048921069185],[12415895851875570],[-74396221632270],[172974914235],[-115008417]]
  let scaled : List (List Int) := [[1224715746503003459170419],[-60180308946936619400385],[60999296320264675410],[-21500508051726030],[2940573541995],[-115008417]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 17*x = (5000)*b+(-7303) := by dsimp [x]; grind only
  have hom (z : K) : 1419857*Box.poly tab z 0 = Box.poly scaled (17*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((5000)*b+(-7303)) 0 = 8666119384765625000000*
      ((-44)*(den b)^3-4*hNum b 2) := by
    dsimp only [scaled,Box.poly,Box.row,den,hNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band2sign3 (b : K) (bl : (7303/5000) ≤ b) (bu : b ≤ (183/125)) :
    1*hNum b 3 < (-220)*(den b)^3 := by
  let x := ((5000)*b+(-7303))/17
  let tab : List (List Int) := [[2832936881657044509],[-665771755445355870],[12832785093777390],[-91048468082040],[262794232845],[-230016834]]
  let scaled : List (List Int) := [[4022365261978926245415213],[-55605922786551567618270],[63047473165728317070],[-26313007275709560],[4467501958365],[-230016834]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 17*x = (5000)*b+(-7303) := by dsimp [x]; grind only
  have hom (z : K) : 1419857*Box.poly tab z 0 = Box.poly scaled (17*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((5000)*b+(-7303)) 0 = 17332238769531250000000*
      ((-220)*(den b)^3-1*hNum b 3) := by
    dsimp only [scaled,Box.poly,Box.row,den,hNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band2sign4 (b : K) (bl : (7303/5000) ≤ b) (bu : b ≤ (183/125)) :
    1*cNum b 0 < (0)*(den b)^4 := by
  let x := ((5000)*b+(-7303))/17
  let tab : List (List Int) := [[10584000838820151384614],[-9938971652085970545303],[-325803274015169666676],[-2169740292821788565],[-40402899153334410],[-639633107895969],[-2811737137672],[-1231016019]]
  let scaled : List (List Int) := [[4343024859232347804821621377222],[-239902614041269107969218788407],[-462594059233356757417585332],[-181218878996768602737365],[-198499443540331956330],[-184853968181935041],[-47799531340424],[-1231016019]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 17*x = (5000)*b+(-7303) := by dsimp [x]; grind only
  have hom (z : K) : 410338673*Box.poly tab z 0 = Box.poly scaled (17*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((5000)*b+(-7303)) 0 = 250450850219726562500000000000000*
      ((0)*(den b)^4-1*cNum b 0) := by
    dsimp only [scaled,Box.poly,Box.row,den,cNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band2sign5 (b : K) (bl : (7303/5000) ≤ b) (bu : b ≤ (183/125)) :
    1*cNum b 1 < (0)*(den b)^4 := by
  let x := ((5000)*b+(-7303))/17
  let tab : List (List Int) := [[1595858625365445765284499],[978036361448872896974427],[-9568427792833265926641],[759284089911924619335],[7651977722743065],[-43648172252669679],[58888837427973],[195731547021]]
  let scaled : List (List Int) := [[654842510628061155380310787129827],[23607420158981109522950122947963],[-13585799180648862458802710337],[63416166473533856131478535],[37594166551836678345],[-12614321781021537231],[1001110236275541],[195731547021]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 17*x = (5000)*b+(-7303) := by dsimp [x]; grind only
  have hom (z : K) : 410338673*Box.poly tab z 0 = Box.poly scaled (17*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((5000)*b+(-7303)) 0 = 500901700439453125000000000000000*
      ((0)*(den b)^4-1*cNum b 1) := by
    dsimp only [scaled,Box.poly,Box.row,den,cNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band2sign6 (b : K) (bl : (7303/5000) ≤ b) (bu : b ≤ (183/125)) :
    1000*cNum b 2 < (-3152)*(den b)^4 := by
  let x := ((5000)*b+(-7303))/17
  let tab : List (List Int) := [[977889311495597047390571259],[17476272256734653132808135108],[-1685391909984536762760023808],[22881175416045848531651076],[-85572465034373537815170],[-149473609594831893204],[1407453772011584472],[-1858770175857012],[-565036352721]]
  let scaled : List (List Int) := [[6821518641139777942072407093209988219],[7171190366815212879631782923821431684],[-40681263519293545044156705107242752],[32487997082700610358604501816132],[-7147097852135912251860813570],[-734363843939409091311252],[406754140111347912408],[-31599092989569204],[-565036352721]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 17*x = (5000)*b+(-7303) := by dsimp [x]; grind only
  have hom (z : K) : 6975757441*Box.poly tab z 0 = Box.poly scaled (17*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((5000)*b+(-7303)) 0 = 5322080567169189453125000000000000*
      ((-3152)*(den b)^4-1000*cNum b 2) := by
    dsimp only [scaled,Box.poly,Box.row,den,cNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band2sign7 (b : K) (bl : (7303/5000) ≤ b) (bu : b ≤ (183/125)) :
    1*cNum b 3 < (256)*(den b)^4 := by
  let x := ((5000)*b+(-7303))/17
  let tab : List (List Int) := [[16283814062041063621294543071],[379305704509987389801733669977],[-10592961245731654896134124027],[118473778004490506415246669],[-666518830630003229637105],[1891405452078538101099],[-2038029515703362457],[-1332189532553553],[3390218116326]]
  let scaled : List (List Int) := [[113591937111143385203799814880223241311],[155643799449958340777977127237782120521],[-255688332983173775539625251956270363],[168215823016121876967232889706333],[-55668319253048499742520646705],[9292474986061857690699387],[-588990530038271750073],[-22647222053410401],[3390218116326]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 17*x = (5000)*b+(-7303) := by dsimp [x]; grind only
  have hom (z : K) : 6975757441*Box.poly tab z 0 = Box.poly scaled (17*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((5000)*b+(-7303)) 0 = 1330520141792297363281250000000000000*
      ((256)*(den b)^4-1*cNum b 3) := by
    dsimp only [scaled,Box.poly,Box.row,den,cNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

private theorem band2sign8 (b : K) (bl : (7303/5000) ≤ b) (bu : b ≤ (183/125)) :
    1*cNum b 4 < (5136)*(den b)^4 := by
  let x := ((5000)*b+(-7303))/17
  let tab : List (List Int) := [[59301755924035618915386148206],[358719208667316633103325624097],[-10876727054991354938557307397],[135393918567549663998962809],[-895468902419749059220905],[3410228354878978660539],[-7608882645852929127],[9507866707236267],[-5085327174489]]
  let scaled : List (List Int) := [[413674665151457299398045272736333300846],[147196364064156805698446508478859803281],[-262537749784020624232917767749297893],[192240003035565363276575337098313],[-74790458198999861175189206505],[16754451907520422159228107],[-2198967084651496517703],[161633734023016539],[-5085327174489]]
  have pos := Box.positive tab x 0 (by dsimp [x]; grind) (by dsimp [x]; grind)
    (by grind) (by grind) (by decide)
  have mulX : 17*x = (5000)*b+(-7303) := by dsimp [x]; grind only
  have hom (z : K) : 6975757441*Box.poly tab z 0 = Box.poly scaled (17*z) 0 := by
    dsimp only [tab,scaled,Box.poly,Box.row]; grind only
  have id : Box.poly scaled ((5000)*b+(-7303)) 0 = 332630035448074340820312500000000000*
      ((5136)*(den b)^4-1*cNum b 4) := by
    dsimp only [scaled,Box.poly,Box.row,den,cNum]; grind only
  have link := hom x; rw [mulX,id] at link; grind only

theorem coefficientBand2 (b : K) (bl : (7303/5000) ≤ b) (bu : b ≤ (183/125)) :
    (1*hNum b 0 < (0)*(den b)^3) ∧
    (1000*hNum b 1 < (108)*(den b)^3) ∧
    (4*hNum b 2 < (-44)*(den b)^3) ∧
    (1*hNum b 3 < (-220)*(den b)^3) ∧
    (1*cNum b 0 < (0)*(den b)^4) ∧
    (1*cNum b 1 < (0)*(den b)^4) ∧
    (1000*cNum b 2 < (-3152)*(den b)^4) ∧
    (1*cNum b 3 < (256)*(den b)^4) ∧
    (1*cNum b 4 < (5136)*(den b)^4) :=
  ⟨band2sign0 b bl bu, band2sign1 b bl bu, band2sign2 b bl bu, band2sign3 b bl bu, band2sign4 b bl bu, band2sign5 b bl bu, band2sign6 b bl bu, band2sign7 b bl bu, band2sign8 b bl bu⟩

end Erdos1033.QHalf
