module
public import R533.ActualCertifiedCells

@[expose] public section
namespace R533.Actual
def freq0135:Fin 4→ℕ:=![0,1,3,5]

theorem freq0135_injective:Function.Injective freq0135:=by decide

def v0135_0_atoms:List RationalAtom:=[⟨25881904,96592581,0,(-5091356),5091357⟩,
  ⟨(-96592581),25881904,0,(-7171188),7171189⟩,
  ⟨99448921,10483883,13561450,8013535,15752133⟩,
  ⟨32001040,94741401,6094316,(-13947472),15220798⟩,
  ⟨(-95095972),30931469,586161,(-1153863),1294212⟩,
  ⟨8961914,(-99597609),46649091,25231209,53035381⟩,
  ⟨99170078,12856722,33968354,8446765,35002813⟩,
  ⟨(-97983339),19981612,(-859374),(-14327630),14353380⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_0:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1:ℚ):ℝ)) ((73460643/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_0_atoms freq0135 freq0135_injective (-1:ℚ) (0:ℚ) (-1:ℚ) (73460643/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_1_atoms:List RationalAtom:=[⟨99999998,0,16554742,9557885,19115770⟩,
  ⟨99999998,0,15584405,26992982,31168811⟩,
  ⟨96592581,25881904,12500551,0,12500552⟩,
  ⟨25881904,96592581,0,(-18398725),18398726⟩,
  ⟨25881904,96592581,12500551,(-21651590),25001103⟩,
  ⟨0,(-99999998),1183541,683318,1366636⟩,
  ⟨0,(-99999998),1625894,2816131,3251788⟩,
  ⟨25881904,(-96592581),40050315,0,40050316⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_1:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((75426861/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_1_atoms freq0135 freq0135_injective (-1:ℚ) (0:ℚ) (-3/4:ℚ) (75426861/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_2_atoms:List RationalAtom:=[⟨99999998,0,4187337,2417560,4835121⟩,
  ⟨25881904,96592581,17611224,(-30503534),35222448⟩,
  ⟨(-96592581),25881904,5215919,(-9034238),10431840⟩,
  ⟨0,(-99999998),7793458,13498666,15586917⟩,
  ⟨25881904,(-96592581),11483220,0,11483221⟩,
  ⟨98469554,17428326,28917268,14850635,32507688⟩,
  ⟨9742743,99524261,(-53184),(-4468868),4469185⟩,
  ⟨18872527,(-98202990),24844757,13239779,28152331⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_2:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((142688777/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_2_atoms freq0135 freq0135_injective (-1:ℚ) (0:ℚ) (-1/2:ℚ) (142688777/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_3_atoms:List RationalAtom:=[⟨99999998,0,5043120,2911647,5823294⟩,
  ⟨99999998,0,5444648,9430407,10889297⟩,
  ⟨96592581,25881904,8984552,5187234,10374468⟩,
  ⟨49999999,86602539,1735381,(-1001923),2003846⟩,
  ⟨25881904,96592581,18622498,(-32255113),37244997⟩,
  ⟨25881904,96592581,12283229,(-7091726),14183452⟩,
  ⟨25881904,(-96592581),8362082,0,8362083⟩,
  ⟨25881904,(-96592581),39524489,22819474,45638949⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_3:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((67260203/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_3_atoms freq0135 freq0135_injective (-1:ℚ) (0:ℚ) (-1/4:ℚ) (67260203/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_4_atoms:List RationalAtom:=[⟨99999998,0,9682600,0,9682601⟩,
  ⟨49999999,86602539,6380045,(-3683521),7367042⟩,
  ⟨25881904,96592581,6380045,(-11050562),12760090⟩,
  ⟨25881904,96592581,32398610,(-18705346),37410693⟩,
  ⟨25881904,(-96592581),32398610,18705346,37410693⟩,
  ⟨25881904,(-96592581),6380045,11050562,12760090⟩,
  ⟨49999999,(-86602539),6380045,3683521,7367042⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_4:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((0:ℚ):ℝ)) ((124758269/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_4_atoms freq0135 freq0135_injective (-1:ℚ) (0:ℚ) (0:ℚ) (124758269/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_5_atoms:List RationalAtom:=[⟨99999998,0,4187337,(-2417560),4835121⟩,
  ⟨25881904,96592581,11483220,0,11483221⟩,
  ⟨0,99999998,7793458,(-13498666),15586917⟩,
  ⟨(-96592581),(-25881904),5215919,9034238,10431840⟩,
  ⟨25881904,(-96592581),17611224,30503534,35222448⟩,
  ⟨18872527,98202990,24844757,(-13239779),28152331⟩,
  ⟨9742743,(-99524261),(-53184),4468868,4469185⟩,
  ⟨98469554,(-17428326),28917268,(-14850635),32507688⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_5:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((142688777/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_5_atoms freq0135 freq0135_injective (-1:ℚ) (0:ℚ) (1/2:ℚ) (142688777/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_6_atoms:List RationalAtom:=[⟨99999998,0,15584405,(-26992982),31168811⟩,
  ⟨99999998,0,16554742,(-9557885),19115770⟩,
  ⟨25881904,96592581,40050315,0,40050316⟩,
  ⟨0,99999998,1625894,(-2816131),3251788⟩,
  ⟨0,99999998,1183541,(-683318),1366636⟩,
  ⟨25881904,(-96592581),12500551,21651590,25001103⟩,
  ⟨25881904,(-96592581),0,18398725,18398726⟩,
  ⟨96592581,(-25881904),12500551,0,12500552⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_6:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((75426861/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_6_atoms freq0135 freq0135_injective (-1:ℚ) (0:ℚ) (3/4:ℚ) (75426861/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_7_atoms:List RationalAtom:=[⟨(-96592581),(-25881904),0,7171188,7171189⟩,
  ⟨25881904,(-96592581),0,5091356,5091357⟩,
  ⟨8961914,99597609,46649091,(-25231209),53035381⟩,
  ⟨(-95095972),(-30931469),586161,1153863,1294212⟩,
  ⟨32001040,(-94741401),6094316,13947472,15220798⟩,
  ⟨99448921,(-10483883),13561450,(-8013535),15752133⟩,
  ⟨(-97983339),(-19981612),(-859374),14327630,14353380⟩,
  ⟨99170078,(-12856722),33968354,(-8446765),35002813⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_7:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1:ℚ):ℝ)) ((73460643/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_7_atoms freq0135 freq0135_injective (-1:ℚ) (0:ℚ) (1:ℚ) (73460643/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_8_atoms:List RationalAtom:=[⟨99999998,0,31056221,17930318,35860636⟩,
  ⟨99999998,0,12487975,21629808,24975951⟩,
  ⟨49999999,86602539,2353028,(-1358521),2717043⟩,
  ⟨25881904,96592581,0,(-4431286),4431287⟩,
  ⟨25881904,96592581,16173078,(-28012593),32346157⟩,
  ⟨(-86602539),49999999,3247327,(-1874845),3749691⟩,
  ⟨(-96592581),25881904,10351929,(-17930067),20703859⟩,
  ⟨0,(-99999998),24330441,14047187,28094374⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_8:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-1:ℚ):ℝ)) ((152879021/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_8_atoms freq0135 freq0135_injective (-1:ℚ) (1/4:ℚ) (-1:ℚ) (152879021/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_9_atoms:List RationalAtom:=[⟨99999998,0,11687329,6747683,13495366⟩,
  ⟨99999998,0,22922134,39702301,45844269⟩,
  ⟨49999999,86602539,7307731,(-4219120),8438241⟩,
  ⟨25881904,96592581,21509823,(-37256106),43019646⟩,
  ⟨(-86602539),49999999,5077584,(-2931545),5863090⟩,
  ⟨(-96592581),25881904,3748617,(-6492794),7497234⟩,
  ⟨0,(-99999998),7706901,4449582,8899164⟩,
  ⟨25881904,(-96592581),20039881,0,20039882⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_9:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((153096911/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_9_atoms freq0135 freq0135_injective (-1:ℚ) (1/4:ℚ) (-3/4:ℚ) (153096911/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_10_atoms:List RationalAtom:=[⟨99999998,0,24418566,42294198,48837133⟩,
  ⟨49999999,86602539,9649401,(-5571085),11142169⟩,
  ⟨25881904,96592581,21492932,(-37226850),42985864⟩,
  ⟨25881904,96592581,9485293,(-5476337),10952674⟩,
  ⟨(-86602539),49999999,8726702,0,8726703⟩,
  ⟨0,(-99999998),527400,913484,1054801⟩,
  ⟨25881904,(-96592581),16924115,0,16924116⟩,
  ⟨25881904,(-96592581),8775590,5066590,10133179⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_10:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((150756657/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_10_atoms freq0135 freq0135_injective (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (150756657/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_11_atoms:List RationalAtom:=[⟨99999998,0,8292946,14363804,16585893⟩,
  ⟨96592581,25881904,9099931,5253847,10507695⟩,
  ⟨25881904,96592581,11021995,(-19090656),22043991⟩,
  ⟨25881904,96592581,37911092,(-21887979),43775959⟩,
  ⟨(-86602539),49999999,1021008,0,1021009⟩,
  ⟨(-96592581),25881904,10455090,(-6036249),12072499⟩,
  ⟨0,(-99999998),12627730,21871870,25255461⟩,
  ⟨25881904,(-96592581),9570209,5525363,11050726⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_11:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((35578313/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_11_atoms freq0135 freq0135_injective (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (35578313/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_12_atoms:List RationalAtom:=[⟨99999998,0,1146414,661883,1323766⟩,
  ⟨99999998,0,2491347,4315139,4982694⟩,
  ⟨96592581,25881904,7372286,4256391,8512783⟩,
  ⟨49999999,86602539,9938548,0,9938549⟩,
  ⟨25881904,96592581,55523202,(-32056335),64112671⟩,
  ⟨0,(-99999998),0,4094337,4094338⟩,
  ⟨25881904,(-96592581),19072874,11011729,22023458⟩,
  ⟨25881904,(-96592581),4455329,7716857,8910659⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_12:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((123898937/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_12_atoms freq0135 freq0135_injective (-1:ℚ) (1/4:ℚ) (0:ℚ) (123898937/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_13_atoms:List RationalAtom:=[⟨99999998,0,3566323,(-6177052),7132646⟩,
  ⟨25881904,96592581,48075018,0,48075019⟩,
  ⟨25881904,96592581,10166938,(-5869884),11739769⟩,
  ⟨0,99999998,6395727,(-11077724),12791454⟩,
  ⟨0,(-99999998),(-5126632),8879588,10253265⟩,
  ⟨25881904,(-96592581),8917900,15446256,17835801⟩,
  ⟨96592581,(-25881904),25924215,0,25924216⟩,
  ⟨96592581,(-25881904),2080511,(-1201183),2402367⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_13:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((136154559/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_13_atoms freq0135 freq0135_injective (-1:ℚ) (1/4:ℚ) (1/2:ℚ) (136154559/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_14_atoms:List RationalAtom:=[⟨99999998,0,4571250,(-7917638),9142501⟩,
  ⟨99999998,0,15136378,(-8738992),17477984⟩,
  ⟨25881904,96592581,53665323,0,53665324⟩,
  ⟨0,99999998,1965146,(-3403733),3930293⟩,
  ⟨0,99999998,6476948,(-3739468),7478936⟩,
  ⟨0,(-99999998),(-6771755),11729024,13543511⟩,
  ⟨25881904,(-96592581),0,12070806,12070807⟩,
  ⟨96592581,(-25881904),24956710,0,24956711⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_14:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((28453217/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_14_atoms freq0135 freq0135_injective (-1:ℚ) (1/4:ℚ) (3/4:ℚ) (28453217/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_15_atoms:List RationalAtom:=[⟨99999998,0,16710723,(-9647940),19295881⟩,
  ⟨25881904,96592581,44828774,0,44828775⟩,
  ⟨25881904,96592581,4843067,2796146,5592293⟩,
  ⟨0,99999998,19844512,(-11457234),22914469⟩,
  ⟨(-99999998),0,(-13979930),8071317,16142634⟩,
  ⟨25881904,(-96592581),0,9157518,9157519⟩,
  ⟨96592581,(-25881904),25881905,0,25881906⟩,
  ⟨96592581,(-25881904),1870951,1080194,2160389⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_15:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((1:ℚ):ℝ)) ((72986943/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_15_atoms freq0135 freq0135_injective (-1:ℚ) (1/4:ℚ) (1:ℚ) (72986943/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_16_atoms:List RationalAtom:=[⟨99999998,0,7522167,13028776,15044335⟩,
  ⟨99800608,6311752,12575086,9395115,15697165⟩,
  ⟨37143707,92845811,21626967,(-27059883),34640482⟩,
  ⟨(-91625175),40060292,1189396,(-1098119),1618805⟩,
  ⟨40000711,91651201,4989992,(-2739138),5692355⟩,
  ⟨(-88519464),46522081,33973977,(-20313164),39583529⟩,
  ⟨(-38849),(-99999990),7555943,12352033,14479814⟩,
  ⟨99712417,(-7578488),10566471,16434379,19538146⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_16:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1:ℚ):ℝ)) ((146294657/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_16_atoms freq0135 freq0135_injective (-1:ℚ) (1/2:ℚ) (-1:ℚ) (146294657/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_17_atoms:List RationalAtom:=[⟨99999998,0,1283290,740908,1481816⟩,
  ⟨99999998,0,22281403,38592523,44562807⟩,
  ⟨49999999,86602539,13230320,(-7638529),15277058⟩,
  ⟨25881904,96592581,16984787,(-29418514),33969574⟩,
  ⟨25881904,96592581,4607224,(-2659982),5319965⟩,
  ⟨(-86602539),49999999,15879995,0,15879996⟩,
  ⟨(-86602539),49999999,19133634,(-11046809),22093618⟩,
  ⟨0,(-99999998),6599346,11430403,13198693⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_17:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((151783547/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_17_atoms freq0135 freq0135_injective (-1:ℚ) (1/2:ℚ) (-3/4:ℚ) (151783547/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_18_atoms:List RationalAtom:=[⟨99999998,0,18459578,31972927,36919157⟩,
  ⟨99999998,0,0,4593733,4593734⟩,
  ⟨49999999,86602539,16356187,0,16356188⟩,
  ⟨25881904,96592581,22139819,(-38347291),44279638⟩,
  ⟨25881904,96592581,8794228,(-5077350),10154700⟩,
  ⟨(-86602539),49999999,26234047,0,26234048⟩,
  ⟨(-96592581),25881904,3042512,(-1756595),3513191⟩,
  ⟨0,(-99999998),4973628,8614577,9947257⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_18:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((75998969/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_18_atoms freq0135 freq0135_injective (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (75998969/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_19_atoms:List RationalAtom:=[⟨99999998,0,6014336,10417135,12028672⟩,
  ⟨99999998,0,0,15118919,15118920⟩,
  ⟨49999999,86602539,12262264,0,12262265⟩,
  ⟨25881904,96592581,6034604,(-10452240),12069208⟩,
  ⟨25881904,96592581,45037984,(-26002692),52005385⟩,
  ⟨(-86602539),49999999,10381806,0,10381807⟩,
  ⟨(-96592581),25881904,10473743,(-6047018),12094037⟩,
  ⟨0,(-99999998),9795265,16965896,19590530⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_19:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((29110169/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_19_atoms freq0135 freq0135_injective (-1:ℚ) (1/2:ℚ) (-1/4:ℚ) (29110169/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_20_atoms:List RationalAtom:=[⟨99999998,0,2182969,3781013,4365938⟩,
  ⟨99999998,0,0,12714555,12714556⟩,
  ⟨49999999,86602539,16293902,0,16293903⟩,
  ⟨25881904,96592581,14608713,0,14608714⟩,
  ⟨25881904,96592581,51688945,(-29842627),59685253⟩,
  ⟨(-86602539),49999999,6748668,3896345,7792691⟩,
  ⟨0,(-99999998),0,4556629,4556630⟩,
  ⟨25881904,(-96592581),8476803,4894085,9788170⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_20:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((0:ℚ):ℝ)) ((129805871/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_20_atoms freq0135 freq0135_injective (-1:ℚ) (1/2:ℚ) (0:ℚ) (129805871/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_21_atoms:List RationalAtom:=[⟨99999998,0,358984,(-621778),717968⟩,
  ⟨25881904,96592581,73694109,0,73694110⟩,
  ⟨25881904,96592581,10166938,(-5869884),11739769⟩,
  ⟨0,99999998,769648,(-1333069),1539296⟩,
  ⟨(-25881904),(-96592581),(-2192951),0,2192952⟩,
  ⟨0,(-99999998),(-5211114),9025915,10422229⟩,
  ⟨96592581,(-25881904),20333876,0,20333877⟩,
  ⟨96592581,(-25881904),2080511,(-1201183),2402367⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_21:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((61521293/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_21_atoms freq0135 freq0135_injective (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (61521293/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_22_atoms:List RationalAtom:=[⟨25881904,96592581,68880133,0,68880134⟩,
  ⟨25881904,96592581,8379949,4838166,9676332⟩,
  ⟨0,99999998,8660254,(-5000000),10000000⟩,
  ⟨(-96592581),25881904,(-4435754),(-2560984),5121968⟩,
  ⟨(-99999998),0,(-5717968),3301270,6602541⟩,
  ⟨(-25881904),(-96592581),(-4029840),0,4029841⟩,
  ⟨(-25881904),(-96592581),(-1001908),(-578452),1156904⟩,
  ⟨96592581,(-25881904),29265134,0,29265135⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_22:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((1077863/800000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_22_atoms freq0135 freq0135_injective (-1:ℚ) (1/2:ℚ) (3/4:ℚ) (1077863/800000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_23_atoms:List RationalAtom:=[⟨99999998,0,5945868,(-3432849),6865698⟩,
  ⟨25881904,96592581,44896884,0,44896885⟩,
  ⟨25881904,96592581,28918790,16696271,33392543⟩,
  ⟨0,99999998,8660254,(-5000000),10000000⟩,
  ⟨(-86602539),49999999,(-131579),(-227901),263158⟩,
  ⟨(-96592581),25881904,(-16415245),(-9477346),18954693⟩,
  ⟨96592581,(-25881904),25627714,0,25627715⟩,
  ⟨96592581,(-25881904),2497313,1441824,2883649⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_23:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1:ℚ):ℝ)) ((3572109/2500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_23_atoms freq0135 freq0135_injective (-1:ℚ) (1/2:ℚ) (1:ℚ) (3572109/2500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_24_atoms:List RationalAtom:=[⟨99999998,0,17317532,29994845,34635064⟩,
  ⟨49999999,86602539,13270128,0,13270129⟩,
  ⟨49999999,86602539,11602540,(-6698730),13397460⟩,
  ⟨25881904,96592581,3531889,(-6117411),7063778⟩,
  ⟨(-86602539),49999999,43301270,(-25000000),50000000⟩,
  ⟨(-96592581),25881904,4314938,(-7473692),8629877⟩,
  ⟨0,(-99999998),7746134,13416698,15492269⟩,
  ⟨96592581,(-25881904),(-1084431),1878290,2168863⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_24:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((-1:ℚ):ℝ)) ((144657459/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_24_atoms freq0135 freq0135_injective (-1:ℚ) (3/4:ℚ) (-1:ℚ) (144657459/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_25_atoms:List RationalAtom:=[⟨99999998,0,10566243,18301270,21132487⟩,
  ⟨49999999,86602539,30772705,0,30772706⟩,
  ⟨49999999,86602539,8138439,(-4698730),9397460⟩,
  ⟨(-86602539),49999999,6635064,0,6635065⟩,
  ⟨(-86602539),49999999,19052559,(-11000000),22000001⟩,
  ⟨(-96592581),25881904,15810300,(-27384242),31620600⟩,
  ⟨0,(-99999998),11666206,20206462,23332413⟩,
  ⟨96592581,(-25881904),(-2641516),4575240,5283033⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_25:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((30034757/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_25_atoms freq0135 freq0135_injective (-1:ℚ) (3/4:ℚ) (-3/4:ℚ) (30034757/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_26_atoms:List RationalAtom:=[⟨99999998,0,3555136,6157677,7110273⟩,
  ⟨99999998,0,0,5358984,5358985⟩,
  ⟨49999999,86602539,48833395,0,48833396⟩,
  ⟨(-86602539),49999999,16966679,0,16966680⟩,
  ⟨(-96592581),25881904,21899507,(-37931058),43799014⟩,
  ⟨0,(-99999998),8903811,15421852,17807622⟩,
  ⟨0,(-99999998),0,10717968,10717969⟩,
  ⟨96592581,(-25881904),(-158528),274578,317056⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_26:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((30182203/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_26_atoms freq0135 freq0135_injective (-1:ℚ) (3/4:ℚ) (-1/2:ℚ) (30182203/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_27_atoms:List RationalAtom:=[⟨99999998,0,0,16420233,16420234⟩,
  ⟨49999999,86602539,23885059,0,23885060⟩,
  ⟨25881904,96592581,673870,(-1167177),1347740⟩,
  ⟨25881904,96592581,41359040,(-23878653),47757306⟩,
  ⟨(-86602539),49999999,30774062,0,30774063⟩,
  ⟨(-96592581),25881904,8321247,(-4804274),9608549⟩,
  ⟨(-25881904),(-96592581),(-5013278),8683251,10026555⟩,
  ⟨0,(-99999998),0,4746620,4746621⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_27:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((28913229/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_27_atoms freq0135 freq0135_injective (-1:ℚ) (3/4:ℚ) (-1/4:ℚ) (28913229/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_28_atoms:List RationalAtom:=[⟨99999998,0,0,13153780,13153781⟩,
  ⟨49999999,86602539,26264973,15164089,30328179⟩,
  ⟨25881904,96592581,58035216,(-33506647),67013295⟩,
  ⟨(-86602539),49999999,12343520,7126534,14253069⟩,
  ⟨(-96592581),25881904,4821139,(-2783486),5566972⟩,
  ⟨96592581,(-25881904),(-1464847),845730,1691460⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_28:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((132006773/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_28_atoms freq0135 freq0135_injective (-1:ℚ) (3/4:ℚ) (0:ℚ) (132006773/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_29_atoms:List RationalAtom:=[⟨99999998,0,10566243,18301270,21132487⟩,
  ⟨49999999,86602539,19059892,0,19059893⟩,
  ⟨49999999,86602539,11602540,(-6698730),13397460⟩,
  ⟨(-86602539),49999999,13397460,0,13397461⟩,
  ⟨(-86602539),49999999,43301270,(-25000000),50000000⟩,
  ⟨(-96592581),25881904,2051910,(-3554012),4103820⟩,
  ⟨0,(-99999998),4903811,8493649,9807622⟩,
  ⟨96592581,(-25881904),(-4883126),8457822,9766252⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_29:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1:ℚ):ℝ)) ((28133003/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_29_atoms freq0135 freq0135_injective (-1:ℚ) (1:ℚ) (-1:ℚ) (28133003/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_30_atoms:List RationalAtom:=[⟨99999998,0,5256842,9105118,10513685⟩,
  ⟨49999999,86602539,33678694,0,33678695⟩,
  ⟨49999999,86602539,8138439,(-4698730),9397460⟩,
  ⟨(-86602539),49999999,25027369,0,25027370⟩,
  ⟨(-86602539),49999999,19052559,(-11000000),22000001⟩,
  ⟨(-96592581),25881904,9487615,(-16433031),18975230⟩,
  ⟨0,(-99999998),6326460,10957751,12652921⟩,
  ⟨96592581,(-25881904),(-6967978),12068892,13935957⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_30:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((146181337/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_30_atoms freq0135 freq0135_injective (-1:ℚ) (1:ℚ) (-3/4:ℚ) (146181337/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_31_atoms:List RationalAtom:=[⟨99999998,0,0,5358984,5358985⟩,
  ⟨49999999,86602539,48230855,0,48230856⟩,
  ⟨25881904,96592581,4297054,(-7442715),8594108⟩,
  ⟨(-86602539),49999999,41435935,0,41435936⟩,
  ⟨(-96592581),25881904,10637663,(-18424972),21275326⟩,
  ⟨0,(-99999998),525589,910347,1051179⟩,
  ⟨0,(-99999998),0,10717968,10717969⟩,
  ⟨96592581,(-25881904),(-5127095),8880389,10254190⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_31:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((18364821/12500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_31_atoms freq0135 freq0135_injective (-1:ℚ) (1:ℚ) (-1/2:ℚ) (18364821/12500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_32_atoms:List RationalAtom:=[⟨99999998,0,0,5358488,5358489⟩,
  ⟨49999999,86602539,34871784,0,34871785⟩,
  ⟨49999999,86602539,5351942,3089945,6179891⟩,
  ⟨25881904,96592581,35806528,(-20672909),41345818⟩,
  ⟨(-86602539),49999999,33717946,0,33717947⟩,
  ⟨(-86602539),49999999,5153138,2975165,5950331⟩,
  ⟨0,(-99999998),0,646019,646020⟩,
  ⟨96592581,(-25881904),(-14901337),8603291,17206582⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_32:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((72638441/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_32_atoms freq0135 freq0135_injective (-1:ℚ) (1:ℚ) (-1/4:ℚ) (72638441/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_33_atoms:List RationalAtom:=[⟨49999999,86602539,43301270,25000000,50000000⟩,
  ⟨25881904,96592581,38822857,(-22414387),44828774⟩,
  ⟨(-86602539),49999999,9150635,5283122,10566244⟩,
  ⟨(-96592581),25881904,16795765,(-9697039),19394079⟩,
  ⟨86602539,(-49999999),(-2451905),(-1415608),2831217⟩,
  ⟨96592581,(-25881904),(-5618622),3243913,6487826⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_33:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((0:ℚ):ℝ)) ((134108159/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_33_atoms freq0135 freq0135_injective (-1:ℚ) (1:ℚ) (0:ℚ) (134108159/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_34_atoms:List RationalAtom:=[⟨49999999,86602539,18347367,10592857,21185715⟩,
  ⟨49999999,86602539,1119734,1939436,2239468⟩,
  ⟨25881904,96592581,59490253,0,59490254⟩,
  ⟨25881904,96592581,8047693,4646338,9292676⟩,
  ⟨(-70710677),70710677,2487190,(-4307939),4974380⟩,
  ⟨(-70710677),70710677,984871,(-568615),1137231⟩,
  ⟨(-70710677),(-70710677),7707678,(-13350090),15415357⟩,
  ⟨96592581,(-25881904),1815214,1048014,2096029⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_34:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((115831131/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_34_atoms freq0135 freq0135_injective (-1:ℚ) (1:ℚ) (1/2:ℚ) (115831131/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_35_atoms:List RationalAtom:=[⟨49999999,86602539,920606,1594537,1841213⟩,
  ⟨25881904,96592581,25010370,0,25010371⟩,
  ⟨25881904,96592581,38822857,22414387,44828774⟩,
  ⟨(-70710677),70710677,6252593,(-10829808),12505186⟩,
  ⟨(-86602539),49999999,(-1092809),(-1892800),2185618⟩,
  ⟨(-70710677),(-70710677),10829808,(-18757778),21659617⟩,
  ⟨(-49999999),(-86602539),(-3157812),(-5469490),6315624⟩,
  ⟨96592581,(-25881904),22414387,12940952,25881905⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_35:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1:ℚ):ℝ)) ((70114161/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_35_atoms freq0135 freq0135_injective (-1:ℚ) (1:ℚ) (1:ℚ) (70114161/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_36_atoms:List RationalAtom:=[⟨(-96592581),(-25881904),0,7171188,7171189⟩,
  ⟨25881904,(-96592581),0,5091356,5091357⟩,
  ⟨8961914,99597609,46649091,(-25231209),53035381⟩,
  ⟨(-95095972),(-30931469),586161,1153863,1294212⟩,
  ⟨32001040,(-94741401),6094316,13947472,15220798⟩,
  ⟨99448921,(-10483883),13561450,(-8013535),15752133⟩,
  ⟨(-97983339),(-19981612),(-859374),14327630,14353380⟩,
  ⟨99170078,(-12856722),33968354,(-8446765),35002813⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_36:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1:ℚ):ℝ)) ((73460643/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_36_atoms freq0135 freq0135_injective (1:ℚ) (0:ℚ) (-1:ℚ) (73460643/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_37_atoms:List RationalAtom:=[⟨99999998,0,47155561,(-27225276),54450552⟩,
  ⟨25881904,96592581,18818127,0,18818128⟩,
  ⟨25881904,96592581,3013146,1739641,3479282⟩,
  ⟨0,99999998,16729435,(-9658744),19317488⟩,
  ⟨(-99999998),0,(-487537),281480,562960⟩,
  ⟨(-96592581),(-25881904),0,13031627,13031628⟩,
  ⟨25881904,(-96592581),0,21831272,21831273⟩,
  ⟨96592581,(-25881904),14771268,0,14771269⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_37:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((731313/500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_37_atoms freq0135 freq0135_injective (1:ℚ) (0:ℚ) (-3/4:ℚ) (731313/500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_38_atoms:List RationalAtom:=[⟨99999998,0,11470971,0,11470972⟩,
  ⟨99999998,0,60700457,(-35045425),70090851⟩,
  ⟨25881904,96592581,17838128,10298848,20597697⟩,
  ⟨0,99999998,4821415,(-2783645),5567291⟩,
  ⟨(-96592581),(-25881904),(-329831),571284,659662⟩,
  ⟨25881904,(-96592581),0,17581959,17581960⟩,
  ⟨25881904,(-96592581),(-2685636),4651658,5371272⟩,
  ⟨96592581,(-25881904),8184496,4725321,9450642⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_38:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((14079037/10000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_38_atoms freq0135 freq0135_injective (1:ℚ) (0:ℚ) (-1/2:ℚ) (14079037/10000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_39_atoms:List RationalAtom:=[⟨99999998,0,100000000,0,100000001⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_39:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((0:ℚ):ℝ)) ((100000019/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_39_atoms freq0135 freq0135_injective (1:ℚ) (0:ℚ) (0:ℚ) (100000019/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_40_atoms:List RationalAtom:=[⟨99999998,0,11470971,0,11470972⟩,
  ⟨99999998,0,60700457,35045425,70090851⟩,
  ⟨96592581,25881904,8184496,(-4725321),9450642⟩,
  ⟨25881904,96592581,(-2685636),(-4651658),5371272⟩,
  ⟨25881904,96592581,0,(-17581959),17581960⟩,
  ⟨(-96592581),25881904,(-329831),(-571284),659662⟩,
  ⟨0,(-99999998),4821415,2783645,5567291⟩,
  ⟨25881904,(-96592581),17838128,(-10298848),20597697⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_40:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((14079037/10000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_40_atoms freq0135 freq0135_injective (1:ℚ) (0:ℚ) (1/2:ℚ) (14079037/10000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_41_atoms:List RationalAtom:=[⟨99999998,0,44380437,25623057,51246115⟩,
  ⟨96592581,25881904,14771268,0,14771269⟩,
  ⟨96592581,25881904,1331976,(-769017),1538034⟩,
  ⟨25881904,96592581,0,(-20293239),20293240⟩,
  ⟨(-96592581),25881904,0,(-15695579),15695580⟩,
  ⟨0,(-99999998),19992097,11542442,23084885⟩,
  ⟨25881904,(-96592581),18818127,0,18818128⟩,
  ⟨25881904,(-96592581),706096,(-407665),815330⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_41:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((146262603/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_41_atoms freq0135 freq0135_injective (1:ℚ) (0:ℚ) (3/4:ℚ) (146262603/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_42_atoms:List RationalAtom:=[⟨25881904,96592581,0,(-5091356),5091357⟩,
  ⟨(-96592581),25881904,0,(-7171188),7171189⟩,
  ⟨99448921,10483883,13561450,8013535,15752133⟩,
  ⟨32001040,94741401,6094316,(-13947472),15220798⟩,
  ⟨(-95095972),30931469,586161,(-1153863),1294212⟩,
  ⟨8961914,(-99597609),46649091,25231209,53035381⟩,
  ⟨99170078,12856722,33968354,8446765,35002813⟩,
  ⟨(-97983339),19981612,(-859374),(-14327630),14353380⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_42:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((1:ℚ):ℝ)) ((73460643/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_42_atoms freq0135 freq0135_injective (1:ℚ) (0:ℚ) (1:ℚ) (73460643/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_43_atoms:List RationalAtom:=[⟨99999998,0,16710723,(-9647940),19295881⟩,
  ⟨25881904,96592581,44828774,0,44828775⟩,
  ⟨25881904,96592581,4843067,2796146,5592293⟩,
  ⟨0,99999998,19844512,(-11457234),22914469⟩,
  ⟨(-99999998),0,(-13979930),8071317,16142634⟩,
  ⟨25881904,(-96592581),0,9157518,9157519⟩,
  ⟨96592581,(-25881904),25881905,0,25881906⟩,
  ⟨96592581,(-25881904),1870951,1080194,2160389⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_43:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-1:ℚ):ℝ)) ((72986943/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_43_atoms freq0135 freq0135_injective (1:ℚ) (1/4:ℚ) (-1:ℚ) (72986943/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_44_atoms:List RationalAtom:=[⟨99999998,0,18594639,(-10735620),21471240⟩,
  ⟨25881904,96592581,18818127,0,18818128⟩,
  ⟨25881904,96592581,13781615,7956819,15913639⟩,
  ⟨0,99999998,30968867,(-17879884),35759768⟩,
  ⟨(-99999998),0,(-15076777),8704581,17409163⟩,
  ⟨25881904,(-96592581),0,1479664,1479665⟩,
  ⟨96592581,(-25881904),14771268,0,14771269⟩,
  ⟨96592581,(-25881904),18142261,10474439,20948879⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_44:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((14657177/10000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_44_atoms freq0135 freq0135_injective (1:ℚ) (1/4:ℚ) (-3/4:ℚ) (14657177/10000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_45_atoms:List RationalAtom:=[⟨99999998,0,10717968,0,10717969⟩,
  ⟨99999998,0,23018469,(-13289719),26579439⟩,
  ⟨25881904,96592581,20389315,11771777,23543554⟩,
  ⟨0,99999998,5358984,0,5358985⟩,
  ⟨0,99999998,24452482,(-14117647),28235295⟩,
  ⟨(-96592581),25881904,(-7578139),(-4375240),8750481⟩,
  ⟨(-99999998),0,(-5509427),3180869,6361739⟩,
  ⟨96592581,(-25881904),29150348,16829961,33659923⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_45:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((35801851/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_45_atoms freq0135 freq0135_injective (1:ℚ) (1/4:ℚ) (-1/2:ℚ) (35801851/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_46_atoms:List RationalAtom:=[⟨99999998,0,6452867,0,6452868⟩,
  ⟨99999998,0,60849620,35131545,70263090⟩,
  ⟨49999999,86602539,3239783,(-5611469),6479567⟩,
  ⟨25881904,96592581,0,(-15260490),15260491⟩,
  ⟨25881904,96592581,2055593,(-3560392),4111187⟩,
  ⟨(-86602539),49999999,3718616,(-6440831),7437232⟩,
  ⟨(-86602539),49999999,15529610,(-8966025),17932050⟩,
  ⟨0,(-99999998),8153910,4707662,9415325⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_46:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((137351833/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_46_atoms freq0135 freq0135_injective (1:ℚ) (1/4:ℚ) (1/2:ℚ) (137351833/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_47_atoms:List RationalAtom:=[⟨99999998,0,50309128,29045988,58091977⟩,
  ⟨99999998,0,5496342,9519944,10992685⟩,
  ⟨49999999,86602539,4627778,(-2671849),5343698⟩,
  ⟨25881904,96592581,0,(-17867132),17867133⟩,
  ⟨25881904,96592581,5878229,(-10181391),11756458⟩,
  ⟨(-86602539),49999999,12055478,(-6960233),13920467⟩,
  ⟨(-96592581),25881904,5791619,(-10031379),11583239⟩,
  ⟨0,(-99999998),15841426,9146052,18292104⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_47:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((73923891/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_47_atoms freq0135 freq0135_injective (1:ℚ) (1/4:ℚ) (3/4:ℚ) (73923891/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_48_atoms:List RationalAtom:=[⟨99999998,0,31056221,17930318,35860636⟩,
  ⟨99999998,0,12487975,21629808,24975951⟩,
  ⟨49999999,86602539,2353028,(-1358521),2717043⟩,
  ⟨25881904,96592581,0,(-4431286),4431287⟩,
  ⟨25881904,96592581,16173078,(-28012593),32346157⟩,
  ⟨(-86602539),49999999,3247327,(-1874845),3749691⟩,
  ⟨(-96592581),25881904,10351929,(-17930067),20703859⟩,
  ⟨0,(-99999998),24330441,14047187,28094374⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_48:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((1:ℚ):ℝ)) ((152879021/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_48_atoms freq0135 freq0135_injective (1:ℚ) (1/4:ℚ) (1:ℚ) (152879021/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_49_atoms:List RationalAtom:=[⟨99999998,0,5945868,(-3432849),6865698⟩,
  ⟨25881904,96592581,44896884,0,44896885⟩,
  ⟨25881904,96592581,28918790,16696271,33392543⟩,
  ⟨0,99999998,8660254,(-5000000),10000000⟩,
  ⟨(-86602539),49999999,(-131579),(-227901),263158⟩,
  ⟨(-96592581),25881904,(-16415245),(-9477346),18954693⟩,
  ⟨96592581,(-25881904),25627714,0,25627715⟩,
  ⟨96592581,(-25881904),2497313,1441824,2883649⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_49:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1:ℚ):ℝ)) ((3572109/2500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_49_atoms freq0135 freq0135_injective (1:ℚ) (1/2:ℚ) (-1:ℚ) (3572109/2500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_50_atoms:List RationalAtom:=[⟨99999998,0,17352813,(-10018651),20037303⟩,
  ⟨25881904,96592581,15598940,0,15598941⟩,
  ⟨25881904,96592581,34864177,20128842,40257684⟩,
  ⟨0,99999998,14664045,(-8466290),16932581⟩,
  ⟨(-86602539),49999999,(-6717381),(-11634846),13434763⟩,
  ⟨(-96592581),25881904,(-670206),(-386944),773888⟩,
  ⟨(-49999999),(-86602539),(-3466290),(-6003791),6932581⟩,
  ⟨96592581,(-25881904),28373902,16381680,32763360⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_50:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((73365561/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_50_atoms freq0135 freq0135_injective (1:ℚ) (1/2:ℚ) (-3/4:ℚ) (73365561/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_51_atoms:List RationalAtom:=[⟨25881904,96592581,27619482,15946115,31892231⟩,
  ⟨(-49999999),(-86602539),0,(-6020966),6020967⟩,
  ⟨8651326,99625068,25080714,(-1234096),25111058⟩,
  ⟨(-36823544),(-92973255),(-1295291),(-2173307),2530029⟩,
  ⟨(-89670519),44262824,(-5008387),(-15933575),16702179⟩,
  ⟨98838862,(-15194700),5196946,417141,5213661⟩,
  ⟨(-91119805),41196854,(-1728433),(-4087142),4437591⟩,
  ⟨98616431,(-16577065),50134969,13085830,51814613⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_51:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((143722353/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_51_atoms freq0135 freq0135_injective (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (143722353/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_52_atoms:List RationalAtom:=[⟨99999998,0,43793190,0,43793191⟩,
  ⟨25881904,96592581,26773777,15457848,30915696⟩,
  ⟨25881904,96592581,4499271,7792967,8998543⟩,
  ⟨0,99999998,8009860,0,8009861⟩,
  ⟨(-86602539),49999999,0,(-28483770),28483771⟩,
  ⟨(-86602539),49999999,2650877,(-4591453),5301754⟩,
  ⟨96592581,(-25881904),12901349,7448597,14897195⟩,
  ⟨96592581,(-25881904),1371675,2375811,2743351⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_52:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((28628677/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_52_atoms freq0135 freq0135_injective (1:ℚ) (1/2:ℚ) (-1/4:ℚ) (28628677/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_53_atoms:List RationalAtom:=[⟨99999998,0,41023251,0,41023252⟩,
  ⟨99999998,0,2618357,1511709,3023419⟩,
  ⟨25881904,96592581,3809377,2199345,4398690⟩,
  ⟨0,99999998,18746321,0,18746322⟩,
  ⟨0,99999998,2047158,1181927,2363855⟩,
  ⟨(-70710677),70710677,2308587,(-1332863),2665727⟩,
  ⟨(-86602539),49999999,15751192,(-27281865),31502385⟩,
  ⟨96592581,(-25881904),13695757,23721747,27391515⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_53:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((0:ℚ):ℝ)) ((65557591/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_53_atoms freq0135 freq0135_injective (1:ℚ) (1/2:ℚ) (0:ℚ) (65557591/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_54_atoms:List RationalAtom:=[⟨99999998,0,47835353,27617754,55235508⟩,
  ⟨49999999,86602539,18080239,(-10438631),20877262⟩,
  ⟨(-86602539),49999999,4641016,(-8038476),9282033⟩,
  ⟨(-86602539),49999999,23553321,(-13598516),27197033⟩,
  ⟨(-96592581),25881904,0,(-6302553),6302554⟩,
  ⟨0,(-99999998),4503064,2599845,5199691⟩,
  ⟨96592581,(-25881904),1387007,2402367,2774015⟩,
  ⟨96592581,(-25881904),0,5758209,5758210⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_54:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((16578291/12500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_54_atoms freq0135 freq0135_injective (1:ℚ) (1/2:ℚ) (1/2:ℚ) (16578291/12500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_55_atoms:List RationalAtom:=[⟨99999998,0,28977646,16730252,33460504⟩,
  ⟨99999998,0,9569219,16574374,19138439⟩,
  ⟨49999999,86602539,21242899,(-12264593),24529187⟩,
  ⟨25881904,96592581,0,(-4320784),4320785⟩,
  ⟨(-86602539),49999999,32985675,(-19044288),38088577⟩,
  ⟨(-96592581),25881904,0,(-10133249),10133250⟩,
  ⟨0,(-99999998),47646,27508,55017⟩,
  ⟨0,(-99999998),7176915,12430781,14353830⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_55:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((28815923/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_55_atoms freq0135 freq0135_injective (1:ℚ) (1/2:ℚ) (3/4:ℚ) (28815923/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_56_atoms:List RationalAtom:=[⟨99999998,0,7522167,13028776,15044335⟩,
  ⟨99800608,6311752,12575086,9395115,15697165⟩,
  ⟨37143707,92845811,21626967,(-27059883),34640482⟩,
  ⟨(-91625175),40060292,1189396,(-1098119),1618805⟩,
  ⟨40000711,91651201,4989992,(-2739138),5692355⟩,
  ⟨(-88519464),46522081,33973977,(-20313164),39583529⟩,
  ⟨(-38849),(-99999990),7555943,12352033,14479814⟩,
  ⟨99712417,(-7578488),10566471,16434379,19538146⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_56:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1:ℚ):ℝ)) ((146294657/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_56_atoms freq0135 freq0135_injective (1:ℚ) (1/2:ℚ) (1:ℚ) (146294657/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_57_atoms:List RationalAtom:=[⟨25881904,96592581,34202156,0,34202157⟩,
  ⟨25881904,96592581,38071008,21980307,43960614⟩,
  ⟨(-86602539),49999999,0,(-13637697),13637698⟩,
  ⟨(-70710677),(-70710677),152396,(-263958),304793⟩,
  ⟨(-49999999),(-86602539),(-5364107),(-9290907),10728215⟩,
  ⟨(-49999999),(-86602539),0,(-4552995),4552996⟩,
  ⟨96592581,(-25881904),22952842,0,22952843⟩,
  ⟨96592581,(-25881904),9985705,5765250,11530500⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_57:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-1:ℚ):ℝ)) ((70934917/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_57_atoms freq0135 freq0135_injective (1:ℚ) (3/4:ℚ) (-1:ℚ) (70934917/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_58_atoms:List RationalAtom:=[⟨99999998,0,3224725,(-1861796),3723592⟩,
  ⟨25881904,96592581,19129104,0,19129105⟩,
  ⟨25881904,96592581,46512172,26853815,53707631⟩,
  ⟨(-86602539),49999999,(-600762),(-1040550),1201524⟩,
  ⟨(-86602539),49999999,0,(-21322614),21322615⟩,
  ⟨(-49999999),(-86602539),0,(-13092795),13092796⟩,
  ⟨96592581,(-25881904),13610686,0,13610687⟩,
  ⟨96592581,(-25881904),18124075,10463940,20927880⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_58:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((73357923/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_58_atoms freq0135 freq0135_injective (1:ℚ) (3/4:ℚ) (-3/4:ℚ) (73357923/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_59_atoms:List RationalAtom:=[⟨99999998,0,11189814,0,11189815⟩,
  ⟨99999998,0,939878,(-542639),1085278⟩,
  ⟨25881904,96592581,51032339,29463534,58927069⟩,
  ⟨0,99999998,4887137,0,4887138⟩,
  ⟨(-70710677),70710677,333646,(-577892),667293⟩,
  ⟨(-86602539),49999999,0,(-35242086),35242087⟩,
  ⟨(-70710677),(-70710677),9833812,(-5677554),11355109⟩,
  ⟨96592581,(-25881904),21783373,12576637,25153273⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_59:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((37126771/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_59_atoms freq0135 freq0135_injective (1:ℚ) (3/4:ℚ) (-1/2:ℚ) (37126771/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_60_atoms:List RationalAtom:=[⟨99999998,0,19599063,0,19599064⟩,
  ⟨25881904,96592581,23734904,13703353,27406707⟩,
  ⟨25881904,96592581,10099296,17492494,20198593⟩,
  ⟨0,99999998,4849945,0,4849946⟩,
  ⟨(-86602539),49999999,0,(-14926079),14926080⟩,
  ⟨(-86602539),49999999,15111592,(-26174045),30223184⟩,
  ⟨(-49999999),(-86602539),2362623,(-4092182),4725246⟩,
  ⟨96592581,(-25881904),24242578,13996459,27992918⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_60:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((74960879/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_60_atoms freq0135 freq0135_injective (1:ℚ) (3/4:ℚ) (-1/4:ℚ) (74960879/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_61_atoms:List RationalAtom:=[⟨99999998,0,27514757,0,27514758⟩,
  ⟨99999998,0,10898460,6292229,12584458⟩,
  ⟨25881904,96592581,12657369,7307736,14615472⟩,
  ⟨25881904,96592581,7203693,12477162,14407386⟩,
  ⟨0,99999998,4603588,2657883,5315766⟩,
  ⟨(-70710677),70710677,10779831,(-6223738),12447477⟩,
  ⟨(-86602539),49999999,19669595,(-34068738),39339191⟩,
  ⟨96592581,(-25881904),6672707,11557467,13345414⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_61:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((69784971/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_61_atoms freq0135 freq0135_injective (1:ℚ) (3/4:ℚ) (0:ℚ) (69784971/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_62_atoms:List RationalAtom:=[⟨99999998,0,24801586,14319202,28638405⟩,
  ⟨99999998,0,5331489,9234410,10662979⟩,
  ⟨70710677,70710677,3888409,0,3888410⟩,
  ⟨49999999,86602539,6212506,0,6212507⟩,
  ⟨49999999,86602539,6438251,(-3717126),7434252⟩,
  ⟨(-86602539),49999999,4396787,(-7615458),8793574⟩,
  ⟨(-86602539),49999999,41990090,(-24242990),48485980⟩,
  ⟨96592581,(-25881904),6940882,12021961,13881765⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_62:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((31999473/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_62_atoms freq0135 freq0135_injective (1:ℚ) (3/4:ℚ) (1/2:ℚ) (31999473/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_63_atoms:List RationalAtom:=[⟨99999998,0,13607066,7856043,15712087⟩,
  ⟨99999998,0,11267901,19516576,22535802⟩,
  ⟨49999999,86602539,4509613,0,4509614⟩,
  ⟨49999999,86602539,16915535,(-9766188),19532378⟩,
  ⟨25881904,96592581,2207248,(-3823066),4414497⟩,
  ⟨(-86602539),49999999,48400480,(-27944030),55888061⟩,
  ⟨0,(-99999998),3092157,5355773,6184314⟩,
  ⟨96592581,(-25881904),0,8804892,8804893⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_63:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((137581669/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_63_atoms freq0135 freq0135_injective (1:ℚ) (3/4:ℚ) (3/4:ℚ) (137581669/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_64_atoms:List RationalAtom:=[⟨99999998,0,17317532,29994845,34635064⟩,
  ⟨49999999,86602539,13270128,0,13270129⟩,
  ⟨49999999,86602539,11602540,(-6698730),13397460⟩,
  ⟨25881904,96592581,3531889,(-6117411),7063778⟩,
  ⟨(-86602539),49999999,43301270,(-25000000),50000000⟩,
  ⟨(-96592581),25881904,4314938,(-7473692),8629877⟩,
  ⟨0,(-99999998),7746134,13416698,15492269⟩,
  ⟨96592581,(-25881904),(-1084431),1878290,2168863⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_64:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((1:ℚ):ℝ)) ((144657459/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_64_atoms freq0135 freq0135_injective (1:ℚ) (3/4:ℚ) (1:ℚ) (144657459/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_65_atoms:List RationalAtom:=[⟨49999999,86602539,920606,1594537,1841213⟩,
  ⟨25881904,96592581,25010370,0,25010371⟩,
  ⟨25881904,96592581,38822857,22414387,44828774⟩,
  ⟨(-70710677),70710677,6252593,(-10829808),12505186⟩,
  ⟨(-86602539),49999999,(-1092809),(-1892800),2185618⟩,
  ⟨(-70710677),(-70710677),10829808,(-18757778),21659617⟩,
  ⟨(-49999999),(-86602539),(-3157812),(-5469490),6315624⟩,
  ⟨96592581,(-25881904),22414387,12940952,25881905⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_65:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1:ℚ):ℝ)) ((70114161/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_65_atoms freq0135 freq0135_injective (1:ℚ) (1:ℚ) (-1:ℚ) (70114161/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_66_atoms:List RationalAtom:=[⟨99999998,0,278921,(-161035),322071⟩,
  ⟨25881904,96592581,6058339,0,6058340⟩,
  ⟨25881904,96592581,54168104,31273969,62547939⟩,
  ⟨(-70710677),70710677,3206200,(-5553301),6412400⟩,
  ⟨(-86602539),49999999,0,(-20158820),20158821⟩,
  ⟨(-70710677),(-70710677),9217967,(-15965988),18435935⟩,
  ⟨(-70710677),(-70710677),4385526,(-2531985),5063970⟩,
  ⟨96592581,(-25881904),22684944,13097158,26194317⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_66:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((145193813/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_66_atoms freq0135 freq0135_injective (1:ℚ) (1:ℚ) (-3/4:ℚ) (145193813/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_67_atoms:List RationalAtom:=[⟨25881904,96592581,32977251,19039424,38078850⟩,
  ⟨96592581,(-25881904),17822573,10289867,20579735⟩,
  ⟨19656987,98048980,9808686,7230844,12185870⟩,
  ⟨(-80883350),58803770,231572,(-410623),471421⟩,
  ⟨97821262,(-20760548),12833627,8356394,15314415⟩,
  ⟨36387449,93144797,3452162,5528660,6517938⟩,
  ⟨(-81624720),57770275,12607795,(-29868916),32420806⟩,
  ⟨(-60350176),(-79736164),10266335,(-20165651),22628547⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_67:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((29639521/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_67_atoms freq0135 freq0135_injective (1:ℚ) (1:ℚ) (-1/2:ℚ) (29639521/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_68_atoms:List RationalAtom:=[⟨25881904,96592581,21007301,12128571,24257142⟩,
  ⟨25881904,96592581,12618623,21856096,25237246⟩,
  ⟨(-70710677),70710677,1535878,(-886740),1773480⟩,
  ⟨(-86602539),49999999,0,(-867685),867686⟩,
  ⟨(-86602539),49999999,23037798,(-39902637),46075597⟩,
  ⟨(-70710677),(-70710677),397725,(-229626),459253⟩,
  ⟨(-49999999),(-86602539),6928993,(-12001368),13857987⟩,
  ⟨96592581,(-25881904),34473682,19903390,39806780⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_68:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((152335191/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_68_atoms freq0135 freq0135_injective (1:ℚ) (1:ℚ) (-1/4:ℚ) (152335191/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_69_atoms:List RationalAtom:=[⟨25881904,96592581,4777870,8275514,9555741⟩,
  ⟨(-70710677),70710677,6986221,(-4033497),8066994⟩,
  ⟨(-86602539),49999999,16323740,(-28273547),32647480⟩,
  ⟨96592581,(-25881904),8190166,14185784,16380333⟩,
  ⟨15468168,98796434,17741953,11412903,21095764⟩,
  ⟨(-80376129),59495189,14925633,(-9196025),17531156⟩,
  ⟨(-65065308),(-75937509),9880166,(-4620510),10907190⟩,
  ⟨99534644,(-9636087),21174251,12249378,24462138⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_69:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((0:ℚ):ℝ)) ((28129363/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_69_atoms freq0135 freq0135_injective (1:ℚ) (1:ℚ) (0:ℚ) (28129363/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_70_atoms:List RationalAtom:=[⟨99999998,0,14210803,8204611,16409222⟩,
  ⟨99999998,0,8849737,15328194,17699474⟩,
  ⟨49999999,86602539,10206519,0,10206520⟩,
  ⟨49999999,86602539,1067544,616347,1232694⟩,
  ⟨(-70710677),70710677,6302977,0,6302978⟩,
  ⟨(-70710677),70710677,6590993,(-3805312),7610624⟩,
  ⟨(-86602539),49999999,48387711,(-27936658),55873316⟩,
  ⟨96592581,(-25881904),4383716,7592818,8767432⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_70:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((62051141/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_70_atoms freq0135 freq0135_injective (1:ℚ) (1:ℚ) (1/2:ℚ) (62051141/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_71_atoms:List RationalAtom:=[⟨99999998,0,14281480,24736249,28562961⟩,
  ⟨49999999,86602539,16879122,0,16879123⟩,
  ⟨49999999,86602539,4465443,(-2578125),5156250⟩,
  ⟨(-70710677),70710677,56675,32721,65443⟩,
  ⟨(-86602539),49999999,57460226,(-33174677),66349354⟩,
  ⟨0,(-99999998),6347201,3664558,7329117⟩,
  ⟨96592581,(-25881904),509853,883092,1019707⟩,
  ⟨96592581,(-25881904),0,6436181,6436182⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_71:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((32949539/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_71_atoms freq0135 freq0135_injective (1:ℚ) (1:ℚ) (3/4:ℚ) (32949539/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0135_72_atoms:List RationalAtom:=[⟨99999998,0,10566243,18301270,21132487⟩,
  ⟨49999999,86602539,19059892,0,19059893⟩,
  ⟨49999999,86602539,11602540,(-6698730),13397460⟩,
  ⟨(-86602539),49999999,13397460,0,13397461⟩,
  ⟨(-86602539),49999999,43301270,(-25000000),50000000⟩,
  ⟨(-96592581),25881904,2051910,(-3554012),4103820⟩,
  ⟨0,(-99999998),4903811,8493649,9807622⟩,
  ⟨96592581,(-25881904),(-4883126),8457822,9766252⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0135_72:dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1:ℚ):ℝ)) ((28133003/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0135_72_atoms freq0135 freq0135_injective (1:ℚ) (1:ℚ) (1:ℚ) (28133003/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

end R533.Actual
