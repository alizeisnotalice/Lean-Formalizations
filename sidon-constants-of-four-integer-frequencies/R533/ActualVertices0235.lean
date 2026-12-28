module
public import R533.ActualCertifiedCells

@[expose] public section
namespace R533.Actual
def freq0235:Fin 4→ℕ:=![0,2,3,5]

theorem freq0235_injective:Function.Injective freq0235:=by decide

def v0235_0_atoms:List RationalAtom:=[⟨99999998,0,7937443,0,7937444⟩,
  ⟨49999999,86602539,1090052,(-1888026),2180105⟩,
  ⟨25881904,96592581,0,(-24468929),24468930⟩,
  ⟨(-70710677),70710677,4449904,2569153,5138307⟩,
  ⟨(-70710677),70710677,3678924,6372084,7357849⟩,
  ⟨99763400,6874853,30996672,4273395,31289864⟩,
  ⟨39163142,92012216,6704754,(-10853794),12757687⟩,
  ⟨(-80681631),59080233,45142250,23996117,51123736⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_0:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1:ℚ):ℝ)) ((35563487/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_0_atoms freq0235 freq0235_injective (-1:ℚ) (0:ℚ) (-1:ℚ) (35563487/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_1_atoms:List RationalAtom:=[⟨99999998,0,27795432,0,27795433⟩,
  ⟨99999998,0,2079741,1200739,2401479⟩,
  ⟨49999999,86602539,8765196,(-5060588),10121177⟩,
  ⟨25881904,96592581,0,(-25414552),25414553⟩,
  ⟨25881904,96592581,5083246,(-8804441),10166493⟩,
  ⟨(-70710677),70710677,13800699,23903512,27601399⟩,
  ⟨(-86602539),49999999,17923293,0,17923294⟩,
  ⟨(-86602539),49999999,24552392,14175330,28350661⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_1:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((149774511/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_1_atoms freq0235 freq0235_injective (-1:ℚ) (0:ℚ) (-3/4:ℚ) (149774511/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_2_atoms:List RationalAtom:=[⟨25881904,96592581,86374,(-149605),172749⟩,
  ⟨(-86602539),49999999,5745279,3317039,6634078⟩,
  ⟨36813533,92977220,14116285,(-23585607),27487277⟩,
  ⟨(-80598177),59194033,25505830,13570076,28891077⟩,
  ⟨99716009,7531078,6337552,598929,6365790⟩,
  ⟨19050101,98168698,756118,(-9732183),9761512⟩,
  ⟨(-79369790),60831209,33139586,31933858,46021772⟩,
  ⟨(-79782933),(-60288334),14312976,(-15952507),21432307⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_2:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((36691647/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_2_atoms freq0235 freq0235_injective (-1:ℚ) (0:ℚ) (-1/2:ℚ) (36691647/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_3_atoms:List RationalAtom:=[⟨25881904,96592581,14408763,(-24956710),28817527⟩,
  ⟨25881904,96592581,1175540,(-678699),1357398⟩,
  ⟨(-70710677),70710677,13592877,23543553,27185754⟩,
  ⟨(-70710677),70710677,0,53928,53929⟩,
  ⟨(-86602539),49999999,44079348,25449224,50898448⟩,
  ⟨(-86602539),(-49999999),22691539,(-13100966),26201933⟩,
  ⟨(-70710677),(-70710677),0,(-12649715),12649716⟩,
  ⟨25881904,(-96592581),4051933,2339384,4678769⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_3:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((30368699/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_3_atoms freq0235 freq0235_injective (-1:ℚ) (0:ℚ) (-1/4:ℚ) (30368699/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_4_atoms:List RationalAtom:=[⟨25881904,96592581,12781541,(-7379426),14758853⟩,
  ⟨(-70710677),70710677,0,20160967,20160968⟩,
  ⟨(-86602539),49999999,37218459,21488087,42976175⟩,
  ⟨(-86602539),(-49999999),37218459,(-21488087),42976175⟩,
  ⟨(-70710677),(-70710677),0,(-20160967),20160968⟩,
  ⟨25881904,(-96592581),12781541,7379426,14758853⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_4:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((0:ℚ):ℝ)) ((155792009/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_4_atoms freq0235 freq0235_injective (-1:ℚ) (0:ℚ) (0:ℚ) (155792009/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_5_atoms:List RationalAtom:=[⟨25881904,96592581,4051933,(-2339384),4678769⟩,
  ⟨(-70710677),70710677,0,12649715,12649716⟩,
  ⟨(-86602539),49999999,22691539,13100966,26201933⟩,
  ⟨(-86602539),(-49999999),44079348,(-25449224),50898448⟩,
  ⟨(-70710677),(-70710677),0,(-53928),53929⟩,
  ⟨(-70710677),(-70710677),13592877,(-23543553),27185754⟩,
  ⟨25881904,(-96592581),1175540,678699,1357398⟩,
  ⟨25881904,(-96592581),14408763,24956710,28817527⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_5:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((30368699/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_5_atoms freq0235 freq0235_injective (-1:ℚ) (0:ℚ) (1/4:ℚ) (30368699/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_6_atoms:List RationalAtom:=[⟨(-86602539),(-49999999),5745279,(-3317039),6634078⟩,
  ⟨25881904,(-96592581),86374,149605,172749⟩,
  ⟨(-80598177),(-59194033),25505830,(-13570076),28891077⟩,
  ⟨36813533,(-92977220),14116285,23585607,27487277⟩,
  ⟨(-79782933),60288334,14312976,15952507,21432307⟩,
  ⟨(-79369790),(-60831209),33139586,(-31933858),46021772⟩,
  ⟨19050101,(-98168698),756118,9732183,9761512⟩,
  ⟨99716009,(-7531078),6337552,(-598929),6365790⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_6:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((36691647/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_6_atoms freq0235 freq0235_injective (-1:ℚ) (0:ℚ) (1/2:ℚ) (36691647/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_7_atoms:List RationalAtom:=[⟨99999998,0,27795432,0,27795433⟩,
  ⟨99999998,0,2079741,(-1200739),2401479⟩,
  ⟨(-86602539),(-49999999),17923293,0,17923294⟩,
  ⟨(-86602539),(-49999999),24552392,(-14175330),28350661⟩,
  ⟨(-70710677),(-70710677),13800699,(-23903512),27601399⟩,
  ⟨25881904,(-96592581),5083246,8804441,10166493⟩,
  ⟨25881904,(-96592581),0,25414552,25414553⟩,
  ⟨49999999,(-86602539),8765196,5060588,10121177⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_7:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((149774511/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_7_atoms freq0235 freq0235_injective (-1:ℚ) (0:ℚ) (3/4:ℚ) (149774511/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_8_atoms:List RationalAtom:=[⟨99999998,0,23467234,0,23467235⟩,
  ⟨99999998,0,15480543,(-8937696),17875392⟩,
  ⟨(-86602539),(-49999999),32047976,0,32047977⟩,
  ⟨(-86602539),(-49999999),6610709,(-3816695),7633390⟩,
  ⟨(-70710677),(-70710677),12968815,(-22462646),25937630⟩,
  ⟨25881904,(-96592581),0,26860450,26860451⟩,
  ⟨49999999,(-86602539),6900068,3983756,7967513⟩,
  ⟨49999999,(-86602539),2524655,4372831,5049311⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_8:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1:ℚ):ℝ)) ((146838917/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_8_atoms freq0235 freq0235_injective (-1:ℚ) (0:ℚ) (1:ℚ) (146838917/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_9_atoms:List RationalAtom:=[⟨99999998,0,43442443,25081506,50163013⟩,
  ⟨99999998,0,1344700,2329088,2689400⟩,
  ⟨96592581,25881904,3059904,0,3059905⟩,
  ⟨49999999,86602539,12129403,(-7002914),14005829⟩,
  ⟨25881904,96592581,0,(-25336456),25336457⟩,
  ⟨25881904,96592581,6300427,(-10912660),12600855⟩,
  ⟨(-70710677),70710677,9146057,15841436,18292115⟩,
  ⟨(-86602539),49999999,24577065,0,24577066⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_9:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-1:ℚ):ℝ)) ((150724663/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_9_atoms freq0235 freq0235_injective (-1:ℚ) (1/4:ℚ) (-1:ℚ) (150724663/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_10_atoms:List RationalAtom:=[⟨99999998,0,1023737,0,1023738⟩,
  ⟨99999998,0,36560009,21107931,42215863⟩,
  ⟨49999999,86602539,10495396,(-6059520),12119040⟩,
  ⟨25881904,96592581,0,(-19952810),19952811⟩,
  ⟨25881904,96592581,13088769,(-22670412),26177538⟩,
  ⟨(-70710677),70710677,9783154,16944919,19566308⟩,
  ⟨(-86602539),49999999,10637424,0,10637425⟩,
  ⟨(-86602539),49999999,18411512,10629891,21259783⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_10:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((152952529/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_10_atoms freq0235 freq0235_injective (-1:ℚ) (1/4:ℚ) (-3/4:ℚ) (152952529/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_11_atoms:List RationalAtom:=[⟨99999998,0,23683744,13673816,27347632⟩,
  ⟨49999999,86602539,6564083,(-3789775),7579551⟩,
  ⟨25881904,96592581,0,(-8556149),8556150⟩,
  ⟨25881904,96592581,20936502,(-36263086),41873005⟩,
  ⟨(-70710677),70710677,9807389,16986897,19614779⟩,
  ⟨(-70710677),70710677,0,4278297,4278298⟩,
  ⟨(-86602539),49999999,31342707,18095721,36191441⟩,
  ⟨(-86602539),(-49999999),7665575,(-4425722),8851444⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_11:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((154292321/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_11_atoms freq0235 freq0235_injective (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (154292321/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_12_atoms:List RationalAtom:=[⟨99999998,0,4609682,2661401,5322803⟩,
  ⟨49999999,86602539,2484403,(-1434371),2868742⟩,
  ⟨25881904,96592581,23486040,(-40679015),46972081⟩,
  ⟨(-70710677),70710677,3275680,5673645,6551361⟩,
  ⟨(-70710677),70710677,0,19056118,19056119⟩,
  ⟨(-86602539),49999999,38573569,22270461,44540922⟩,
  ⟨(-86602539),(-49999999),14496691,0,14496692⟩,
  ⟨(-86602539),(-49999999),13073934,(-7548240),15096479⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_12:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((7745261/5000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_12_atoms freq0235 freq0235_injective (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (7745261/5000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_13_atoms:List RationalAtom:=[⟨25881904,96592581,5275564,(-9137546),10551129⟩,
  ⟨25881904,96592581,24901015,(-14376608),28753216⟩,
  ⟨(-70710677),70710677,0,28833454,28833455⟩,
  ⟨(-86602539),49999999,25497527,14721004,29442009⟩,
  ⟨(-86602539),49999999,3239907,5611684,6479815⟩,
  ⟨(-86602539),(-49999999),3799779,0,3799780⟩,
  ⟨(-86602539),(-49999999),33714037,(-19464808),38929617⟩,
  ⟨(-70710677),(-70710677),3572170,(-6187180),7144341⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_13:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((153933383/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_13_atoms freq0235 freq0235_injective (-1:ℚ) (1/4:ℚ) (0:ℚ) (153933383/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_14_atoms:List RationalAtom:=[⟨25881904,96592581,20290341,(-11714634),23429268⟩,
  ⟨(-70710677),70710677,0,15689744,15689745⟩,
  ⟨(-86602539),49999999,7821594,4515800,9031600⟩,
  ⟨(-86602539),49999999,10244770,17744462,20489540⟩,
  ⟨(-86602539),(-49999999),17761734,0,17761735⟩,
  ⟨(-86602539),(-49999999),26192855,(-15122452),30244904⟩,
  ⟨(-70710677),(-70710677),12052376,(-20875328),24104753⟩,
  ⟨25881904,(-96592581),5636330,9762409,11272660⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_14:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((76012113/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_14_atoms freq0235 freq0235_injective (-1:ℚ) (1/4:ℚ) (1/4:ℚ) (76012113/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_15_atoms:List RationalAtom:=[⟨25881904,96592581,4375592,(-2526249),5052499⟩,
  ⟨(-70710677),70710677,0,616994,616995⟩,
  ⟨(-86602539),49999999,2433914,1405221,2810442⟩,
  ⟨(-86602539),49999999,12489815,21632994,24979630⟩,
  ⟨(-86602539),(-49999999),45492894,0,45492895⟩,
  ⟨(-86602539),(-49999999),6921496,(-3996128),7992256⟩,
  ⟨(-70710677),(-70710677),19088967,(-33063062),38177936⟩,
  ⟨25881904,(-96592581),9197322,15930229,18394645⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_15:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((143517319/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_15_atoms freq0235 freq0235_injective (-1:ℚ) (1/4:ℚ) (1/2:ℚ) (143517319/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_16_atoms:List RationalAtom:=[⟨99999998,0,1836342,0,1836343⟩,
  ⟨(-86602539),49999999,13981439,8072187,16144375⟩,
  ⟨(-86602539),49999999,1156967,2003926,2313935⟩,
  ⟨(-86602539),(-49999999),59398858,0,59398859⟩,
  ⟨(-70710677),(-70710677),15310999,(-26519427),30621997⟩,
  ⟨(-70710677),(-70710677),6214069,(-3587694),7175389⟩,
  ⟨25881904,(-96592581),0,16391403,16391404⟩,
  ⟨49999999,(-86602539),2101327,3639605,4202654⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_16:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((69042489/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_16_atoms freq0235 freq0235_injective (-1:ℚ) (1/4:ℚ) (3/4:ℚ) (69042489/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_17_atoms:List RationalAtom:=[⟨99999998,0,20705330,0,20705331⟩,
  ⟨(-86602539),49999999,2457338,4256234,4914676⟩,
  ⟨(-86602539),(-49999999),49565004,0,49565005⟩,
  ⟨(-70710677),(-70710677),10793979,(-18695720),21587958⟩,
  ⟨(-70710677),(-70710677),13187905,(-7614041),15228082⟩,
  ⟨25881904,(-96592581),0,16162310,16162311⟩,
  ⟨25881904,(-96592581),(-55426),96001,110853⟩,
  ⟨49999999,(-86602539),3345870,5795216,6691740⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_17:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((1:ℚ):ℝ)) ((134965979/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_17_atoms freq0235 freq0235_injective (-1:ℚ) (1/4:ℚ) (1:ℚ) (134965979/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_18_atoms:List RationalAtom:=[⟨99999998,0,37359378,21569447,43138894⟩,
  ⟨99999998,0,13268395,22981535,26536791⟩,
  ⟨49999999,86602539,9043152,(-5221066),10442133⟩,
  ⟨25881904,96592581,0,(-16806729),16806730⟩,
  ⟨25881904,96592581,12919044,(-22376440),25838088⟩,
  ⟨(-70710677),70710677,3299948,5715678,6599897⟩,
  ⟨(-86602539),49999999,13956066,0,13956067⟩,
  ⟨25881904,(-96592581),10154017,(-5862425),11724850⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_18:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1:ℚ):ℝ)) ((9690217/6250000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_18_atoms freq0235 freq0235_injective (-1:ℚ) (1/2:ℚ) (-1:ℚ) (9690217/6250000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_19_atoms:List RationalAtom:=[⟨99999998,0,20435437,11798405,23596811⟩,
  ⟨99999998,0,15824786,27409333,31649572⟩,
  ⟨49999999,86602539,14284394,(-8247099),16494198⟩,
  ⟨25881904,96592581,0,(-4436534),4436535⟩,
  ⟨25881904,96592581,22259871,(-38555227),44519742⟩,
  ⟨(-70710677),70710677,7116127,12325494,14232255⟩,
  ⟨(-86602539),49999999,19569519,0,19569520⟩,
  ⟨25881904,(-96592581),509866,(-294371),588743⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_19:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((155087399/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_19_atoms freq0235 freq0235_injective (-1:ℚ) (1/2:ℚ) (-3/4:ℚ) (155087399/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_20_atoms:List RationalAtom:=[⟨99999998,0,20356487,11752823,23505647⟩,
  ⟨99999998,0,8520088,14757225,17040176⟩,
  ⟨49999999,86602539,9338552,0,9338553⟩,
  ⟨49999999,86602539,5438707,(-3140039),6280078⟩,
  ⟨25881904,96592581,28633567,(-49594792),57267134⟩,
  ⟨(-70710677),70710677,5074663,8789574,10149326⟩,
  ⟨(-70710677),70710677,0,4365190,4365191⟩,
  ⟨(-86602539),49999999,22637937,13070019,26140039⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_20:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((77043083/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_20_atoms freq0235 freq0235_injective (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (77043083/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_21_atoms:List RationalAtom:=[⟨99999998,0,18152155,10480152,20960304⟩,
  ⟨49999999,86602539,12236802,0,12236803⟩,
  ⟨25881904,96592581,25513383,(-44190475),51026766⟩,
  ⟨25881904,96592581,9265831,(-5349630),10699261⟩,
  ⟨(-70710677),70710677,0,15473452,15473453⟩,
  ⟨(-86602539),49999999,17097184,9871064,19742128⟩,
  ⟨(-86602539),49999999,7918612,13715438,15837224⟩,
  ⟨(-86602539),(-49999999),9816033,0,9816034⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_21:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((31158399/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_21_atoms freq0235 freq0235_injective (-1:ℚ) (1/2:ℚ) (-1/4:ℚ) (31158399/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_22_atoms:List RationalAtom:=[⟨(-86602539),49999999,4301962,7451217,8603925⟩,
  ⟨(-86602539),(-49999999),19631379,0,19631380⟩,
  ⟨20197179,97939132,19421063,(-26664059),32987115⟩,
  ⟨(-82139491),57035985,12555818,19126769,22879726⟩,
  ⟨(-79982617),(-60023167),15166176,(-8394493),17334371⟩,
  ⟨99997815,(-660782),254685,229800,343035⟩,
  ⟨37426308,92732255,22319001,(-12325555),25496218⟩,
  ⟨(-79206999),61043026,6349917,20576320,21533843⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_22:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((0:ℚ):ℝ)) ((29761927/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_22_atoms freq0235 freq0235_injective (-1:ℚ) (1/2:ℚ) (0:ℚ) (29761927/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_23_atoms:List RationalAtom:=[⟨25881904,96592581,37023451,(-21375499),42750999⟩,
  ⟨(-70710677),70710677,0,9642765,9642766⟩,
  ⟨(-70710677),70710677,(-2530400),4382782,5060801⟩,
  ⟨(-86602539),49999999,14043776,24324533,28087552⟩,
  ⟨(-86602539),(-49999999),33840195,0,33840196⟩,
  ⟨(-86602539),(-49999999),9094570,(-5250752),10501505⟩,
  ⟨(-70710677),(-70710677),7648583,(-13247734),15297166⟩,
  ⟨25881904,(-96592581),879827,1523905,1759654⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_23:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((146940657/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_23_atoms freq0235 freq0235_injective (-1:ℚ) (1/2:ℚ) (1/4:ℚ) (146940657/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_24_atoms:List RationalAtom:=[⟨25881904,96592581,18991131,0,18991132⟩,
  ⟨25881904,96592581,8086427,(-4668701),9337402⟩,
  ⟨(-70710677),70710677,(-4753081),8232578,9506163⟩,
  ⟨(-86602539),49999999,11381697,19713678,22763395⟩,
  ⟨(-86602539),(-49999999),50477945,0,50477946⟩,
  ⟨(-86602539),(-49999999),2942286,(-1698730),3397460⟩,
  ⟨(-70710677),(-70710677),12666067,(-21938272),25332135⟩,
  ⟨25881904,(-96592581),207527,359447,415054⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_24:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((140220709/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_24_atoms freq0235 freq0235_injective (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (140220709/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_25_atoms:List RationalAtom:=[⟨25881904,96592581,12540376,0,12540377⟩,
  ⟨(-70710677),70710677,(-3245899),5622062,6491799⟩,
  ⟨(-86602539),49999999,6121450,10602662,12242900⟩,
  ⟨(-86602539),(-49999999),58495837,0,58495838⟩,
  ⟨(-70710677),(-70710677),6310118,(-10929445),12620237⟩,
  ⟨(-70710677),(-70710677),18818127,(-10864650),21729302⟩,
  ⟨25881904,(-96592581),959991,1662754,1919983⟩,
  ⟨25881904,(-96592581),0,3906617,3906618⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_25:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((32486769/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_25_atoms freq0235 freq0235_injective (-1:ℚ) (1/2:ℚ) (3/4:ℚ) (32486769/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_26_atoms:List RationalAtom:=[⟨99999998,0,745235,430261,860523⟩,
  ⟨(-70710677),70710677,0,3229051,3229052⟩,
  ⟨(-86602539),49999999,2400699,4158132,4801398⟩,
  ⟨(-86602539),(-49999999),54310586,0,54310587⟩,
  ⟨(-86602539),(-49999999),5277533,3046985,6093971⟩,
  ⟨(-70710677),(-70710677),35665522,(-20591499),41182998⟩,
  ⟨25881904,(-96592581),1600425,2772018,3200851⟩,
  ⟨25881904,(-96592581),0,6955050,6955051⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_26:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1:ℚ):ℝ)) ((120634453/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_26_atoms freq0235 freq0235_injective (-1:ℚ) (1/2:ℚ) (1:ℚ) (120634453/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_27_atoms:List RationalAtom:=[⟨99999998,0,29001664,16744118,33488237⟩,
  ⟨99999998,0,21156190,36643595,42312380⟩,
  ⟨96592581,25881904,123165,0,123166⟩,
  ⟨49999999,86602539,4073078,(-2351593),4703186⟩,
  ⟨25881904,96592581,0,(-6279188),6279189⟩,
  ⟨25881904,96592581,17931367,(-31058038),35862734⟩,
  ⟨(-86602539),49999999,3987355,0,3987356⟩,
  ⟨25881904,(-96592581),23727182,(-13698895),27397790⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_27:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((-1:ℚ):ℝ)) ((154154063/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_27_atoms freq0235 freq0235_injective (-1:ℚ) (3/4:ℚ) (-1:ℚ) (154154063/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_28_atoms:List RationalAtom:=[⟨99999998,0,14558148,8405151,16810302⟩,
  ⟨99999998,0,23868462,41341388,47736924⟩,
  ⟨49999999,86602539,8972680,(-5180379),10360759⟩,
  ⟨25881904,96592581,24658203,(-42709261),49316407⟩,
  ⟨(-70710677),70710677,1966043,3405286,3932086⟩,
  ⟨(-86602539),49999999,8268862,0,8268863⟩,
  ⟨25881904,(-96592581),8593233,0,8593234⟩,
  ⟨25881904,(-96592581),9114370,(-5262184),10524368⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_28:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((38885741/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_28_atoms freq0235 freq0235_injective (-1:ℚ) (3/4:ℚ) (-3/4:ℚ) (38885741/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_29_atoms:List RationalAtom:=[⟨99999998,0,7769924,4485968,8971936⟩,
  ⟨99999998,0,20685976,35829161,41371952⟩,
  ⟨49999999,86602539,13338374,0,13338375⟩,
  ⟨25881904,96592581,28868763,(-50002164),57737526⟩,
  ⟨25881904,96592581,1897667,(-1095619),2191238⟩,
  ⟨(-70710677),70710677,1259350,2181259,2518701⟩,
  ⟨(-86602539),49999999,14898053,8601395,17202790⟩,
  ⟨25881904,(-96592581),11281893,0,11281894⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_29:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((15461443/10000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_29_atoms freq0235 freq0235_injective (-1:ℚ) (3/4:ℚ) (-1/2:ℚ) (15461443/10000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_30_atoms:List RationalAtom:=[⟨99999998,0,11550003,6668398,13336796⟩,
  ⟨99999998,0,8514733,14747951,17029467⟩,
  ⟨49999999,86602539,18430046,0,18430047⟩,
  ⟨25881904,96592581,18897142,(-32730810),37794284⟩,
  ⟨25881904,96592581,26820703,(-15484940),30969881⟩,
  ⟨(-70710677),70710677,0,11439314,11439315⟩,
  ⟨(-86602539),49999999,10378834,5992223,11984446⟩,
  ⟨(-86602539),49999999,5408539,9367864,10817078⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_30:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((151801333/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_30_atoms freq0235 freq0235_injective (-1:ℚ) (3/4:ℚ) (-1/4:ℚ) (151801333/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_31_atoms:List RationalAtom:=[⟨99999998,0,1532369,884714,1769428⟩,
  ⟨99999998,0,4028255,6977142,8056510⟩,
  ⟨49999999,86602539,4763762,0,4763763⟩,
  ⟨25881904,96592581,10408526,(-18028096),20817053⟩,
  ⟨25881904,96592581,43884688,(-25336836),50673673⟩,
  ⟨(-70710677),70710677,0,12840694,12840695⟩,
  ⟨(-86602539),49999999,13084133,22662383,26168266⟩,
  ⟨(-86602539),(-49999999),22298268,0,22298269⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_31:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((36846919/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_31_atoms freq0235 freq0235_injective (-1:ℚ) (3/4:ℚ) (0:ℚ) (36846919/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_32_atoms:List RationalAtom:=[⟨25881904,96592581,1328121,0,1328122⟩,
  ⟨25881904,96592581,49017514,(-28300275),56600550⟩,
  ⟨0,99999998,190759,(-330405),381519⟩,
  ⟨(-70710677),70710677,(-6707493),11617718,13414986⟩,
  ⟨(-86602539),49999999,11190809,19383050,22381619⟩,
  ⟨(-86602539),(-49999999),42543595,0,42543596⟩,
  ⟨(-70710677),(-70710677),834209,(-1444893),1668419⟩,
  ⟨(-70710677),(-70710677),1602484,(-925195),1850390⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_32:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((17521153/12500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_32_atoms freq0235 freq0235_injective (-1:ℚ) (3/4:ℚ) (1/4:ℚ) (17521153/12500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_33_atoms:List RationalAtom:=[⟨25881904,96592581,15657977,0,15657978⟩,
  ⟨25881904,96592581,10724409,(-6191741),12383482⟩,
  ⟨0,99999998,8184881,(-14176631),16369764⟩,
  ⟨(-70710677),70710677,(-5394449),9343460,10788899⟩,
  ⟨(-86602539),49999999,5526626,9572397,11053252⟩,
  ⟨(-86602539),49999999,0,2487113,2487114⟩,
  ⟨(-86602539),(-49999999),64703230,0,64703231⟩,
  ⟨(-70710677),(-70710677),597326,(-1034598),1194652⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_33:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((134638391/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_33_atoms freq0235 freq0235_injective (-1:ℚ) (3/4:ℚ) (1/2:ℚ) (134638391/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_34_atoms:List RationalAtom:=[⟨99999998,0,18568686,10720636,21441272⟩,
  ⟨99999998,0,25881905,44828774,51763810⟩,
  ⟨25881904,96592581,15161269,(-26260088),30322538⟩,
  ⟨25881904,96592581,8956827,(-5171226),10342453⟩,
  ⟨25881904,(-96592581),5171226,(-8956827),10342453⟩,
  ⟨25881904,(-96592581),26260088,(-15161269),30322538⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_34:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1:ℚ):ℝ)) ((154535083/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_34_atoms freq0235 freq0235_injective (-1:ℚ) (1:ℚ) (-1:ℚ) (154535083/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_35_atoms:List RationalAtom:=[⟨99999998,0,8784494,5071730,10143460⟩,
  ⟨99999998,0,27270316,47233572,54540632⟩,
  ⟨96592581,25881904,1936371,1117964,2235929⟩,
  ⟨49999999,86602539,2777358,(-1603509),3207018⟩,
  ⟨25881904,96592581,21024736,(-36415911),42049473⟩,
  ⟨25881904,96592581,6265076,(-3617144),7234287⟩,
  ⟨25881904,(-96592581),11526478,0,11526479⟩,
  ⟨25881904,(-96592581),20415171,(-11786704),23573409⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_35:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((154510711/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_35_atoms freq0235 freq0235_injective (-1:ℚ) (1:ℚ) (-3/4:ℚ) (154510711/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_36_atoms:List RationalAtom:=[⟨99999998,0,25400237,43994501,50800474⟩,
  ⟨99999998,0,0,399502,399503⟩,
  ⟨96592581,25881904,3703066,2137966,4275933⟩,
  ⟨49999999,86602539,8563409,0,8563410⟩,
  ⟨25881904,96592581,25082735,(-43444572),50165471⟩,
  ⟨25881904,96592581,8809600,(-5086225),10172450⟩,
  ⟨(-86602539),49999999,3462072,1998828,3997657⟩,
  ⟨25881904,(-96592581),24978881,0,24978882⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_36:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((76676901/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_36_atoms freq0235 freq0235_injective (-1:ℚ) (1:ℚ) (-1/2:ℚ) (76676901/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_37_atoms:List RationalAtom:=[⟨99999998,0,13648865,23640527,27297730⟩,
  ⟨99999998,0,0,5827711,5827712⟩,
  ⟨49999999,86602539,19163148,0,19163149⟩,
  ⟨25881904,96592581,13633076,(-23613181),27266153⟩,
  ⟨25881904,96592581,36300990,(-20958386),41916773⟩,
  ⟨(-70710677),70710677,0,7607936,7607937⟩,
  ⟨(-86602539),49999999,12982403,7495394,14990788⟩,
  ⟨25881904,(-96592581),4271518,0,4271519⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_37:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((148341783/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_37_atoms freq0235 freq0235_injective (-1:ℚ) (1:ℚ) (-1/4:ℚ) (148341783/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_38_atoms:List RationalAtom:=[⟨99999998,0,7397712,12813214,14795425⟩,
  ⟨49999999,86602539,13437874,0,13437875⟩,
  ⟨25881904,96592581,2458900,(-4258939),4917800⟩,
  ⟨25881904,96592581,58972598,(-34047845),68095691⟩,
  ⟨(-70710677),70710677,0,8259239,8259240⟩,
  ⟨(-70710677),70710677,(-1800427),3118432,3600855⟩,
  ⟨(-86602539),49999999,8149819,14115900,16299638⟩,
  ⟨(-86602539),(-49999999),11383524,0,11383525⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_38:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((0:ℚ):ℝ)) ((140790071/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_38_atoms freq0235 freq0235_injective (-1:ℚ) (1:ℚ) (0:ℚ) (140790071/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_39_atoms:List RationalAtom:=[⟨49999999,86602539,711103,410556,821112⟩,
  ⟨25881904,96592581,6097726,0,6097727⟩,
  ⟨25881904,96592581,56183890,(-32437784),64875569⟩,
  ⟨(-70710677),70710677,(-3812770),6603912,7625541⟩,
  ⟨(-86602539),49999999,6650462,11518938,13300924⟩,
  ⟨(-86602539),49999999,0,7783597,7783598⟩,
  ⟨(-86602539),(-49999999),23568087,0,23568088⟩,
  ⟨(-86602539),(-49999999),10601503,6120781,12241562⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_39:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((6815707/5000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_39_atoms freq0235 freq0235_injective (-1:ℚ) (1:ℚ) (1/4:ℚ) (6815707/5000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_40_atoms:List RationalAtom:=[⟨25881904,96592581,22653530,0,22653531⟩,
  ⟨25881904,96592581,21294281,(-12294259),24588518⟩,
  ⟨0,99999998,5267279,(-9123196),10534559⟩,
  ⟨(-70710677),70710677,(-2827156),4896778,5654313⟩,
  ⟨(-86602539),49999999,0,11849213,11849214⟩,
  ⟨(-86602539),(-49999999),42024562,0,42024563⟩,
  ⟨(-86602539),(-49999999),9839358,5680756,11361512⟩,
  ⟨(-70710677),(-70710677),1748145,(-1009292),2018584⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_40:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((130684817/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_40_atoms freq0235 freq0235_injective (-1:ℚ) (1:ℚ) (1/2:ℚ) (130684817/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_41_atoms:List RationalAtom:=[⟨0,99999998,7735027,(-13397460),15470055⟩,
  ⟨0,99999998,13397460,(-7735027),15470055⟩,
  ⟨(-86602539),(-49999999),42264973,0,42264974⟩,
  ⟨(-86602539),(-49999999),36602540,21132487,42264973⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_41:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1:ℚ):ℝ)) ((28867519/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_41_atoms freq0235 freq0235_injective (-1:ℚ) (1:ℚ) (1:ℚ) (28867519/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_42_atoms:List RationalAtom:=[⟨99999998,0,7937443,0,7937444⟩,
  ⟨(-70710677),(-70710677),3678924,(-6372084),7357849⟩,
  ⟨(-70710677),(-70710677),4449904,(-2569153),5138307⟩,
  ⟨25881904,(-96592581),0,24468929,24468930⟩,
  ⟨49999999,(-86602539),1090052,1888026,2180105⟩,
  ⟨(-80681631),(-59080233),45142250,(-23996117),51123736⟩,
  ⟨39163142,(-92012216),6704754,10853794,12757687⟩,
  ⟨99763400,(-6874853),30996672,(-4273395),31289864⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_42:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1:ℚ):ℝ)) ((35563487/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_42_atoms freq0235 freq0235_injective (1:ℚ) (0:ℚ) (-1:ℚ) (35563487/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_43_atoms:List RationalAtom:=[⟨99999998,0,19840280,0,19840281⟩,
  ⟨99999998,0,20765567,(-11989006),23978012⟩,
  ⟨(-70710677),(-70710677),35641264,(-20577493),41154987⟩,
  ⟨25881904,(-96592581),0,20201864,20201865⟩,
  ⟨25881904,(-96592581),(-1301113),2253593,2602226⟩,
  ⟨49999999,(-86602539),397224,688012,794448⟩,
  ⟨96592581,(-25881904),8335612,0,8335613⟩,
  ⟨96592581,(-25881904),16321166,9423030,18846060⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_43:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((135753511/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_43_atoms freq0235 freq0235_injective (1:ℚ) (0:ℚ) (-1/2:ℚ) (135753511/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_44_atoms:List RationalAtom:=[⟨99999998,0,100000000,0,100000001⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_44:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((0:ℚ):ℝ)) ((100000021/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_44_atoms freq0235 freq0235_injective (1:ℚ) (0:ℚ) (0:ℚ) (100000021/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_45_atoms:List RationalAtom:=[⟨99999998,0,19840280,0,19840281⟩,
  ⟨99999998,0,20765567,11989006,23978012⟩,
  ⟨96592581,25881904,8335612,0,8335613⟩,
  ⟨96592581,25881904,16321166,(-9423030),18846060⟩,
  ⟨49999999,86602539,397224,(-688012),794448⟩,
  ⟨25881904,96592581,(-1301113),(-2253593),2602226⟩,
  ⟨25881904,96592581,0,(-20201864),20201865⟩,
  ⟨(-70710677),70710677,35641264,20577493,41154987⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_45:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((135753511/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_45_atoms freq0235 freq0235_injective (1:ℚ) (0:ℚ) (1/2:ℚ) (135753511/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_46_atoms:List RationalAtom:=[⟨99999998,0,24125531,0,24125532⟩,
  ⟨99999998,0,14879340,8590591,17181182⟩,
  ⟨96592581,25881904,13408268,0,13408269⟩,
  ⟨49999999,86602539,1774992,(-3074377),3549985⟩,
  ⟨25881904,96592581,0,(-28459529),28459530⟩,
  ⟨(-70710677),70710677,17542839,10128363,20256726⟩,
  ⟨(-70710677),70710677,7398716,12814952,14797432⟩,
  ⟨(-86602539),49999999,20870313,0,20870314⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_46:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((4457781/3125000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_46_atoms freq0235 freq0235_injective (1:ℚ) (0:ℚ) (3/4:ℚ) (4457781/3125000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_47_atoms:List RationalAtom:=[⟨99999998,0,7937443,0,7937444⟩,
  ⟨49999999,86602539,1090052,(-1888026),2180105⟩,
  ⟨25881904,96592581,0,(-24468929),24468930⟩,
  ⟨(-70710677),70710677,4449904,2569153,5138307⟩,
  ⟨(-70710677),70710677,3678924,6372084,7357849⟩,
  ⟨99763400,6874853,30996672,4273395,31289864⟩,
  ⟨39163142,92012216,6704754,(-10853794),12757687⟩,
  ⟨(-80681631),59080233,45142250,23996117,51123736⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_47:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((1:ℚ):ℝ)) ((35563487/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_47_atoms freq0235 freq0235_injective (1:ℚ) (0:ℚ) (1:ℚ) (35563487/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_48_atoms:List RationalAtom:=[⟨99999998,0,15075343,0,15075344⟩,
  ⟨99999998,0,61228019,35350013,70700027⟩,
  ⟨49999999,86602539,3409852,(-5906037),6819705⟩,
  ⟨25881904,96592581,0,(-24264424),24264425⟩,
  ⟨(-70710677),70710677,5110716,2950674,5901347⟩,
  ⟨(-86602539),49999999,1094106,0,1094107⟩,
  ⟨(-86602539),49999999,7926379,(-4576297),9152595⟩,
  ⟨25881904,(-96592581),6155585,(-3553929),7107858⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_48:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((140115429/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_48_atoms freq0235 freq0235_injective (1:ℚ) (1/4:ℚ) (1/2:ℚ) (140115429/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_49_atoms:List RationalAtom:=[⟨99999998,0,59725097,34482301,68964602⟩,
  ⟨49999999,86602539,7162442,(-4135238),8270476⟩,
  ⟨25881904,96592581,0,(-32099339),32099340⟩,
  ⟨25881904,96592581,1189328,(-2059977),2378657⟩,
  ⟨(-70710677),70710677,6568648,3792411,7584822⟩,
  ⟨(-70710677),70710677,1089479,1887033,2178959⟩,
  ⟨(-86602539),49999999,21030935,0,21030936⟩,
  ⟨25881904,(-96592581),3234071,(-1867192),3734384⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_49:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((146242197/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_49_atoms freq0235 freq0235_injective (1:ℚ) (1/4:ℚ) (3/4:ℚ) (146242197/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_50_atoms:List RationalAtom:=[⟨99999998,0,43442443,25081506,50163013⟩,
  ⟨99999998,0,1344700,2329088,2689400⟩,
  ⟨96592581,25881904,3059904,0,3059905⟩,
  ⟨49999999,86602539,12129403,(-7002914),14005829⟩,
  ⟨25881904,96592581,0,(-25336456),25336457⟩,
  ⟨25881904,96592581,6300427,(-10912660),12600855⟩,
  ⟨(-70710677),70710677,9146057,15841436,18292115⟩,
  ⟨(-86602539),49999999,24577065,0,24577066⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_50:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((1:ℚ):ℝ)) ((150724663/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_50_atoms freq0235 freq0235_injective (1:ℚ) (1/4:ℚ) (1:ℚ) (150724663/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_51_atoms:List RationalAtom:=[⟨99999998,0,745235,430261,860523⟩,
  ⟨(-70710677),70710677,0,3229051,3229052⟩,
  ⟨(-86602539),49999999,2400699,4158132,4801398⟩,
  ⟨(-86602539),(-49999999),54310586,0,54310587⟩,
  ⟨(-86602539),(-49999999),5277533,3046985,6093971⟩,
  ⟨(-70710677),(-70710677),35665522,(-20591499),41182998⟩,
  ⟨25881904,(-96592581),1600425,2772018,3200851⟩,
  ⟨25881904,(-96592581),0,6955050,6955051⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_51:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1:ℚ):ℝ)) ((120634453/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_51_atoms freq0235 freq0235_injective (1:ℚ) (1/2:ℚ) (-1:ℚ) (120634453/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_52_atoms:List RationalAtom:=[⟨(-86602539),(-49999999),9239904,0,9239905⟩,
  ⟨(-86602539),(-49999999),8001992,4619952,9239905⟩,
  ⟨(-70710677),(-70710677),16526414,0,16526415⟩,
  ⟨(-70710677),(-70710677),41961524,(-24226497),48452995⟩,
  ⟨86602539,(-49999999),331698,574517,663396⟩,
  ⟨86602539,(-49999999),0,663395,663396⟩,
  ⟨96592581,(-25881904),20000000,11547005,23094011⟩,
  ⟨96592581,(-25881904),3938469,6821628,7876938⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_52:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((115756983/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_52_atoms freq0235 freq0235_injective (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (115756983/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_53_atoms:List RationalAtom:=[⟨99999998,0,31756365,0,31756366⟩,
  ⟨99999998,0,32503841,18766101,37532203⟩,
  ⟨(-86602539),(-49999999),21207918,12244397,24488795⟩,
  ⟨(-70710677),(-70710677),2169770,0,2169771⟩,
  ⟨(-70710677),(-70710677),12598965,(-7274016),14548032⟩,
  ⟨25881904,(-96592581),0,(-23326231),23326232⟩,
  ⟨49999999,(-86602539),(-736487),(-1275633),1472975⟩,
  ⟨96592581,(-25881904),499628,865381,999256⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_53:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((0:ℚ):ℝ)) ((136293653/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_53_atoms freq0235 freq0235_injective (1:ℚ) (1/2:ℚ) (0:ℚ) (136293653/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_54_atoms:List RationalAtom:=[⟨99999998,0,9146611,0,9146612⟩,
  ⟨99999998,0,64274449,37108871,74217742⟩,
  ⟨25881904,96592581,1003275,(-1737723),2006550⟩,
  ⟨(-86602539),(-49999999),11637012,0,11637013⟩,
  ⟨(-70710677),(-70710677),8071607,(-4660144),9320289⟩,
  ⟨25881904,(-96592581),0,(-8552111),8552112⟩,
  ⟨25881904,(-96592581),9330244,(-16160457),18660489⟩,
  ⟨49999999,(-86602539),(-3463198),(-5998436),6926397⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_54:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((35116807/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_54_atoms freq0235 freq0235_injective (1:ℚ) (1/2:ℚ) (1/4:ℚ) (35116807/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_55_atoms:List RationalAtom:=[⟨99999998,0,808717,0,808718⟩,
  ⟨99999998,0,76971520,44439528,88879056⟩,
  ⟨25881904,96592581,0,(-9506274),9506275⟩,
  ⟨25881904,96592581,8184594,(-14176134),16369190⟩,
  ⟨25881904,(-96592581),10958609,(-18980867),21917218⟩,
  ⟨25881904,(-96592581),3076561,(-1776253),3552507⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_55:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((70516493/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_55_atoms freq0235 freq0235_injective (1:ℚ) (1/2:ℚ) (1/2:ℚ) (70516493/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_56_atoms:List RationalAtom:=[⟨99999998,0,57041771,32933082,65866164⟩,
  ⟨99999998,0,8188128,14182253,16376256⟩,
  ⟨96592581,25881904,995368,0,995369⟩,
  ⟨49999999,86602539,3879231,(-2239675),4479351⟩,
  ⟨25881904,96592581,0,(-23890257),23890258⟩,
  ⟨25881904,96592581,6084070,(-10537918),12168140⟩,
  ⟨(-86602539),49999999,5715858,0,5715859⟩,
  ⟨25881904,(-96592581),18095575,(-10447485),20894971⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_56:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((18798299/12500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_56_atoms freq0235 freq0235_injective (1:ℚ) (1/2:ℚ) (3/4:ℚ) (18798299/12500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_57_atoms:List RationalAtom:=[⟨99999998,0,37359378,21569447,43138894⟩,
  ⟨99999998,0,13268395,22981535,26536791⟩,
  ⟨49999999,86602539,9043152,(-5221066),10442133⟩,
  ⟨25881904,96592581,0,(-16806729),16806730⟩,
  ⟨25881904,96592581,12919044,(-22376440),25838088⟩,
  ⟨(-70710677),70710677,3299948,5715678,6599897⟩,
  ⟨(-86602539),49999999,13956066,0,13956067⟩,
  ⟨25881904,(-96592581),10154017,(-5862425),11724850⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_57:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1:ℚ):ℝ)) ((9690217/6250000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_57_atoms freq0235 freq0235_injective (1:ℚ) (1/2:ℚ) (1:ℚ) (9690217/6250000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_58_atoms:List RationalAtom:=[⟨99999998,0,21517178,0,21517179⟩,
  ⟨99999998,0,23158770,13370722,26741445⟩,
  ⟨(-86602539),(-49999999),23158770,13370722,26741445⟩,
  ⟨(-70710677),(-70710677),28119723,0,28119724⟩,
  ⟨25881904,(-96592581),0,(-13842390),13842391⟩,
  ⟨25881904,(-96592581),5746416,(-9953084),11492832⟩,
  ⟨49999999,(-86602539),(-4295195),(-7439496),8590391⟩,
  ⟨96592581,(-25881904),2594338,4493526,5188677⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_58:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((142234103/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_58_atoms freq0235 freq0235_injective (1:ℚ) (3/4:ℚ) (0:ℚ) (142234103/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_59_atoms:List RationalAtom:=[⟨99999998,0,58316007,33668762,67337525⟩,
  ⟨25881904,96592581,1913492,(-3314265),3826984⟩,
  ⟨(-86602539),(-49999999),15094401,8714756,17429513⟩,
  ⟨(-70710677),(-70710677),12153536,0,12153537⟩,
  ⟨(-70710677),(-70710677),2482769,(-1433428),2866856⟩,
  ⟨25881904,(-96592581),0,(-5569673),5569674⟩,
  ⟨25881904,(-96592581),14276599,(-24727794),28553198⟩,
  ⟨49999999,(-86602539),(-4236803),(-7338359),8473607⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_59:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((73105461/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_59_atoms freq0235 freq0235_injective (1:ℚ) (3/4:ℚ) (1/4:ℚ) (73105461/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_60_atoms:List RationalAtom:=[⟨99999998,0,54032403,31195622,62391245⟩,
  ⟨99999998,0,8867639,15359202,17735279⟩,
  ⟨25881904,96592581,8730893,(-15122351),17461787⟩,
  ⟨25881904,96592581,1034494,(-597265),1194531⟩,
  ⟨(-86602539),(-49999999),7168728,4138867,8277735⟩,
  ⟨(-70710677),(-70710677),2866444,0,2866445⟩,
  ⟨25881904,(-96592581),17299399,(-29963438),34598798⟩,
  ⟨49999999,(-86602539),0,(-5010637),5010638⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_60:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((74768241/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_60_atoms freq0235 freq0235_injective (1:ℚ) (3/4:ℚ) (1/2:ℚ) (74768241/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_61_atoms:List RationalAtom:=[⟨99999998,0,44665317,25787533,51575066⟩,
  ⟨99999998,0,15619638,27054007,31239277⟩,
  ⟨49999999,86602539,2527571,(-1459294),2918588⟩,
  ⟨25881904,96592581,15403556,(-26679742),30807113⟩,
  ⟨25881904,(-96592581),7973467,(-13810450),15946935⟩,
  ⟨25881904,(-96592581),13810450,(-7973467),15946935⟩,
  ⟨49999999,(-86602539),0,(-2918587),2918588⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_61:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((9459533/6250000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_61_atoms freq0235 freq0235_injective (1:ℚ) (3/4:ℚ) (3/4:ℚ) (9459533/6250000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_62_atoms:List RationalAtom:=[⟨99999998,0,29001664,16744118,33488237⟩,
  ⟨99999998,0,21156190,36643595,42312380⟩,
  ⟨96592581,25881904,123165,0,123166⟩,
  ⟨49999999,86602539,4073078,(-2351593),4703186⟩,
  ⟨25881904,96592581,0,(-6279188),6279189⟩,
  ⟨25881904,96592581,17931367,(-31058038),35862734⟩,
  ⟨(-86602539),49999999,3987355,0,3987356⟩,
  ⟨25881904,(-96592581),23727182,(-13698895),27397790⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_62:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((1:ℚ):ℝ)) ((154154063/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_62_atoms freq0235 freq0235_injective (1:ℚ) (3/4:ℚ) (1:ℚ) (154154063/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_63_atoms:List RationalAtom:=[⟨0,99999998,7735027,(-13397460),15470055⟩,
  ⟨0,99999998,13397460,(-7735027),15470055⟩,
  ⟨(-86602539),(-49999999),42264973,0,42264974⟩,
  ⟨(-86602539),(-49999999),36602540,21132487,42264973⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_63:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1:ℚ):ℝ)) ((28867519/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_63_atoms freq0235 freq0235_injective (1:ℚ) (1:ℚ) (-1:ℚ) (28867519/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_64_atoms:List RationalAtom:=[⟨99999998,0,2117406,(-1222485),2444970⟩,
  ⟨(-70710677),70710677,2478118,(-4292227),4956237⟩,
  ⟨(-86602539),49999999,0,(-1516647),1516648⟩,
  ⟨(-86602539),(-49999999),51690116,29843303,59686606⟩,
  ⟨(-70710677),(-70710677),16417402,0,16417403⟩,
  ⟨(-70710677),(-70710677),22247676,(-12844702),25689404⟩,
  ⟨25881904,(-96592581),0,(-1221631),1221632⟩,
  ⟨25881904,(-96592581),5049281,(-8745611),10098562⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_64:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((30507871/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_64_atoms freq0235 freq0235_injective (1:ℚ) (1:ℚ) (-1/2:ℚ) (30507871/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_65_atoms:List RationalAtom:=[⟨99999998,0,3602364,0,3602365⟩,
  ⟨(-70710677),(-70710677),20667402,0,20667403⟩,
  ⟨25881904,(-96592581),0,(-13271361),13271362⟩,
  ⟨25881904,(-96592581),7296816,(-12638456),14593632⟩,
  ⟨(-87501504),48409569,714517,(-1764318),1903511⟩,
  ⟨(-81620899),(-57775673),37473492,20916418,42915722⟩,
  ⟨41825083,(-90833155),165327,(-11205261),11206481⟩,
  ⟨99640987,(-8466005),30080082,17962979,35035410⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_65:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((0:ℚ):ℝ)) ((35798977/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_65_atoms freq0235 freq0235_injective (1:ℚ) (1:ℚ) (0:ℚ) (35798977/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_66_atoms:List RationalAtom:=[⟨99999998,0,39679650,22909056,45818113⟩,
  ⟨(-86602539),(-49999999),10576414,6106296,12212592⟩,
  ⟨(-86602539),(-49999999),2408855,4172259,4817710⟩,
  ⟨(-70710677),(-70710677),25997022,0,25997023⟩,
  ⟨25881904,(-96592581),22289736,(-38606956),44579473⟩,
  ⟨49999999,(-86602539),(-951677),(-1648354),1903355⟩,
  ⟨49999999,(-86602539),0,(-3404164),3404165⟩,
  ⟨96592581,(-25881904),0,10471862,10471863⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_66:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((149204319/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_66_atoms freq0235 freq0235_injective (1:ℚ) (1:ℚ) (1/4:ℚ) (149204319/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_67_atoms:List RationalAtom:=[⟨99999998,0,37893585,21877872,43755744⟩,
  ⟨99999998,0,14066067,24363143,28132135⟩,
  ⟨25881904,96592581,10740397,(-6200971),12401943⟩,
  ⟨(-86602539),(-49999999),11251476,6496043,12992086⟩,
  ⟨(-70710677),(-70710677),4229356,0,4229357⟩,
  ⟨25881904,(-96592581),20886656,(-36176749),41773312⟩,
  ⟨25881904,(-96592581),932462,(-538357),1076715⟩,
  ⟨49999999,(-86602539),0,(-9820980),9820981⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_67:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((1541823/1000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_67_atoms freq0235 freq0235_injective (1:ℚ) (1:ℚ) (1/2:ℚ) (1541823/1000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_68_atoms:List RationalAtom:=[⟨99999998,0,30928410,17856526,35713052⟩,
  ⟨99999998,0,19676223,34080218,39352447⟩,
  ⟨25881904,96592581,4931084,(-8540888),9862168⟩,
  ⟨25881904,96592581,18309191,(-10570817),21141634⟩,
  ⟨25881904,(-96592581),15810187,(-27384047),31620374⟩,
  ⟨25881904,(-96592581),10344905,(-5972634),11945268⟩,
  ⟨49999999,(-86602539),0,(-2650971),2650972⟩,
  ⟨96592581,(-25881904),0,3182614,3182615⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_68:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((3109371/2000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_68_atoms freq0235 freq0235_injective (1:ℚ) (1:ℚ) (3/4:ℚ) (3109371/2000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0235_69_atoms:List RationalAtom:=[⟨99999998,0,18568686,10720636,21441272⟩,
  ⟨99999998,0,25881905,44828774,51763810⟩,
  ⟨25881904,96592581,15161269,(-26260088),30322538⟩,
  ⟨25881904,96592581,8956827,(-5171226),10342453⟩,
  ⟨25881904,(-96592581),5171226,(-8956827),10342453⟩,
  ⟨25881904,(-96592581),26260088,(-15161269),30322538⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0235_69:dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1:ℚ):ℝ)) ((154535083/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0235_69_atoms freq0235 freq0235_injective (1:ℚ) (1:ℚ) (1:ℚ) (154535083/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

end R533.Actual
