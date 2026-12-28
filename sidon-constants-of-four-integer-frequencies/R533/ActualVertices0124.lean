module
public import R533.ActualSpecialCertifiedCells

@[expose] public section
namespace R533.Actual
def freq0124:Fin 4→ℕ:=![0,1,2,4]

theorem freq0124_injective:Function.Injective freq0124:=by decide

def v0124_0_atoms:List RationalAtom:=[⟨25881904,96592581,4224242,0,4224243⟩,
  ⟨25881904,96592581,18674007,(-10781443),21562886⟩,
  ⟨0,99999998,40652626,(-23470805),46941610⟩,
  ⟨(-99999998),0,(-720072),(-415734),831468⟩,
  ⟨(-96592581),(-25881904),(-3250319),0,3250320⟩,
  ⟨(-70710677),(-70710677),0,41372698,41372699⟩,
  ⟨70710677,(-70710677),28806605,0,28806606⟩,
  ⟨86602539,(-49999999),11612910,(-6704717),13409434⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_0:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1:ℚ):ℝ)) ((32079857/20000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_0_atoms freq0124 freq0124_injective (-1:ℚ) (0:ℚ) (-1:ℚ) (32079857/20000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_1_atoms:List RationalAtom:=[⟨25881904,96592581,19018411,(-10980285),21960570⟩,
  ⟨0,99999998,2146135,(-3717215),4292271⟩,
  ⟨0,99999998,39404676,(-22750300),45500601⟩,
  ⟨(-86602539),(-49999999),(-5567431),3214358,6428716⟩,
  ⟨(-70710677),(-70710677),(-6035663),10454075,12071327⟩,
  ⟨(-49999999),(-86602539),15723699,27234246,31447399⟩,
  ⟨70710677,(-70710677),29326148,0,29326149⟩,
  ⟨86602539,(-49999999),5984026,(-3454879),6909759⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_1:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((15793681/10000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_1_atoms freq0124 freq0124_injective (-1:ℚ) (0:ℚ) (-3/4:ℚ) (15793681/10000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_2_atoms:List RationalAtom:=[⟨0,99999998,10330157,(-17892357),20660315⟩,
  ⟨0,99999998,45505103,(-26272383),52544767⟩,
  ⟨(-49999999),(-86602539),11713061,20287616,23426122⟩,
  ⟨(-49999999),(-86602539),0,23426121,23426122⟩,
  ⟨(-25881904),(-96592581),1070730,1854558,2141460⟩,
  ⟨70710677,(-70710677),26142812,0,26142813⟩,
  ⟨86602539,(-49999999),2807110,0,2807111⟩,
  ⟨86602539,(-49999999),2431028,(-1403555),2807110⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_2:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((76977919/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_2_atoms freq0124 freq0124_injective (-1:ℚ) (0:ℚ) (-1/2:ℚ) (76977919/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_3_atoms:List RationalAtom:=[⟨0,99999998,14401953,(-24944914),28803906⟩,
  ⟨0,99999998,37917947,(-21891937),43783874⟩,
  ⟨(-25881904),96592581,281876,(-488224),563753⟩,
  ⟨(-25881904),(-96592581),27148656,47022851,54297312⟩,
  ⟨0,(-99999998),454952,262667,525334⟩,
  ⟨25881904,(-96592581),68513,39556,79112⟩,
  ⟨70710677,(-70710677),19075139,0,19075140⟩,
  ⟨86602539,(-49999999),650965,0,650966⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_3:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((147779413/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_3_atoms freq0124 freq0124_injective (-1:ℚ) (0:ℚ) (-1/4:ℚ) (147779413/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_4_atoms:List RationalAtom:=[⟨99999998,0,5728447,0,5728448⟩,
  ⟨25881904,96592581,18514633,(-10689428),21378857⟩,
  ⟨0,99999998,10106510,(-5834996),11669993⟩,
  ⟨(-25881904),96592581,18514633,(-32068285),37029266⟩,
  ⟨(-25881904),(-96592581),18514633,32068285,37029266⟩,
  ⟨0,(-99999998),10106510,5834996,11669993⟩,
  ⟨25881904,(-96592581),18514633,10689428,21378857⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_4:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((0:ℚ):ℝ)) ((145884697/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_4_atoms freq0124 freq0124_injective (-1:ℚ) (0:ℚ) (0:ℚ) (145884697/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_5_atoms:List RationalAtom:=[⟨86602539,49999999,650965,0,650966⟩,
  ⟨70710677,70710677,19075139,0,19075140⟩,
  ⟨25881904,96592581,68513,(-39556),79112⟩,
  ⟨0,99999998,454952,(-262667),525334⟩,
  ⟨(-25881904),96592581,27148656,(-47022851),54297312⟩,
  ⟨(-25881904),(-96592581),281876,488224,563753⟩,
  ⟨0,(-99999998),37917947,21891937,43783874⟩,
  ⟨0,(-99999998),14401953,24944914,28803906⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_5:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((147779413/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_5_atoms freq0124 freq0124_injective (-1:ℚ) (0:ℚ) (1/4:ℚ) (147779413/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_6_atoms:List RationalAtom:=[⟨86602539,49999999,2807110,0,2807111⟩,
  ⟨86602539,49999999,2431028,1403555,2807110⟩,
  ⟨70710677,70710677,26142812,0,26142813⟩,
  ⟨(-25881904),96592581,1070730,(-1854558),2141460⟩,
  ⟨(-49999999),86602539,0,(-23426121),23426122⟩,
  ⟨(-49999999),86602539,11713061,(-20287616),23426122⟩,
  ⟨0,(-99999998),45505103,26272383,52544767⟩,
  ⟨0,(-99999998),10330157,17892357,20660315⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_6:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((76977919/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_6_atoms freq0124 freq0124_injective (-1:ℚ) (0:ℚ) (1/2:ℚ) (76977919/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_7_atoms:List RationalAtom:=[⟨86602539,49999999,5984026,3454879,6909759⟩,
  ⟨70710677,70710677,29326148,0,29326149⟩,
  ⟨(-49999999),86602539,15723699,(-27234246),31447399⟩,
  ⟨(-70710677),70710677,(-6035663),(-10454075),12071327⟩,
  ⟨(-86602539),49999999,(-5567431),(-3214358),6428716⟩,
  ⟨0,(-99999998),39404676,22750300,45500601⟩,
  ⟨0,(-99999998),2146135,3717215,4292271⟩,
  ⟨25881904,(-96592581),19018411,10980285,21960570⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_7:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((15793681/10000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_7_atoms freq0124 freq0124_injective (-1:ℚ) (0:ℚ) (3/4:ℚ) (15793681/10000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_8_atoms:List RationalAtom:=[⟨86602539,49999999,11612910,6704717,13409434⟩,
  ⟨70710677,70710677,28806605,0,28806606⟩,
  ⟨(-70710677),70710677,0,(-41372698),41372699⟩,
  ⟨(-96592581),25881904,(-3250319),0,3250320⟩,
  ⟨(-99999998),0,(-720072),415734,831468⟩,
  ⟨0,(-99999998),40652626,23470805,46941610⟩,
  ⟨25881904,(-96592581),4224242,0,4224243⟩,
  ⟨25881904,(-96592581),18674007,10781443,21562886⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_8:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1:ℚ):ℝ)) ((32079857/20000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_8_atoms freq0124 freq0124_injective (-1:ℚ) (0:ℚ) (1:ℚ) (32079857/20000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_9_atoms:List RationalAtom:=[⟨25881904,96592581,54719174,0,54719175⟩,
  ⟨25881904,96592581,12100373,(-6986154),13972308⟩,
  ⟨0,99999998,15161516,(-8753506),17507012⟩,
  ⟨(-99999998),0,(-5967675),(-3445439),6890878⟩,
  ⟨(-86602539),(-49999999),(-12566817),7255455,14510911⟩,
  ⟨(-70710677),(-70710677),0,11099000,11099001⟩,
  ⟨(-70710677),(-70710677),(-479572),830643,959144⟩,
  ⟨70710677,(-70710677),37033000,0,37033001⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_9:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-1:ℚ):ℝ)) ((78345723/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_9_atoms freq0124 freq0124_injective (-1:ℚ) (1/4:ℚ) (-1:ℚ) (78345723/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_10_atoms:List RationalAtom:=[⟨25881904,96592581,44451700,0,44451701⟩,
  ⟨25881904,96592581,9506026,(-5488307),10976614⟩,
  ⟨0,99999998,28491754,(-16449722),32899444⟩,
  ⟨(-86602539),(-49999999),(-8241114),4758009,9516019⟩,
  ⟨(-70710677),(-70710677),(-9357979),16208495,18715958⟩,
  ⟨(-49999999),(-86602539),1537015,2662188,3074030⟩,
  ⟨70710677,(-70710677),30684284,0,30684285⟩,
  ⟨86602539,(-49999999),2928314,(-1690663),3381326⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_10:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((15369939/10000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_10_atoms freq0124 freq0124_injective (-1:ℚ) (1/4:ℚ) (-3/4:ℚ) (15369939/10000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_11_atoms:List RationalAtom:=[⟨25881904,96592581,26428971,0,26428972⟩,
  ⟨25881904,96592581,1051275,(-606954),1213908⟩,
  ⟨0,99999998,51716979,(-29858812),59717624⟩,
  ⟨(-70710677),(-70710677),(-7946115),13763074,15892230⟩,
  ⟨(-49999999),(-86602539),0,15958281,15958282⟩,
  ⟨70710677,(-70710677),23357466,0,23357467⟩,
  ⟨70710677,(-70710677),1289356,744410,1488821⟩,
  ⟨86602539,(-49999999),4102068,0,4102069⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_11:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((148159391/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_11_atoms freq0124 freq0124_injective (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (148159391/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_12_atoms:List RationalAtom:=[⟨0,99999998,5873221,0,5873222⟩,
  ⟨0,99999998,69096205,(-39892712),79785425⟩,
  ⟨(-25881904),96592581,803247,(-463755),927510⟩,
  ⟨(-49999999),(-86602539),0,25586845,25586846⟩,
  ⟨(-25881904),(-96592581),1730757,2997758,3461514⟩,
  ⟨0,(-99999998),2761756,4783502,5523513⟩,
  ⟨49999999,(-86602539),12104198,6988362,13976724⟩,
  ⟨86602539,(-49999999),7630616,0,7630617⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_12:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((142765389/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_12_atoms freq0124 freq0124_injective (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (142765389/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_13_atoms:List RationalAtom:=[⟨99999998,0,386267,0,386268⟩,
  ⟨25881904,96592581,1518797,(-876878),1753756⟩,
  ⟨0,99999998,70340623,(-40611177),81222355⟩,
  ⟨(-25881904),96592581,1456559,(-2522834),2913118⟩,
  ⟨(-25881904),(-96592581),1338554,2318444,2677109⟩,
  ⟨0,(-99999998),23655000,40971662,47310001⟩,
  ⟨25881904,(-96592581),1248433,720783,1441567⟩,
  ⟨96592581,(-25881904),55767,0,55768⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_13:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((68879979/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_13_atoms freq0124 freq0124_injective (-1:ℚ) (1/4:ℚ) (0:ℚ) (68879979/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_14_atoms:List RationalAtom:=[⟨86602539,49999999,487669,0,487670⟩,
  ⟨86602539,49999999,11870435,6853399,13706798⟩,
  ⟨70710677,70710677,499397,0,499398⟩,
  ⟨0,99999998,23349438,(-13480804),26961609⟩,
  ⟨(-25881904),96592581,13706461,(-23740287),27412923⟩,
  ⟨(-25881904),96592581,19828693,(-11448101),22896203⟩,
  ⟨0,(-99999998),9173321,5296219,10592439⟩,
  ⟨0,(-99999998),21084586,36519574,42169172⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_14:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((18090779/12500000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_14_atoms freq0124 freq0124_injective (-1:ℚ) (1/4:ℚ) (1/4:ℚ) (18090779/12500000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_15_atoms:List RationalAtom:=[⟨86602539,49999999,21681234,12517666,25035333⟩,
  ⟨70710677,70710677,1574602,0,1574603⟩,
  ⟨0,99999998,10994995,(-6347963),12695927⟩,
  ⟨(-25881904),96592581,6511673,(-11278548),13023346⟩,
  ⟨(-25881904),96592581,7552999,(-4360726),8721453⟩,
  ⟨(-49999999),86602539,17320508,(-30000000),34641017⟩,
  ⟨0,(-99999998),17364332,10025302,20050604⟩,
  ⟨0,(-99999998),16999657,29444269,33999314⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_15:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((149741613/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_15_atoms freq0124 freq0124_injective (-1:ℚ) (1/4:ℚ) (1/2:ℚ) (149741613/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_16_atoms:List RationalAtom:=[⟨86602539,49999999,28449593,16425380,32850761⟩,
  ⟨70710677,70710677,2780821,0,2780822⟩,
  ⟨49999999,86602539,1147845,0,1147846⟩,
  ⟨(-49999999),86602539,31059218,(-53796144),62118437⟩,
  ⟨(-25881904),(-96592581),13087034,22667408,26174069⟩,
  ⟨0,(-99999998),1575316,909509,1819019⟩,
  ⟨0,(-99999998),995735,1724664,1991471⟩,
  ⟨25881904,(-96592581),20904438,12069183,24138366⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_16:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((38255201/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_16_atoms freq0124 freq0124_injective (-1:ℚ) (1/4:ℚ) (3/4:ℚ) (38255201/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_17_atoms:List RationalAtom:=[⟨86602539,49999999,22883045,13211532,26423065⟩,
  ⟨70710677,70710677,7133484,4118519,8237038⟩,
  ⟨49999999,86602539,4050247,0,4050248⟩,
  ⟨(-49999999),86602539,30130241,(-52187108),60260482⟩,
  ⟨(-96592581),(-25881904),(-3489499),6043989,6978998⟩,
  ⟨(-25881904),(-96592581),3583802,6207326,7167604⟩,
  ⟨0,(-99999998),1722806,2983988,3445613⟩,
  ⟨25881904,(-96592581),33985875,19621754,39243509⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_17:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((1:ℚ):ℝ)) ((38951643/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_17_atoms freq0124 freq0124_injective (-1:ℚ) (1/4:ℚ) (1:ℚ) (38951643/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_18_atoms:List RationalAtom:=[⟨49999999,86602539,7082805,4089259,8178519⟩,
  ⟨25881904,96592581,81216909,0,81216910⟩,
  ⟨(-86602539),49999999,2360935,(-4089259),4721870⟩,
  ⟨(-96592581),25881904,0,(-6158523),6158524⟩,
  ⟨(-96592581),(-25881904),(-8690185),0,8690186⟩,
  ⟨(-86602539),(-49999999),(-8178519),4721870,9443741⟩,
  ⟨(-70710677),(-70710677),0,1436653,1436654⟩,
  ⟨70710677,(-70710677),26208055,0,26208056⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_18:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1:ℚ):ℝ)) ((18256809/12500000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_18_atoms freq0124 freq0124_injective (-1:ℚ) (1/2:ℚ) (-1:ℚ) (18256809/12500000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_19_atoms:List RationalAtom:=[⟨25881904,96592581,80746233,0,80746234⟩,
  ⟨0,99999998,4867446,(-2810221),5620443⟩,
  ⟨(-96592581),25881904,0,(-17923527),17923528⟩,
  ⟨(-70710677),(-70710677),(-3141484),5441210,6282969⟩,
  ⟨(-49999999),(-86602539),0,14187810,14187811⟩,
  ⟨70710677,(-70710677),14852391,0,14852392⟩,
  ⟨70710677,(-70710677),1913447,1104729,2209459⟩,
  ⟨86602539,(-49999999),761967,0,761968⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_19:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((142584823/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_19_atoms freq0124 freq0124_injective (-1:ℚ) (1/2:ℚ) (-3/4:ℚ) (142584823/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_20_atoms:List RationalAtom:=[⟨25881904,96592581,54779627,0,54779628⟩,
  ⟨0,99999998,11077568,0,11077569⟩,
  ⟨0,99999998,13212031,(-7627969),15255939⟩,
  ⟨(-25881904),96592581,7369361,(-4254702),8509405⟩,
  ⟨(-96592581),25881904,0,(-12977622),12977623⟩,
  ⟨(-49999999),(-86602539),0,23382991,23382992⟩,
  ⟨70710677,(-70710677),2558762,1477302,2954604⟩,
  ⟨86602539,(-49999999),11002651,0,11002652⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_20:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((8746277/6250000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_20_atoms freq0124 freq0124_injective (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (8746277/6250000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_21_atoms:List RationalAtom:=[⟨25881904,96592581,2184745,0,2184746⟩,
  ⟨0,99999998,44114093,0,44114094⟩,
  ⟨0,99999998,41873555,(-24175708),48351417⟩,
  ⟨(-25881904),96592581,2481423,(-1432650),2865301⟩,
  ⟨(-99999998),0,(-626020),(-1084299),1252041⟩,
  ⟨(-70710677),(-70710677),(-4429171),7671548,8858341⟩,
  ⟨(-49999999),(-86602539),0,10706471,10706472⟩,
  ⟨70710677,(-70710677),14401375,8314638,16629276⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_21:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((134961707/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_21_atoms freq0124 freq0124_injective (-1:ℚ) (1/2:ℚ) (-1/4:ℚ) (134961707/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_22_atoms:List RationalAtom:=[⟨25881904,96592581,23943057,0,23943058⟩,
  ⟨0,99999998,12308749,0,12308750⟩,
  ⟨0,99999998,24297848,(-14028369),28056739⟩,
  ⟨(-25881904),96592581,27647061,(-15962038),31924077⟩,
  ⟨(-25881904),(-96592581),0,13823530,13823531⟩,
  ⟨0,(-99999998),8099283,14028369,16198566⟩,
  ⟨96592581,(-25881904),3704004,2138508,4277016⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_22:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((0:ℚ):ℝ)) ((130531749/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_22_atoms freq0124 freq0124_injective (-1:ℚ) (1/2:ℚ) (0:ℚ) (130531749/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_23_atoms:List RationalAtom:=[⟨96592581,25881904,3279415,1893371,3786743⟩,
  ⟨86602539,49999999,11114752,6417105,12834211⟩,
  ⟨0,99999998,10536057,0,10536058⟩,
  ⟨0,99999998,14783698,(-8535372),17070745⟩,
  ⟨(-25881904),96592581,49988367,(-28860797),57721595⟩,
  ⟨(-25881904),(-96592581),4001831,6931374,8003662⟩,
  ⟨(-25881904),(-96592581),0,11249535,11249536⟩,
  ⟨0,(-99999998),6295880,10904784,12591760⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_23:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((16724291/12500000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_23_atoms freq0124 freq0124_injective (-1:ℚ) (1/2:ℚ) (1/4:ℚ) (16724291/12500000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_24_atoms:List RationalAtom:=[⟨96592581,25881904,1155238,2000931,2310477⟩,
  ⟨86602539,49999999,16469632,9508746,19017493⟩,
  ⟨86602539,49999999,1583420,2742564,3166841⟩,
  ⟨(-25881904),96592581,64607511,(-37301164),74602328⟩,
  ⟨(-49999999),86602539,2349884,(-4070118),4699768⟩,
  ⟨(-99999998),0,(-2640085),1524254,3048508⟩,
  ⟨0,(-99999998),2545865,1469856,2939712⟩,
  ⟨0,(-99999998),13928535,24124931,27857071⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_24:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((137642213/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_24_atoms freq0124 freq0124_injective (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (137642213/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_25_atoms:List RationalAtom:=[⟨96592581,25881904,4093528,7090199,8187057⟩,
  ⟨86602539,49999999,8713977,5031017,10062034⟩,
  ⟨86602539,49999999,8110163,14047215,16220327⟩,
  ⟨(-25881904),96592581,34955089,(-20181330),40362661⟩,
  ⟨(-49999999),86602539,15392434,(-26660478),30784869⟩,
  ⟨(-49999999),86602539,3144041,(-1815213),3630426⟩,
  ⟨0,(-99999998),6680308,11570632,13360616⟩,
  ⟨25881904,(-96592581),18910459,10917959,21835918⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_25:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((14444393/10000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_25_atoms freq0124 freq0124_injective (-1:ℚ) (1/2:ℚ) (3/4:ℚ) (14444393/10000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_26_atoms:List RationalAtom:=[⟨(-49999999),86602539,14393249,(-24929839),28786499⟩,
  ⟨(-99999998),0,(-1061356),612774,1225549⟩,
  ⟨(-96592581),(-25881904),(-533300),923703,1066601⟩,
  ⟨0,(-99999998),2604398,1503650,3007300⟩,
  ⟨25881904,(-96592581),3658693,2112347,4224695⟩,
  ⟨84307197,53780071,29045395,25927338,38934071⟩,
  ⟨(-43280594),90148709,33207947,(-24708048),41391490⟩,
  ⟨13157609,(-99130605),18684975,18558074,26334966⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_26:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1:ℚ):ℝ)) ((72485597/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_26_atoms freq0124 freq0124_injective (-1:ℚ) (1/2:ℚ) (1:ℚ) (72485597/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_27_atoms:List RationalAtom:=[⟨49999999,86602539,40851945,23585881,47171763⟩,
  ⟨25881904,96592581,13877901,0,13877902⟩,
  ⟨25881904,96592581,20096189,11602540,23205081⟩,
  ⟨(-86602539),49999999,4249404,(-7360184),8498809⟩,
  ⟨(-96592581),25881904,0,(-18296111),18296112⟩,
  ⟨(-96592581),25881904,3870492,(-6703889),7740985⟩,
  ⟨(-25881904),(-96592581),12155418,0,12155419⟩,
  ⟨86602539,(-49999999),4898651,(-2828238),5656476⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_27:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1:ℚ):ℝ)) ((68301281/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_27_atoms freq0124 freq0124_injective (-1:ℚ) (1:ℚ) (-1:ℚ) (68301281/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_28_atoms:List RationalAtom:=[⟨25881904,96592581,30611001,0,30611002⟩,
  ⟨25881904,96592581,41815406,24142136,48284272⟩,
  ⟨0,99999998,1435935,0,1435936⟩,
  ⟨0,99999998,9282032,(-5358984),10717968⟩,
  ⟨(-96592581),25881904,0,(-9282032),9282033⟩,
  ⟨(-96592581),25881904,7320508,(-12679492),14641017⟩,
  ⟨(-25881904),(-96592581),4030015,0,4030016⟩,
  ⟨(-25881904),(-96592581),5505103,3178372,6356746⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_28:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((3917469/3125000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_28_atoms freq0124 freq0124_injective (-1:ℚ) (1:ℚ) (-1/2:ℚ) (3917469/3125000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_29_atoms:List RationalAtom:=[⟨0,99999998,100000000,0,100000001⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_29:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((0:ℚ):ℝ)) ((20000003/20000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_29_atoms freq0124 freq0124_injective (-1:ℚ) (1:ℚ) (0:ℚ) (20000003/20000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_30_atoms:List RationalAtom:=[⟨99999998,0,(-1976100),3422706,3952201⟩,
  ⟨96592581,25881904,7320508,12679492,14641017⟩,
  ⟨96592581,25881904,0,5329832,5329833⟩,
  ⟨0,99999998,9340336,0,9340337⟩,
  ⟨(-25881904),96592581,41486428,0,41486429⟩,
  ⟨(-25881904),96592581,34236462,(-19766430),39532861⟩,
  ⟨0,(-99999998),3353731,1936278,3872556⟩,
  ⟨25881904,(-96592581),6238634,(-3601877),7203755⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_30:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((125359009/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_30_atoms freq0124 freq0124_injective (-1:ℚ) (1:ℚ) (1/2:ℚ) (125359009/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_31_atoms:List RationalAtom:=[⟨96592581,25881904,6698730,11602540,13397460⟩,
  ⟨96592581,25881904,0,4569624,4569625⟩,
  ⟨86602539,49999999,6698730,11602540,13397460⟩,
  ⟨(-25881904),96592581,23205081,0,23205082⟩,
  ⟨(-25881904),96592581,12451060,(-7188623),14377246⟩,
  ⟨(-49999999),86602539,43301270,(-25000000),50000000⟩,
  ⟨(-96592581),(-25881904),0,8827836,8827837⟩,
  ⟨25881904,(-96592581),7645130,(-4413918),8827836⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_31:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1:ℚ):ℝ)) ((136602563/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_31_atoms freq0124 freq0124_injective (-1:ℚ) (1:ℚ) (1:ℚ) (136602563/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_32_atoms:List RationalAtom:=[⟨86602539,49999999,11612910,6704717,13409434⟩,
  ⟨70710677,70710677,28806605,0,28806606⟩,
  ⟨(-70710677),70710677,0,(-41372698),41372699⟩,
  ⟨(-96592581),25881904,(-3250319),0,3250320⟩,
  ⟨(-99999998),0,(-720072),415734,831468⟩,
  ⟨0,(-99999998),40652626,23470805,46941610⟩,
  ⟨25881904,(-96592581),4224242,0,4224243⟩,
  ⟨25881904,(-96592581),18674007,10781443,21562886⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_32:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1:ℚ):ℝ)) ((32079857/20000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_32_atoms freq0124 freq0124_injective (1:ℚ) (0:ℚ) (-1:ℚ) (32079857/20000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_33_atoms:List RationalAtom:=[⟨70710677,70710677,22340975,0,22340976⟩,
  ⟨49999999,86602539,1321643,0,1321644⟩,
  ⟨(-96592581),(-25881904),(-7942177),13756254,15884354⟩,
  ⟨0,(-99999998),1973891,1139626,2279253⟩,
  ⟨25881904,(-96592581),21537194,12434505,24869010⟩,
  ⟨69912266,71500172,15485240,2750631,15727640⟩,
  ⟨(-60264040),79801285,10136523,(-40514864),41763661⟩,
  ⟨23812542,(-97123439),35146712,10433847,36662741⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_33:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((160849297/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_33_atoms freq0124 freq0124_injective (1:ℚ) (0:ℚ) (-3/4:ℚ) (160849297/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_34_atoms:List RationalAtom:=[⟨70710677,70710677,17872466,0,17872467⟩,
  ⟨49999999,86602539,1192777,0,1192778⟩,
  ⟨(-70710677),70710677,0,(-38553952),38553953⟩,
  ⟨(-96592581),(-25881904),(-6170317),10687303,12340635⟩,
  ⟨0,(-99999998),8993746,5192542,10385084⟩,
  ⟨25881904,(-96592581),19818237,11442065,22884130⟩,
  ⟨68079943,73246986,25300134,5497124,25890446⟩,
  ⟨32692656,(-94504972),32992957,5734919,33487677⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_34:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-5/8:ℚ):ℝ)) ((40651797/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_34_atoms freq0124 freq0124_injective (1:ℚ) (0:ℚ) (-5/8:ℚ) (40651797/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_35_atoms:List RationalAtom:=[⟨(-86602539),49999999,(-4986952),(-8637653),9973903⟩,
  ⟨(-96592581),(-25881904),(-162671),281755,325343⟩,
  ⟨68079943,73246986,42871065,9314874,43871348⟩,
  ⟨32692656,(-94504972),33333447,5794104,33833273⟩,
  ⟨57146268,82062803,7228668,(-850903),7278577⟩,
  ⟨(-79087533),61197727,(-7983657),(-24371741),25646063⟩,
  ⟨(-92597838),(-37757647),(-3121505),6450854,7166402⟩,
  ⟨28967141,(-95712613),32821606,12018709,34952929⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_35:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((81523929/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_35_atoms freq0124 freq0124_injective (1:ℚ) (0:ℚ) (-1/2:ℚ) (81523929/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_36_atoms:List RationalAtom:=[⟨49999999,86602539,293208,0,293209⟩,
  ⟨(-70710677),70710677,0,(-17239190),17239191⟩,
  ⟨66975144,74258533,32894370,6346149,33500944⟩,
  ⟨(-74301472),66927505,565736,(-11137715),11152074⟩,
  ⟨37439219,(-92727043),58760487,14576881,60541559⟩,
  ⟨54808911,83641992,12414361,(-2438915),12651667⟩,
  ⟨(-78979454),61337145,(-2422992),(-9255197),9567109⟩,
  ⟨(-87814318),(-47839786),(-2505171),19147988,19311172⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_36:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-3/8:ℚ):ℝ)) ((41064237/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_36_atoms freq0124 freq0124_injective (1:ℚ) (0:ℚ) (-3/8:ℚ) (41064237/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_37_atoms:List RationalAtom:=[⟨49999999,86602539,1660273,0,1660274⟩,
  ⟨(-70710677),70710677,0,(-4187287),4187288⟩,
  ⟨66894138,74331513,23480965,4486658,23905770⟩,
  ⟨(-75289147),65814466,802197,(-32803764),32813572⟩,
  ⟨37849997,(-92560128),54134062,13808158,55867360⟩,
  ⟨54736080,83689671,20864821,(-4127368),21269131⟩,
  ⟨(-87953829),(-47582807),(-3227931),22649224,22878088⟩,
  ⟨40693323,(-91345788),2285614,174378,2292257⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_37:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-5/16:ℚ):ℝ)) ((82436881/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_37_atoms freq0124 freq0124_injective (1:ℚ) (0:ℚ) (-5/16:ℚ) (82436881/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_38_atoms:List RationalAtom:=[⟨(-75289147),65814466,738253,(-30188957),30197983⟩,
  ⟨(-93217005),(-36202067),(-2076372),4684122,5123702⟩,
  ⟨37849997,(-92560128),22612421,5767827,23336440⟩,
  ⟨(-78784468),61587395,(-263487),(-1414095),1438434⟩,
  ⟨41504280,(-90980186),12806819,1034788,12848557⟩,
  ⟨58809482,80879196,50316923,431006,50318769⟩,
  ⟨(-91785960),(-39690518),(-7378544),16461810,18039793⟩,
  ⟨44702989,(-89451900),23243986,3223499,23466441⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_38:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((164770143/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_38_atoms freq0124 freq0124_injective (1:ℚ) (0:ℚ) (-1/4:ℚ) (164770143/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_39_atoms:List RationalAtom:=[⟨66293747,74867474,3225040,571793,3275337⟩,
  ⟨(-94741306),(-32001322),(-1828809),2756829,3308270⟩,
  ⟨56378093,82592435,16332017,(-1031671),16364570⟩,
  ⟨(-89280545),(-45044244),(-5378445),19187521,19927083⟩,
  ⟨39258852,(-91971420),19737097,3338319,20017427⟩,
  ⟨45009210,(-89298212),38577482,5859117,39019885⟩,
  ⟨55651708,83083615,32263819,120348,32264044⟩,
  ⟨(-79797270),60269356,(-2928200),(-30802256),30941127⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_39:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-3/16:ℚ):ℝ)) ((515993/312500:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_39_atoms freq0124 freq0124_injective (1:ℚ) (0:ℚ) (-3/16:ℚ) (515993/312500:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_40_atoms:List RationalAtom:=[⟨(-94741306),32001322,(-1828809),(-2756829),3308270⟩,
  ⟨66293747,(-74867474),3225040,(-571793),3275337⟩,
  ⟨39258852,91971420,19737097,(-3338319),20017427⟩,
  ⟨(-89280545),45044244,(-5378445),(-19187521),19927083⟩,
  ⟨56378093,(-82592435),16332017,1031671,16364570⟩,
  ⟨45009210,89298212,38577482,(-5859117),39019885⟩,
  ⟨(-79797270),(-60269356),(-2928200),30802256,30941127⟩,
  ⟨55651708,(-83083615),32263819,(-120348),32264044⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_40:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((0:ℚ):ℝ) ((3/16:ℚ):ℝ)) ((515993/312500:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_40_atoms freq0124 freq0124_injective (1:ℚ) (0:ℚ) (3/16:ℚ) (515993/312500:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_41_atoms:List RationalAtom:=[⟨37849997,92560128,22612421,(-5767827),23336440⟩,
  ⟨(-93217005),36202067,(-2076372),(-4684122),5123702⟩,
  ⟨(-75289147),(-65814466),738253,30188957,30197983⟩,
  ⟨41504280,90980186,12806819,(-1034788),12848557⟩,
  ⟨(-78784468),(-61587395),(-263487),1414095,1438434⟩,
  ⟨44702989,89451900,23243986,(-3223499),23466441⟩,
  ⟨(-91785960),39690518,(-7378544),(-16461810),18039793⟩,
  ⟨58809482,(-80879196),50316923,(-431006),50318769⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_41:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((0:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((164770143/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_41_atoms freq0124 freq0124_injective (1:ℚ) (0:ℚ) (1/4:ℚ) (164770143/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_42_atoms:List RationalAtom:=[⟨(-70710677),(-70710677),0,4187287,4187288⟩,
  ⟨49999999,(-86602539),1660273,0,1660274⟩,
  ⟨37849997,92560128,54134062,(-13808158),55867360⟩,
  ⟨(-75289147),(-65814466),802197,32803764,32813572⟩,
  ⟨66894138,(-74331513),23480965,(-4486658),23905770⟩,
  ⟨40693323,91345788,2285614,(-174378),2292257⟩,
  ⟨(-87953829),47582807,(-3227931),(-22649224),22878088⟩,
  ⟨54736080,(-83689671),20864821,4127368,21269131⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_42:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((0:ℚ):ℝ) ((5/16:ℚ):ℝ)) ((82436881/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_42_atoms freq0124 freq0124_injective (1:ℚ) (0:ℚ) (5/16:ℚ) (82436881/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_43_atoms:List RationalAtom:=[⟨(-70710677),(-70710677),0,17239190,17239191⟩,
  ⟨49999999,(-86602539),293208,0,293209⟩,
  ⟨37439219,92727043,58760487,(-14576881),60541559⟩,
  ⟨(-74301472),(-66927505),565736,11137715,11152074⟩,
  ⟨66975144,(-74258533),32894370,(-6346149),33500944⟩,
  ⟨(-87814318),47839786,(-2505171),(-19147988),19311172⟩,
  ⟨(-78979454),(-61337145),(-2422992),9255197,9567109⟩,
  ⟨54808911,(-83641992),12414361,2438915,12651667⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_43:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((0:ℚ):ℝ) ((3/8:ℚ):ℝ)) ((41064237/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_43_atoms freq0124 freq0124_injective (1:ℚ) (0:ℚ) (3/8:ℚ) (41064237/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_44_atoms:List RationalAtom:=[⟨(-96592581),25881904,(-162671),(-281755),325343⟩,
  ⟨(-86602539),(-49999999),(-4986952),8637653,9973903⟩,
  ⟨32692656,94504972,33333447,(-5794104),33833273⟩,
  ⟨68079943,(-73246986),42871065,(-9314874),43871348⟩,
  ⟨28967141,95712613,32821606,(-12018709),34952929⟩,
  ⟨(-92597838),37757647,(-3121505),(-6450854),7166402⟩,
  ⟨(-79087533),(-61197727),(-7983657),24371741,25646063⟩,
  ⟨57146268,(-82062803),7228668,850903,7278577⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_44:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((0:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((81523929/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_44_atoms freq0124 freq0124_injective (1:ℚ) (0:ℚ) (1/2:ℚ) (81523929/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_45_atoms:List RationalAtom:=[⟨25881904,96592581,19818237,(-11442065),22884130⟩,
  ⟨0,99999998,8993746,(-5192542),10385084⟩,
  ⟨(-96592581),25881904,(-6170317),(-10687303),12340635⟩,
  ⟨(-70710677),(-70710677),0,38553952,38553953⟩,
  ⟨49999999,(-86602539),1192777,0,1192778⟩,
  ⟨70710677,(-70710677),17872466,0,17872467⟩,
  ⟨32692656,94504972,32992957,(-5734919),33487677⟩,
  ⟨68079943,(-73246986),25300134,(-5497124),25890446⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_45:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((0:ℚ):ℝ) ((5/8:ℚ):ℝ)) ((40651797/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_45_atoms freq0124 freq0124_injective (1:ℚ) (0:ℚ) (5/8:ℚ) (40651797/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_46_atoms:List RationalAtom:=[⟨25881904,96592581,21537194,(-12434505),24869010⟩,
  ⟨0,99999998,1973891,(-1139626),2279253⟩,
  ⟨(-96592581),25881904,(-7942177),(-13756254),15884354⟩,
  ⟨49999999,(-86602539),1321643,0,1321644⟩,
  ⟨70710677,(-70710677),22340975,0,22340976⟩,
  ⟨23812542,97123439,35146712,(-10433847),36662741⟩,
  ⟨(-60264040),(-79801285),10136523,40514864,41763661⟩,
  ⟨69912266,(-71500172),15485240,(-2750631),15727640⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_46:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((0:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((160849297/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_46_atoms freq0124 freq0124_injective (1:ℚ) (0:ℚ) (3/4:ℚ) (160849297/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_47_atoms:List RationalAtom:=[⟨25881904,96592581,4224242,0,4224243⟩,
  ⟨25881904,96592581,18674007,(-10781443),21562886⟩,
  ⟨0,99999998,40652626,(-23470805),46941610⟩,
  ⟨(-99999998),0,(-720072),(-415734),831468⟩,
  ⟨(-96592581),(-25881904),(-3250319),0,3250320⟩,
  ⟨(-70710677),(-70710677),0,41372698,41372699⟩,
  ⟨70710677,(-70710677),28806605,0,28806606⟩,
  ⟨86602539,(-49999999),11612910,(-6704717),13409434⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_47:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((0:ℚ):ℝ) ((1:ℚ):ℝ)) ((32079857/20000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_47_atoms freq0124 freq0124_injective (1:ℚ) (0:ℚ) (1:ℚ) (32079857/20000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_48_atoms:List RationalAtom:=[⟨49999999,86602539,10199714,0,10199715⟩,
  ⟨(-70710677),70710677,0,(-19562662),19562663⟩,
  ⟨(-86602539),49999999,(-776470),(-1344885),1552940⟩,
  ⟨25881904,(-96592581),4308506,2487517,4975035⟩,
  ⟨66894138,74331513,39451471,7538245,40165206⟩,
  ⟨(-75289147),65814466,417937,(-17090444),17095554⟩,
  ⟨(-93217005),(-36202067),(-6426596),14497866,15858413⟩,
  ⟨37849997,(-92560128),52825438,13474363,54516836⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_48:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/16:ℚ):ℝ) ((-3/8:ℚ):ℝ)) ((163926381/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_48_atoms freq0124 freq0124_injective (1:ℚ) (1/16:ℚ) (-3/8:ℚ) (163926381/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_49_atoms:List RationalAtom:=[⟨49999999,86602539,19266363,0,19266364⟩,
  ⟨(-86602539),49999999,(-4493497),(-7782965),8986994⟩,
  ⟨(-96592581),25881904,(-1448008),(-836008),1672016⟩,
  ⟨49999999,(-86602539),341401,0,341402⟩,
  ⟨66894138,74331513,33763919,6451488,34374758⟩,
  ⟨(-75289147),65814466,630120,(-25767125),25774829⟩,
  ⟨(-93217005),(-36202067),(-5848758),13194312,14432528⟩,
  ⟨37849997,(-92560128),57788460,14740298,59638767⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_49:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/16:ℚ):ℝ) ((-5/16:ℚ):ℝ)) ((128506/78125:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_49_atoms freq0124 freq0124_injective (1:ℚ) (1/16:ℚ) (-5/16:ℚ) (128506/78125:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_50_atoms:List RationalAtom:=[⟨66293747,74867474,10799674,1914760,10968103⟩,
  ⟨40769280,(-91311913),24239227,7458988,25360928⟩,
  ⟨60937395,79288294,27731709,6299894,28438291⟩,
  ⟨34404764,(-93895217),9083377,1637437,9229786⟩,
  ⟨56454571,82540178,15518492,(-874628),15543120⟩,
  ⟨(-81231254),58322233,(-7682308),(-34527084),35371421⟩,
  ⟨(-89755426),(-44090398),(-4582848),14084028,14810886⟩,
  ⟨41834759,(-90828699),24892677,4006605,25213058⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_50:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/16:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((164935611/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_50_atoms freq0124 freq0124_injective (1:ℚ) (1/16:ℚ) (-1/4:ℚ) (164935611/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_51_atoms:List RationalAtom:=[⟨(-82277264),56837060,(-5838834),(-31176362),31718410⟩,
  ⟨40769280,(-91311913),24621522,7576629,25760914⟩,
  ⟨58526356,81084310,50468328,3612277,50597438⟩,
  ⟨(-72711238),68651842,296899,(-4040578),4051472⟩,
  ⟨(-87306122),(-48761057),(-2281238),13341462,13535090⟩,
  ⟨58852722,80847738,3231594,822489,3334620⟩,
  ⟨(-85315661),(-52165483),(-901399),5071685,5151166⟩,
  ⟨43094356,(-90237886),30403128,4792398,30778520⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_51:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/16:ℚ):ℝ) ((-3/16:ℚ):ℝ)) ((164927649/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_51_atoms freq0124 freq0124_injective (1:ℚ) (1/16:ℚ) (-3/16:ℚ) (164927649/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_52_atoms:List RationalAtom:=[⟨(-85966203),51086314,(-1319019),(-4876394),5051637⟩,
  ⟨58387593,81184288,41924348,3663110,42084075⟩,
  ⟨(-80092823),59876033,(-1052737),(-20551237),20578183⟩,
  ⟨45092512,(-89256176),39753715,5466434,40127793⟩,
  ⟨53004498,84796951,14458059,(-563562),14469039⟩,
  ⟨(-83442450),55112223,(-1298689),(-5741760),5886799⟩,
  ⟨(-89165366),(-45271813),(-8114288),19194953,20839576⟩,
  ⟨43127504,(-90222048),15648611,3408457,16015512⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_52:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/16:ℚ):ℝ) ((-1/8:ℚ):ℝ)) ((165052637/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_52_atoms freq0124 freq0124_injective (1:ℚ) (1/16:ℚ) (-1/8:ℚ) (165052637/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_53_atoms:List RationalAtom:=[⟨53214833,84665112,1194038,(-2770),1194042⟩,
  ⟨54494289,83847314,56481452,1924905,56514244⟩,
  ⟨(-84254587),53862456,(-5220924),(-26653710),27160234⟩,
  ⟨(-88399951),(-46748778),(-110596),316423,335194⟩,
  ⟨47626213,(-87930333),36931778,4807607,37243380⟩,
  ⟨(-82709252),56206576,(-465456),(-3489068),3519978⟩,
  ⟨(-87257779),(-48847514),(-6525074),20167670,21196970⟩,
  ⟨45758271,(-88916704),17714782,2928943,17955284⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_53:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/16:ℚ):ℝ) ((-1/16:ℚ):ℝ)) ((41279837/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_53_atoms freq0124 freq0124_injective (1:ℚ) (1/16:ℚ) (-1/16:ℚ) (41279837/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_54_atoms:List RationalAtom:=[⟨48880961,87239047,5948668,(-194555),5951849⟩,
  ⟨(-86659035),49902017,(-4006496),(-19121069),19536307⟩,
  ⟨(-84341418),(-53726389),(-6114494),24348994,25104991⟩,
  ⟨50283635,86438161,12959458,(-213293),12961214⟩,
  ⟨(-85775856),51405273,(-1599795),(-8344315),8496290⟩,
  ⟨51136285,(-85936488),20223445,1905198,20312989⟩,
  ⟨49446051,86920007,40712807,(-1448115),40738553⟩,
  ⟨51883917,(-85487185),31876407,3067155,32023629⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_54:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/16:ℚ):ℝ) ((1/16:ℚ):ℝ)) ((165125839/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_54_atoms freq0124 freq0124_injective (1:ℚ) (1/16:ℚ) (1/16:ℚ) (165125839/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_55_atoms:List RationalAtom:=[⟨49999999,(-86602539),263092,0,263093⟩,
  ⟨(-92359901),38335993,(-4546961),(-8629407),9754052⟩,
  ⟨43544779,90021396,2215496,(-267184),2231549⟩,
  ⟨(-83886110),54434549,(-620271),(-17165418),17176622⟩,
  ⟨51331865,(-85819807),34424499,4083073,34665799⟩,
  ⟨46953587,88291337,58146898,(-3909487),58278177⟩,
  ⟨(-83114246),(-55605951),(-5825657),26171199,26811750⟩,
  ⟨59072449,(-80687331),15942903,(-282776),15945411⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_55:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ)) ((82563239/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_55_atoms freq0124 freq0124_injective (1:ℚ) (1/16:ℚ) (1/8:ℚ) (82563239/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_56_atoms:List RationalAtom:=[⟨59154936,(-80626876),10763301,736002,10788436⟩,
  ⟨42285601,90619686,32342567,(-4079485),32598832⟩,
  ⟨(-90685950),42143304,(-5949749),(-19168577),20070722⟩,
  ⟨64055637,(-76791112),7421071,(-1628712),7597697⟩,
  ⟨46146857,88715653,30306248,(-1641973),30350696⟩,
  ⟨(-86987560),49327111,(-832589),(-3822354),3911981⟩,
  ⟨(-83086918),(-55646776),(-6591935),26129296,26947982⟩,
  ⟨51843307,(-85511819),32541087,3475802,32726191⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_56:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/16:ℚ):ℝ) ((3/16:ℚ):ℝ)) ((164992557/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_56_atoms freq0124 freq0124_injective (1:ℚ) (1/16:ℚ) (3/16:ℚ) (164992557/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_57_atoms:List RationalAtom:=[⟨(-86602539),(-49999999),(-5666864),9815296,11333728⟩,
  ⟨(-93217005),36202067,(-5364594),(-12102077),13237792⟩,
  ⟨40693323,91345788,25127508,(-1917074),25200533⟩,
  ⟨(-78967641),(-61352354),(-1766277),6663920,6894024⟩,
  ⟨43787090,89903784,40019593,(-4735225),40298762⟩,
  ⟨(-89030076),45537294,(-1886556),(-6950315),7201804⟩,
  ⟨(-80572590),(-59228856),(-1399438),9399514,9503121⟩,
  ⟨57693551,(-81678968),50936627,(-174038),50936925⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_57:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/16:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((32921341/20000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_57_atoms freq0124 freq0124_injective (1:ℚ) (1/16:ℚ) (1/4:ℚ) (32921341/20000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_58_atoms:List RationalAtom:=[⟨37439219,92727043,33178019,(-8230566),34183669⟩,
  ⟨(-92830357),37182314,(-5751041),(-14262401),15378250⟩,
  ⟨(-74301472),(-66927505),1401754,27596493,27632071⟩,
  ⟨66975144,(-74258533),15484147,(-2987280),15769676⟩,
  ⟨41120582,91154250,27939619,(-1813929),27998441⟩,
  ⟨(-87814318),47839786,(-1255936),(-9599606),9681416⟩,
  ⟨(-78979454),(-61337145),(-896195),3423231,3538599⟩,
  ⟨54808911,(-83641992),29899633,5874057,30471177⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_58:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/16:ℚ):ℝ) ((5/16:ℚ):ℝ)) ((4116333/2500000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_58_atoms freq0124 freq0124_injective (1:ℚ) (1/16:ℚ) (5/16:ℚ) (4116333/2500000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_59_atoms:List RationalAtom:=[⟨49999999,86602539,13576178,0,13576179⟩,
  ⟨(-86602539),(-49999999),(-13370711),23158751,26741423⟩,
  ⟨(-70710677),(-70710677),0,2877135,2877136⟩,
  ⟨32692656,94504972,53615767,(-9319628),54419721⟩,
  ⟨68079943,(-73246986),31734541,(-6895169),32474982⟩,
  ⟨39196442,91998036,1827646,(-491918),1892690⟩,
  ⟨(-92422254),38185422,(-6141568),(-12100868),13570183⟩,
  ⟨56494641,(-82512757),18758149,2771697,18961816⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_59:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/16:ℚ):ℝ) ((3/8:ℚ):ℝ)) ((3290283/2000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_59_atoms freq0124 freq0124_injective (1:ℚ) (1/16:ℚ) (3/8:ℚ) (3290283/2000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_60_atoms:List RationalAtom:=[⟨49999999,86602539,28418904,0,28418905⟩,
  ⟨49999999,(-86602539),1738026,0,1738027⟩,
  ⟨64444480,76465080,12763610,2556325,13017087⟩,
  ⟨(-83205094),55469919,(-3142591),(-33768332),33914247⟩,
  ⟨(-85419064),(-51995991),(-4870167),21560113,22103326⟩,
  ⟨38938123,(-92107666),14997124,4035234,15530514⟩,
  ⟨56709094,82365516,15872158,(-85173),15872387⟩,
  ⟨48435155,(-87487344),34222935,5701833,34694671⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_60:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ)) ((5165287/3125000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_60_atoms freq0124 freq0124_injective (1:ℚ) (3/32:ℚ) (-1/16:ℚ) (5165287/3125000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_61_atoms:List RationalAtom:=[⟨49999999,86602539,29357834,0,29357835⟩,
  ⟨49999999,(-86602539),434312,0,434313⟩,
  ⟨(-83205094),55469919,(-3019680),(-32447609),32587817⟩,
  ⟨59740190,80194197,1904726,586433,1992959⟩,
  ⟨(-86337394),(-50456457),(-6053267),21778441,22604038⟩,
  ⟨50266206,(-86448298),38825107,5640157,39232644⟩,
  ⟨57438967,81858199,26684840,1355485,26719245⟩,
  ⟨37938459,(-92523905),11866129,3087093,12261124⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_61:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/32:ℚ):ℝ) ((-1/32:ℚ):ℝ)) ((165189991/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_61_atoms freq0124 freq0124_injective (1:ℚ) (3/32:ℚ) (-1/32:ℚ) (165189991/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_62_atoms:List RationalAtom:=[⟨49999999,86602539,34151336,0,34151337⟩,
  ⟨49999999,(-86602539),30228,0,30229⟩,
  ⟨(-83230522),55431758,(-1417608),(-22790792),22834838⟩,
  ⟨(-84957639),(-52746556),(-5861226),23461330,24182390⟩,
  ⟨52004482,(-85413895),40730142,5002384,41036183⟩,
  ⟨57356624,81915916,23689034,1575230,23741350⟩,
  ⟨(-79773025),60301443,(-700654),(-9536694),9562398⟩,
  ⟨41065519,(-91179070),9378748,2288542,9653929⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_62:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/32:ℚ):ℝ) ((0:ℚ):ℝ)) ((16519267/10000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_62_atoms freq0124 freq0124_injective (1:ℚ) (3/32:ℚ) (0:ℚ) (16519267/10000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_63_atoms:List RationalAtom:=[⟨49999999,86602539,60171005,0,60171006⟩,
  ⟨(-70710677),70710677,0,(-981633),981634⟩,
  ⟨25881904,(-96592581),1987311,1147374,2294749⟩,
  ⟨49999999,(-86602539),4668826,0,4668827⟩,
  ⟨(-83230522),55431758,(-1724065),(-27717677),27771245⟩,
  ⟨(-91155904),(-41116916),(-1921056),2904592,3482401⟩,
  ⟨(-89246626),(-45111410),(-7988339),19074040,20679279⟩,
  ⟨51957388,(-85442550),44806318,5573304,45151610⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_63:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/32:ℚ):ℝ) ((1/32:ℚ):ℝ)) ((41300191/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_63_atoms freq0124 freq0124_injective (1:ℚ) (3/32:ℚ) (1/32:ℚ) (41300191/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_64_atoms:List RationalAtom:=[⟨49999999,86602539,61558835,0,61558836⟩,
  ⟨49999999,(-86602539),10341558,0,10341559⟩,
  ⟨(-83230522),55431758,(-1595510),(-25650907),25700481⟩,
  ⟨(-93318692),35939134,(-525992),(-978118),1110578⟩,
  ⟨(-91155904),(-41116916),(-9862881),14912448,17878969⟩,
  ⟨60627753,(-79525311),4376233,98241,4377336⟩,
  ⟨(-81192654),(-58375958),(-1198061),6810540,6915115⟩,
  ⟨51466505,(-85739130),36905818,4807797,37217662⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_64:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/32:ℚ):ℝ) ((1/16:ℚ):ℝ)) ((33020111/20000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_64_atoms freq0124 freq0124_injective (1:ℚ) (3/32:ℚ) (1/16:ℚ) (33020111/20000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_65_atoms:List RationalAtom:=[⟨86602539,49999999,3122657,1802867,3605734⟩,
  ⟨70710677,70710677,24404136,0,24404137⟩,
  ⟨70710677,70710677,9801280,5658772,11317544⟩,
  ⟨(-49999999),86602539,22642419,(-39217819),45284838⟩,
  ⟨(-70710677),70710677,0,(-6728949),6728950⟩,
  ⟨(-96592581),(-25881904),(-7766353),13451718,15532707⟩,
  ⟨25881904,(-96592581),4436719,0,4436720⟩,
  ⟨25881904,(-96592581),43359142,25033413,50066825⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_65:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((161377471/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_65_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (-3/4:ℚ) (161377471/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_66_atoms:List RationalAtom:=[⟨70710677,70710677,21907847,0,21907848⟩,
  ⟨70710677,70710677,23242502,13419065,26838130⟩,
  ⟨(-49999999),86602539,3523087,(-6102166),7046175⟩,
  ⟨(-70710677),70710677,0,(-39482521),39482522⟩,
  ⟨(-96592581),(-25881904),(-2264709),3922590,4529418⟩,
  ⟨(-86602539),(-49999999),0,2810901,2810902⟩,
  ⟨25881904,(-96592581),9541531,0,9541532⟩,
  ⟨25881904,(-96592581),44049742,25432130,50864261⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_66:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((-5/8:ℚ):ℝ)) ((40755201/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_66_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (-5/8:ℚ) (40755201/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_67_atoms:List RationalAtom:=[⟨(-86602539),49999999,(-7207677),(-12484063),14415355⟩,
  ⟨(-96592581),(-25881904),(-1636136),2833870,3272272⟩,
  ⟨(-86602539),(-49999999),0,7778606,7778607⟩,
  ⟨25881904,(-96592581),35712395,20618561,41237122⟩,
  ⟨49999999,(-86602539),5008664,0,5008665⟩,
  ⟨68079943,73246986,46807576,10170185,47899706⟩,
  ⟨(-61988246),78469465,11153046,(-30683567),32647691⟩,
  ⟨32692656,(-94504972),10162132,1766407,10314511⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_67:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((40643487/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_67_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (-1/2:ℚ) (40643487/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_68_atoms:List RationalAtom:=[⟨70710677,70710677,4190918,2419628,4839256⟩,
  ⟨49999999,86602539,7569403,0,7569404⟩,
  ⟨(-49999999),86602539,1605475,(-2780765),3210951⟩,
  ⟨25881904,(-96592581),16772556,9683640,19367280⟩,
  ⟨66894138,74331513,38945751,7441614,39650336⟩,
  ⟨(-75289147),65814466,937613,(-38341269),38352732⟩,
  ⟨(-93217005),(-36202067),(-5547808),12515392,13689895⟩,
  ⟨37849997,(-92560128),35526091,9061760,36663588⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_68:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((-3/8:ℚ):ℝ)) ((81671731/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_68_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (-3/8:ℚ) (81671731/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_69_atoms:List RationalAtom:=[⟨70710677,70710677,7020938,4053540,8107081⟩,
  ⟨49999999,86602539,10781243,0,10781244⟩,
  ⟨(-96592581),(-25881904),(-6457173),3728050,7456101⟩,
  ⟨25881904,(-96592581),4487516,2590869,5181738⟩,
  ⟨66894138,74331513,36141379,6905765,36795229⟩,
  ⟨(-75289147),65814466,899279,(-36773690),36784685⟩,
  ⟨(-93217005),(-36202067),(-2976782),6715372,7345574⟩,
  ⟨37849997,(-92560128),50103598,12780094,51707846⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_69:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((-5/16:ℚ):ℝ)) ((164159519/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_69_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (-5/16:ℚ) (164159519/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_70_atoms:List RationalAtom:=[⟨25881904,(-96592581),440917,254563,509127⟩,
  ⟨66016962,75111652,7174076,1239048,7280289⟩,
  ⟨58249231,81283619,18176561,1176077,18214570⟩,
  ⟨(-82230838),56904208,(-7925725),(-36583229),37431936⟩,
  ⟨(-90838399),(-41813693),(-4363713),9718857,10653553⟩,
  ⟨38779712,(-92174473),53473923,14295223,55351729⟩,
  ⟨63525849,77229956,31243517,9244044,32582353⟩,
  ⟨28851919,(-95747409),1780445,655416,1897250⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_70:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((163920829/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_70_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (-1/4:ℚ) (163920829/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_71_atoms:List RationalAtom:=[⟨49999999,86602539,19566593,0,19566594⟩,
  ⟨25881904,(-96592581),987142,569927,1139854⟩,
  ⟨66000367,75126235,31935697,5527750,32410566⟩,
  ⟨(-81511518),57929890,(-1825706),(-37768797),37812898⟩,
  ⟨43839206,(-89878382),2156514,820577,2307358⟩,
  ⟨61330765,78984409,4343826,1158775,4495730⟩,
  ⟨(-87826744),(-47816970),(-4815720),16874151,17547882⟩,
  ⟨38821355,(-92156942),47651655,12817618,49345431⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_71:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((-3/16:ℚ):ℝ)) ((164626331/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_71_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (-3/16:ℚ) (164626331/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_72_atoms:List RationalAtom:=[⟨(-81765184),57571298,(-409211),(-7833146),7843828⟩,
  ⟨58372102,81195426,14614697,1345277,14676483⟩,
  ⟨54456109,83872116,20699036,1127226,20729707⟩,
  ⟨(-81248735),58297879,(-2093187),(-26843561),26925048⟩,
  ⟨43761929,(-89916034),41432501,8844753,42366046⟩,
  ⟨59891942,80080927,22546047,4139623,22922930⟩,
  ⟨(-90129650),(-43320270),(-7335924),16312401,17886034⟩,
  ⟨41400967,(-91027246),10546041,2907426,10939475⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_72:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((-1/8:ℚ):ℝ)) ((5134049/3125000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_72_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (-1/8:ℚ) (5134049/3125000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_73_atoms:List RationalAtom:=[⟨49999999,86602539,22880698,0,22880699⟩,
  ⟨(-86602539),49999999,(-589543),(-1021119),1179087⟩,
  ⟨(-83205094),55469919,(-2884085),(-30990590),31124502⟩,
  ⟨(-96809175),(-25059593),(-3823444),3078929,4909026⟩,
  ⟨38938123,(-92107666),14403805,3875592,14916093⟩,
  ⟨58058625,81419873,37041013,5372652,37428626⟩,
  ⟨(-88124831),(-47265354),(-4630575),13372359,14151404⟩,
  ⟨48296985,(-87563696),37602131,6312177,38128256⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_73:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ)) ((10294857/6250000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_73_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (-1/16:ℚ) (10294857/6250000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_74_atoms:List RationalAtom:=[⟨49999999,86602539,39051932,0,39051933⟩,
  ⟨25881904,(-96592581),3771596,2177532,4355064⟩,
  ⟨64444480,76465080,15198520,3043995,15500353⟩,
  ⟨(-83205094),55469919,(-3164363),(-34002284),34149210⟩,
  ⟨44251847,(-89675937),1068584,397115,1139988⟩,
  ⟨59321347,80504518,4571953,1453097,4797317⟩,
  ⟨(-85775427),(-51405989),(-5261799),20092484,20770038⟩,
  ⟨49607057,(-86828219),44763576,6838061,45282854⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_74:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((-1/32:ℚ):ℝ)) ((6601871/4000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_74_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (-1/32:ℚ) (6601871/4000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_75_atoms:List RationalAtom:=[⟨49999999,86602539,2996702,0,2996703⟩,
  ⟨49936213,(-86639334),48486302,7115552,49005639⟩,
  ⟨53670461,84377018,54375632,4240374,54540720⟩,
  ⟨(-82523008),56479667,(-2548958),(-31314543),31418113⟩,
  ⟨(-88045722),(-47412556),(-8252246),18662183,20405310⟩,
  ⟨52712063,84979045,3137851,74957,3138747⟩,
  ⟨(-86857894),(-49555079),(-276774),841517,885864⟩,
  ⟨45760701,(-88915453),2081491,379959,2115887⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_75:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((0:ℚ):ℝ)) ((82253499/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_75_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (0:ℚ) (82253499/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_76_atoms:List RationalAtom:=[⟨49999999,86602539,54337749,0,54337750⟩,
  ⟨(-86602539),49999999,0,(-2574605),2574606⟩,
  ⟨(-83230522),55431758,(-1625826),(-26138306),26188822⟩,
  ⟨(-94184248),(-33605462),(-9444321),11015882,14510164⟩,
  ⟨44657714,(-89474511),933085,338621,992629⟩,
  ⟨56425116,82560316,7604047,2178827,7910046⟩,
  ⟨(-83387441),(-55195419),(-1566603),7846451,8001315⟩,
  ⟨49884765,(-86668967),49761869,7333131,50299289⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_76:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((1/32:ℚ):ℝ)) ((82407319/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_76_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (1/32:ℚ) (82407319/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_77_atoms:List RationalAtom:=[⟨49999999,86602539,61849946,0,61849947⟩,
  ⟨(-86602539),49999999,0,(-6310499),6310500⟩,
  ⟨(-80670928),59094848,1563628,(-14647430),14730654⟩,
  ⟨(-89757769),(-44085627),(-10505249),19268675,21946346⟩,
  ⟨58865636,(-80838335),3073718,112579,3075779⟩,
  ⟨(-85111208),52498399,(-1164612),(-7830440),7916572⟩,
  ⟨(-81530310),(-57903438),(-572003),2543870,2607387⟩,
  ⟨49429871,(-86929209),45754573,6863245,46266458⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_77:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((1/16:ℚ):ℝ)) ((164703659/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_77_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (1/16:ℚ) (164703659/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_78_atoms:List RationalAtom:=[⟨(-82942566),(-55861707),(-1762049),7056467,7273139⟩,
  ⟨53063284,(-84760177),32114561,4377622,32411551⟩,
  ⟨48936714,87207784,16165704,630649,16178001⟩,
  ⟨51646930,(-85630568),7214714,830692,7262379⟩,
  ⟨48143233,87648324,46811088,(-297194),46812032⟩,
  ⟨(-87202589),48945972,(-5263945),(-28864997),29341050⟩,
  ⟨(-83749559),(-54644405),(-4200886),15482178,16041985⟩,
  ⟨53980283,(-84179146),8920814,784582,8955250⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_78:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((1/8:ℚ):ℝ)) ((82137703/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_78_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (1/8:ℚ) (82137703/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_79_atoms:List RationalAtom:=[⟨49999999,86602539,28290701,0,28290702⟩,
  ⟨(-86602539),49999999,0,(-16177235),16177236⟩,
  ⟨49999999,(-86602539),5737740,0,5737741⟩,
  ⟨(-89446926),44712941,(-4591963),(-15965452),16612700⟩,
  ⟨53844034,(-84266361),37277910,7982097,38122913⟩,
  ⟨42423264,90555322,32013544,(-3314689),32184689⟩,
  ⟨(-75530603),(-65537224),1166743,27493935,27518681⟩,
  ⟨66214449,(-74937616),105325,(-18656),106965⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_79:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ)) ((41187911/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_79_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (3/16:ℚ) (41187911/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_80_atoms:List RationalAtom:=[⟨49999999,86602539,22613531,0,22613532⟩,
  ⟨(-86602539),(-49999999),(-13182958),22833554,26365917⟩,
  ⟨53844034,(-84266361),2292968,490980,2344945⟩,
  ⟨42423264,90555322,5021476,(-519925),5048321⟩,
  ⟨(-91555671),40218885,(-1383506),(-5020516),5207655⟩,
  ⟨39996599,91652996,40321235,(-2792809),40417840⟩,
  ⟨(-87438473),48523325,(-1838497),(-15777780),15884534⟩,
  ⟨57750270,(-81638875),46155753,786496,46162454⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_80:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((32809043/20000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_80_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (1/4:ℚ) (32809043/20000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_81_atoms:List RationalAtom:=[⟨49999999,86602539,30899769,0,30899770⟩,
  ⟨(-86602539),49999999,0,(-29574643),29574644⟩,
  ⟨(-86602539),(-49999999),(-201930),349753,403860⟩,
  ⟨(-70710677),(-70710677),0,33063561,33063562⟩,
  ⟨70710677,(-70710677),4532878,0,4532879⟩,
  ⟨53286101,(-84620275),20250889,4448662,20733768⟩,
  ⟨39191060,92000328,30563395,(-6137056),31173460⟩,
  ⟨65854425,(-75254198),13954998,(-2150276),14119691⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_81:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((5/16:ℚ):ℝ)) ((20562707/12500000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_81_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (5/16:ℚ) (20562707/12500000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_82_atoms:List RationalAtom:=[⟨49999999,86602539,26099956,0,26099957⟩,
  ⟨(-86602539),49999999,0,(-28331102),28331103⟩,
  ⟨(-70710677),(-70710677),0,34599071,34599072⟩,
  ⟨70710677,(-70710677),13769308,0,13769309⟩,
  ⟨29507001,95547562,13567893,(-3041671),13904657⟩,
  ⟨54455536,(-83872488),16066304,3043854,16352100⟩,
  ⟨38918112,92116123,22213986,(-4650836),22695627⟩,
  ⟨67180993,(-74072355),8282553,(-1619316),8439365⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_82:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((3/8:ℚ):ℝ)) ((20523901/12500000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_82_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (3/8:ℚ) (20523901/12500000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_83_atoms:List RationalAtom:=[⟨49999999,86602539,17193854,0,17193855⟩,
  ⟨(-86602539),49999999,0,(-13101357),13101358⟩,
  ⟨(-96592581),25881904,(-5285972),(-9155571),10571944⟩,
  ⟨(-70710677),(-70710677),0,32243018,32243019⟩,
  ⟨70710677,(-70710677),23534661,0,23534662⟩,
  ⟨70710677,(-70710677),2784231,(-1607476),3214953⟩,
  ⟨29507001,95547562,48549553,(-10883914),49754585⟩,
  ⟨54455536,(-83872488),13223673,2505301,13458903⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_83:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((32614659/20000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_83_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (1/2:ℚ) (32614659/20000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_84_atoms:List RationalAtom:=[⟨49999999,86602539,6319482,0,6319483⟩,
  ⟨25881904,96592581,31505567,0,31505568⟩,
  ⟨25881904,96592581,27043651,(-15613659),31227319⟩,
  ⟨(-86602539),49999999,0,(-17035285),17035286⟩,
  ⟨(-96592581),25881904,(-2176326),(-3769507),4352652⟩,
  ⟨(-70710677),(-70710677),0,35419481,35419482⟩,
  ⟨49999999,(-86602539),1730268,998970,1997942⟩,
  ⟨70710677,(-70710677),35577358,0,35577359⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_84:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((5/8:ℚ):ℝ)) ((163435111/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_84_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (5/8:ℚ) (163435111/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_85_atoms:List RationalAtom:=[⟨25881904,96592581,35585045,0,35585046⟩,
  ⟨25881904,96592581,24391136,(-14082229),28164458⟩,
  ⟨0,99999998,9349137,(-5397727),10795454⟩,
  ⟨(-96592581),25881904,(-7255856),(-12567512),14511713⟩,
  ⟨(-99999998),0,(-1349704),(-779252),1558504⟩,
  ⟨(-70710677),(-70710677),0,31833865,31833866⟩,
  ⟨49999999,(-86602539),1719675,992855,1985710⟩,
  ⟨70710677,(-70710677),37560567,0,37560568⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_85:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/8:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((32399067/20000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_85_atoms freq0124 freq0124_injective (1:ℚ) (1/8:ℚ) (3/4:ℚ) (32399067/20000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_86_atoms:List RationalAtom:=[⟨49999999,86602539,14640751,0,14640752⟩,
  ⟨49999999,(-86602539),4264734,0,4264735⟩,
  ⟨65648941,75433522,10674597,1914729,10844963⟩,
  ⟨(-81765184),57571298,(-2046633),(-39176781),39230204⟩,
  ⟨43924470,(-89836744),20206345,7651515,21606529⟩,
  ⟨60913940,79306315,32903888,8966892,34103827⟩,
  ⟨(-87419985),(-48556624),(-3963306),14369693,14906236⟩,
  ⟨38846491,(-92146349),23319624,6273951,24148858⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_86:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ)) ((40936531/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_86_atoms freq0124 freq0124_injective (1:ℚ) (3/16:ℚ) (-1/8:ℚ) (40936531/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_87_atoms:List RationalAtom:=[⟨49999999,86602539,20925797,0,20925798⟩,
  ⟨49999999,(-86602539),13670554,0,13670555⟩,
  ⟨64444480,76465080,16711401,3346998,17043278⟩,
  ⟨(-83205094),55469919,(-3517255),(-37794244),37957555⟩,
  ⟨44251847,(-89675937),28996896,10776037,30934495⟩,
  ⟨58359813,81204260,22086682,6764516,23099355⟩,
  ⟨(-84556750),(-53386849),(-3236129),15733709,16063068⟩,
  ⟨38970591,(-92093934),4362054,1172984,4517014⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_87:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/16:ℚ):ℝ) ((-1/16:ℚ):ℝ)) ((32842227/20000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_87_atoms freq0124 freq0124_injective (1:ℚ) (3/16:ℚ) (-1/16:ℚ) (32842227/20000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_88_atoms:List RationalAtom:=[⟨49999999,86602539,54186565,0,54186566⟩,
  ⟨(-70710677),70710677,9773824,(-16928759),19547648⟩,
  ⟨(-86602539),49999999,0,(-7552583),7552584⟩,
  ⟨49999999,(-86602539),17977857,0,17977858⟩,
  ⟨63013363,77648668,7417595,1698260,7609521⟩,
  ⟨(-83230522),55431758,(-332261),(-5341737),5352061⟩,
  ⟨(-94184248),(-33605462),(-15785862),18412673,24253247⟩,
  ⟨44657714,(-89474511),26762282,9712147,28470082⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_88:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/16:ℚ):ℝ) ((0:ℚ):ℝ)) ((32989917/20000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_88_atoms freq0124 freq0124_injective (1:ℚ) (3/16:ℚ) (0:ℚ) (32989917/20000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_89_atoms:List RationalAtom:=[⟨49999999,86602539,48882638,0,48882639⟩,
  ⟨(-86602539),49999999,0,(-18637223),18637224⟩,
  ⟨(-86602539),(-49999999),(-5106257),8844296,10212514⟩,
  ⟨49999999,(-86602539),21256308,0,21256309⟩,
  ⟨60516613,79609918,14914976,4189743,15492271⟩,
  ⟨(-80670928),59094848,1371629,(-12848863),12921867⟩,
  ⟨(-89757769),(-44085627),(-5477835),10047417,11443657⟩,
  ⟨45376365,(-89112205),24158540,8404630,25578758⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_89:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/16:ℚ):ℝ) ((1/16:ℚ):ℝ)) ((164425259/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_89_atoms freq0124 freq0124_injective (1:ℚ) (3/16:ℚ) (1/16:ℚ) (164425259/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_90_atoms:List RationalAtom:=[⟨49999999,86602539,61521410,0,61521411⟩,
  ⟨(-70710677),70710677,5905640,(-10228869),11811281⟩,
  ⟨(-86602539),49999999,0,(-22294569),22294570⟩,
  ⟨(-96592581),(-25881904),(-4120509),2378977,4757954⟩,
  ⟨25881904,(-96592581),4252159,2454985,4909971⟩,
  ⟨49999999,(-86602539),7289208,0,7289209⟩,
  ⟨(-81049804),(-58574131),(-3895997),21854180,22198739⟩,
  ⟨53898610,(-84231463),29048089,5835296,29628402⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_90:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/16:ℚ):ℝ) ((1/8:ℚ):ℝ)) ((5137861/3125000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_90_atoms freq0124 freq0124_injective (1:ℚ) (3/16:ℚ) (1/8:ℚ) (5137861/3125000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_91_atoms:List RationalAtom:=[⟨86602539,49999999,22883045,13211532,26423065⟩,
  ⟨70710677,70710677,7133484,4118519,8237038⟩,
  ⟨49999999,86602539,4050247,0,4050248⟩,
  ⟨(-49999999),86602539,30130241,(-52187108),60260482⟩,
  ⟨(-96592581),(-25881904),(-3489499),6043989,6978998⟩,
  ⟨(-25881904),(-96592581),3583802,6207326,7167604⟩,
  ⟨0,(-99999998),1722806,2983988,3445613⟩,
  ⟨25881904,(-96592581),33985875,19621754,39243509⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_91:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-1:ℚ):ℝ)) ((38951643/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_91_atoms freq0124 freq0124_injective (1:ℚ) (1/4:ℚ) (-1:ℚ) (38951643/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_92_atoms:List RationalAtom:=[⟨86602539,49999999,13184487,7612067,15224135⟩,
  ⟨70710677,70710677,2087595,0,2087596⟩,
  ⟨70710677,70710677,25409934,14670432,29340865⟩,
  ⟨(-49999999),86602539,15854010,(-27459951),31708021⟩,
  ⟨(-70710677),70710677,0,(-23579188),23579189⟩,
  ⟨(-96592581),(-25881904),(-1957152),3389887,3914305⟩,
  ⟨25881904,(-96592581),1484620,0,1484621⟩,
  ⟨25881904,(-96592581),43936506,25366753,50733507⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_92:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((79036129/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_92_atoms freq0124 freq0124_injective (1:ℚ) (1/4:ℚ) (-3/4:ℚ) (79036129/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_93_atoms:List RationalAtom:=[⟨86602539,49999999,10210810,5895214,11790428⟩,
  ⟨70710677,70710677,389678,0,389679⟩,
  ⟨70710677,70710677,35384192,20429073,40858146⟩,
  ⟨(-49999999),86602539,4837322,(-8378487),9674644⟩,
  ⟨(-70710677),70710677,0,(-41617678),41617679⟩,
  ⟨25881904,(-96592581),1415685,0,1415686⟩,
  ⟨25881904,(-96592581),41000896,23671878,47343757⟩,
  ⟨49999999,(-86602539),6761418,0,6761419⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_93:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-5/8:ℚ):ℝ)) ((159851451/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_93_atoms freq0124 freq0124_injective (1:ℚ) (1/4:ℚ) (-5/8:ℚ) (159851451/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_94_atoms:List RationalAtom:=[⟨70710677,70710677,29801971,17206176,34412352⟩,
  ⟨49999999,86602539,4621881,0,4621882⟩,
  ⟨(-70710677),70710677,0,(-33774896),33774897⟩,
  ⟨25881904,(-96592581),30184414,17426979,34853959⟩,
  ⟨77412651,63303089,14727034,6476446,16088191⟩,
  ⟨(-71028344),70391576,3711827,(-14446676),14915902⟩,
  ⟨(-97476299),(-22324218),(-1437552),2007006,2468731⟩,
  ⟨38593319,(-92252671),18390424,5104964,19085816⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_94:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((20027719/12500000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_94_atoms freq0124 freq0124_injective (1:ℚ) (1/4:ℚ) (-1/2:ℚ) (20027719/12500000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_95_atoms:List RationalAtom:=[⟨70710677,70710677,7299023,0,7299024⟩,
  ⟨70710677,70710677,39270472,22672818,45345636⟩,
  ⟨49999999,86602539,8419139,0,8419140⟩,
  ⟨(-70710677),70710677,0,(-13150195),13150196⟩,
  ⟨(-70710677),70710677,6189115,(-10719862),12378231⟩,
  ⟨(-86602539),49999999,(-10862181),(-18813850),21724363⟩,
  ⟨25881904,(-96592581),34660223,20011089,40022179⟩,
  ⟨49999999,(-86602539),15024209,0,15024210⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_95:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-3/8:ℚ):ℝ)) ((40840749/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_95_atoms freq0124 freq0124_injective (1:ℚ) (1/4:ℚ) (-3/8:ℚ) (40840749/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_96_atoms:List RationalAtom:=[⟨(-73864068),67409933,7698254,(-39128808),39878901⟩,
  ⟨(-77956926),62631600,148789,(-4643419),4645803⟩,
  ⟨35278710,(-93570360),2194328,1045290,2430578⟩,
  ⟨64809116,76156274,37297814,10278306,38688119⟩,
  ⟨(-92729032),(-37434291),(-1724305),3064959,3516704⟩,
  ⟨(-91823218),(-39604245),(-4350103),8142355,9231541⟩,
  ⟨64501895,76416655,17132783,5592647,18022485⟩,
  ⟨36948797,(-92923549),41602441,15648669,44448217⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_96:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((160862369/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_96_atoms freq0124 freq0124_injective (1:ℚ) (1/4:ℚ) (-1/4:ℚ) (160862369/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_97_atoms:List RationalAtom:=[⟨70710677,70710677,31634295,18264069,36528138⟩,
  ⟨49999999,86602539,28994896,0,28994897⟩,
  ⟨(-86602539),(-49999999),(-3154756),5464197,6309512⟩,
  ⟨25881904,(-96592581),11097076,6406900,12813800⟩,
  ⟨49999999,(-86602539),19964636,0,19964637⟩,
  ⟨(-83205094),55469919,(-3549839),(-38144375),38309199⟩,
  ⟨(-96809175),(-25059593),(-2064495),1662489,2650663⟩,
  ⟨44251847,(-89675937),17078187,6346720,18219367⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_97:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ)) ((163790229/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_97_atoms freq0124 freq0124_injective (1:ℚ) (1/4:ℚ) (-1/8:ℚ) (163790229/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_98_atoms:List RationalAtom:=[⟨49999999,86602539,33495173,0,33495174⟩,
  ⟨(-70710677),70710677,16356510,(-28330306),32713020⟩,
  ⟨25881904,(-96592581),4133878,2386695,4773391⟩,
  ⟨49999999,(-86602539),10965345,0,10965346⟩,
  ⟨63013363,77648668,25743403,5893956,26409497⟩,
  ⟨(-83230522),55431758,(-385448),(-6196823),6208800⟩,
  ⟨(-94184248),(-33605462),(-14862628),17335810,22834799⟩,
  ⟨44657714,(-89474511),24553767,8910668,26120634⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_98:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-1/16:ℚ):ℝ)) ((40880169/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_98_atoms freq0124 freq0124_injective (1:ℚ) (1/4:ℚ) (-1/16:ℚ) (40880169/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_99_atoms:List RationalAtom:=[⟨60516613,79609918,14347826,4030425,14903169⟩,
  ⟨(-80670928),59094848,3848803,(-36054013),36258863⟩,
  ⟨(-89757769),(-44085627),(-8477420),15549240,17710040⟩,
  ⟨45376365,(-89112205),20857832,7256331,22084010⟩,
  ⟨53306812,(-84607230),12177447,1260692,12242531⟩,
  ⟨54294735,83976671,47669627,6866499,48161626⟩,
  ⟨(-77214065),63545163,126760,(-985671),993789⟩,
  ⟨43292904,(-90142798),9449125,2076496,9674596⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_99:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((162028643/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_99_atoms freq0124 freq0124_injective (1:ℚ) (1/4:ℚ) (0:ℚ) (162028643/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_100_atoms:List RationalAtom:=[⟨70710677,70710677,14506950,8375591,16751183⟩,
  ⟨49999999,86602539,48869725,0,48869726⟩,
  ⟨(-70710677),70710677,5380270,(-9318901),10760541⟩,
  ⟨(-86602539),49999999,0,(-24547740),24547741⟩,
  ⟨(-86602539),(-49999999),(-10180980),17633975,20361961⟩,
  ⟨25881904,(-96592581),4056684,2342127,4684255⟩,
  ⟨49999999,(-86602539),27815182,0,27815183⟩,
  ⟨49999999,(-86602539),9552170,5514948,11029896⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_100:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((1/16:ℚ):ℝ)) ((164820503/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_100_atoms freq0124 freq0124_injective (1:ℚ) (1/4:ℚ) (1/16:ℚ) (164820503/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_101_atoms:List RationalAtom:=[⟨49999999,86602539,53327463,0,53327464⟩,
  ⟨(-70710677),70710677,12929099,(-22393857),25858199⟩,
  ⟨(-86602539),49999999,0,(-11457768),11457769⟩,
  ⟨(-96592581),(-25881904),(-4338942),2505089,5010179⟩,
  ⟨(-86602539),(-49999999),(-3017087),5225748,6034175⟩,
  ⟨57141134,82066378,7678517,3045967,8260602⟩,
  ⟨(-81049804),(-58574131),(-2815887),15795419,16044454⟩,
  ⟨53898610,(-84231463),36236837,7279400,36960764⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_101:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((1/8:ℚ):ℝ)) ((162953627/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_101_atoms freq0124 freq0124_injective (1:ℚ) (1/4:ℚ) (1/8:ℚ) (162953627/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_102_atoms:List RationalAtom:=[⟨56640597,(-82412635),12449816,1690575,12564075⟩,
  ⟨(-87152107),49035803,(-133835),(-2428201),2431887⟩,
  ⟨45901250,88842979,22269193,1488802,22318905⟩,
  ⟨(-88016878),47466081,(-2159025),(-22188718),22293511⟩,
  ⟨46827832,88358099,46617141,4037123,46791626⟩,
  ⟨(-88239062),47051754,(-554072),(-5979472),6005088⟩,
  ⟨(-82476632),(-56547368),(-6567505),19052294,20152470⟩,
  ⟨56346167,(-82614219),28078287,4327597,28409828⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_102:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((40241853/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_102_atoms freq0124 freq0124_injective (1:ℚ) (1/4:ℚ) (1/4:ℚ) (40241853/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_103_atoms:List RationalAtom:=[⟨49999999,86602539,45426707,0,45426708⟩,
  ⟨49999999,86602539,4401393,2541145,5082291⟩,
  ⟨25881904,96592581,17059881,0,17059882⟩,
  ⟨(-86602539),49999999,0,(-33551432),33551433⟩,
  ⟨(-70710677),(-70710677),0,28045213,28045214⟩,
  ⟨49999999,(-86602539),2018718,0,2018719⟩,
  ⟨49999999,(-86602539),5135658,2965074,5930148⟩,
  ⟨70710677,(-70710677),25957643,0,25957644⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_103:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ)) ((40768013/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_103_atoms freq0124 freq0124_injective (1:ℚ) (1/4:ℚ) (3/8:ℚ) (40768013/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_104_atoms:List RationalAtom:=[⟨(-86602539),49999999,0,(-13408090),13408091⟩,
  ⟨(-70710677),(-70710677),0,866344,866345⟩,
  ⟨30199604,95330916,42263087,(-9049543),43221092⟩,
  ⟨(-74826535),(-66339952),(-366757),1275149,1326845⟩,
  ⟨44892943,89356719,28375431,5076780,28826009⟩,
  ⟨(-89901601),43791572,489736,(-11861174),11871281⟩,
  ⟨(-78197402),(-62331099),(-6458623),23475060,24347326⟩,
  ⟨64420478,(-76485304),35697125,3625474,35880759⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_104:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((19968471/12500000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_104_atoms freq0124 freq0124_injective (1:ℚ) (1/4:ℚ) (1/2:ℚ) (19968471/12500000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_105_atoms:List RationalAtom:=[⟨49999999,86602539,18601689,0,18601690⟩,
  ⟨25881904,96592581,50825260,0,50825261⟩,
  ⟨25881904,96592581,7482525,(-4320038),8640076⟩,
  ⟨(-96592581),25881904,(-10219107),(-17700013),20438215⟩,
  ⟨(-99999998),0,(-3092082),(-1785214),3570429⟩,
  ⟨(-70710677),(-70710677),0,21571057,21571058⟩,
  ⟨49999999,(-86602539),3869762,2234208,4468417⟩,
  ⟨70710677,(-70710677),32531953,0,32531954⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_105:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((5/8:ℚ):ℝ)) ((80323557/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_105_atoms freq0124 freq0124_injective (1:ℚ) (1/4:ℚ) (5/8:ℚ) (80323557/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_106_atoms:List RationalAtom:=[⟨49999999,86602539,3621079,0,3621080⟩,
  ⟨25881904,96592581,60281854,0,60281855⟩,
  ⟨25881904,96592581,15204626,(-8778395),17556790⟩,
  ⟨(-96592581),25881904,(-3229698),(-5594001),6459396⟩,
  ⟨(-99999998),0,(-12874426),(-7433053),14866107⟩,
  ⟨(-70710677),(-70710677),0,18737022,18737023⟩,
  ⟨49999999,(-86602539),5314673,3068428,6136856⟩,
  ⟨70710677,(-70710677),31681892,0,31681893⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_106:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((159341017/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_106_atoms freq0124 freq0124_injective (1:ℚ) (1/4:ℚ) (3/4:ℚ) (159341017/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_107_atoms:List RationalAtom:=[⟨25881904,96592581,54719174,0,54719175⟩,
  ⟨25881904,96592581,12100373,(-6986154),13972308⟩,
  ⟨0,99999998,15161516,(-8753506),17507012⟩,
  ⟨(-99999998),0,(-5967675),(-3445439),6890878⟩,
  ⟨(-86602539),(-49999999),(-12566817),7255455,14510911⟩,
  ⟨(-70710677),(-70710677),0,11099000,11099001⟩,
  ⟨(-70710677),(-70710677),(-479572),830643,959144⟩,
  ⟨70710677,(-70710677),37033000,0,37033001⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_107:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((1:ℚ):ℝ)) ((78345723/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_107_atoms freq0124 freq0124_injective (1:ℚ) (1/4:ℚ) (1:ℚ) (78345723/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_108_atoms:List RationalAtom:=[⟨70710677,70710677,44359310,25610859,51221719⟩,
  ⟨49999999,86602539,12318635,0,12318636⟩,
  ⟨(-70710677),70710677,15808049,(-27380344),31616098⟩,
  ⟨(-86602539),49999999,(-5996318),(-10385927),11992636⟩,
  ⟨(-96592581),25881904,(-6956022),(-4016061),8032123⟩,
  ⟨25881904,(-96592581),25281801,14596455,29192910⟩,
  ⟨49999999,(-86602539),12456534,0,12456535⟩,
  ⟨49999999,(-86602539),2728011,1575018,3150036⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_108:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((79990353/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_108_atoms freq0124 freq0124_injective (1:ℚ) (3/8:ℚ) (-1/4:ℚ) (79990353/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_109_atoms:List RationalAtom:=[⟨70710677,70710677,40330612,23284890,46569780⟩,
  ⟨49999999,86602539,20524924,0,20524925⟩,
  ⟨(-70710677),70710677,8079823,(-13994664),16159647⟩,
  ⟨(-86602539),49999999,0,(-24967976),24967977⟩,
  ⟨(-99999998),0,(-5144290),0,5144291⟩,
  ⟨(-96592581),(-25881904),(-3477926),2007982,4015964⟩,
  ⟨25881904,(-96592581),23676732,13669768,27339536⟩,
  ⟨49999999,(-86602539),16010125,0,16010126⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_109:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/8:ℚ):ℝ) ((-1/8:ℚ):ℝ)) ((160732257/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_109_atoms freq0124 freq0124_injective (1:ℚ) (3/8:ℚ) (-1/8:ℚ) (160732257/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_110_atoms:List RationalAtom:=[⟨70710677,70710677,27537268,15898649,31797299⟩,
  ⟨49999999,86602539,29492993,0,29492994⟩,
  ⟨49999999,86602539,2148828,1240627,2481254⟩,
  ⟨(-70710677),70710677,16618377,(-28783873),33236754⟩,
  ⟨(-86602539),49999999,0,(-10918891),10918892⟩,
  ⟨(-86602539),(-49999999),(-9101351),15764002,18202702⟩,
  ⟨49999999,(-86602539),21526828,0,21526829⟩,
  ⟨49999999,(-86602539),11777056,6799487,13598974⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_110:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/8:ℚ):ℝ) ((0:ℚ):ℝ)) ((40313929/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_110_atoms freq0124 freq0124_injective (1:ℚ) (3/8:ℚ) (0:ℚ) (40313929/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_111_atoms:List RationalAtom:=[⟨70710677,70710677,16000149,9237690,18475381⟩,
  ⟨49999999,86602539,32617704,0,32617705⟩,
  ⟨49999999,86602539,19221159,11097341,22194683⟩,
  ⟨(-86602539),49999999,0,(-37203392),37203393⟩,
  ⟨(-86602539),(-49999999),(-5811805),10066342,11623611⟩,
  ⟨49999999,(-86602539),22779211,0,22779212⟩,
  ⟨49999999,(-86602539),11781442,6802019,13604038⟩,
  ⟨70710677,(-70710677),3412141,0,3412142⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_111:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/8:ℚ):ℝ) ((1/8:ℚ):ℝ)) ((8095509/5000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_111_atoms freq0124 freq0124_injective (1:ℚ) (3/8:ℚ) (1/8:ℚ) (8095509/5000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_112_atoms:List RationalAtom:=[⟨70710677,70710677,1688032,974586,1949172⟩,
  ⟨49999999,86602539,40384932,0,40384933⟩,
  ⟨49999999,86602539,28461825,16432443,32864885⟩,
  ⟨(-86602539),49999999,0,(-34352229),34352230⟩,
  ⟨(-86602539),(-49999999),(-6940225),12020823,13880451⟩,
  ⟨49999999,(-86602539),13481538,0,13481539⟩,
  ⟨49999999,(-86602539),8529273,4924378,9848757⟩,
  ⟨70710677,(-70710677),14394626,0,14394627⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_112:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/8:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((161156613/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_112_atoms freq0124 freq0124_injective (1:ℚ) (3/8:ℚ) (1/4:ℚ) (161156613/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_113_atoms:List RationalAtom:=[⟨(-49999999),86602539,14393249,(-24929839),28786499⟩,
  ⟨(-99999998),0,(-1061356),612774,1225549⟩,
  ⟨(-96592581),(-25881904),(-533300),923703,1066601⟩,
  ⟨0,(-99999998),2604398,1503650,3007300⟩,
  ⟨25881904,(-96592581),3658693,2112347,4224695⟩,
  ⟨84307197,53780071,29045395,25927338,38934071⟩,
  ⟨(-43280594),90148709,33207947,(-24708048),41391490⟩,
  ⟨13157609,(-99130605),18684975,18558074,26334966⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_113:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1:ℚ):ℝ)) ((72485597/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_113_atoms freq0124 freq0124_injective (1:ℚ) (1/2:ℚ) (-1:ℚ) (72485597/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_114_atoms:List RationalAtom:=[⟨86602539,49999999,9795482,5655424,11310849⟩,
  ⟨86602539,49999999,10321630,17877587,20643260⟩,
  ⟨70710677,70710677,14022125,8095678,16191356⟩,
  ⟨(-49999999),86602539,15008139,(-25994859),30016278⟩,
  ⟨(-49999999),86602539,20597516,(-11891981),23783963⟩,
  ⟨(-70710677),70710677,0,(-12887109),12887110⟩,
  ⟨0,(-99999998),1452728,2516198,2905456⟩,
  ⟨25881904,(-96592581),28802381,16629063,33258126⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_114:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((75498207/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_114_atoms freq0124 freq0124_injective (1:ℚ) (1/2:ℚ) (-3/4:ℚ) (75498207/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_115_atoms:List RationalAtom:=[⟨86602539,49999999,6293922,10901393,12587845⟩,
  ⟨70710677,70710677,25359331,14641217,29282434⟩,
  ⟨(-70710677),70710677,1893127,(-3278993),3786255⟩,
  ⟨(-96592581),(-25881904),(-879403),1523171,1758807⟩,
  ⟨25881904,(-96592581),29233817,16878152,33756305⟩,
  ⟨81684193,57686152,10068162,7302661,12437715⟩,
  ⟨(-63615714),77155949,25772130,(-48498361),54920795⟩,
  ⟨35227603,(-93589612),2258914,530760,2320431⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_115:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((9428163/6250000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_115_atoms freq0124 freq0124_injective (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (9428163/6250000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_116_atoms:List RationalAtom:=[⟨70710677,70710677,50599287,29213512,58427024⟩,
  ⟨49999999,86602539,1406027,0,1406028⟩,
  ⟨(-70710677),70710677,24777192,(-42915355),49554384⟩,
  ⟨(-86602539),49999999,(-123915),(-214626),247830⟩,
  ⟨(-96592581),25881904,(-6215588),(-3588571),7177143⟩,
  ⟨(-86602539),(-49999999),0,3578192,3578193⟩,
  ⟨25881904,(-96592581),24122009,13926848,27853697⟩,
  ⟨49999999,(-86602539),5434988,0,5434989⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_116:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((30735861/20000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_116_atoms freq0124 freq0124_injective (1:ℚ) (1/2:ℚ) (-1/4:ℚ) (30735861/20000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_117_atoms:List RationalAtom:=[⟨70710677,70710677,47207182,27255079,54510159⟩,
  ⟨49999999,86602539,5427469,0,5427470⟩,
  ⟨49999999,86602539,492366,284268,568536⟩,
  ⟨(-70710677),70710677,26112204,(-45227665),52224409⟩,
  ⟨(-86602539),(-49999999),(-6618210),11463077,13236421⟩,
  ⟨25881904,(-96592581),4808966,2776458,5552916⟩,
  ⟨49999999,(-86602539),16596555,0,16596556⟩,
  ⟨49999999,(-86602539),5973469,3448784,6897568⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_117:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1/8:ℚ):ℝ)) ((4844189/3125000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_117_atoms freq0124 freq0124_injective (1:ℚ) (1/2:ℚ) (-1/8:ℚ) (4844189/3125000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_118_atoms:List RationalAtom:=[⟨70710677,70710677,38668219,22325106,44650213⟩,
  ⟨49999999,86602539,5650391,0,5650392⟩,
  ⟨49999999,86602539,18570797,10721855,21443710⟩,
  ⟨(-70710677),70710677,5954404,(-10313331),11908809⟩,
  ⟨(-86602539),49999999,0,(-32713814),32713815⟩,
  ⟨(-86602539),(-49999999),(-2674894),4633052,5349788⟩,
  ⟨49999999,(-86602539),24569578,0,24569579⟩,
  ⟨49999999,(-86602539),9261505,5347132,10694265⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_118:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((0:ℚ):ℝ)) ((19622573/12500000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_118_atoms freq0124 freq0124_injective (1:ℚ) (1/2:ℚ) (0:ℚ) (19622573/12500000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_119_atoms:List RationalAtom:=[⟨70710677,70710677,28711468,16576574,33153148⟩,
  ⟨49999999,86602539,8872910,0,8872911⟩,
  ⟨49999999,86602539,29884088,17253586,34507173⟩,
  ⟨(-86602539),49999999,0,(-40699408),40699409⟩,
  ⟨(-86602539),(-49999999),(-2463265),4266500,4926530⟩,
  ⟨49999999,(-86602539),17859264,0,17859265⟩,
  ⟨49999999,(-86602539),4508091,2602748,5205496⟩,
  ⟨70710677,(-70710677),12627445,0,12627446⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_119:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1/8:ℚ):ℝ)) ((78925697/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_119_atoms freq0124 freq0124_injective (1:ℚ) (1/2:ℚ) (1/8:ℚ) (78925697/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_120_atoms:List RationalAtom:=[⟨70710677,70710677,14399351,8313469,16626939⟩,
  ⟨49999999,86602539,16640138,0,16640139⟩,
  ⟨49999999,86602539,39124754,22588687,45177375⟩,
  ⟨(-86602539),49999999,0,(-37848245),37848246⟩,
  ⟨(-86602539),(-49999999),(-3591685),6220981,7183371⟩,
  ⟨49999999,(-86602539),8561590,0,8561591⟩,
  ⟨49999999,(-86602539),1255922,725107,1450214⟩,
  ⟨70710677,(-70710677),23609929,0,23609930⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_120:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((157097827/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_120_atoms freq0124 freq0124_injective (1:ℚ) (1/2:ℚ) (1/4:ℚ) (157097827/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_121_atoms:List RationalAtom:=[⟨49999999,86602539,15570151,0,15570152⟩,
  ⟨49999999,86602539,41639283,24040451,48080903⟩,
  ⟨25881904,96592581,21503855,0,21503856⟩,
  ⟨(-86602539),49999999,0,(-9513680),9513681⟩,
  ⟨(-96592581),25881904,(-11024895),(-19095678),22049790⟩,
  ⟨(-86602539),(-49999999),(-183184),317284,366369⟩,
  ⟨(-70710677),(-70710677),0,4251622,4251623⟩,
  ⟨70710677,(-70710677),32494790,0,32494791⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_121:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((76915591/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_121_atoms freq0124 freq0124_injective (1:ℚ) (1/2:ℚ) (1/2:ℚ) (76915591/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_122_atoms:List RationalAtom:=[⟨49999999,86602539,3824396,0,3824397⟩,
  ⟨49999999,86602539,25141884,14515673,29031347⟩,
  ⟨25881904,96592581,57256747,0,57256748⟩,
  ⟨(-96592581),25881904,(-1405891),(-2435075),2811783⟩,
  ⟨(-96592581),25881904,0,(-4950246),4950247⟩,
  ⟨(-99999998),0,(-16217245),(-9363031),18726062⟩,
  ⟨(-70710677),(-70710677),0,2232678,2232679⟩,
  ⟨70710677,(-70710677),31400110,0,31400111⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_122:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((150233389/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_122_atoms freq0124 freq0124_injective (1:ℚ) (1/2:ℚ) (3/4:ℚ) (150233389/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_123_atoms:List RationalAtom:=[⟨49999999,86602539,7082805,4089259,8178519⟩,
  ⟨25881904,96592581,81216909,0,81216910⟩,
  ⟨(-86602539),49999999,2360935,(-4089259),4721870⟩,
  ⟨(-96592581),25881904,0,(-6158523),6158524⟩,
  ⟨(-96592581),(-25881904),(-8690185),0,8690186⟩,
  ⟨(-86602539),(-49999999),(-8178519),4721870,9443741⟩,
  ⟨(-70710677),(-70710677),0,1436653,1436654⟩,
  ⟨70710677,(-70710677),26208055,0,26208056⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_123:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1:ℚ):ℝ)) ((18256809/12500000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_123_atoms freq0124 freq0124_injective (1:ℚ) (1/2:ℚ) (1:ℚ) (18256809/12500000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_124_atoms:List RationalAtom:=[⟨96592581,25881904,3726667,6454777,7453335⟩,
  ⟨86602539,49999999,5147763,2972062,5944125⟩,
  ⟨86602539,49999999,13397460,23205081,26794920⟩,
  ⟨(-25881904),96592581,27294912,0,27294913⟩,
  ⟨(-49999999),86602539,18545223,(-32121268),37090446⟩,
  ⟨(-49999999),86602539,12909555,(-7453335),14906671⟩,
  ⟨25881904,(-96592581),6953343,0,6953344⟩,
  ⟨25881904,(-96592581),12025078,6942682,13885365⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_124:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-1:ℚ):ℝ)) ((140323133/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_124_atoms freq0124 freq0124_injective (1:ℚ) (3/4:ℚ) (-1:ℚ) (140323133/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_125_atoms:List RationalAtom:=[⟨96592581,25881904,1067226,1848489,2134452⟩,
  ⟨86602539,49999999,4773289,2755860,5511720⟩,
  ⟨86602539,49999999,19125783,33126828,38251567⟩,
  ⟨(-49999999),86602539,12163294,(-21067443),24326588⟩,
  ⟨(-49999999),86602539,41937634,(-24212704),48425409⟩,
  ⟨(-96592581),(-25881904),0,256166,256167⟩,
  ⟨25881904,(-96592581),8301267,0,8301268⟩,
  ⟨25881904,(-96592581),12631508,7292804,14585609⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_125:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((35448199/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_125_atoms freq0124 freq0124_injective (1:ℚ) (3/4:ℚ) (-3/4:ℚ) (35448199/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_126_atoms:List RationalAtom:=[⟨86602539,49999999,9043043,5221003,10442007⟩,
  ⟨86602539,49999999,6537742,11323702,13075485⟩,
  ⟨70710677,70710677,17391511,10040993,20081987⟩,
  ⟨(-49999999),86602539,62341326,(-35992782),71985564⟩,
  ⟨(-70710677),70710677,0,(-2151833),2151834⟩,
  ⟨(-70710677),70710677,487638,(-844614),975277⟩,
  ⟨(-96592581),(-25881904),(-7161182),12403530,14322364⟩,
  ⟨49999999,(-86602539),11359921,0,11359922⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_126:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((144394461/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_126_atoms freq0124 freq0124_injective (1:ℚ) (3/4:ℚ) (-1/2:ℚ) (144394461/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_127_atoms:List RationalAtom:=[⟨86602539,49999999,10680621,18499378,21361242⟩,
  ⟨70710677,70710677,24387139,14079921,28159843⟩,
  ⟨70710677,70710677,6366004,11026242,12732008⟩,
  ⟨(-49999999),86602539,12255634,(-7075793),14151587⟩,
  ⟨(-70710677),70710677,21990930,(-38089408),43981860⟩,
  ⟨(-70710677),70710677,619438,(-357633),715266⟩,
  ⟨(-86602539),(-49999999),0,1917293,1917294⟩,
  ⟨49999999,(-86602539),23700235,0,23700236⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_127:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((146719349/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_127_atoms freq0124 freq0124_injective (1:ℚ) (3/4:ℚ) (-1/4:ℚ) (146719349/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_128_atoms:List RationalAtom:=[⟨70710677,70710677,36239553,20922916,41845832⟩,
  ⟨70710677,70710677,10381998,17982147,20763996⟩,
  ⟨49999999,86602539,9784114,5648861,11297722⟩,
  ⟨(-70710677),70710677,7003548,(-12130501),14007097⟩,
  ⟨(-70710677),70710677,12130919,(-7003790),14007580⟩,
  ⟨(-86602539),49999999,0,(-22595444),22595445⟩,
  ⟨49999999,(-86602539),19568229,0,19568230⟩,
  ⟨70710677,(-70710677),4891639,(-2824189),5648379⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_128:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((74867147/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_128_atoms freq0124 freq0124_injective (1:ℚ) (3/4:ℚ) (0:ℚ) (74867147/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_129_atoms:List RationalAtom:=[⟨70710677,70710677,21144444,12207750,24415501⟩,
  ⟨49999999,86602539,40589504,23434361,46868723⟩,
  ⟨(-70710677),70710677,11858745,(-6846650),13693300⟩,
  ⟨(-86602539),49999999,0,(-26301553),26301554⟩,
  ⟨(-86602539),49999999,6046985,(-10473686),12093971⟩,
  ⟨(-70710677),(-70710677),5632362,9755537,11264724⟩,
  ⟨70710677,(-70710677),11652253,0,11652254⟩,
  ⟨70710677,(-70710677),3075707,(-1775760),3551521⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_129:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((29968313/20000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_129_atoms freq0124 freq0124_injective (1:ℚ) (3/4:ℚ) (1/4:ℚ) (29968313/20000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_130_atoms:List RationalAtom:=[⟨49999999,86602539,17894746,0,17894747⟩,
  ⟨49999999,86602539,49173295,28390215,56780431⟩,
  ⟨25881904,96592581,3398201,0,3398202⟩,
  ⟨(-86602539),49999999,0,(-7045152),7045153⟩,
  ⟨(-86602539),49999999,17116690,(-29646976),34233380⟩,
  ⟨(-70710677),(-70710677),0,12010173,12010174⟩,
  ⟨70710677,(-70710677),5994173,0,5994174⟩,
  ⟨70710677,(-70710677),6422896,(-3708261),7416522⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_130:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((144772801/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_130_atoms freq0124 freq0124_injective (1:ℚ) (3/4:ℚ) (1/2:ℚ) (144772801/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_131_atoms:List RationalAtom:=[⟨49999999,86602539,2636584,0,2636585⟩,
  ⟨49999999,86602539,37278437,21522716,43045432⟩,
  ⟨25881904,96592581,35510462,0,35510463⟩,
  ⟨(-86602539),49999999,14251176,(-24683762),28502353⟩,
  ⟨(-96592581),25881904,0,(-6479308),6479309⟩,
  ⟨(-70710677),(-70710677),0,13159479,13159480⟩,
  ⟨70710677,(-70710677),4228037,0,4228038⟩,
  ⟨86602539,(-49999999),6095304,(-3519126),7038252⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_131:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((35149981/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_131_atoms freq0124 freq0124_injective (1:ℚ) (3/4:ℚ) (3/4:ℚ) (35149981/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_132_atoms:List RationalAtom:=[⟨49999999,86602539,28176568,16267749,32535499⟩,
  ⟨25881904,96592581,43024382,0,43024383⟩,
  ⟨25881904,96592581,11369734,6564319,13128638⟩,
  ⟨(-96592581),25881904,0,(-27572611),27572612⟩,
  ⟨(-49999999),(-86602539),4018563,6960355,8037126⟩,
  ⟨70710677,(-70710677),8788232,0,8788233⟩,
  ⟨86602539,(-49999999),777692,0,777693⟩,
  ⟨86602539,(-49999999),3844828,(-2219813),4439626⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_132:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((1:ℚ):ℝ)) ((34575957/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_132_atoms freq0124 freq0124_injective (1:ℚ) (3/4:ℚ) (1:ℚ) (34575957/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_133_atoms:List RationalAtom:=[⟨96592581,25881904,6698730,11602540,13397460⟩,
  ⟨96592581,25881904,0,4569624,4569625⟩,
  ⟨86602539,49999999,6698730,11602540,13397460⟩,
  ⟨(-25881904),96592581,23205081,0,23205082⟩,
  ⟨(-25881904),96592581,12451060,(-7188623),14377246⟩,
  ⟨(-49999999),86602539,43301270,(-25000000),50000000⟩,
  ⟨(-96592581),(-25881904),0,8827836,8827837⟩,
  ⟨25881904,(-96592581),7645130,(-4413918),8827836⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_133:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1:ℚ):ℝ)) ((136602563/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_133_atoms freq0124 freq0124_injective (1:ℚ) (1:ℚ) (-1:ℚ) (136602563/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_134_atoms:List RationalAtom:=[⟨96592581,25881904,3823085,6621778,7646171⟩,
  ⟨86602539,49999999,15430781,26726896,30861562⟩,
  ⟨(-25881904),96592581,7888577,0,7888578⟩,
  ⟨(-25881904),96592581,209930,(-121203),242407⟩,
  ⟨(-49999999),86602539,62569219,(-36124356),72248712⟩,
  ⟨(-96592581),(-25881904),0,7646171,7646172⟩,
  ⟨25881904,(-96592581),1852402,0,1852403⟩,
  ⟨25881904,(-96592581),8226005,(-4749286),9498573⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_134:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((34471149/25000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_134_atoms freq0124 freq0124_injective (1:ℚ) (1:ℚ) (-3/4:ℚ) (34471149/25000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_135_atoms:List RationalAtom:=[⟨86602539,49999999,23791651,41208349,47583303⟩,
  ⟨86602539,49999999,0,287259,287260⟩,
  ⟨(-49999999),86602539,62005674,(-35798993),71597986⟩,
  ⟨(-86602539),(-49999999),0,1674266,1674267⟩,
  ⟨(-70710677),(-70710677),3169873,1830127,3660255⟩,
  ⟨49999999,(-86602539),3484707,(-2011896),4023793⟩,
  ⟨70710677,(-70710677),2451905,(-4246825),4903811⟩,
  ⟨70710677,(-70710677),5096189,(-2942286),5884573⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_135:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((69807633/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_135_atoms freq0124 freq0124_injective (1:ℚ) (1:ℚ) (-1/2:ℚ) (69807633/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_136_atoms:List RationalAtom:=[⟨86602539,49999999,11092559,19212875,22185118⟩,
  ⟨86602539,49999999,0,14649300,14649301⟩,
  ⟨70710677,70710677,23673641,13667983,27335967⟩,
  ⟨(-49999999),86602539,35543931,(-20521298),41042597⟩,
  ⟨(-70710677),70710677,4093164,(-7089568),8186328⟩,
  ⟨(-70710677),70710677,9843677,(-5683249),11366499⟩,
  ⟨70710677,(-70710677),4452261,(-7711543),8904523⟩,
  ⟨70710677,(-70710677),11300767,(-6524501),13049002⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_136:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((146719353/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_136_atoms freq0124 freq0124_injective (1:ℚ) (1:ℚ) (-1/4:ℚ) (146719353/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_137_atoms:List RationalAtom:=[⟨70710677,70710677,31698730,18301270,36602541⟩,
  ⟨70710677,70710677,18301270,31698730,36602541⟩,
  ⟨(-70710677),70710677,12940952,(-22414387),25881905⟩,
  ⟨(-70710677),70710677,22414387,(-12940952),25881905⟩,
  ⟨70710677,(-70710677),5360318,(-9284343),10720636⟩,
  ⟨70710677,(-70710677),9284343,(-5360318),10720636⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_137:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1:ℚ):ℝ) ((0:ℚ):ℝ)) ((2287659/1562500:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_137_atoms freq0124 freq0124_injective (1:ℚ) (1:ℚ) (0:ℚ) (2287659/1562500:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_138_atoms:List RationalAtom:=[⟨70710677,70710677,21144444,12207750,24415501⟩,
  ⟨70710677,70710677,8545425,14801111,17090851⟩,
  ⟨49999999,86602539,35543931,20521298,41042597⟩,
  ⟨(-70710677),70710677,23673641,(-13667983),27335967⟩,
  ⟨(-86602539),49999999,0,(-12503960),12503961⟩,
  ⟨(-86602539),49999999,1418780,(-2457400),2837561⟩,
  ⟨86602539,(-49999999),0,(-2145340),2145341⟩,
  ⟨86602539,(-49999999),9673778,(-16755476),19347557⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_138:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((146719353/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_138_atoms freq0124 freq0124_injective (1:ℚ) (1:ℚ) (1/4:ℚ) (146719353/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_139_atoms:List RationalAtom:=[⟨70710677,70710677,5096189,2942286,5884573⟩,
  ⟨70710677,70710677,2451905,4246825,4903811⟩,
  ⟨49999999,86602539,65490381,37810889,75621779⟩,
  ⟨(-70710677),70710677,3169873,(-1830127),3660255⟩,
  ⟨(-86602539),49999999,0,(-1674266),1674267⟩,
  ⟨(-86602539),49999999,14201007,(-24596866),28402015⟩,
  ⟨86602539,(-49999999),0,(-287259),287260⟩,
  ⟨86602539,(-49999999),9590644,(-16611483),19181289⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_139:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((139615269/100000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_139_atoms freq0124 freq0124_injective (1:ℚ) (1:ℚ) (1/2:ℚ) (139615269/100000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_140_atoms:List RationalAtom:=[⟨49999999,86602539,60011230,34647500,69295000⟩,
  ⟨25881904,96592581,8435935,4870490,9740980⟩,
  ⟨(-86602539),49999999,12603209,(-21829399),25206419⟩,
  ⟨(-96592581),25881904,0,(-12762150),12762151⟩,
  ⟨(-96592581),25881904,869373,(-1505799),1738747⟩,
  ⟨(-25881904),(-96592581),12694691,0,12694692⟩,
  ⟨86602539,(-49999999),269582,(-466929),539164⟩,
  ⟨86602539,(-49999999),5115979,(-2953712),5907424⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_140:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((27576919/20000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_140_atoms freq0124 freq0124_injective (1:ℚ) (1:ℚ) (3/4:ℚ) (27576919/20000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0124_141_atoms:List RationalAtom:=[⟨49999999,86602539,40851945,23585881,47171763⟩,
  ⟨25881904,96592581,13877901,0,13877902⟩,
  ⟨25881904,96592581,20096189,11602540,23205081⟩,
  ⟨(-86602539),49999999,4249404,(-7360184),8498809⟩,
  ⟨(-96592581),25881904,0,(-18296111),18296112⟩,
  ⟨(-96592581),25881904,3870492,(-6703889),7740985⟩,
  ⟨(-25881904),(-96592581),12155418,0,12155419⟩,
  ⟨86602539,(-49999999),4898651,(-2828238),5656476⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0124_141:dualBound (fun i=>(freq0124 i:ℤ)) (specialDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1:ℚ):ℝ)) ((68301281/50000000:ℚ):ℝ):=by
  convert rational_special_vertex_bound v0124_141_atoms freq0124 freq0124_injective (1:ℚ) (1:ℚ) (1:ℚ) (68301281/50000000:ℚ) (by decide) (by unfold specialVertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

end R533.Actual
