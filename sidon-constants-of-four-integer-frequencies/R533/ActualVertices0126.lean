module
public import R533.ActualCertifiedCells

@[expose] public section
namespace R533.Actual
def freq0126:Fin 4→ℕ:=![0,1,2,6]

theorem freq0126_injective:Function.Injective freq0126:=by decide

def v0126_0_atoms:List RationalAtom:=[⟨99999998,0,3130073,0,3130074⟩,
  ⟨99999998,0,8702350,5024304,10048609⟩,
  ⟨96592581,25881904,23026718,0,23026719⟩,
  ⟨49999999,86602539,37961536,(-21917103),43834207⟩,
  ⟨25881904,96592581,9450896,(-16369432),18901792⟩,
  ⟨(-96592581),25881904,(-1190764),2062463,2381528⟩,
  ⟨(-70710677),(-70710677),17560195,30415151,35120391⟩,
  ⟨(-49999999),(-86602539),1358995,784616,1569233⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_0:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1:ℚ):ℝ)) ((34503143/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_0_atoms freq0126 freq0126_injective (-1:ℚ) (0:ℚ) (-1:ℚ) (34503143/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_1_atoms:List RationalAtom:=[⟨49999999,86602539,1187175,0,1187176⟩,
  ⟨49999999,86602539,62412077,(-36033630),72067260⟩,
  ⟨25881904,96592581,10978704,(-6338558),12677116⟩,
  ⟨(-70710677),(-70710677),0,10892372,10892373⟩,
  ⟨(-49999999),(-86602539),18125036,31393483,36250072⟩,
  ⟨25881904,(-96592581),6189026,0,6189027⟩,
  ⟨25881904,(-96592581),149532,86332,172665⟩,
  ⟨49999999,(-86602539),958450,0,958451⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_1:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((70197079/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_1_atoms freq0126 freq0126_injective (-1:ℚ) (0:ℚ) (-1/2:ℚ) (70197079/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_2_atoms:List RationalAtom:=[⟨49999999,86602539,3071930,0,3071931⟩,
  ⟨49999999,86602539,22324691,(-12889166),25778333⟩,
  ⟨25881904,96592581,41031602,(-23689606),47379213⟩,
  ⟨(-49999999),86602539,2570842,(-4452829),5141685⟩,
  ⟨(-70710677),(-70710677),0,36141583,36141584⟩,
  ⟨25881904,(-96592581),15219845,0,15219846⟩,
  ⟨25881904,(-96592581),8469761,4890019,9780038⟩,
  ⟨49999999,(-86602539),7311329,0,7311330⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_2:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((149823979/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_2_atoms freq0126 freq0126_injective (-1:ℚ) (0:ℚ) (-1/4:ℚ) (149823979/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_3_atoms:List RationalAtom:=[⟨49999999,86602539,8569798,0,8569799⟩,
  ⟨25881904,96592581,37145303,(-21445851),42891702⟩,
  ⟨(-49999999),86602539,4284899,(-7421663),8569799⟩,
  ⟨(-70710677),70710677,0,(-15699452),15699453⟩,
  ⟨(-70710677),(-70710677),0,15699452,15699453⟩,
  ⟨(-49999999),(-86602539),4284899,7421663,8569799⟩,
  ⟨25881904,(-96592581),37145303,21445851,42891702⟩,
  ⟨49999999,(-86602539),8569798,0,8569799⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_3:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((0:ℚ):ℝ)) ((75730761/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_3_atoms freq0126 freq0126_injective (-1:ℚ) (0:ℚ) (0:ℚ) (75730761/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_4_atoms:List RationalAtom:=[⟨49999999,86602539,7311329,0,7311330⟩,
  ⟨25881904,96592581,15219845,0,15219846⟩,
  ⟨25881904,96592581,8469761,(-4890019),9780038⟩,
  ⟨(-70710677),70710677,0,(-36141583),36141584⟩,
  ⟨(-49999999),(-86602539),2570842,4452829,5141685⟩,
  ⟨25881904,(-96592581),41031602,23689606,47379213⟩,
  ⟨49999999,(-86602539),3071930,0,3071931⟩,
  ⟨49999999,(-86602539),22324691,12889166,25778333⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_4:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((149823979/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_4_atoms freq0126 freq0126_injective (-1:ℚ) (0:ℚ) (1/4:ℚ) (149823979/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_5_atoms:List RationalAtom:=[⟨49999999,86602539,958450,0,958451⟩,
  ⟨25881904,96592581,6189026,0,6189027⟩,
  ⟨25881904,96592581,149532,(-86332),172665⟩,
  ⟨(-49999999),86602539,18125036,(-31393483),36250072⟩,
  ⟨(-70710677),70710677,0,(-10892372),10892373⟩,
  ⟨25881904,(-96592581),10978704,6338558,12677116⟩,
  ⟨49999999,(-86602539),1187175,0,1187176⟩,
  ⟨49999999,(-86602539),62412077,36033630,72067260⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_5:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((70197079/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_5_atoms freq0126 freq0126_injective (-1:ℚ) (0:ℚ) (1/2:ℚ) (70197079/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_6_atoms:List RationalAtom:=[⟨99999998,0,4796261,(-2769123),5538246⟩,
  ⟨(-49999999),86602539,11822969,(-20477983),23645938⟩,
  ⟨(-49999999),86602539,461012,(-266166),532332⟩,
  ⟨(-70710677),70710677,10548394,(-18270355),21096789⟩,
  ⟨25881904,(-96592581),6648618,11515744,13297236⟩,
  ⟨49999999,(-86602539),54101009,31235232,62470465⟩,
  ⟨96592581,(-25881904),9946238,0,9946239⟩,
  ⟨96592581,(-25881904),1675499,(-967350),1934700⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_6:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((34615491/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_6_atoms freq0126 freq0126_injective (-1:ℚ) (0:ℚ) (3/4:ℚ) (34615491/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_7_atoms:List RationalAtom:=[⟨99999998,0,3130073,0,3130074⟩,
  ⟨99999998,0,8702350,(-5024304),10048609⟩,
  ⟨(-49999999),86602539,1358995,(-784616),1569233⟩,
  ⟨(-70710677),70710677,17560195,(-30415151),35120391⟩,
  ⟨(-96592581),(-25881904),(-1190764),(-2062463),2381528⟩,
  ⟨25881904,(-96592581),9450896,16369432,18901792⟩,
  ⟨49999999,(-86602539),37961536,21917103,43834207⟩,
  ⟨96592581,(-25881904),23026718,0,23026719⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_7:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1:ℚ):ℝ)) ((34503143/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_7_atoms freq0126 freq0126_injective (-1:ℚ) (0:ℚ) (1:ℚ) (34503143/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_8_atoms:List RationalAtom:=[⟨49999999,86602539,43256027,0,43256028⟩,
  ⟨49999999,86602539,28301979,(-16340155),32680311⟩,
  ⟨25881904,96592581,19220997,(-11097248),22194496⟩,
  ⟨(-70710677),(-70710677),0,18576500,18576501⟩,
  ⟨(-49999999),(-86602539),0,210176,210177⟩,
  ⟨(-25881904),(-96592581),2881251,4990473,5762502⟩,
  ⟨25881904,(-96592581),6106775,3525748,7051497⟩,
  ⟨49999999,(-86602539),232971,134506,269012⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_8:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((65000271/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_8_atoms freq0126 freq0126_injective (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (65000271/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_9_atoms:List RationalAtom:=[⟨49999999,86602539,42036164,0,42036165⟩,
  ⟨25881904,96592581,32284997,(-18639752),37279504⟩,
  ⟨(-49999999),86602539,0,(-497397),497398⟩,
  ⟨(-49999999),86602539,7866827,(-13625744),15733654⟩,
  ⟨(-70710677),(-70710677),0,17634811,17634812⟩,
  ⟨(-70710677),(-70710677),(-1858701),3219364,3717402⟩,
  ⟨0,(-99999998),477895,827739,955791⟩,
  ⟨25881904,(-96592581),19192818,11080979,22161958⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_9:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((70008349/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_9_atoms freq0126 freq0126_injective (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (70008349/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_10_atoms:List RationalAtom:=[⟨49999999,86602539,36554551,0,36554552⟩,
  ⟨25881904,96592581,27249094,0,27249095⟩,
  ⟨(-49999999),86602539,212393,(-367876),424787⟩,
  ⟨(-49999999),86602539,885926,(-511490),1022980⟩,
  ⟨(-70710677),70710677,0,(-29564510),29564511⟩,
  ⟨(-70710677),(-70710677),(-4408076),7635012,8816153⟩,
  ⟨25881904,(-96592581),33972586,19614082,39228164⟩,
  ⟨49999999,(-86602539),5533525,3194782,6389565⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_10:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((149249827/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_10_atoms freq0126 freq0126_injective (-1:ℚ) (1/4:ℚ) (0:ℚ) (149249827/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_11_atoms:List RationalAtom:=[⟨49999999,86602539,11824181,0,11824182⟩,
  ⟨25881904,96592581,19063635,0,19063636⟩,
  ⟨(-49999999),86602539,18650255,(-32303190),37300511⟩,
  ⟨(-49999999),86602539,13765174,(-7947327),15894654⟩,
  ⟨(-70710677),(-70710677),(-7008959),12139872,14017918⟩,
  ⟨25881904,(-96592581),4517284,2608055,5216111⟩,
  ⟨25881904,(-96592581),2491675,4315708,4983351⟩,
  ⟨49999999,(-86602539),36696755,21186882,42373764⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_11:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((150674143/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_11_atoms freq0126 freq0126_injective (-1:ℚ) (1/4:ℚ) (1/4:ℚ) (150674143/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_12_atoms:List RationalAtom:=[⟨49999999,86602539,9585481,0,9585482⟩,
  ⟨(-25881904),96592581,11830127,(-6830127),13660255⟩,
  ⟨(-49999999),86602539,7387321,(-12795215),14774642⟩,
  ⟨(-49999999),86602539,8957835,(-5171808),10343617⟩,
  ⟨(-70710677),70710677,13660254,(-23660254),27320509⟩,
  ⟨25881904,(-96592581),11830127,20490381,23660254⟩,
  ⟨49999999,(-86602539),30903130,17841930,35683861⟩,
  ⟨49999999,(-86602539),5845725,10125093,11691451⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_12:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((14672009/10000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_12_atoms freq0126 freq0126_injective (-1:ℚ) (1/4:ℚ) (1/2:ℚ) (14672009/10000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_13_atoms:List RationalAtom:=[⟨99999998,0,10766723,0,10766724⟩,
  ⟨(-49999999),86602539,24104589,(-13916791),27833582⟩,
  ⟨(-70710677),70710677,18930077,(-32787855),37860154⟩,
  ⟨25881904,(-96592581),17573546,30438275,35147093⟩,
  ⟨49999999,(-86602539),4487238,2590708,5181417⟩,
  ⟨49999999,(-86602539),4059582,7031402,8119164⟩,
  ⟨70710677,(-70710677),11508198,6644261,13288523⟩,
  ⟨96592581,(-25881904),8570047,0,8570048⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_13:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((73383361/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_13_atoms freq0126 freq0126_injective (-1:ℚ) (1/4:ℚ) (3/4:ℚ) (73383361/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_14_atoms:List RationalAtom:=[⟨99999998,0,9127051,0,9127052⟩,
  ⟨(-49999999),86602539,34338678,(-19825445),39650890⟩,
  ⟨(-70710677),70710677,5664256,(-9810779),11328512⟩,
  ⟨(-70710677),70710677,507693,(-293117),586234⟩,
  ⟨(-96592581),(-25881904),(-6171949),(-10690129),12343898⟩,
  ⟨49999999,(-86602539),18432877,10642227,21284454⟩,
  ⟨49999999,(-86602539),17307369,29977243,34614739⟩,
  ⟨96592581,(-25881904),20794025,0,20794026⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_14:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((1:ℚ):ℝ)) ((7486491/5000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_14_atoms freq0126 freq0126_injective (-1:ℚ) (1/4:ℚ) (1:ℚ) (7486491/5000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_15_atoms:List RationalAtom:=[⟨99999998,0,4327166,2498291,4996582⟩,
  ⟨99999998,0,10272715,17792865,20545431⟩,
  ⟨70710677,70710677,2914456,0,2914457⟩,
  ⟨49999999,86602539,45630298,0,45630299⟩,
  ⟨49999999,86602539,30097325,(-17376699),34753398⟩,
  ⟨(-99999998),0,6758039,0,6758040⟩,
  ⟨(-25881904),(-96592581),0,(-2914456),2914457⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_15:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1:ℚ):ℝ)) ((118512687/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_15_atoms freq0126 freq0126_injective (-1:ℚ) (1/2:ℚ) (-1:ℚ) (118512687/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_16_atoms:List RationalAtom:=[⟨49999999,86602539,88588552,0,88588553⟩,
  ⟨25881904,96592581,7113664,(-4107076),8214152⟩,
  ⟨(-49999999),86602539,0,(-890422),890423⟩,
  ⟨(-49999999),86602539,1737299,(-3009090),3474598⟩,
  ⟨(-70710677),(-70710677),0,4267867,4267868⟩,
  ⟨(-70710677),(-70710677),(-532330),922023,1064661⟩,
  ⟨0,(-99999998),892924,1546590,1785849⟩,
  ⟨25881904,(-96592581),2199891,1270108,2540216⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_16:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((110826339/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_16_atoms freq0126 freq0126_injective (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (110826339/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_17_atoms:List RationalAtom:=[⟨49999999,86602539,54662029,0,54662030⟩,
  ⟨49999999,86602539,14852292,8574975,17149950⟩,
  ⟨25881904,96592581,12644782,0,12644783⟩,
  ⟨(-49999999),86602539,4615606,(-7994465),9231213⟩,
  ⟨(-70710677),70710677,0,(-13225291),13225292⟩,
  ⟨(-70710677),(-70710677),0,2755231,2755232⟩,
  ⟨(-70710677),(-70710677),(-975978),1690444,1951957⟩,
  ⟨25881904,(-96592581),14201269,8199107,16398214⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_17:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((12801869/10000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_17_atoms freq0126 freq0126_injective (-1:ℚ) (1/2:ℚ) (-1/4:ℚ) (12801869/10000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_18_atoms:List RationalAtom:=[⟨49999999,86602539,37027125,0,37027126⟩,
  ⟨25881904,96592581,22776610,0,22776611⟩,
  ⟨(-49999999),86602539,2678838,(-4639883),5357676⟩,
  ⟨(-49999999),86602539,31336066,(-18091886),36183773⟩,
  ⟨(-70710677),70710677,0,(-2290963),2290964⟩,
  ⟨(-70710677),(-70710677),(-9289821),16090441,18579642⟩,
  ⟨25881904,(-96592581),11580783,6686168,13372337⟩,
  ⟨49999999,(-86602539),3890398,2246123,4492245⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_18:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((0:ℚ):ℝ)) ((35020099/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_18_atoms freq0126 freq0126_injective (-1:ℚ) (1/2:ℚ) (0:ℚ) (35020099/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_19_atoms:List RationalAtom:=[⟨49999999,86602539,10085478,0,10085479⟩,
  ⟨25881904,96592581,26309000,0,26309001⟩,
  ⟨(-49999999),86602539,2287491,(-3962051),4574983⟩,
  ⟨(-49999999),86602539,38444968,(-22196213),44392426⟩,
  ⟨(-70710677),70710677,5783537,(-10017379),11567074⟩,
  ⟨(-70710677),(-70710677),(-4255628),7370963,8511256⟩,
  ⟨25881904,(-96592581),14273007,24721573,28546014⟩,
  ⟨49999999,(-86602539),7072147,4083106,8166212⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_19:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((28430493/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_19_atoms freq0126 freq0126_injective (-1:ℚ) (1/2:ℚ) (1/4:ℚ) (28430493/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_20_atoms:List RationalAtom:=[⟨49999999,86602539,3228736,0,3228737⟩,
  ⟨25881904,96592581,6356745,0,6356746⟩,
  ⟨(-25881904),96592581,3572473,(-2062568),4125137⟩,
  ⟨(-49999999),86602539,51612862,(-29798700),59597400⟩,
  ⟨(-70710677),70710677,7303509,(-12650049),14607019⟩,
  ⟨25881904,(-96592581),9077576,15722822,18155152⟩,
  ⟨49999999,(-86602539),3340580,1928685,3857370⟩,
  ⟨49999999,(-86602539),15507519,26859810,31015038⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_20:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((70471309/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_20_atoms freq0126 freq0126_injective (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (70471309/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_21_atoms:List RationalAtom:=[⟨99999998,0,3208829,0,3208830⟩,
  ⟨(-49999999),86602539,57527311,(-33213409),66426818⟩,
  ⟨(-70710677),70710677,9774999,(-5643598),11287197⟩,
  ⟨(-96592581),(-25881904),(-2391167),(-4141622),4782334⟩,
  ⟨25881904,(-96592581),0,7383832,7383833⟩,
  ⟨49999999,(-86602539),2298892,1327266,2654532⟩,
  ⟨49999999,(-86602539),19795915,34287530,39591830⟩,
  ⟨96592581,(-25881904),9785220,0,9785221⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_21:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((145120619/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_21_atoms freq0126 freq0126_injective (-1:ℚ) (1/2:ℚ) (3/4:ℚ) (145120619/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_22_atoms:List RationalAtom:=[⟨(-70710677),70710677,8125108,(-4691034),9382067⟩,
  ⟨49999999,(-86602539),3862905,6690747,7725810⟩,
  ⟨(-61486128),78863525,49467307,(-31558013),58676424⟩,
  ⟨(-99306819),(-11753947),(-572503),(-9844864),9861497⟩,
  ⟨36397671,(-93140803),9382869,25212602,26901925⟩,
  ⟨98532752,(-17067407),1873779,279785,1894553⟩,
  ⟨33685887,(-94155513),565295,2437120,2501822⟩,
  ⟨94589309,(-32447838),27295239,11473657,29608696⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_22:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1:ℚ):ℝ)) ((73276409/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_22_atoms freq0126 freq0126_injective (-1:ℚ) (1/2:ℚ) (1:ℚ) (73276409/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_23_atoms:List RationalAtom:=[⟨49999999,86602539,3811978,2200847,4401694⟩,
  ⟨25881904,96592581,3636707,2099654,4199308⟩,
  ⟨(-49999999),86602539,13931262,0,13931263⟩,
  ⟨(-49999999),86602539,61361530,(-35427096),70854192⟩,
  ⟨(-70710677),70710677,2615161,(-1509864),3019728⟩,
  ⟨(-70710677),(-70710677),(-589790),340515,681031⟩,
  ⟨25881904,(-96592581),0,5911353,5911354⟩,
  ⟨49999999,(-86602539),15233151,26384591,30466302⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_23:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((66732447/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_23_atoms freq0126 freq0126_injective (-1:ℚ) (3/4:ℚ) (1/2:ℚ) (66732447/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_24_atoms:List RationalAtom:=[⟨(-49999999),86602539,19321950,0,19321951⟩,
  ⟨(-49999999),86602539,32728019,(-18895530),37791061⟩,
  ⟨(-70710677),70710677,30004806,(-17323283),34646566⟩,
  ⟨25881904,(-96592581),0,26284959,26284960⟩,
  ⟨49999999,(-86602539),2104801,3645622,4209602⟩,
  ⟨86602539,(-49999999),2568385,1482858,2965716⟩,
  ⟨96592581,(-25881904),4948886,0,4948887⟩,
  ⟨96592581,(-25881904),8323154,4805375,9610751⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_24:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((139779509/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_24_atoms freq0126 freq0126_injective (-1:ℚ) (3/4:ℚ) (3/4:ℚ) (139779509/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_25_atoms:List RationalAtom:=[⟨99999998,0,727140,0,727141⟩,
  ⟨(-49999999),86602539,17894452,0,17894453⟩,
  ⟨(-49999999),86602539,13672599,(-7893879),15787758⟩,
  ⟨(-70710677),70710677,39675328,(-22906561),45813123⟩,
  ⟨(-99999998),0,5123919,(-8874888),10247838⟩,
  ⟨25881904,(-96592581),0,29424897,29424898⟩,
  ⟨96592581,(-25881904),5152294,0,5152295⟩,
  ⟨96592581,(-25881904),17754268,10250431,20500863⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_25:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((1:ℚ):ℝ)) ((145548389/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_25_atoms freq0126 freq0126_injective (-1:ℚ) (3/4:ℚ) (1:ℚ) (145548389/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_26_atoms:List RationalAtom:=[⟨99999998,0,7423652,12858142,14847304⟩,
  ⟨99999998,0,0,730820,730821⟩,
  ⟨70710677,70710677,30460837,17586572,35173145⟩,
  ⟨49999999,86602539,45766832,0,45766833⟩,
  ⟨(-96592581),(-25881904),17428787,(-10062515),20125030⟩,
  ⟨(-86602539),(-49999999),714698,(-1237893),1429396⟩,
  ⟨(-25881904),(-96592581),(-1794806),(-3108695),3589612⟩,
  ⟨(-25881904),(-96592581),0,(-16766432),16766433⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_26:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1:ℚ):ℝ)) ((138428593/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_26_atoms freq0126 freq0126_injective (-1:ℚ) (1:ℚ) (-1:ℚ) (138428593/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_27_atoms:List RationalAtom:=[⟨70710677,70710677,10220265,5900673,11801346⟩,
  ⟨49999999,86602539,35744635,0,35744636⟩,
  ⟨49999999,86602539,35016898,20217015,40434031⟩,
  ⟨25881904,96592581,5190755,0,5190756⟩,
  ⟨(-25881904),96592581,1229614,(-709918),1419836⟩,
  ⟨(-49999999),86602539,6808862,(-3931098),7862197⟩,
  ⟨(-49999999),(-86602539),5788972,(-10026794),11577945⟩,
  ⟨(-25881904),(-96592581),0,(-11449878),11449879⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_27:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((125480643/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_27_atoms freq0126 freq0126_injective (-1:ℚ) (1:ℚ) (-1/2:ℚ) (125480643/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_28_atoms:List RationalAtom:=[⟨49999999,86602539,43301270,25000000,50000000⟩,
  ⟨(-49999999),86602539,50000000,(-28867513),57735027⟩,
  ⟨(-49999999),(-86602539),6698730,3867513,7735027⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_28:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((0:ℚ):ℝ)) ((14433759/12500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_28_atoms freq0126 freq0126_injective (-1:ℚ) (1:ℚ) (0:ℚ) (14433759/12500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_29_atoms:List RationalAtom:=[⟨49999999,86602539,6808862,3931098,7862197⟩,
  ⟨25881904,96592581,1229614,709918,1419836⟩,
  ⟨(-25881904),96592581,5190755,0,5190756⟩,
  ⟨(-49999999),86602539,35744635,0,35744636⟩,
  ⟨(-49999999),86602539,35016898,(-20217015),40434031⟩,
  ⟨(-70710677),70710677,10220265,(-5900673),11801346⟩,
  ⟨25881904,(-96592581),0,11449878,11449879⟩,
  ⟨49999999,(-86602539),5788972,10026794,11577945⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_29:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((125480643/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_29_atoms freq0126 freq0126_injective (-1:ℚ) (1:ℚ) (1/2:ℚ) (125480643/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_30_atoms:List RationalAtom:=[⟨(-49999999),86602539,49021605,0,49021606⟩,
  ⟨(-49999999),86602539,13248781,(-7649187),15298375⟩,
  ⟨(-70710677),70710677,25354091,(-14638191),29276383⟩,
  ⟨(-96592581),25881904,143799,(-249067),287598⟩,
  ⟨(-99999998),0,0,(-4373064),4373065⟩,
  ⟨25881904,(-96592581),0,18339075,18339076⟩,
  ⟨86602539,(-49999999),1306352,2262668,2612704⟩,
  ⟨96592581,(-25881904),10925372,6307767,12615534⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_30:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((3295609/2500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_30_atoms freq0126 freq0126_injective (-1:ℚ) (1:ℚ) (3/4:ℚ) (3295609/2500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_31_atoms:List RationalAtom:=[⟨(-49999999),86602539,45766832,0,45766833⟩,
  ⟨(-70710677),70710677,30460837,(-17586572),35173145⟩,
  ⟨(-99999998),0,0,(-730820),730821⟩,
  ⟨(-99999998),0,7423652,(-12858142),14847304⟩,
  ⟨25881904,(-96592581),0,16766432,16766433⟩,
  ⟨25881904,(-96592581),(-1794806),3108695,3589612⟩,
  ⟨86602539,(-49999999),714698,1237893,1429396⟩,
  ⟨96592581,(-25881904),17428787,10062515,20125030⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_31:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1:ℚ):ℝ)) ((138428593/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_31_atoms freq0126 freq0126_injective (-1:ℚ) (1:ℚ) (1:ℚ) (138428593/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_32_atoms:List RationalAtom:=[⟨99999998,0,3130073,0,3130074⟩,
  ⟨99999998,0,8702350,(-5024304),10048609⟩,
  ⟨(-49999999),86602539,1358995,(-784616),1569233⟩,
  ⟨(-70710677),70710677,17560195,(-30415151),35120391⟩,
  ⟨(-96592581),(-25881904),(-1190764),(-2062463),2381528⟩,
  ⟨25881904,(-96592581),9450896,16369432,18901792⟩,
  ⟨49999999,(-86602539),37961536,21917103,43834207⟩,
  ⟨96592581,(-25881904),23026718,0,23026719⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_32:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1:ℚ):ℝ)) ((34503143/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_32_atoms freq0126 freq0126_injective (1:ℚ) (0:ℚ) (-1:ℚ) (34503143/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_33_atoms:List RationalAtom:=[⟨99999998,0,21321840,0,21321841⟩,
  ⟨99999998,0,763784,(-440971),881942⟩,
  ⟨(-49999999),86602539,4974037,(-2871762),5743524⟩,
  ⟨(-70710677),70710677,4924191,(-8528949),9848383⟩,
  ⟨(-70710677),70710677,3264886,(-1884983),3769966⟩,
  ⟨(-96592581),(-25881904),(-8189077),(-14183897),16378154⟩,
  ⟨49999999,(-86602539),48342510,27910561,55821123⟩,
  ⟨96592581,(-25881904),24597829,0,24597830⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_33:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((138362783/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_33_atoms freq0126 freq0126_injective (1:ℚ) (0:ℚ) (-3/4:ℚ) (138362783/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_34_atoms:List RationalAtom:=[⟨99999998,0,34950795,0,34950796⟩,
  ⟨99999998,0,12267447,(-7082614),14165228⟩,
  ⟨(-70710677),70710677,12554985,(-7248624),14497248⟩,
  ⟨(-96592581),(-25881904),(-6009080),(-10408032),12018161⟩,
  ⟨25881904,(-96592581),0,6545905,6545906⟩,
  ⟨49999999,(-86602539),27112881,15653629,31307259⟩,
  ⟨49999999,(-86602539),1466317,2539736,2932635⟩,
  ⟨96592581,(-25881904),17656656,0,17656657⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_34:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((134073907/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_34_atoms freq0126 freq0126_injective (1:ℚ) (0:ℚ) (-1/2:ℚ) (134073907/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_35_atoms:List RationalAtom:=[⟨99999998,0,59510418,0,59510419⟩,
  ⟨99999998,0,9551357,(-5514478),11028957⟩,
  ⟨(-70710677),70710677,3962515,(-2287759),4575519⟩,
  ⟨(-96592581),(-25881904),0,(-9706058),9706059⟩,
  ⟨25881904,(-96592581),0,3962515,3962516⟩,
  ⟨49999999,(-86602539),10741851,6201811,12403622⟩,
  ⟨49999999,(-86602539),4240043,7343969,8480086⟩,
  ⟨96592581,(-25881904),11993817,0,11993818⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_35:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((121661013/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_35_atoms freq0126 freq0126_injective (1:ℚ) (0:ℚ) (-1/4:ℚ) (121661013/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_36_atoms:List RationalAtom:=[⟨99999998,0,100000000,0,100000001⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_36:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((0:ℚ):ℝ)) ((100000019/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_36_atoms freq0126 freq0126_injective (1:ℚ) (0:ℚ) (0:ℚ) (100000019/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_37_atoms:List RationalAtom:=[⟨99999998,0,34950795,0,34950796⟩,
  ⟨99999998,0,12267447,7082614,14165228⟩,
  ⟨96592581,25881904,17656656,0,17656657⟩,
  ⟨49999999,86602539,1466317,(-2539736),2932635⟩,
  ⟨49999999,86602539,27112881,(-15653629),31307259⟩,
  ⟨25881904,96592581,0,(-6545905),6545906⟩,
  ⟨(-96592581),25881904,(-6009080),10408032,12018161⟩,
  ⟨(-70710677),(-70710677),12554985,7248624,14497248⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_37:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((134073907/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_37_atoms freq0126 freq0126_injective (1:ℚ) (0:ℚ) (1/2:ℚ) (134073907/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_38_atoms:List RationalAtom:=[⟨99999998,0,3130073,0,3130074⟩,
  ⟨99999998,0,8702350,5024304,10048609⟩,
  ⟨96592581,25881904,23026718,0,23026719⟩,
  ⟨49999999,86602539,37961536,(-21917103),43834207⟩,
  ⟨25881904,96592581,9450896,(-16369432),18901792⟩,
  ⟨(-96592581),25881904,(-1190764),2062463,2381528⟩,
  ⟨(-70710677),(-70710677),17560195,30415151,35120391⟩,
  ⟨(-49999999),(-86602539),1358995,784616,1569233⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_38:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((1:ℚ):ℝ)) ((34503143/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_38_atoms freq0126 freq0126_injective (1:ℚ) (0:ℚ) (1:ℚ) (34503143/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_39_atoms:List RationalAtom:=[⟨99999998,0,9127051,0,9127052⟩,
  ⟨(-49999999),86602539,34338678,(-19825445),39650890⟩,
  ⟨(-70710677),70710677,5664256,(-9810779),11328512⟩,
  ⟨(-70710677),70710677,507693,(-293117),586234⟩,
  ⟨(-96592581),(-25881904),(-6171949),(-10690129),12343898⟩,
  ⟨49999999,(-86602539),18432877,10642227,21284454⟩,
  ⟨49999999,(-86602539),17307369,29977243,34614739⟩,
  ⟨96592581,(-25881904),20794025,0,20794026⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_39:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-1:ℚ):ℝ)) ((7486491/5000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_39_atoms freq0126 freq0126_injective (1:ℚ) (1/4:ℚ) (-1:ℚ) (7486491/5000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_40_atoms:List RationalAtom:=[⟨99999998,0,23964920,0,23964921⟩,
  ⟨(-49999999),86602539,22252550,(-12847516),25695032⟩,
  ⟨(-70710677),70710677,15269863,(-8816059),17632119⟩,
  ⟨(-96592581),(-25881904),(-7809383),(-13526247),15618766⟩,
  ⟨25881904,(-96592581),0,7460480,7460481⟩,
  ⟨49999999,(-86602539),11955299,6902395,13804791⟩,
  ⟨49999999,(-86602539),12024444,20826947,24048888⟩,
  ⟨96592581,(-25881904),22342307,0,22342308⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_40:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((150567329/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_40_atoms freq0126 freq0126_injective (1:ℚ) (1/4:ℚ) (-3/4:ℚ) (150567329/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_41_atoms:List RationalAtom:=[⟨99999998,0,42801698,0,42801699⟩,
  ⟨99999998,0,575406,(-332211),664422⟩,
  ⟨(-49999999),86602539,2193507,(-1266422),2532844⟩,
  ⟨(-70710677),70710677,32063450,(-18511842),37023684⟩,
  ⟨(-96592581),(-25881904),(-4049439),(-7013834),8098878⟩,
  ⟨(-96592581),(-25881904),0,(-889702),889703⟩,
  ⟨25881904,(-96592581),0,28014011,28014012⟩,
  ⟨96592581,(-25881904),26415378,0,26415379⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_41:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((146440641/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_41_atoms freq0126 freq0126_injective (1:ℚ) (1/4:ℚ) (-1/2:ℚ) (146440641/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_42_atoms:List RationalAtom:=[⟨99999998,0,49487766,0,49487767⟩,
  ⟨(-70710677),70710677,15734651,(-9084405),18168810⟩,
  ⟨(-86602539),49999999,917843,(-1589750),1835686⟩,
  ⟨(-96592581),(-25881904),(-1724195),(-2986394),3448391⟩,
  ⟨(-96592581),(-25881904),0,(-15867393),15867394⟩,
  ⟨49999999,(-86602539),6973835,12079037,13947671⟩,
  ⟨49999999,(-86602539),0,930857,930858⟩,
  ⟨96592581,(-25881904),28610100,16518049,33036098⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_42:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((68361349/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_42_atoms freq0126 freq0126_injective (1:ℚ) (1/4:ℚ) (-1/4:ℚ) (68361349/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_43_atoms:List RationalAtom:=[⟨99999998,0,53363510,0,53363511⟩,
  ⟨99999998,0,40754137,23529412,47058824⟩,
  ⟨(-99999998),0,0,(-13340878),13340879⟩,
  ⟨(-99999998),0,5882353,(-10188534),11764706⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_43:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((125527939/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_43_atoms freq0126 freq0126_injective (1:ℚ) (1/4:ℚ) (0:ℚ) (125527939/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_44_atoms:List RationalAtom:=[⟨(-70710677),70710677,8125108,(-4691034),9382067⟩,
  ⟨49999999,(-86602539),3862905,6690747,7725810⟩,
  ⟨(-61486128),78863525,49467307,(-31558013),58676424⟩,
  ⟨(-99306819),(-11753947),(-572503),(-9844864),9861497⟩,
  ⟨36397671,(-93140803),9382869,25212602,26901925⟩,
  ⟨98532752,(-17067407),1873779,279785,1894553⟩,
  ⟨33685887,(-94155513),565295,2437120,2501822⟩,
  ⟨94589309,(-32447838),27295239,11473657,29608696⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_44:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1:ℚ):ℝ)) ((73276409/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_44_atoms freq0126 freq0126_injective (1:ℚ) (1/2:ℚ) (-1:ℚ) (73276409/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_45_atoms:List RationalAtom:=[⟨99999998,0,18022358,0,18022359⟩,
  ⟨(-49999999),86602539,11989352,(-6922056),13844112⟩,
  ⟨(-70710677),70710677,41587662,(-24010648),48021296⟩,
  ⟨(-99999998),0,0,(-3051291),3051292⟩,
  ⟨(-99999998),0,4389980,(-7603668),8779960⟩,
  ⟨25881904,(-96592581),0,35129438,35129439⟩,
  ⟨96592581,(-25881904),12824676,0,12824677⟩,
  ⟨96592581,(-25881904),11185972,6458224,12916448⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_45:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((76294801/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_45_atoms freq0126 freq0126_injective (1:ℚ) (1/2:ℚ) (-3/4:ℚ) (76294801/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_46_atoms:List RationalAtom:=[⟨99999998,0,16070698,0,16070699⟩,
  ⟨(-49999999),86602539,2258720,0,2258721⟩,
  ⟨(-70710677),70710677,36611920,(-21137902),42275804⟩,
  ⟨(-99999998),0,4223371,(-7315093),8446742⟩,
  ⟨(-96592581),(-25881904),0,(-15474018),15474019⟩,
  ⟨25881904,(-96592581),0,15474018,15474019⟩,
  ⟨49999999,(-86602539),4223371,7315093,8446742⟩,
  ⟨96592581,(-25881904),36611920,21137902,42275804⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_46:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((150722569/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_46_atoms freq0126 freq0126_injective (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (150722569/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_47_atoms:List RationalAtom:=[⟨99999998,0,9949622,0,9949623⟩,
  ⟨99999998,0,21016137,12133672,24267345⟩,
  ⟨(-49999999),86602539,2839835,0,2839836⟩,
  ⟨(-70710677),70710677,10947850,0,10947851⟩,
  ⟨(-70710677),70710677,12255553,(-7075747),14151494⟩,
  ⟨(-96592581),(-25881904),0,(-33113725),33113726⟩,
  ⟨49999999,(-86602539),2801533,4852397,5603066⟩,
  ⟨96592581,(-25881904),40189472,23203402,46406805⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_47:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((36819941/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_47_atoms freq0126 freq0126_injective (1:ℚ) (1/2:ℚ) (-1/4:ℚ) (36819941/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_48_atoms:List RationalAtom:=[⟨99999998,0,10717968,0,10717969⟩,
  ⟨99999998,0,69282032,40000000,80000000⟩,
  ⟨(-99999998),0,0,(-5358984),5358985⟩,
  ⟨(-99999998),0,20000000,(-34641016),40000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_48:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((0:ℚ):ℝ)) ((136076973/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_48_atoms freq0126 freq0126_injective (1:ℚ) (1/2:ℚ) (0:ℚ) (136076973/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_49_atoms:List RationalAtom:=[⟨99999998,0,43320416,25011054,50022108⟩,
  ⟨70710677,70710677,10384058,0,10384059⟩,
  ⟨70710677,70710677,3662088,(-2114307),4228615⟩,
  ⟨49999999,86602539,15993320,(-9233748),18467496⟩,
  ⟨(-99999998),0,2999206,(-5194777),5998412⟩,
  ⟨(-99999998),0,1565322,(-903739),1807479⟩,
  ⟨(-96592581),(-25881904),13221473,(-22900263),26442947⟩,
  ⟨96592581,(-25881904),8854117,15335780,17708234⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_49:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((135059369/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_49_atoms freq0126 freq0126_injective (1:ℚ) (1/2:ℚ) (1/4:ℚ) (135059369/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_50_atoms:List RationalAtom:=[⟨99999998,0,46212866,26681011,53362022⟩,
  ⟨70710677,70710677,18132497,0,18132498⟩,
  ⟨49999999,86602539,20848176,0,20848177⟩,
  ⟨49999999,86602539,11777032,(-6799473),13598946⟩,
  ⟨(-99999998),0,3029428,(-1749041),3498083⟩,
  ⟨(-96592581),(-25881904),1713376,(-2967655),3426753⟩,
  ⟨(-96592581),(-25881904),5281537,(-3049297),6098594⟩,
  ⟨(-25881904),(-96592581),(-6994913),(-12115545),13989827⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_50:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((33238731/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_50_atoms freq0126 freq0126_injective (1:ℚ) (1/2:ℚ) (1/2:ℚ) (33238731/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_51_atoms:List RationalAtom:=[⟨99999998,0,16489075,9519972,19039944⟩,
  ⟨99999998,0,3378645,5851985,6757291⟩,
  ⟨70710677,70710677,8513509,0,8513510⟩,
  ⟨49999999,86602539,27226242,0,27226243⟩,
  ⟨49999999,86602539,32491817,(-18759159),37518319⟩,
  ⟨(-96592581),(-25881904),12611991,(-7281536),14563073⟩,
  ⟨(-25881904),(-96592581),(-711280),(-1231973),1422560⟩,
  ⟨96592581,(-25881904),0,11900711,11900712⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_51:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((63470837/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_51_atoms freq0126 freq0126_injective (1:ℚ) (1/2:ℚ) (3/4:ℚ) (63470837/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_52_atoms:List RationalAtom:=[⟨99999998,0,4327166,2498291,4996582⟩,
  ⟨99999998,0,10272715,17792865,20545431⟩,
  ⟨70710677,70710677,2914456,0,2914457⟩,
  ⟨49999999,86602539,45630298,0,45630299⟩,
  ⟨49999999,86602539,30097325,(-17376699),34753398⟩,
  ⟨(-99999998),0,6758039,0,6758040⟩,
  ⟨(-25881904),(-96592581),0,(-2914456),2914457⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_52:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1:ℚ):ℝ)) ((118512687/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_52_atoms freq0126 freq0126_injective (1:ℚ) (1/2:ℚ) (1:ℚ) (118512687/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_53_atoms:List RationalAtom:=[⟨99999998,0,727140,0,727141⟩,
  ⟨(-49999999),86602539,17894452,0,17894453⟩,
  ⟨(-49999999),86602539,13672599,(-7893879),15787758⟩,
  ⟨(-70710677),70710677,39675328,(-22906561),45813123⟩,
  ⟨(-99999998),0,5123919,(-8874888),10247838⟩,
  ⟨25881904,(-96592581),0,29424897,29424898⟩,
  ⟨96592581,(-25881904),5152294,0,5152295⟩,
  ⟨96592581,(-25881904),17754268,10250431,20500863⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_53:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-1:ℚ):ℝ)) ((145548389/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_53_atoms freq0126 freq0126_injective (1:ℚ) (3/4:ℚ) (-1:ℚ) (145548389/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_54_atoms:List RationalAtom:=[⟨(-49999999),86602539,23566931,0,23566932⟩,
  ⟨(-70710677),70710677,36228411,(-20916483),41832966⟩,
  ⟨(-99999998),0,5425626,(-9397460),10851253⟩,
  ⟨(-96592581),(-25881904),0,(-11383121),11383122⟩,
  ⟨25881904,(-96592581),0,17580226,17580227⟩,
  ⟨49999999,(-86602539),2479428,4294496,4958857⟩,
  ⟨49999999,(-86602539),0,1174157,1174158⟩,
  ⟨96592581,(-25881904),32299604,18648185,37296371⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_54:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((148643903/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_54_atoms freq0126 freq0126_injective (1:ℚ) (3/4:ℚ) (-3/4:ℚ) (148643903/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_55_atoms:List RationalAtom:=[⟨99999998,0,7847219,4530594,9061189⟩,
  ⟨(-49999999),86602539,27758484,0,27758485⟩,
  ⟨(-70710677),70710677,13978484,0,13978485⟩,
  ⟨(-70710677),70710677,8533281,(-4926692),9853385⟩,
  ⟨(-96592581),(-25881904),0,(-34064828),34064829⟩,
  ⟨49999999,(-86602539),2891012,5007380,5782025⟩,
  ⟨49999999,(-86602539),0,6941782,6941783⟩,
  ⟨96592581,(-25881904),38991520,22511765,45023530⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_55:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((152463729/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_55_atoms freq0126 freq0126_injective (1:ℚ) (3/4:ℚ) (-1/2:ℚ) (152463729/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_56_atoms:List RationalAtom:=[⟨99999998,0,39107208,22578557,45157115⟩,
  ⟨(-49999999),86602539,10172370,0,10172371⟩,
  ⟨(-70710677),70710677,18222371,0,18222372⟩,
  ⟨(-99999998),0,13284141,(-23008807),26568282⟩,
  ⟨(-99999998),0,3363990,(-1942200),3884401⟩,
  ⟨(-96592581),(-25881904),0,(-15849921),15849922⟩,
  ⟨25881904,(-96592581),(-3928038),6803561,7856076⟩,
  ⟨96592581,(-25881904),19777959,11418810,22837620⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_56:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((9409261/6250000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_56_atoms freq0126 freq0126_injective (1:ℚ) (3/4:ℚ) (-1/4:ℚ) (9409261/6250000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_57_atoms:List RationalAtom:=[⟨99999998,0,54430781,31425626,62851253⟩,
  ⟨99999998,0,9569219,16574374,19138439⟩,
  ⟨(-99999998),0,23569219,(-40823085),47138439⟩,
  ⟨(-99999998),0,12430781,(-7176915),14353830⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_57:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((7174099/5000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_57_atoms freq0126 freq0126_injective (1:ℚ) (3/4:ℚ) (0:ℚ) (7174099/5000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_58_atoms:List RationalAtom:=[⟨99999998,0,28458927,16430769,32861539⟩,
  ⟨99999998,0,6182002,10707541,12364004⟩,
  ⟨70710677,70710677,25469092,0,25469093⟩,
  ⟨49999999,86602539,7843137,0,7843138⟩,
  ⟨(-99999998),0,12133148,(-7005076),14010153⟩,
  ⟨(-96592581),(-25881904),15768811,(-27312382),31537623⟩,
  ⟨(-25881904),(-96592581),(-3144035),(-5445628),6288070⟩,
  ⟨96592581,(-25881904),7288918,12624776,14577836⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_58:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((5798059/4000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_58_atoms freq0126 freq0126_injective (1:ℚ) (3/4:ℚ) (1/4:ℚ) (5798059/4000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_59_atoms:List RationalAtom:=[⟨99999998,0,25691102,14832764,29665529⟩,
  ⟨99999998,0,8682879,15039188,17365759⟩,
  ⟨70710677,70710677,22306176,0,22306177⟩,
  ⟨49999999,86602539,30215534,0,30215535⟩,
  ⟨(-99999998),0,13104309,(-7565776),15131553⟩,
  ⟨(-96592581),(-25881904),292420,(-506486),584840⟩,
  ⟨(-96592581),(-25881904),9220228,(-5323301),10646603⟩,
  ⟨(-25881904),(-96592581),(-9512648),(-16476389),19025296⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_59:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((566177/390625:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_59_atoms freq0126 freq0126_injective (1:ℚ) (3/4:ℚ) (1/2:ℚ) (566177/390625:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_60_atoms:List RationalAtom:=[⟨99999998,0,7560617,4365124,8730249⟩,
  ⟨99999998,0,2250946,3898753,4501893⟩,
  ⟨70710677,70710677,20746399,0,20746400⟩,
  ⟨49999999,86602539,46158831,0,46158832⟩,
  ⟨49999999,86602539,6847360,(-3953325),7906651⟩,
  ⟨(-96592581),(-25881904),21310339,(-12303530),24607060⟩,
  ⟨(-25881904),(-96592581),(-4874492),(-8442869),9748986⟩,
  ⟨96592581,(-25881904),0,16435847,16435848⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_60:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((69417969/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_60_atoms freq0126 freq0126_injective (1:ℚ) (3/4:ℚ) (3/4:ℚ) (69417969/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_61_atoms:List RationalAtom:=[⟨99999998,0,3445462,5967715,6890924⟩,
  ⟨70710677,70710677,18013013,0,18013014⟩,
  ⟨49999999,86602539,64885298,0,64885299⟩,
  ⟨49999999,86602539,1021288,(-589641),1179282⟩,
  ⟨(-96592581),(-25881904),14211701,(-8205130),16410260⟩,
  ⟨(-25881904),(-96592581),(-1576762),(-2731032),3153525⟩,
  ⟨(-25881904),(-96592581),0,(-7076852),7076853⟩,
  ⟨96592581,(-25881904),0,12634939,12634940⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_61:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((1:ℚ):ℝ)) ((65122057/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_61_atoms freq0126 freq0126_injective (1:ℚ) (3/4:ℚ) (1:ℚ) (65122057/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_62_atoms:List RationalAtom:=[⟨(-49999999),86602539,45766832,0,45766833⟩,
  ⟨(-70710677),70710677,30460837,(-17586572),35173145⟩,
  ⟨(-99999998),0,0,(-730820),730821⟩,
  ⟨(-99999998),0,7423652,(-12858142),14847304⟩,
  ⟨25881904,(-96592581),0,16766432,16766433⟩,
  ⟨25881904,(-96592581),(-1794806),3108695,3589612⟩,
  ⟨86602539,(-49999999),714698,1237893,1429396⟩,
  ⟨96592581,(-25881904),17428787,10062515,20125030⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_62:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1:ℚ):ℝ)) ((138428593/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_62_atoms freq0126 freq0126_injective (1:ℚ) (1:ℚ) (-1:ℚ) (138428593/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_63_atoms:List RationalAtom:=[⟨(-49999999),86602539,53318233,0,53318234⟩,
  ⟨(-70710677),70710677,10709399,0,10709400⟩,
  ⟨(-70710677),70710677,4721381,(-2725891),5451782⟩,
  ⟨(-99999998),0,2334089,(-4042760),4668178⟩,
  ⟨(-96592581),(-25881904),0,(-24001005),24001006⟩,
  ⟨49999999,(-86602539),2190002,3793195,4380005⟩,
  ⟨49999999,(-86602539),0,11545680,11545681⟩,
  ⟨96592581,(-25881904),26726896,15430781,30861562⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_63:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((72467933/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_63_atoms freq0126 freq0126_injective (1:ℚ) (1:ℚ) (-3/4:ℚ) (72467933/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_64_atoms:List RationalAtom:=[⟨99999998,0,13334315,7698570,15397141⟩,
  ⟨(-49999999),86602539,30016276,0,30016277⟩,
  ⟨(-70710677),70710677,25204947,0,25204948⟩,
  ⟨(-99999998),0,5796361,(-10039591),11592722⟩,
  ⟨(-99999998),0,6587429,(-3803254),7606508⟩,
  ⟨(-96592581),(-25881904),0,(-19060672),19060673⟩,
  ⟨25881904,(-96592581),(-6148894),10650197,12297789⟩,
  ⟨96592581,(-25881904),25209566,14554750,29109500⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_64:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((75142789/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_64_atoms freq0126 freq0126_injective (1:ℚ) (1:ℚ) (-1/2:ℚ) (75142789/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_65_atoms:List RationalAtom:=[⟨99999998,0,36866010,21284601,42569202⟩,
  ⟨(-49999999),86602539,7886103,0,7886104⟩,
  ⟨(-70710677),70710677,20058815,0,20058816⟩,
  ⟨(-99999998),0,18209913,(-31540494),36419826⟩,
  ⟨(-99999998),0,16979159,(-9802922),19605845⟩,
  ⟨25881904,(-96592581),(-5827690),10093856,11655381⟩,
  ⟨96592581,(-25881904),111628,64448,128897⟩,
  ⟨96592581,(-25881904),5716063,9900511,11432126⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_65:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((74878109/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_65_atoms freq0126 freq0126_injective (1:ℚ) (1:ℚ) (-1/4:ℚ) (74878109/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_66_atoms:List RationalAtom:=[⟨99999998,0,2085443,1204031,2408063⟩,
  ⟨70710677,70710677,513020,0,513021⟩,
  ⟨(-96592581),25881904,7526203,(-4345255),8690511⟩,
  ⟨(-99999998),0,1854339,(-1070603),2141207⟩,
  ⟨96592581,(-25881904),2985009,5170188,5970019⟩,
  ⟨99999975,67631,43148758,43087142,60978006⟩,
  ⟨57412697,81876625,1475275,317283,1509008⟩,
  ⟨(-99897670),(-4522733),40411952,(-44362786),60009855⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_66:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((0:ℚ):ℝ)) ((71109857/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_66_atoms freq0126 freq0126_injective (1:ℚ) (1:ℚ) (0:ℚ) (71109857/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_67_atoms:List RationalAtom:=[⟨99999998,0,16979159,9802922,19605845⟩,
  ⟨99999998,0,18209913,31540494,36419826⟩,
  ⟨70710677,70710677,20058815,0,20058816⟩,
  ⟨49999999,86602539,7886103,0,7886104⟩,
  ⟨(-99999998),0,36866010,(-21284601),42569202⟩,
  ⟨(-96592581),(-25881904),5716063,(-9900511),11432126⟩,
  ⟨(-96592581),(-25881904),111628,(-64448),128897⟩,
  ⟨(-25881904),(-96592581),(-5827690),(-10093856),11655381⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_67:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((74878109/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_67_atoms freq0126 freq0126_injective (1:ℚ) (1:ℚ) (1/4:ℚ) (74878109/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_68_atoms:List RationalAtom:=[⟨99999998,0,20829621,36077961,41659242⟩,
  ⟨(-49999999),(-86602539),0,(-8194409),8194410⟩,
  ⟨58661474,80986610,33813963,(-2659431),33918383⟩,
  ⟨(-99152394),(-12992400),31315424,(-18840998),36546395⟩,
  ⟨99124697,(-13202047),438695,737614,858212⟩,
  ⟨64333350,76558603,13582713,3013260,13912938⟩,
  ⟨(-97087756),(-23957614),2030065,(-2166435),2968940⟩,
  ⟨(-36221686),(-93209383),(-2010480),(-7967563),8217305⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_68:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((29255169/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_68_atoms freq0126 freq0126_injective (1:ℚ) (1:ℚ) (1/2:ℚ) (29255169/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_69_atoms:List RationalAtom:=[⟨99999998,0,2334089,4042760,4668178⟩,
  ⟨70710677,70710677,10709399,0,10709400⟩,
  ⟨70710677,70710677,4721381,2725891,5451782⟩,
  ⟨49999999,86602539,53318233,0,53318234⟩,
  ⟨(-96592581),(-25881904),26726896,(-15430781),30861562⟩,
  ⟨(-49999999),(-86602539),0,(-11545680),11545681⟩,
  ⟨(-49999999),(-86602539),2190002,(-3793195),4380005⟩,
  ⟨96592581,(-25881904),0,24001005,24001006⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_69:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((72467933/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_69_atoms freq0126 freq0126_injective (1:ℚ) (1:ℚ) (3/4:ℚ) (72467933/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0126_70_atoms:List RationalAtom:=[⟨99999998,0,7423652,12858142,14847304⟩,
  ⟨99999998,0,0,730820,730821⟩,
  ⟨70710677,70710677,30460837,17586572,35173145⟩,
  ⟨49999999,86602539,45766832,0,45766833⟩,
  ⟨(-96592581),(-25881904),17428787,(-10062515),20125030⟩,
  ⟨(-86602539),(-49999999),714698,(-1237893),1429396⟩,
  ⟨(-25881904),(-96592581),(-1794806),(-3108695),3589612⟩,
  ⟨(-25881904),(-96592581),0,(-16766432),16766433⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0126_70:dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1:ℚ):ℝ)) ((138428593/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0126_70_atoms freq0126 freq0126_injective (1:ℚ) (1:ℚ) (1:ℚ) (138428593/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

end R533.Actual
