module
public import R533.ActualCertifiedCells

@[expose] public section
namespace R533.Actual
def freq0136:Fin 4→ℕ:=![0,1,3,6]

theorem freq0136_injective:Function.Injective freq0136:=by decide

def v0136_0_atoms:List RationalAtom:=[⟨49999999,86602539,350078,(-606353),700157⟩,
  ⟨(-49999999),(-86602539),350078,606353,700157⟩,
  ⟨(-39231136),(-91983246),0,0,1⟩,
  ⟨99999998,0,21283124,21173268,30021304⟩,
  ⟨49999999,86602539,49539286,(-49283582),69878555⟩,
  ⟨(-49999999),(-86602539),28366798,28220379,40013311⟩,
  ⟨49999999,(-86602539),110636,(-110065),156060⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_0:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1:ℚ):ℝ)) ((28293913/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_0_atoms freq0136 freq0136_injective (-1:ℚ) (0:ℚ) (-1:ℚ) (28293913/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_1_atoms:List RationalAtom:=[⟨99999998,0,1547005,2679492,3094011⟩,
  ⟨49999999,86602539,70000000,(-40414519),80829038⟩,
  ⟨(-49999999),(-86602539),18452995,31961524,36905990⟩,
  ⟨(-49999999),(-86602539),0,5358984,5358985⟩,
  ⟨49999999,(-86602539),9282032,0,9282033⟩,
  ⟨49999999,(-86602539),717968,414519,829039⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_1:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((136299117/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_1_atoms freq0136 freq0136_injective (-1:ℚ) (0:ℚ) (-1/2:ℚ) (136299117/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_2_atoms:List RationalAtom:=[⟨49999999,86602539,50000000,(-28867513),57735027⟩,
  ⟨49999999,(-86602539),50000000,28867513,57735027⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_2:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((0:ℚ):ℝ)) ((115470071/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_2_atoms freq0136 freq0136_injective (-1:ℚ) (0:ℚ) (0:ℚ) (115470071/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_3_atoms:List RationalAtom:=[⟨49999999,86602539,6188022,0,6188023⟩,
  ⟨49999999,86602539,717968,(-414519),829039⟩,
  ⟨(-49999999),86602539,0,(-5358984),5358985⟩,
  ⟨(-49999999),86602539,20000000,(-34641016),40000000⟩,
  ⟨49999999,(-86602539),3094011,0,3094012⟩,
  ⟨49999999,(-86602539),70000000,40414519,80829038⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_3:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((34074779/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_3_atoms freq0136 freq0136_injective (-1:ℚ) (0:ℚ) (1/2:ℚ) (34074779/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_4_atoms:List RationalAtom:=[⟨99999998,0,147961,(-256275),295922⟩,
  ⟨(-49999999),86602539,202118,(-350078),404236⟩,
  ⟨49999999,(-86602539),350078,606353,700157⟩,
  ⟨99275396,(-12016462),0,0,1⟩,
  ⟨99999998,0,20984526,(-20876211),29600111⟩,
  ⟨(-49999999),86602539,28665396,(-28517435),40434503⟩,
  ⟨49999999,(-86602539),49649922,49393647,70034614⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_4:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1:ℚ):ℝ)) ((70734783/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_4_atoms freq0136 freq0136_injective (-1:ℚ) (0:ℚ) (1:ℚ) (70734783/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_5_atoms:List RationalAtom:=[⟨99999998,0,350078,606353,700157⟩,
  ⟨(-99999998),0,350078,(-606353),700157⟩,
  ⟨(-60044260),79966784,0,0,1⟩,
  ⟨39231136,(-91983246),0,0,1⟩,
  ⟨99999998,0,46384895,46145473,65429070⟩,
  ⟨49999999,86602539,28672012,(-28524017),40443836⟩,
  ⟨(-49999999),86602539,3265027,3248174,4605545⟩,
  ⟨(-99999998),0,20977910,(-20869629),29590778⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_5:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1:ℚ):ℝ)) ((141469569/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_5_atoms freq0136 freq0136_injective (-1:ℚ) (1/2:ℚ) (-1:ℚ) (141469569/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_6_atoms:List RationalAtom:=[⟨99999998,0,20000000,34641016,40000000⟩,
  ⟨99999998,0,0,5358984,5358985⟩,
  ⟨49999999,86602539,60000000,(-34641016),69282033⟩,
  ⟨(-99999998),0,10717968,0,10717969⟩,
  ⟨(-99999998),0,9282032,(-5358984),10717968⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_6:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((8504811/6250000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_6_atoms freq0136 freq0136_injective (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (8504811/6250000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_7_atoms:List RationalAtom:=[⟨49999999,86602539,86188022,0,86188023⟩,
  ⟨49999999,86602539,10000000,(-5773503),11547006⟩,
  ⟨49999999,(-86602539),717968,414519,829039⟩,
  ⟨49999999,(-86602539),3094011,5358984,6188022⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_7:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((0:ℚ):ℝ)) ((104752107/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_7_atoms freq0136 freq0136_injective (-1:ℚ) (1/2:ℚ) (0:ℚ) (104752107/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_8_atoms:List RationalAtom:=[⟨49999999,86602539,13811978,0,13811979⟩,
  ⟨49999999,86602539,39282032,22679492,45358984⟩,
  ⟨(-49999999),86602539,0,(-5358984),5358985⟩,
  ⟨(-49999999),86602539,20000000,(-34641016),40000000⟩,
  ⟨49999999,(-86602539),25358984,14641016,29282033⟩,
  ⟨49999999,(-86602539),1547005,2679492,3094011⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_8:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((136906017/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_8_atoms freq0136 freq0136_injective (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (136906017/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_9_atoms:List RationalAtom:=[⟨49999999,86602539,4484252,2588984,5177969⟩,
  ⟨(-49999999),86602539,350078,(-606353),700157⟩,
  ⟨49999999,(-86602539),2889539,5004828,5779078⟩,
  ⟨39231136,(-91983246),0,0,1⟩,
  ⟨49999999,86602539,12836256,12770000,18106418⟩,
  ⟨(-49999999),86602539,49649922,(-49393647),70034614⟩,
  ⟨49999999,(-86602539),29789953,29636188,42020768⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_9:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1:ℚ):ℝ)) ((5672761/4000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_9_atoms freq0136 freq0136_injective (-1:ℚ) (1/2:ℚ) (1:ℚ) (5672761/4000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_10_atoms:List RationalAtom:=[⟨99999998,0,2641136,1524860,3049721⟩,
  ⟨49999999,86602539,945262,(-545747),1091495⟩,
  ⟨(-99999998),0,3376751,(-1949568),3899137⟩,
  ⟨(-96592581),(-25881904),0,(-3089927),3089928⟩,
  ⟨96592581,(-25881904),0,3717100,3717101⟩,
  ⟨99992742,1204637,46149588,43893964,63690381⟩,
  ⟨(-59019128),80726341,1029694,65537,1031778⟩,
  ⟨(-99992742),1204637,45857570,(-43616219),63287371⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_10:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1:ℚ):ℝ)) ((71428467/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_10_atoms freq0136 freq0136_injective (-1:ℚ) (1:ℚ) (-1:ℚ) (71428467/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_11_atoms:List RationalAtom:=[⟨99999998,0,20000000,34641016,40000000⟩,
  ⟨99999998,0,0,5358984,5358985⟩,
  ⟨49999999,86602539,23094011,0,23094012⟩,
  ⟨49999999,86602539,12679492,(-7320508),14641017⟩,
  ⟨(-99999998),0,6188022,(-10717968),12376044⟩,
  ⟨(-99999998),0,38038476,(-21961524),43923049⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_11:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((17424141/12500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_11_atoms freq0136 freq0136_injective (-1:ℚ) (1:ℚ) (-1/2:ℚ) (17424141/12500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_12_atoms:List RationalAtom:=[⟨49999999,86602539,42264973,0,42264974⟩,
  ⟨49999999,86602539,36602540,21132487,42264973⟩,
  ⟨(-99999998),0,7735027,(-13397460),15470055⟩,
  ⟨(-99999998),0,13397460,(-7735027),15470055⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_12:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((0:ℚ):ℝ)) ((57735039/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_12_atoms freq0136 freq0136_injective (-1:ℚ) (1:ℚ) (0:ℚ) (57735039/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_13_atoms:List RationalAtom:=[⟨99999998,0,0,(-5358984),5358985⟩,
  ⟨99999998,0,1132487,(-1961524),2264974⟩,
  ⟨49999999,86602539,69282032,40000000,80000000⟩,
  ⟨(-49999999),86602539,15773503,(-27320508),31547006⟩,
  ⟨(-99999998),0,10717968,0,10717969⟩,
  ⟨(-49999999),(-86602539),3094011,(-5358984),6188022⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_13:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((136076979/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_13_atoms freq0136 freq0136_injective (-1:ℚ) (1:ℚ) (1/2:ℚ) (136076979/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_14_atoms:List RationalAtom:=[⟨(-49999999),(-86602539),350078,(-606353),700157⟩,
  ⟨49999999,(-86602539),350078,606353,700157⟩,
  ⟨(-99275396),(-12016462),0,0,1⟩,
  ⟨49999999,86602539,33482662,33309836,47229587⟩,
  ⟨(-49999999),86602539,49649922,(-49393647),70034614⟩,
  ⟨(-99999998),0,11796453,11735564,16639705⟩,
  ⟨49999999,(-86602539),4370807,4348246,6165323⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_14:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1:ℚ):ℝ)) ((70734783/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_14_atoms freq0136 freq0136_injective (-1:ℚ) (1:ℚ) (1:ℚ) (70734783/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_15_atoms:List RationalAtom:=[⟨99999998,0,147961,(-256275),295922⟩,
  ⟨(-49999999),86602539,202118,(-350078),404236⟩,
  ⟨49999999,(-86602539),350078,606353,700157⟩,
  ⟨99275396,(-12016462),0,0,1⟩,
  ⟨99999998,0,20984526,(-20876211),29600111⟩,
  ⟨(-49999999),86602539,28665396,(-28517435),40434503⟩,
  ⟨49999999,(-86602539),49649922,49393647,70034614⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_15:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1:ℚ):ℝ)) ((70734783/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_15_atoms freq0136 freq0136_injective (1:ℚ) (0:ℚ) (-1:ℚ) (70734783/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_16_atoms:List RationalAtom:=[⟨99999998,0,10717968,0,10717969⟩,
  ⟨99999998,0,46188022,(-26666667),53333334⟩,
  ⟨(-49999999),86602539,23094011,(-13333333),26666667⟩,
  ⟨(-99999998),0,0,1786328,1786329⟩,
  ⟨49999999,(-86602539),20000000,34641016,40000000⟩,
  ⟨49999999,(-86602539),0,3572656,3572657⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_16:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((8504811/6250000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_16_atoms freq0136 freq0136_injective (1:ℚ) (0:ℚ) (-1/2:ℚ) (8504811/6250000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_17_atoms:List RationalAtom:=[⟨99999998,0,100000000,0,100000001⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_17:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((0:ℚ):ℝ)) ((100000021/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_17_atoms freq0136 freq0136_injective (1:ℚ) (0:ℚ) (0:ℚ) (100000021/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_18_atoms:List RationalAtom:=[⟨99999998,0,10717968,0,10717969⟩,
  ⟨99999998,0,46961524,27113249,54226498⟩,
  ⟨49999999,86602539,0,(-5358984),5358985⟩,
  ⟨49999999,86602539,19226497,(-33301270),38452995⟩,
  ⟨(-99999998),0,773503,(-1339746),1547006⟩,
  ⟨(-49999999),(-86602539),22320508,12886751,25773503⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_18:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((136076979/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_18_atoms freq0136 freq0136_injective (1:ℚ) (0:ℚ) (1/2:ℚ) (136076979/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_19_atoms:List RationalAtom:=[⟨49999999,86602539,350078,(-606353),700157⟩,
  ⟨(-49999999),(-86602539),350078,606353,700157⟩,
  ⟨(-39231136),(-91983246),0,0,1⟩,
  ⟨99999998,0,21283124,21173268,30021304⟩,
  ⟨49999999,86602539,49539286,(-49283582),69878555⟩,
  ⟨(-49999999),(-86602539),28366798,28220379,40013311⟩,
  ⟨49999999,(-86602539),110636,(-110065),156060⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_19:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((1:ℚ):ℝ)) ((28293913/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_19_atoms freq0136 freq0136_injective (1:ℚ) (0:ℚ) (1:ℚ) (28293913/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_20_atoms:List RationalAtom:=[⟨49999999,86602539,4484252,2588984,5177969⟩,
  ⟨(-49999999),86602539,350078,(-606353),700157⟩,
  ⟨49999999,(-86602539),2889539,5004828,5779078⟩,
  ⟨39231136,(-91983246),0,0,1⟩,
  ⟨49999999,86602539,12836256,12770000,18106418⟩,
  ⟨(-49999999),86602539,49649922,(-49393647),70034614⟩,
  ⟨49999999,(-86602539),29789953,29636188,42020768⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_20:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1:ℚ):ℝ)) ((5672761/4000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_20_atoms freq0136 freq0136_injective (1:ℚ) (1/2:ℚ) (-1:ℚ) (5672761/4000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_21_atoms:List RationalAtom:=[⟨99999998,0,13811978,0,13811979⟩,
  ⟨(-49999999),86602539,1547005,(-2679492),3094011⟩,
  ⟨(-49999999),86602539,64641016,(-37320508),74641016⟩,
  ⟨49999999,(-86602539),20000000,34641016,40000000⟩,
  ⟨49999999,(-86602539),0,5358984,5358985⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_21:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((4278313/3125000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_21_atoms freq0136 freq0136_injective (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (4278313/3125000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_22_atoms:List RationalAtom:=[⟨99999998,0,7623957,0,7623958⟩,
  ⟨99999998,0,49282032,28452995,56905990⟩,
  ⟨(-49999999),86602539,3094011,(-5358984),6188022⟩,
  ⟨(-49999999),86602539,40000000,(-23094011),46188022⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_22:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((0:ℚ):ℝ)) ((116906013/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_22_atoms freq0136 freq0136_injective (1:ℚ) (1/2:ℚ) (0:ℚ) (116906013/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_23_atoms:List RationalAtom:=[⟨99999998,0,10717968,0,10717969⟩,
  ⟨99999998,0,69282032,40000000,80000000⟩,
  ⟨(-99999998),0,0,(-5358984),5358985⟩,
  ⟨(-99999998),0,20000000,(-34641016),40000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_23:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((68038489/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_23_atoms freq0136 freq0136_injective (1:ℚ) (1/2:ℚ) (1/2:ℚ) (68038489/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_24_atoms:List RationalAtom:=[⟨99999998,0,350078,606353,700157⟩,
  ⟨(-99999998),0,350078,(-606353),700157⟩,
  ⟨(-60044260),79966784,0,0,1⟩,
  ⟨39231136,(-91983246),0,0,1⟩,
  ⟨99999998,0,46384895,46145473,65429070⟩,
  ⟨49999999,86602539,28672012,(-28524017),40443836⟩,
  ⟨(-49999999),86602539,3265027,3248174,4605545⟩,
  ⟨(-99999998),0,20977910,(-20869629),29590778⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_24:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1:ℚ):ℝ)) ((141469569/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_24_atoms freq0136 freq0136_injective (1:ℚ) (1/2:ℚ) (1:ℚ) (141469569/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_25_atoms:List RationalAtom:=[⟨(-49999999),(-86602539),350078,(-606353),700157⟩,
  ⟨49999999,(-86602539),350078,606353,700157⟩,
  ⟨(-99275396),(-12016462),0,0,1⟩,
  ⟨49999999,86602539,33482662,33309836,47229587⟩,
  ⟨(-49999999),86602539,49649922,(-49393647),70034614⟩,
  ⟨(-99999998),0,11796453,11735564,16639705⟩,
  ⟨49999999,(-86602539),4370807,4348246,6165323⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_25:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1:ℚ):ℝ)) ((70734783/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_25_atoms freq0136 freq0136_injective (1:ℚ) (1:ℚ) (-1:ℚ) (70734783/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_26_atoms:List RationalAtom:=[⟨99999998,0,10717968,0,10717969⟩,
  ⟨99999998,0,3397460,(-1961524),3923049⟩,
  ⟨49999999,86602539,18038476,31243557,36076953⟩,
  ⟨(-49999999),86602539,65884573,(-38038476),76076952⟩,
  ⟨(-99999998),0,0,5358984,5358985⟩,
  ⟨49999999,(-86602539),1961524,3397460,3923049⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_26:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((8504811/6250000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_26_atoms freq0136 freq0136_injective (1:ℚ) (1:ℚ) (-1/2:ℚ) (8504811/6250000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_27_atoms:List RationalAtom:=[⟨99999998,0,13397460,7735027,15470055⟩,
  ⟨99999998,0,7735027,13397460,15470055⟩,
  ⟨(-49999999),86602539,42264973,0,42264974⟩,
  ⟨(-49999999),86602539,36602540,(-21132487),42264973⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_27:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((0:ℚ):ℝ)) ((57735039/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_27_atoms freq0136 freq0136_injective (1:ℚ) (1:ℚ) (0:ℚ) (57735039/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_28_atoms:List RationalAtom:=[⟨99999998,0,38038476,21961524,43923049⟩,
  ⟨99999998,0,6188022,10717968,12376044⟩,
  ⟨(-49999999),86602539,23094011,0,23094012⟩,
  ⟨(-49999999),86602539,12679492,7320508,14641017⟩,
  ⟨(-99999998),0,0,(-5358984),5358985⟩,
  ⟨(-99999998),0,20000000,(-34641016),40000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_28:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((17424141/12500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_28_atoms freq0136 freq0136_injective (1:ℚ) (1:ℚ) (1/2:ℚ) (17424141/12500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0136_29_atoms:List RationalAtom:=[⟨99999998,0,2641136,1524860,3049721⟩,
  ⟨49999999,86602539,945262,(-545747),1091495⟩,
  ⟨(-99999998),0,3376751,(-1949568),3899137⟩,
  ⟨(-96592581),(-25881904),0,(-3089927),3089928⟩,
  ⟨96592581,(-25881904),0,3717100,3717101⟩,
  ⟨99992742,1204637,46149588,43893964,63690381⟩,
  ⟨(-59019128),80726341,1029694,65537,1031778⟩,
  ⟨(-99992742),1204637,45857570,(-43616219),63287371⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0136_29:dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1:ℚ):ℝ)) ((71428467/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0136_29_atoms freq0136 freq0136_injective (1:ℚ) (1:ℚ) (1:ℚ) (71428467/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

end R533.Actual
