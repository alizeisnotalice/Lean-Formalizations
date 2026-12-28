module
public import R533.ActualCertifiedCells

@[expose] public section
namespace R533.Actual
def freq0236:Fin 4→ℕ:=![0,2,3,6]

theorem freq0236_injective:Function.Injective freq0236:=by decide

def v0236_0_atoms:List RationalAtom:=[⟨99999998,0,2698509,1557985,3115970⟩,
  ⟨49999999,86602539,303318,(-175121),350242⟩,
  ⟨(-49999999),86602539,303318,175121,350242⟩,
  ⟨(-99999998),0,2698509,(-1557985),3115970⟩,
  ⟨99275396,12016462,6032742,3376298,6913275⟩,
  ⟨(-99275396),12016462,6032742,(-3376298),6913275⟩,
  ⟨99989465,(-1451379),40965432,44801416,60706948⟩,
  ⟨(-99989465),(-1451379),40965432,(-44801416),60706948⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_0:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1:ℚ):ℝ)) ((142172889/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_0_atoms freq0236 freq0236_injective (-1:ℚ) (0:ℚ) (-1:ℚ) (142172889/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_1_atoms:List RationalAtom:=[⟨99999998,0,20000000,34641016,40000000⟩,
  ⟨99999998,0,0,5358984,5358985⟩,
  ⟨(-99999998),0,10717968,0,10717969⟩,
  ⟨(-99999998),0,69282032,(-40000000),80000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_1:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((136076979/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_1_atoms freq0236 freq0236_injective (-1:ℚ) (0:ℚ) (-1/2:ℚ) (136076979/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_2_atoms:List RationalAtom:=[⟨(-99999998),0,100000000,0,100000001⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_2:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((0:ℚ):ℝ)) ((100000023/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_2_atoms freq0236 freq0236_injective (-1:ℚ) (0:ℚ) (0:ℚ) (100000023/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_3_atoms:List RationalAtom:=[⟨99999998,0,0,(-5358984),5358985⟩,
  ⟨99999998,0,20000000,(-34641016),40000000⟩,
  ⟨(-99999998),0,10717968,0,10717969⟩,
  ⟨(-99999998),0,69282032,40000000,80000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_3:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((136076979/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_3_atoms freq0236 freq0236_injective (-1:ℚ) (0:ℚ) (1/2:ℚ) (136076979/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_4_atoms:List RationalAtom:=[⟨99999998,0,2604894,(-1503936),3007873⟩,
  ⟨(-99999998),0,3001827,1733105,3466211⟩,
  ⟨(-49999999),(-86602539),396933,(-229169),458339⟩,
  ⟨(-99275396),(-12016462),5670611,3173627,6498288⟩,
  ⟨60044260,(-79966784),362130,202671,414987⟩,
  ⟨99275396,(-12016462),6032742,(-3376298),6913275⟩,
  ⟨99989465,1451379,40965432,(-44801416),60706948⟩,
  ⟨(-99989465),1451379,40965432,44801416,60706948⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_4:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1:ℚ):ℝ)) ((142172893/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_4_atoms freq0236 freq0236_injective (-1:ℚ) (0:ℚ) (1:ℚ) (142172893/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_5_atoms:List RationalAtom:=[⟨99999998,0,350078,606353,700157⟩,
  ⟨(-99999998),0,350078,(-606353),700157⟩,
  ⟨(-60044260),79966784,0,0,1⟩,
  ⟨99999998,0,35285288,35103158,49772315⟩,
  ⟨49999999,86602539,48287620,(-48038377),68112994⟩,
  ⟨(-49999999),86602539,14364634,14290489,20262300⟩,
  ⟨(-99999998),0,1362302,(-1355270),1921621⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_5:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1:ℚ):ℝ)) ((1105231/781250:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_5_atoms freq0236 freq0236_injective (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1105231/781250:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_6_atoms:List RationalAtom:=[⟨99999998,0,20493082,35495059,40986164⟩,
  ⟨96592581,25881904,2596164,1498896,2997792⟩,
  ⟨49999999,86602539,44330030,(-25593955),51187910⟩,
  ⟨25881904,96592581,0,(-2527849),2527850⟩,
  ⟨(-25881904),96592581,(-1733867),1001048,2002097⟩,
  ⟨(-96592581),25881904,2762820,1595115,3190230⟩,
  ⟨(-99999998),0,11688069,0,11688070⟩,
  ⟨(-99999998),0,19863702,(-11468314),22936628⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_6:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((68758383/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_6_atoms freq0236 freq0236_injective (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (68758383/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_7_atoms:List RationalAtom:=[⟨49999999,86602539,3094011,(-5358984),6188022⟩,
  ⟨49999999,86602539,40000000,(-23094011),46188022⟩,
  ⟨(-99999998),0,7623957,0,7623958⟩,
  ⟨(-99999998),0,49282032,28452995,56905990⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_7:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((0:ℚ):ℝ)) ((58453007/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_7_atoms freq0236 freq0236_injective (-1:ℚ) (1/2:ℚ) (0:ℚ) (58453007/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_8_atoms:List RationalAtom:=[⟨49999999,86602539,3094011,0,3094012⟩,
  ⟨49999999,86602539,15358984,8867513,17735027⟩,
  ⟨(-49999999),86602539,0,(-5358984),5358985⟩,
  ⟨(-99999998),0,7623957,0,7623958⟩,
  ⟨(-99999998),0,53923048,31132487,62264973⟩,
  ⟨(-49999999),(-86602539),20000000,(-34641016),40000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_8:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((6803849/5000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_8_atoms freq0236 freq0236_injective (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (6803849/5000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_9_atoms:List RationalAtom:=[⟨(-99999998),0,350078,606353,700157⟩,
  ⟨(-49999999),(-86602539),350078,(-606353),700157⟩,
  ⟨99999998,0,9985509,(-9933968),14085245⟩,
  ⟨(-49999999),86602539,8517425,(-8473462),12014412⟩,
  ⟨(-99999998),0,49649922,49393647,70034614⟩,
  ⟨(-49999999),(-86602539),31146987,(-30986217),43934957⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_9:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1:ℚ):ℝ)) ((141469569/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_9_atoms freq0236 freq0236_injective (-1:ℚ) (1/2:ℚ) (1:ℚ) (141469569/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_10_atoms:List RationalAtom:=[⟨99999998,0,350078,606353,700157⟩,
  ⟨49999999,86602539,147961,(-256275),295922⟩,
  ⟨49999999,(-86602539),202118,(-350078),404236⟩,
  ⟨99999998,0,20984526,20876211,29600111⟩,
  ⟨49999999,86602539,49649922,(-49393647),70034614⟩,
  ⟨(-49999999),(-86602539),28665396,28517435,40434503⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_10:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1:ℚ):ℝ)) ((1105231/781250:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_10_atoms freq0236 freq0236_injective (-1:ℚ) (1:ℚ) (-1:ℚ) (1105231/781250:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_11_atoms:List RationalAtom:=[⟨99999998,0,9106836,15773503,18213673⟩,
  ⟨99999998,0,0,5358984,5358985⟩,
  ⟨49999999,86602539,10717968,0,10717969⟩,
  ⟨49999999,86602539,69282032,(-40000000),80000000⟩,
  ⟨(-49999999),86602539,6012825,10414519,12025651⟩,
  ⟨(-49999999),(-86602539),4880339,8452995,9760678⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_11:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((136076979/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_11_atoms freq0236 freq0236_injective (-1:ℚ) (1:ℚ) (-1/2:ℚ) (136076979/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_12_atoms:List RationalAtom:=[⟨49999999,86602539,42264973,0,42264974⟩,
  ⟨49999999,86602539,36602540,(-21132487),42264973⟩,
  ⟨(-99999998),0,13397460,7735027,15470055⟩,
  ⟨(-99999998),0,7735027,13397460,15470055⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_12:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((0:ℚ):ℝ)) ((57735039/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_12_atoms freq0236 freq0236_injective (-1:ℚ) (1:ℚ) (0:ℚ) (57735039/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_13_atoms:List RationalAtom:=[⟨49999999,86602539,17848146,0,17848147⟩,
  ⟨49999999,86602539,33515083,19349942,38699885⟩,
  ⟨25881904,96592581,5367293,(-3098808),6197617⟩,
  ⟨(-96592581),25881904,0,7156390,7156391⟩,
  ⟨(-99999998),0,16496268,9524125,19048250⟩,
  ⟨(-99999998),0,2847121,4931359,5694243⟩,
  ⟨(-70710677),(-70710677),3098808,(-1789098),3578196⟩,
  ⟨(-49999999),(-86602539),20827282,(-36073910),41654564⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_13:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((34969329/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_13_atoms freq0236 freq0236_injective (-1:ℚ) (1:ℚ) (1/2:ℚ) (34969329/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_14_atoms:List RationalAtom:=[⟨(-99999998),0,350078,606353,700157⟩,
  ⟨(-49999999),(-86602539),350078,(-606353),700157⟩,
  ⟨49999999,86602539,28813842,28665115,40643897⟩,
  ⟨(-49999999),86602539,148446,(-147680),209394⟩,
  ⟨(-99999998),0,20836080,20728531,29390717⟩,
  ⟨(-49999999),(-86602539),49501475,(-49245966),69825219⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_14:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1:ℚ):ℝ)) ((1105231/781250:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_14_atoms freq0236 freq0236_injective (-1:ℚ) (1:ℚ) (1:ℚ) (1105231/781250:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_15_atoms:List RationalAtom:=[⟨99999998,0,2604894,(-1503936),3007873⟩,
  ⟨(-99999998),0,3001827,1733105,3466211⟩,
  ⟨(-49999999),(-86602539),396933,(-229169),458339⟩,
  ⟨(-99275396),(-12016462),5670611,3173627,6498288⟩,
  ⟨60044260,(-79966784),362130,202671,414987⟩,
  ⟨99275396,(-12016462),6032742,(-3376298),6913275⟩,
  ⟨99989465,1451379,40965432,(-44801416),60706948⟩,
  ⟨(-99989465),1451379,40965432,44801416,60706948⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_15:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1:ℚ):ℝ)) ((142172893/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_15_atoms freq0236 freq0236_injective (1:ℚ) (0:ℚ) (-1:ℚ) (142172893/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_16_atoms:List RationalAtom:=[⟨99999998,0,10717968,0,10717969⟩,
  ⟨99999998,0,69282032,(-40000000),80000000⟩,
  ⟨(-99999998),0,20000000,34641016,40000000⟩,
  ⟨(-99999998),0,0,5358984,5358985⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_16:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((136076979/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_16_atoms freq0236 freq0236_injective (1:ℚ) (0:ℚ) (-1/2:ℚ) (136076979/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_17_atoms:List RationalAtom:=[⟨99999998,0,100000000,0,100000001⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_17:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((0:ℚ):ℝ)) ((100000023/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_17_atoms freq0236 freq0236_injective (1:ℚ) (0:ℚ) (0:ℚ) (100000023/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_18_atoms:List RationalAtom:=[⟨99999998,0,10717968,0,10717969⟩,
  ⟨99999998,0,64641016,37320508,74641016⟩,
  ⟨49999999,86602539,0,(-5358984),5358985⟩,
  ⟨(-49999999),86602539,4641016,2679492,5358984⟩,
  ⟨(-99999998),0,20000000,(-34641016),40000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_18:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((136076979/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_18_atoms freq0236 freq0236_injective (1:ℚ) (0:ℚ) (1/2:ℚ) (136076979/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_19_atoms:List RationalAtom:=[⟨99999998,0,2698509,1557985,3115970⟩,
  ⟨49999999,86602539,303318,(-175121),350242⟩,
  ⟨(-49999999),86602539,303318,175121,350242⟩,
  ⟨(-99999998),0,2698509,(-1557985),3115970⟩,
  ⟨99275396,12016462,6032742,3376298,6913275⟩,
  ⟨(-99275396),12016462,6032742,(-3376298),6913275⟩,
  ⟨99989465,(-1451379),40965432,44801416,60706948⟩,
  ⟨(-99989465),(-1451379),40965432,(-44801416),60706948⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_19:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((1:ℚ):ℝ)) ((142172889/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_19_atoms freq0236 freq0236_injective (1:ℚ) (0:ℚ) (1:ℚ) (142172889/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_20_atoms:List RationalAtom:=[⟨(-99999998),0,350078,606353,700157⟩,
  ⟨(-49999999),(-86602539),350078,(-606353),700157⟩,
  ⟨99999998,0,9985509,(-9933968),14085245⟩,
  ⟨(-49999999),86602539,8517425,(-8473462),12014412⟩,
  ⟨(-99999998),0,49649922,49393647,70034614⟩,
  ⟨(-49999999),(-86602539),31146987,(-30986217),43934957⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_20:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1:ℚ):ℝ)) ((141469569/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_20_atoms freq0236 freq0236_injective (1:ℚ) (1/2:ℚ) (-1:ℚ) (141469569/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_21_atoms:List RationalAtom:=[⟨99999998,0,11688069,0,11688070⟩,
  ⟨99999998,0,19863702,(-11468314),22936628⟩,
  ⟨(-99999998),0,20493082,35495059,40986164⟩,
  ⟨(-96592581),(-25881904),2596164,1498896,2997792⟩,
  ⟨(-49999999),(-86602539),44330030,(-25593955),51187910⟩,
  ⟨(-25881904),(-96592581),0,(-2527849),2527850⟩,
  ⟨25881904,(-96592581),(-1733867),1001048,2002097⟩,
  ⟨96592581,(-25881904),2762820,1595115,3190230⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_21:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((68758383/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_21_atoms freq0236 freq0236_injective (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (68758383/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_22_atoms:List RationalAtom:=[⟨99999998,0,7623957,0,7623958⟩,
  ⟨99999998,0,49282032,28452995,56905990⟩,
  ⟨(-49999999),(-86602539),3094011,(-5358984),6188022⟩,
  ⟨(-49999999),(-86602539),40000000,(-23094011),46188022⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_22:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((0:ℚ):ℝ)) ((58453007/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_22_atoms freq0236 freq0236_injective (1:ℚ) (1/2:ℚ) (0:ℚ) (58453007/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_23_atoms:List RationalAtom:=[⟨99999998,0,7623957,0,7623958⟩,
  ⟨99999998,0,49282032,28452995,56905990⟩,
  ⟨49999999,86602539,0,(-5358984),5358985⟩,
  ⟨49999999,86602539,20000000,(-34641016),40000000⟩,
  ⟨(-49999999),(-86602539),3094011,0,3094012⟩,
  ⟨(-49999999),(-86602539),20000000,11547005,23094011⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_23:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((6803849/5000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_23_atoms freq0236 freq0236_injective (1:ℚ) (1/2:ℚ) (1/2:ℚ) (6803849/5000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_24_atoms:List RationalAtom:=[⟨99999998,0,350078,606353,700157⟩,
  ⟨(-99999998),0,350078,(-606353),700157⟩,
  ⟨(-60044260),79966784,0,0,1⟩,
  ⟨99999998,0,35285288,35103158,49772315⟩,
  ⟨49999999,86602539,48287620,(-48038377),68112994⟩,
  ⟨(-49999999),86602539,14364634,14290489,20262300⟩,
  ⟨(-99999998),0,1362302,(-1355270),1921621⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_24:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1:ℚ):ℝ)) ((1105231/781250:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_24_atoms freq0236 freq0236_injective (1:ℚ) (1/2:ℚ) (1:ℚ) (1105231/781250:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_25_atoms:List RationalAtom:=[⟨(-99999998),0,350078,606353,700157⟩,
  ⟨(-49999999),(-86602539),350078,(-606353),700157⟩,
  ⟨49999999,86602539,28813842,28665115,40643897⟩,
  ⟨(-49999999),86602539,148446,(-147680),209394⟩,
  ⟨(-99999998),0,20836080,20728531,29390717⟩,
  ⟨(-49999999),(-86602539),49501475,(-49245966),69825219⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_25:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1:ℚ):ℝ)) ((1105231/781250:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_25_atoms freq0236 freq0236_injective (1:ℚ) (1:ℚ) (-1:ℚ) (1105231/781250:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_26_atoms:List RationalAtom:=[⟨99999998,0,10717968,0,10717969⟩,
  ⟨49999999,86602539,10566243,18301270,21132487⟩,
  ⟨(-99999998),0,9433757,16339746,18867514⟩,
  ⟨(-99999998),0,0,4226497,4226498⟩,
  ⟨(-49999999),(-86602539),69282032,(-40000000),80000000⟩,
  ⟨49999999,(-86602539),0,1132487,1132488⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_26:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((6803849/5000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_26_atoms freq0236 freq0236_injective (1:ℚ) (1:ℚ) (-1/2:ℚ) (6803849/5000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_27_atoms:List RationalAtom:=[⟨99999998,0,13397460,7735027,15470055⟩,
  ⟨99999998,0,7735027,13397460,15470055⟩,
  ⟨(-49999999),(-86602539),42264973,0,42264974⟩,
  ⟨(-49999999),(-86602539),36602540,(-21132487),42264973⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_27:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((0:ℚ):ℝ)) ((57735039/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_27_atoms freq0236 freq0236_injective (1:ℚ) (1:ℚ) (0:ℚ) (57735039/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_28_atoms:List RationalAtom:=[⟨99999998,0,16496268,9524125,19048250⟩,
  ⟨99999998,0,2847121,4931359,5694243⟩,
  ⟨70710677,70710677,3098808,(-1789098),3578196⟩,
  ⟨49999999,86602539,20827282,(-36073910),41654564⟩,
  ⟨(-49999999),(-86602539),17848146,0,17848147⟩,
  ⟨(-49999999),(-86602539),33515083,19349942,38699885⟩,
  ⟨(-25881904),(-96592581),5367293,(-3098808),6197617⟩,
  ⟨96592581,(-25881904),0,7156390,7156391⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_28:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((34969329/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_28_atoms freq0236 freq0236_injective (1:ℚ) (1:ℚ) (1/2:ℚ) (34969329/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0236_29_atoms:List RationalAtom:=[⟨99999998,0,350078,606353,700157⟩,
  ⟨49999999,86602539,147961,(-256275),295922⟩,
  ⟨49999999,(-86602539),202118,(-350078),404236⟩,
  ⟨99999998,0,20984526,20876211,29600111⟩,
  ⟨49999999,86602539,49649922,(-49393647),70034614⟩,
  ⟨(-49999999),(-86602539),28665396,28517435,40434503⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0236_29:dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1:ℚ):ℝ)) ((1105231/781250:ℚ):ℝ):=by
  convert rational_vertex_bound v0236_29_atoms freq0236 freq0236_injective (1:ℚ) (1:ℚ) (1:ℚ) (1105231/781250:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

end R533.Actual
