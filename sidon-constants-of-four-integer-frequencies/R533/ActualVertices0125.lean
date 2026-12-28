module
public import R533.ActualCertifiedCells

@[expose] public section
namespace R533.Actual
def freq0125:Fin 4→ℕ:=![0,1,2,5]

theorem freq0125_injective:Function.Injective freq0125:=by decide

def v0125_0_atoms:List RationalAtom:=[⟨99999998,0,13336506,0,13336507⟩,
  ⟨96592581,25881904,23553921,0,23553922⟩,
  ⟨49999999,86602539,3634685,(-2098486),4196973⟩,
  ⟨(-86602539),(-49999999),6778958,11741500,13557917⟩,
  ⟨0,(-99999998),2078422,1199977,2399955⟩,
  ⟨99833014,5776581,4640394,923789,4731453⟩,
  ⟨31290925,94978301,42698562,(-35750272),55688861⟩,
  ⟨(-90597940),(-42332173),3278552,23983492,24206545⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_0:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1:ℚ):ℝ)) ((2833443/2000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_0_atoms freq0125 freq0125_injective (-1:ℚ) (0:ℚ) (-1:ℚ) (2833443/2000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_1_atoms:List RationalAtom:=[⟨99999998,0,14533338,0,14533339⟩,
  ⟨96592581,25881904,14505348,0,14505349⟩,
  ⟨49999999,86602539,11804050,(-6815071),13630143⟩,
  ⟨25881904,96592581,8278741,(-14339199),16557482⟩,
  ⟨25881904,96592581,35400851,(-20438691),40877382⟩,
  ⟨(-86602539),(-49999999),9102751,15766427,18205502⟩,
  ⟨(-86602539),(-49999999),0,22145973,22145974⟩,
  ⟨0,(-99999998),6374921,3680563,7361126⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_1:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((147816313/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_1_atoms freq0125 freq0125_injective (-1:ℚ) (0:ℚ) (-3/4:ℚ) (147816313/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_2_atoms:List RationalAtom:=[⟨96592581,25881904,18844598,0,18844599⟩,
  ⟨49999999,86602539,104239,(-60182),120365⟩,
  ⟨25881904,96592581,35713245,(-20619052),41238104⟩,
  ⟨(-86602539),(-49999999),0,22741254,22741255⟩,
  ⟨(-70710677),(-70710677),722264,1250999,1444529⟩,
  ⟨0,(-99999998),21058468,12158112,24316225⟩,
  ⟨23883190,97106091,21189136,(-22456305),30874992⟩,
  ⟨(-84279804),(-53822990),2368050,6985174,7375658⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_2:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((29391149/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_2_atoms freq0125 freq0125_injective (-1:ℚ) (0:ℚ) (-1/2:ℚ) (29391149/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_3_atoms:List RationalAtom:=[⟨49999999,86602539,1383760,(-798914),1597829⟩,
  ⟨25881904,96592581,51078680,(-29490289),58980579⟩,
  ⟨0,99999998,9690376,(-16784223),19380752⟩,
  ⟨(-86602539),(-49999999),0,15817539,15817540⟩,
  ⟨(-49999999),(-86602539),4693877,8130034,9387755⟩,
  ⟨(-25881904),(-96592581),3450923,5977175,6901847⟩,
  ⟨0,(-99999998),6725735,3883105,7766210⟩,
  ⟨25881904,(-96592581),22976649,13265574,26531149⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_3:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((73181839/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_3_atoms freq0125 freq0125_injective (-1:ℚ) (0:ℚ) (-1/4:ℚ) (73181839/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_4_atoms:List RationalAtom:=[⟨(-25881904),96592581,1664083,(-2882276),3328166⟩,
  ⟨(-49999999),86602539,0,(-469116),469117⟩,
  ⟨(-99999998),0,(-460934),0,460935⟩,
  ⟨(-49999999),(-86602539),0,469116,469117⟩,
  ⟨(-25881904),(-96592581),1664083,2882276,3328166⟩,
  ⟨2218037,99975397,48566384,(-45943981),66854642⟩,
  ⟨2218037,(-99975397),48566384,45943981,66854642⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_4:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((0:ℚ):ℝ)) ((28352959/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_4_atoms freq0125 freq0125_injective (-1:ℚ) (0:ℚ) (0:ℚ) (28352959/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_5_atoms:List RationalAtom:=[⟨25881904,96592581,22976649,(-13265574),26531149⟩,
  ⟨0,99999998,6725735,(-3883105),7766210⟩,
  ⟨(-25881904),96592581,3450923,(-5977175),6901847⟩,
  ⟨(-49999999),86602539,4693877,(-8130034),9387755⟩,
  ⟨(-86602539),49999999,0,(-15817539),15817540⟩,
  ⟨0,(-99999998),9690376,16784223,19380752⟩,
  ⟨25881904,(-96592581),51078680,29490289,58980579⟩,
  ⟨49999999,(-86602539),1383760,798914,1597829⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_5:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((73181839/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_5_atoms freq0125 freq0125_injective (-1:ℚ) (0:ℚ) (1/4:ℚ) (73181839/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_6_atoms:List RationalAtom:=[⟨0,99999998,21058468,(-12158112),24316225⟩,
  ⟨(-70710677),70710677,722264,(-1250999),1444529⟩,
  ⟨(-86602539),49999999,0,(-22741254),22741255⟩,
  ⟨25881904,(-96592581),35713245,20619052,41238104⟩,
  ⟨49999999,(-86602539),104239,60182,120365⟩,
  ⟨96592581,(-25881904),18844598,0,18844599⟩,
  ⟨(-84279804),53822990,2368050,(-6985174),7375658⟩,
  ⟨23883190,(-97106091),21189136,22456305,30874992⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_6:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((29391149/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_6_atoms freq0125 freq0125_injective (-1:ℚ) (0:ℚ) (1/2:ℚ) (29391149/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_7_atoms:List RationalAtom:=[⟨99999998,0,14533338,0,14533339⟩,
  ⟨0,99999998,6374921,(-3680563),7361126⟩,
  ⟨(-86602539),49999999,0,(-22145973),22145974⟩,
  ⟨(-86602539),49999999,9102751,(-15766427),18205502⟩,
  ⟨25881904,(-96592581),35400851,20438691,40877382⟩,
  ⟨25881904,(-96592581),8278741,14339199,16557482⟩,
  ⟨49999999,(-86602539),11804050,6815071,13630143⟩,
  ⟨96592581,(-25881904),14505348,0,14505349⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_7:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((147816313/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_7_atoms freq0125 freq0125_injective (-1:ℚ) (0:ℚ) (3/4:ℚ) (147816313/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_8_atoms:List RationalAtom:=[⟨99999998,0,21760751,0,21760752⟩,
  ⟨(-86602539),49999999,0,(-10311984),10311985⟩,
  ⟨(-86602539),49999999,10165926,(-17607900),20331852⟩,
  ⟨(-96592581),25881904,0,(-9746501),9746502⟩,
  ⟨25881904,(-96592581),25919707,14964750,29929500⟩,
  ⟨25881904,(-96592581),8498577,14719966,16997153⟩,
  ⟨49999999,(-86602539),13824656,7981669,15963338⟩,
  ⟨96592581,(-25881904),19830383,0,19830384⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_8:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1:ℚ):ℝ)) ((144871483/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_8_atoms freq0125 freq0125_injective (-1:ℚ) (0:ℚ) (1:ℚ) (144871483/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_9_atoms:List RationalAtom:=[⟨99999998,0,31717970,18312379,36624758⟩,
  ⟨99999998,0,50954,88254,101908⟩,
  ⟨96592581,25881904,4167183,2405924,4811849⟩,
  ⟨49999999,86602539,9812853,(-5665453),11330907⟩,
  ⟨25881904,96592581,3454352,(-5983114),6908705⟩,
  ⟨25881904,96592581,43642295,(-25196891),50393782⟩,
  ⟨(-96592581),(-25881904),0,3647128,3647129⟩,
  ⟨(-86602539),(-49999999),7154393,12391773,14308787⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_9:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-1:ℚ):ℝ)) ((64063919/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_9_atoms freq0125 freq0125_injective (-1:ℚ) (1/4:ℚ) (-1:ℚ) (64063919/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_10_atoms:List RationalAtom:=[⟨99999998,0,24977098,14420534,28841069⟩,
  ⟨49999999,86602539,6143986,0,6143987⟩,
  ⟨49999999,86602539,7725041,(-4460055),8920110⟩,
  ⟨25881904,96592581,54703688,(-31583189),63166378⟩,
  ⟨(-86602539),(-49999999),3067046,5312280,6134093⟩,
  ⟨(-86602539),(-49999999),0,11935519,11935520⟩,
  ⟨(-70710677),(-70710677),2097213,3632479,4194426⟩,
  ⟨0,(-99999998),1285928,742431,1484862⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_10:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((65410231/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_10_atoms freq0125 freq0125_injective (-1:ℚ) (1/4:ℚ) (-3/4:ℚ) (65410231/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_11_atoms:List RationalAtom:=[⟨99999998,0,1965996,1135068,2270137⟩,
  ⟨96592581,25881904,10125283,5845835,11691670⟩,
  ⟨49999999,86602539,12138080,0,12138081⟩,
  ⟨25881904,96592581,3134124,0,3134125⟩,
  ⟨25881904,96592581,61129132,(-35292921),70585842⟩,
  ⟨(-86602539),(-49999999),0,18321451,18321452⟩,
  ⟨0,(-99999998),2898392,5020162,5796784⟩,
  ⟨25881904,(-96592581),8608993,4970405,9940810⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_11:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((33469729/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_11_atoms freq0125 freq0125_injective (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (33469729/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_12_atoms:List RationalAtom:=[⟨25881904,96592581,19672042,0,19672043⟩,
  ⟨25881904,96592581,53548583,(-30916289),61832578⟩,
  ⟨0,99999998,10771298,(-6218812),12437624⟩,
  ⟨(-86602539),(-49999999),0,1715157,1715158⟩,
  ⟨(-70710677),(-70710677),0,13648757,13648758⟩,
  ⟨0,(-99999998),1298763,749841,1499683⟩,
  ⟨0,(-99999998),10850363,18793380,21700727⟩,
  ⟨25881904,(-96592581),3858950,2227966,4455932⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_12:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((34240631/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_12_atoms freq0125 freq0125_injective (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (34240631/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_13_atoms:List RationalAtom:=[⟨25881904,96592581,15023234,0,15023235⟩,
  ⟨25881904,96592581,16736051,(-9662564),19325128⟩,
  ⟨0,99999998,38907999,(-22463543),44927088⟩,
  ⟨(-70710677),70710677,0,(-2420015),2420016⟩,
  ⟨(-70710677),70710677,422706,(-732149),845413⟩,
  ⟨(-86602539),49999999,0,(-7340156),7340157⟩,
  ⟨0,(-99999998),6456374,3727590,7455179⟩,
  ⟨0,(-99999998),22453636,38890838,44907272⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_13:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((28448701/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_13_atoms freq0125 freq0125_injective (-1:ℚ) (1/4:ℚ) (0:ℚ) (28448701/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_14_atoms:List RationalAtom:=[⟨25881904,96592581,6595656,0,6595657⟩,
  ⟨25881904,96592581,11710041,(-6760796),13521591⟩,
  ⟨0,99999998,29952359,(-17293003),34586006⟩,
  ⟨(-70710677),70710677,8130893,(-14083120),16261787⟩,
  ⟨(-86602539),49999999,7841940,(-13582639),15683881⟩,
  ⟨0,(-99999998),18767894,32506946,37535789⟩,
  ⟨25881904,(-96592581),8863215,5117180,10234360⟩,
  ⟨25881904,(-96592581),8138001,14095431,16276002⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_14:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((75347547/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_14_atoms freq0125 freq0125_injective (-1:ℚ) (1/4:ℚ) (1/4:ℚ) (75347547/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_15_atoms:List RationalAtom:=[⟨25881904,96592581,12881007,0,12881008⟩,
  ⟨25881904,96592581,14528706,(-8388152),16776305⟩,
  ⟨0,99999998,1877210,(-1083808),2167616⟩,
  ⟨(-70710677),70710677,11930354,(-20663980),23860709⟩,
  ⟨(-86602539),49999999,12676489,(-21956322),25352978⟩,
  ⟨25881904,(-96592581),16560077,9560965,19121930⟩,
  ⟨25881904,(-96592581),24555456,42531297,49110912⟩,
  ⟨96592581,(-25881904),4990702,0,4990703⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_15:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((77131089/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_15_atoms freq0125 freq0125_injective (-1:ℚ) (1/4:ℚ) (1/2:ℚ) (77131089/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_16_atoms:List RationalAtom:=[⟨25881904,96592581,11532432,0,11532433⟩,
  ⟨25881904,96592581,1286812,(-742941),1485883⟩,
  ⟨0,99999998,9073478,(-5238575),10477150⟩,
  ⟨(-70710677),70710677,3378607,(-5851919),6757215⟩,
  ⟨(-86602539),49999999,20973477,(-36327127),41946954⟩,
  ⟨25881904,(-96592581),3328906,1921945,3843890⟩,
  ⟨25881904,(-96592581),26695878,46238617,53391756⟩,
  ⟨96592581,(-25881904),23730411,0,23730412⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_16:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((15316571/10000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_16_atoms freq0125 freq0125_injective (-1:ℚ) (1/4:ℚ) (3/4:ℚ) (15316571/10000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_17_atoms:List RationalAtom:=[⟨99999998,0,28559105,0,28559106⟩,
  ⟨25881904,96592581,4086618,0,4086619⟩,
  ⟨0,99999998,60602,(-34988),69977⟩,
  ⟨(-49999999),86602539,9394722,(-5424045),10848091⟩,
  ⟨(-86602539),49999999,23500653,(-40704325),47001306⟩,
  ⟨25881904,(-96592581),25684042,44486065,51368084⟩,
  ⟨86602539,(-49999999),2905157,1677293,3354587⟩,
  ⟨96592581,(-25881904),5809102,0,5809103⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_17:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((1:ℚ):ℝ)) ((15109689/10000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_17_atoms freq0125 freq0125_injective (-1:ℚ) (1/4:ℚ) (1:ℚ) (15109689/10000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_18_atoms:List RationalAtom:=[⟨99999998,0,17156367,9905233,19810467⟩,
  ⟨99999998,0,9341547,16180033,18683094⟩,
  ⟨49999999,86602539,20687310,0,20687311⟩,
  ⟨25881904,96592581,993050,0,993051⟩,
  ⟨25881904,96592581,41356834,(-23877379),47754759⟩,
  ⟨(-70710677),(-70710677),360387,(-624208),720774⟩,
  ⟨(-70710677),(-70710677),10104506,(-5833839),11667679⟩,
  ⟨96592581,(-25881904),0,4250160,4250161⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_18:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1:ℚ):ℝ)) ((7785457/6250000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_18_atoms freq0125 freq0125_injective (-1:ℚ) (1/2:ℚ) (-1:ℚ) (7785457/6250000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_19_atoms:List RationalAtom:=[⟨99999998,0,7227842,4172997,8345994⟩,
  ⟨99999998,0,9932901,17204289,19865802⟩,
  ⟨49999999,86602539,13149332,0,13149333⟩,
  ⟨25881904,96592581,16481573,0,16481574⟩,
  ⟨25881904,96592581,45199201,(-26095771),52191542⟩,
  ⟨(-86602539),(-49999999),2201102,0,2201103⟩,
  ⟨(-86602539),(-49999999),5808049,3353278,6706557⟩,
  ⟨96592581,(-25881904),0,1365207,1365208⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_19:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((120307129/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_19_atoms freq0125 freq0125_injective (-1:ℚ) (1/2:ℚ) (-3/4:ℚ) (120307129/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_20_atoms:List RationalAtom:=[⟨99999998,0,9207038,5315686,10631372⟩,
  ⟨99999998,0,1433227,2482422,2866455⟩,
  ⟨49999999,86602539,18008565,0,18008566⟩,
  ⟨25881904,96592581,41795950,0,41795951⟩,
  ⟨25881904,96592581,30240303,(-17459247),34918495⟩,
  ⟨(-96592581),(-25881904),0,1490020,1490021⟩,
  ⟨(-96592581),(-25881904),(-685084),1186600,1370168⟩,
  ⟨(-86602539),(-49999999),0,6984519,6984520⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_20:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((118065569/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_20_atoms freq0125 freq0125_injective (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (118065569/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_21_atoms:List RationalAtom:=[⟨25881904,96592581,63662035,0,63662036⟩,
  ⟨25881904,96592581,27762834,(-16028879),32057760⟩,
  ⟨0,99999998,4534991,(-2618278),5236557⟩,
  ⟨(-99999998),0,(-542087),0,542088⟩,
  ⟨(-49999999),(-86602539),0,5187376,5187377⟩,
  ⟨(-25881904),(-96592581),218843,379047,437686⟩,
  ⟨(-25881904),(-96592581),0,5523132,5523133⟩,
  ⟨0,(-99999998),4363384,7557602,8726768⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_21:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((4854937/4000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_21_atoms freq0125 freq0125_injective (-1:ℚ) (1/2:ℚ) (-1/4:ℚ) (4854937/4000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_22_atoms:List RationalAtom:=[⟨25881904,96592581,63126955,0,63126956⟩,
  ⟨25881904,96592581,853963,(-493036),986072⟩,
  ⟨0,99999998,13286106,(-7670737),15341474⟩,
  ⟨(-70710677),70710677,5488349,(-9506099),10976698⟩,
  ⟨(-86602539),49999999,0,(-8220154),8220155⟩,
  ⟨(-86602539),49999999,1148507,(-1989273),2297015⟩,
  ⟨0,(-99999998),13777844,23863925,27555688⟩,
  ⟨25881904,(-96592581),2318277,4015373,4636554⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_22:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((0:ℚ):ℝ)) ((133140629/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_22_atoms freq0125 freq0125_injective (-1:ℚ) (1/2:ℚ) (0:ℚ) (133140629/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_23_atoms:List RationalAtom:=[⟨25881904,96592581,46218647,0,46218648⟩,
  ⟨0,99999998,6502968,0,6502969⟩,
  ⟨0,99999998,3976867,(-2296046),4592091⟩,
  ⟨(-70710677),70710677,8167972,(-14147342),16335944⟩,
  ⟨(-86602539),49999999,0,(-475100),475101⟩,
  ⟨(-86602539),49999999,12682826,(-21967300),25365653⟩,
  ⟨0,(-99999998),10487319,18164570,20974639⟩,
  ⟨25881904,(-96592581),11963401,20721218,23926802⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_23:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((72195931/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_23_atoms freq0125 freq0125_injective (-1:ℚ) (1/2:ℚ) (1/4:ℚ) (72195931/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_24_atoms:List RationalAtom:=[⟨25881904,96592581,33212063,0,33212064⟩,
  ⟨0,99999998,3136109,0,3136110⟩,
  ⟨(-70710677),70710677,4765945,(-2751620),5503240⟩,
  ⟨(-86602539),49999999,13625734,(-23600463),27251468⟩,
  ⟨25881904,(-96592581),24748386,42865462,49496773⟩,
  ⟨96592581,(-25881904),2057437,1187862,2375724⟩,
  ⟨(-74565738),66632952,16082882,(-18382105),24424596⟩,
  ⟨95991608,(-28028748),2371445,680864,2467251⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_24:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((73933621/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_24_atoms freq0125 freq0125_injective (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (73933621/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_25_atoms:List RationalAtom:=[⟨25881904,96592581,5422518,0,5422519⟩,
  ⟨0,99999998,17204653,0,17204654⟩,
  ⟨(-70710677),70710677,9102601,(-5255389),10510779⟩,
  ⟨(-86602539),49999999,23992477,(-41556189),47984954⟩,
  ⟨(-86602539),49999999,4043084,(-2334276),4668552⟩,
  ⟨25881904,(-96592581),20939693,36268612,41879386⟩,
  ⟨25881904,(-96592581),0,1737284,1737285⟩,
  ⟨96592581,(-25881904),19294974,11139958,22279917⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_25:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((75844031/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_25_atoms freq0125 freq0125_injective (-1:ℚ) (1/2:ℚ) (3/4:ℚ) (75844031/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_26_atoms:List RationalAtom:=[⟨99999998,0,1215635,701847,1403695⟩,
  ⟨0,99999998,13052232,0,13052233⟩,
  ⟨(-86602539),49999999,24055049,(-41664566),48110098⟩,
  ⟨(-86602539),49999999,17038082,(-9836941),19673883⟩,
  ⟨25881904,(-96592581),14312655,24790246,28625311⟩,
  ⟨25881904,(-96592581),0,3174648,3174649⟩,
  ⟨49999999,(-86602539),4612314,7988762,9224628⟩,
  ⟨96592581,(-25881904),25714032,14846004,29692007⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_26:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1:ℚ):ℝ)) ((152956523/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_26_atoms freq0125 freq0125_injective (-1:ℚ) (1/2:ℚ) (1:ℚ) (152956523/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_27_atoms:List RationalAtom:=[⟨25881904,96592581,63687977,0,63687978⟩,
  ⟨25881904,96592581,15970202,9220401,18440802⟩,
  ⟨(-70710677),70710677,1858079,(-3218287),3716158⟩,
  ⟨(-70710677),70710677,5108206,(-2949224),5898449⟩,
  ⟨(-86602539),49999999,0,(-7922107),7922108⟩,
  ⟨(-86602539),49999999,4632495,(-8023717),9264991⟩,
  ⟨0,(-99999998),1948952,1125228,2250456⟩,
  ⟨0,(-99999998),6794088,11767706,13588177⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_27:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((62384569/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_27_atoms freq0125 freq0125_injective (-1:ℚ) (3/4:ℚ) (0:ℚ) (62384569/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_28_atoms:List RationalAtom:=[⟨25881904,96592581,36302321,0,36302322⟩,
  ⟨25881904,96592581,13156295,7595791,15191582⟩,
  ⟨0,99999998,11654452,0,11654453⟩,
  ⟨(-70710677),70710677,12749344,(-7360837),14721675⟩,
  ⟨(-86602539),49999999,14937477,(-25872469),29874954⟩,
  ⟨0,(-99999998),7652215,13254025,15304430⟩,
  ⟨0,(-99999998),0,6238354,6238355⟩,
  ⟨25881904,(-96592581),3547896,6145137,7095793⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_28:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((136383581/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_28_atoms freq0125 freq0125_injective (-1:ℚ) (3/4:ℚ) (1/4:ℚ) (136383581/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_29_atoms:List RationalAtom:=[⟨25881904,96592581,28853112,0,28853113⟩,
  ⟨0,99999998,14206970,0,14206971⟩,
  ⟨(-70710677),70710677,24330606,(-14047282),28094564⟩,
  ⟨(-86602539),49999999,6969839,(-12072115),13939678⟩,
  ⟨(-86602539),49999999,17137516,(-9894350),19788700⟩,
  ⟨0,(-99999998),0,20864688,20864689⟩,
  ⟨25881904,(-96592581),8501957,14725821,17003914⟩,
  ⟨25881904,(-96592581),0,423238,423239⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_29:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((71587441/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_29_atoms freq0125 freq0125_injective (-1:ℚ) (3/4:ℚ) (1/2:ℚ) (71587441/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_30_atoms:List RationalAtom:=[⟨25881904,96592581,25292242,0,25292243⟩,
  ⟨(-70710677),70710677,26856873,(-15505823),31011646⟩,
  ⟨(-86602539),49999999,5981874,(-10360909),11963748⟩,
  ⟨(-86602539),49999999,27920019,(-16119630),32239261⟩,
  ⟨0,(-99999998),0,2626719,2626720⟩,
  ⟨25881904,(-96592581),9450406,16368583,18900812⟩,
  ⟨25881904,(-96592581),0,20393800,20393801⟩,
  ⟨96592581,(-25881904),4498587,2597260,5194521⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_30:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((147622769/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_30_atoms freq0125 freq0125_injective (-1:ℚ) (3/4:ℚ) (3/4:ℚ) (147622769/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_31_atoms:List RationalAtom:=[⟨25881904,96592581,12402507,0,12402508⟩,
  ⟨0,99999998,3778568,0,3778569⟩,
  ⟨(-70710677),70710677,17716198,(-10228452),20456904⟩,
  ⟨(-86602539),49999999,6471457,(-11208893),12942915⟩,
  ⟨(-86602539),49999999,38732968,(-22362489),44724979⟩,
  ⟨25881904,(-96592581),5068567,8779015,10137134⟩,
  ⟨25881904,(-96592581),0,25881516,25881517⟩,
  ⟨96592581,(-25881904),15829736,9139302,18278605⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_31:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((1:ℚ):ℝ)) ((148603149/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_31_atoms freq0125 freq0125_injective (-1:ℚ) (3/4:ℚ) (1:ℚ) (148603149/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_32_atoms:List RationalAtom:=[⟨99999998,0,11396398,19739141,22792797⟩,
  ⟨99999998,0,0,9358449,9358450⟩,
  ⟨49999999,86602539,35750967,0,35750968⟩,
  ⟨25881904,96592581,31045601,0,31045602⟩,
  ⟨(-70710677),(-70710677),16686071,(-28901122),33372142⟩,
  ⟨(-70710677),(-70710677),4993372,(-2882925),5765850⟩,
  ⟨(-49999999),(-86602539),127591,(-220994),255182⟩,
  ⟨96592581,(-25881904),0,2907452,2907453⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_32:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1:ℚ):ℝ)) ((141248461/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_32_atoms freq0125 freq0125_injective (-1:ℚ) (1:ℚ) (-1:ℚ) (141248461/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_33_atoms:List RationalAtom:=[⟨99999998,0,0,1808418,1808419⟩,
  ⟨49999999,86602539,20960827,0,20960828⟩,
  ⟨49999999,86602539,19033300,10988881,21977762⟩,
  ⟨25881904,96592581,51568456,0,51568457⟩,
  ⟨(-70710677),(-70710677),4065916,(-7042372),8131832⟩,
  ⟨(-70710677),(-70710677),1573340,(-908368),1816737⟩,
  ⟨(-49999999),(-86602539),6222566,(-10777801),12445133⟩,
  ⟨96592581,(-25881904),(-3424404),5931242,6848809⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_33:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((25111599/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_33_atoms freq0125 freq0125_injective (-1:ℚ) (1:ℚ) (-1/2:ℚ) (25111599/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_34_atoms:List RationalAtom:=[⟨49999999,86602539,7701455,13339312,15402911⟩,
  ⟨25881904,96592581,52496966,0,52496967⟩,
  ⟨25881904,96592581,14255196,8230241,16460483⟩,
  ⟨(-70710677),70710677,12027370,(-6944005),13888011⟩,
  ⟨(-86602539),49999999,0,(-2870723),2870724⟩,
  ⟨(-86602539),49999999,5931889,(-10274333),11863778⟩,
  ⟨25881904,(-96592581),5022837,0,5022838⟩,
  ⟨25881904,(-96592581),2564286,(-1480491),2960983⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_34:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((0:ℚ):ℝ)) ((24193343/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_34_atoms freq0125 freq0125_injective (-1:ℚ) (1:ℚ) (0:ℚ) (24193343/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_35_atoms:List RationalAtom:=[⟨25881904,96592581,22328425,0,22328426⟩,
  ⟨25881904,96592581,35273681,20365269,40730539⟩,
  ⟨(-70710677),70710677,2965300,0,2965301⟩,
  ⟨(-70710677),70710677,11351273,(-6553660),13107321⟩,
  ⟨(-86602539),49999999,13610808,(-23574611),27221617⟩,
  ⟨(-86602539),49999999,5602945,(-3234862),6469724⟩,
  ⟨0,(-99999998),6822697,11817258,13645395⟩,
  ⟨25881904,(-96592581),2044871,1180607,2361214⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_35:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((25765911/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_35_atoms freq0125 freq0125_injective (-1:ℚ) (1:ℚ) (1/4:ℚ) (25765911/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_36_atoms:List RationalAtom:=[⟨25881904,96592581,14826405,0,14826406⟩,
  ⟨25881904,96592581,23946682,13825623,27651247⟩,
  ⟨(-70710677),70710677,24777713,(-14305419),28610839⟩,
  ⟨(-86602539),49999999,5143912,(-8909516),10287824⟩,
  ⟨(-86602539),49999999,24564104,(-14182092),28364185⟩,
  ⟨0,(-99999998),59379,102848,118759⟩,
  ⟨0,(-99999998),0,11895331,11895332⟩,
  ⟨25881904,(-96592581),6681805,11573226,13363611⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_36:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((135118223/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_36_atoms freq0125 freq0125_injective (-1:ℚ) (1:ℚ) (1/2:ℚ) (135118223/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_37_atoms:List RationalAtom:=[⟨25881904,96592581,10933991,0,10933992⟩,
  ⟨25881904,96592581,14036402,8103920,16207841⟩,
  ⟨(-70710677),70710677,24766961,(-14299211),28598423⟩,
  ⟨(-86602539),49999999,42816869,(-24720331),49440662⟩,
  ⟨0,(-99999998),0,9854325,9854326⟩,
  ⟨25881904,(-96592581),2888319,5002716,5776639⟩,
  ⟨25881904,(-96592581),0,13427331,13427332⟩,
  ⟨96592581,(-25881904),4557459,2631250,5262501⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_37:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((139501731/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_37_atoms freq0125 freq0125_injective (-1:ℚ) (1:ℚ) (3/4:ℚ) (139501731/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_38_atoms:List RationalAtom:=[⟨25881904,96592581,1327772,0,1327773⟩,
  ⟨25881904,96592581,13339510,7701570,15403140⟩,
  ⟨(-70710677),70710677,18310255,(-10571431),21142862⟩,
  ⟨(-86602539),49999999,53019066,(-30610572),61221145⟩,
  ⟨0,(-99999998),0,3486117,3486118⟩,
  ⟨25881904,(-96592581),0,21142862,21142863⟩,
  ⟨96592581,(-25881904),13339510,7701570,15403140⟩,
  ⟨96592581,(-25881904),663886,1149885,1327773⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_38:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1:ℚ):ℝ)) ((70227417/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_38_atoms freq0125 freq0125_injective (-1:ℚ) (1:ℚ) (1:ℚ) (70227417/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_39_atoms:List RationalAtom:=[⟨99999998,0,13336506,0,13336507⟩,
  ⟨0,99999998,2078422,(-1199977),2399955⟩,
  ⟨(-86602539),49999999,6778958,(-11741500),13557917⟩,
  ⟨49999999,(-86602539),3634685,2098486,4196973⟩,
  ⟨96592581,(-25881904),23553921,0,23553922⟩,
  ⟨(-90597940),42332173,3278552,(-23983492),24206545⟩,
  ⟨31290925,(-94978301),42698562,35750272,55688861⟩,
  ⟨99833014,(-5776581),4640394,(-923789),4731453⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_39:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1:ℚ):ℝ)) ((2833443/2000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_39_atoms freq0125 freq0125_injective (1:ℚ) (0:ℚ) (-1:ℚ) (2833443/2000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_40_atoms:List RationalAtom:=[⟨99999998,0,21896992,0,21896993⟩,
  ⟨99999998,0,12903134,(-7449628),14899256⟩,
  ⟨(-86602539),49999999,13394294,(-23199597),26788588⟩,
  ⟨(-96592581),25881904,0,(-6516385),6516386⟩,
  ⟨25881904,(-96592581),8998288,5195164,10390328⟩,
  ⟨25881904,(-96592581),14971265,25930991,29942530⟩,
  ⟨49999999,(-86602539),10460643,6039455,12078911⟩,
  ⟨96592581,(-25881904),17375385,0,17375386⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_40:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((69944197/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_40_atoms freq0125 freq0125_injective (1:ℚ) (0:ℚ) (-3/4:ℚ) (69944197/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_41_atoms:List RationalAtom:=[⟨99999998,0,31936485,0,31936486⟩,
  ⟨99999998,0,17455162,(-10077743),20155486⟩,
  ⟨(-86602539),49999999,6113690,(-10589222),12227381⟩,
  ⟨(-86602539),49999999,487410,(-281406),562813⟩,
  ⟨(-96592581),25881904,6191125,(-10723343),12382250⟩,
  ⟨25881904,(-96592581),18174921,31479887,36349843⟩,
  ⟨49999999,(-86602539),332254,191827,383654⟩,
  ⟨96592581,(-25881904),19308951,0,19308952⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_41:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((133306889/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_41_atoms freq0125 freq0125_injective (1:ℚ) (0:ℚ) (-1/2:ℚ) (133306889/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_42_atoms:List RationalAtom:=[⟨99999998,0,59010696,0,59010697⟩,
  ⟨99999998,0,14524636,(-8385802),16771605⟩,
  ⟨(-86602539),49999999,4760768,(-2748631),5497262⟩,
  ⟨(-96592581),25881904,3954098,(-6848698),7908196⟩,
  ⟨0,(-99999998),(-1118521),1937335,2237042⟩,
  ⟨25881904,(-96592581),6224935,10781904,12449871⟩,
  ⟨25881904,(-96592581),0,5263893,5263894⟩,
  ⟨96592581,(-25881904),12643388,0,12643389⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_42:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((60890987/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_42_atoms freq0125 freq0125_injective (1:ℚ) (0:ℚ) (-1/4:ℚ) (60890987/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_43_atoms:List RationalAtom:=[⟨99999998,0,100000000,0,100000001⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_43:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((0:ℚ):ℝ)) ((100000017/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_43_atoms freq0125 freq0125_injective (1:ℚ) (0:ℚ) (0:ℚ) (100000017/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_44_atoms:List RationalAtom:=[⟨99999998,0,31936485,0,31936486⟩,
  ⟨99999998,0,17455162,10077743,20155486⟩,
  ⟨96592581,25881904,19308951,0,19308952⟩,
  ⟨49999999,86602539,332254,(-191827),383654⟩,
  ⟨25881904,96592581,18174921,(-31479887),36349843⟩,
  ⟨(-96592581),(-25881904),6191125,10723343,12382250⟩,
  ⟨(-86602539),(-49999999),487410,281406,562813⟩,
  ⟨(-86602539),(-49999999),6113690,10589222,12227381⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_44:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((133306889/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_44_atoms freq0125 freq0125_injective (1:ℚ) (0:ℚ) (1/2:ℚ) (133306889/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_45_atoms:List RationalAtom:=[⟨99999998,0,13336506,0,13336507⟩,
  ⟨96592581,25881904,23553921,0,23553922⟩,
  ⟨49999999,86602539,3634685,(-2098486),4196973⟩,
  ⟨(-86602539),(-49999999),6778958,11741500,13557917⟩,
  ⟨0,(-99999998),2078422,1199977,2399955⟩,
  ⟨99833014,5776581,4640394,923789,4731453⟩,
  ⟨31290925,94978301,42698562,(-35750272),55688861⟩,
  ⟨(-90597940),(-42332173),3278552,23983492,24206545⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_45:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((1:ℚ):ℝ)) ((2833443/2000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_45_atoms freq0125 freq0125_injective (1:ℚ) (0:ℚ) (1:ℚ) (2833443/2000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_46_atoms:List RationalAtom:=[⟨99999998,0,28559105,0,28559106⟩,
  ⟨25881904,96592581,4086618,0,4086619⟩,
  ⟨0,99999998,60602,(-34988),69977⟩,
  ⟨(-49999999),86602539,9394722,(-5424045),10848091⟩,
  ⟨(-86602539),49999999,23500653,(-40704325),47001306⟩,
  ⟨25881904,(-96592581),25684042,44486065,51368084⟩,
  ⟨86602539,(-49999999),2905157,1677293,3354587⟩,
  ⟨96592581,(-25881904),5809102,0,5809103⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_46:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-1:ℚ):ℝ)) ((15109689/10000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_46_atoms freq0125 freq0125_injective (1:ℚ) (1/4:ℚ) (-1:ℚ) (15109689/10000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_47_atoms:List RationalAtom:=[⟨99999998,0,37512321,0,37512322⟩,
  ⟨(-70710677),70710677,3273601,(-1890014),3780029⟩,
  ⟨(-86602539),49999999,23117635,(-40040918),46235270⟩,
  ⟨(-86602539),49999999,4714680,(-2722022),5444044⟩,
  ⟨25881904,(-96592581),16368024,28350250,32736049⟩,
  ⟨49999999,(-86602539),6611687,11451777,13223374⟩,
  ⟨86602539,(-49999999),5289009,3053611,6107222⟩,
  ⟨96592581,(-25881904),3113043,1797316,3594633⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_47:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((148632959/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_47_atoms freq0125 freq0125_injective (1:ℚ) (1/4:ℚ) (-3/4:ℚ) (148632959/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_48_atoms:List RationalAtom:=[⟨99999998,0,26150936,0,26150937⟩,
  ⟨(-86602539),49999999,10394534,(-18003860),20789068⟩,
  ⟨(-96592581),25881904,13477318,(-23343400),26954637⟩,
  ⟨25881904,(-96592581),10299014,17838415,20598028⟩,
  ⟨25881904,(-96592581),0,4603175,4603176⟩,
  ⟨49999999,(-86602539),2558774,4431927,5117549⟩,
  ⟨96592581,(-25881904),12050164,0,12050165⟩,
  ⟨96592581,(-25881904),25069260,14473744,28947489⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_48:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((145211067/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_48_atoms freq0125 freq0125_injective (1:ℚ) (1/4:ℚ) (-1/2:ℚ) (145211067/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_49_atoms:List RationalAtom:=[⟨99999998,0,44275615,0,44275616⟩,
  ⟨(-86602539),49999999,3041156,(-5267437),6082313⟩,
  ⟨(-96592581),25881904,15065127,(-26093565),30130254⟩,
  ⟨25881904,(-96592581),82707,143252,165414⟩,
  ⟨25881904,(-96592581),0,9008669,9008670⟩,
  ⟨49999999,(-86602539),1522634,2637280,3045269⟩,
  ⟨96592581,(-25881904),2113408,0,2113409⟩,
  ⟨96592581,(-25881904),33899353,19571800,39143601⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_49:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((33491141/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_49_atoms freq0125 freq0125_injective (1:ℚ) (1/4:ℚ) (-1/4:ℚ) (33491141/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_50_atoms:List RationalAtom:=[⟨99999998,0,51349873,0,51349874⟩,
  ⟨99999998,0,33338881,19248212,38496424⟩,
  ⟨96592581,25881904,251749,0,251750⟩,
  ⟨(-86602539),49999999,5175497,(-8964224),10350995⟩,
  ⟨(-96592581),25881904,2276430,(-3942892),4552860⟩,
  ⟨(-86602539),(-49999999),0,(-9393699),9393700⟩,
  ⟨(-70710677),(-70710677),(-1160154),(-2009445),2320308⟩,
  ⟨96592581,(-25881904),8767724,5062048,10124096⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_50:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((126840023/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_50_atoms freq0125 freq0125_injective (1:ℚ) (1/4:ℚ) (0:ℚ) (126840023/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_51_atoms:List RationalAtom:=[⟨99999998,0,1215635,701847,1403695⟩,
  ⟨0,99999998,13052232,0,13052233⟩,
  ⟨(-86602539),49999999,24055049,(-41664566),48110098⟩,
  ⟨(-86602539),49999999,17038082,(-9836941),19673883⟩,
  ⟨25881904,(-96592581),14312655,24790246,28625311⟩,
  ⟨25881904,(-96592581),0,3174648,3174649⟩,
  ⟨49999999,(-86602539),4612314,7988762,9224628⟩,
  ⟨96592581,(-25881904),25714032,14846004,29692007⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_51:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1:ℚ):ℝ)) ((152956523/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_51_atoms freq0125 freq0125_injective (1:ℚ) (1/2:ℚ) (-1:ℚ) (152956523/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_52_atoms:List RationalAtom:=[⟨99999998,0,12323409,7114923,14229847⟩,
  ⟨(-86602539),49999999,21285338,(-36867287),42570677⟩,
  ⟨(-86602539),49999999,24597143,(-14201167),28402335⟩,
  ⟨(-96592581),25881904,1344905,(-2329443),2689810⟩,
  ⟨25881904,(-96592581),8075578,13987311,16151156⟩,
  ⟨25881904,(-96592581),0,2212665,2212666⟩,
  ⟨49999999,(-86602539),9865827,17088113,19731654⟩,
  ⟨96592581,(-25881904),22507801,12994885,25989770⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_52:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((75988967/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_52_atoms freq0125 freq0125_injective (1:ℚ) (1/2:ℚ) (-3/4:ℚ) (75988967/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_53_atoms:List RationalAtom:=[⟨96592581,(-25881904),27065668,15626371,31252742⟩,
  ⟨(-90597940),42332173,10412906,(-13431929),16995451⟩,
  ⟨(-90543255),42449011,27878955,(-29740133),40764098⟩,
  ⟨38019719,(-92490543),2277505,8421389,8723923⟩,
  ⟨98849893,(-15122775),22226916,10640736,24642668⟩,
  ⟨(-94044961),33993308,3711064,(-5587722),6707804⟩,
  ⟨49256426,(-87027606),5897651,13871707,15073372⟩,
  ⟨98434530,(-17625067),529335,199581,565711⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_53:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((144725787/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_53_atoms freq0125 freq0125_injective (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (144725787/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_54_atoms:List RationalAtom:=[⟨99999998,0,11435935,6602540,13205081⟩,
  ⟨(-86602539),49999999,2187852,(-1263157),2526314⟩,
  ⟨(-96592581),25881904,21732089,(-37641083),43464179⟩,
  ⟨(-96592581),25881904,8136479,(-4697599),9395198⟩,
  ⟨(-25881904),(-96592581),(-1833417),0,1833418⟩,
  ⟨0,(-99999998),(-944296),545189,1090379⟩,
  ⟨96592581,(-25881904),57357849,33115570,66231140⟩,
  ⟨96592581,(-25881904),1927507,3338539,3855014⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_54:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((28320149/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_54_atoms freq0125 freq0125_injective (1:ℚ) (1/2:ℚ) (-1/4:ℚ) (28320149/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_55_atoms:List RationalAtom:=[⟨99999998,0,11256314,0,11256315⟩,
  ⟨99999998,0,57525983,33212642,66425284⟩,
  ⟨(-86602539),49999999,4214703,(-7300079),8429406⟩,
  ⟨(-86602539),49999999,14850608,(-8574002),17148005⟩,
  ⟨(-96592581),25881904,207041,(-358606),414083⟩,
  ⟨(-86602539),(-49999999),0,(-16700950),16700951⟩,
  ⟨(-70710677),(-70710677),0,(-7175656),7175657⟩,
  ⟨96592581,(-25881904),11945351,6896652,13793304⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_55:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((0:ℚ):ℝ)) ((70671511/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_55_atoms freq0125 freq0125_injective (1:ℚ) (1/2:ℚ) (0:ℚ) (70671511/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_56_atoms:List RationalAtom:=[⟨99999998,0,709621,0,709622⟩,
  ⟨99999998,0,66767230,38548078,77096157⟩,
  ⟨49999999,86602539,6213736,0,6213737⟩,
  ⟨49999999,86602539,12573254,(-7259171),14518343⟩,
  ⟨25881904,96592581,1284156,(-741408),1482816⟩,
  ⟨(-86602539),49999999,10975145,(-6336503),12673006⟩,
  ⟨(-86602539),(-49999999),1476858,(-2557993),2953716⟩,
  ⟨(-70710677),(-70710677),0,(-21653003),21653004⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_56:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((68650209/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_56_atoms freq0125 freq0125_injective (1:ℚ) (1/2:ℚ) (1/4:ℚ) (68650209/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_57_atoms:List RationalAtom:=[⟨99999998,0,55278473,31915041,63830083⟩,
  ⟨96592581,25881904,822259,474731,949463⟩,
  ⟨49999999,86602539,28699232,0,28699233⟩,
  ⟨49999999,86602539,4572273,(-2639803),5279607⟩,
  ⟨25881904,96592581,8150687,(-4705801),9411603⟩,
  ⟨(-70710677),(-70710677),0,(-7751611),7751612⟩,
  ⟨(-70710677),(-70710677),2477077,(-4290424),4954155⟩,
  ⟨(-49999999),(-86602539),0,(-13002133),13002134⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_57:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((33469477/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_57_atoms freq0125 freq0125_injective (1:ℚ) (1/2:ℚ) (1/2:ℚ) (33469477/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_58_atoms:List RationalAtom:=[⟨99999998,0,28850988,16657126,33314252⟩,
  ⟨99999998,0,8699577,15068109,17399154⟩,
  ⟨49999999,86602539,15883103,0,15883104⟩,
  ⟨49999999,86602539,6003147,(-3465918),6931837⟩,
  ⟨25881904,96592581,30403592,(-17553522),35107045⟩,
  ⟨(-70710677),(-70710677),7216266,(-12498939),14432532⟩,
  ⟨(-70710677),(-70710677),2943328,(-1699331),3398663⟩,
  ⟨96592581,(-25881904),0,3492476,3492477⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_58:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((3248977/2500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_58_atoms freq0125 freq0125_injective (1:ℚ) (1/2:ℚ) (3/4:ℚ) (3248977/2500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_59_atoms:List RationalAtom:=[⟨99999998,0,17156367,9905233,19810467⟩,
  ⟨99999998,0,9341547,16180033,18683094⟩,
  ⟨49999999,86602539,20687310,0,20687311⟩,
  ⟨25881904,96592581,993050,0,993051⟩,
  ⟨25881904,96592581,41356834,(-23877379),47754759⟩,
  ⟨(-70710677),(-70710677),360387,(-624208),720774⟩,
  ⟨(-70710677),(-70710677),10104506,(-5833839),11667679⟩,
  ⟨96592581,(-25881904),0,4250160,4250161⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_59:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1:ℚ):ℝ)) ((7785457/6250000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_59_atoms freq0125 freq0125_injective (1:ℚ) (1/2:ℚ) (1:ℚ) (7785457/6250000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_60_atoms:List RationalAtom:=[⟨25881904,96592581,12402507,0,12402508⟩,
  ⟨0,99999998,3778568,0,3778569⟩,
  ⟨(-70710677),70710677,17716198,(-10228452),20456904⟩,
  ⟨(-86602539),49999999,6471457,(-11208893),12942915⟩,
  ⟨(-86602539),49999999,38732968,(-22362489),44724979⟩,
  ⟨25881904,(-96592581),5068567,8779015,10137134⟩,
  ⟨25881904,(-96592581),0,25881516,25881517⟩,
  ⟨96592581,(-25881904),15829736,9139302,18278605⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_60:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-1:ℚ):ℝ)) ((148603149/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_60_atoms freq0125 freq0125_injective (1:ℚ) (3/4:ℚ) (-1:ℚ) (148603149/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_61_atoms:List RationalAtom:=[⟨99999998,0,8896754,5136543,10273087⟩,
  ⟨0,99999998,4939018,0,4939019⟩,
  ⟨(-70710677),70710677,12793886,(-7386553),14773107⟩,
  ⟨(-86602539),49999999,6066161,(-10506900),12132323⟩,
  ⟨(-86602539),49999999,46450960,(-26818474),53636949⟩,
  ⟨25881904,(-96592581),0,26980337,26980338⟩,
  ⟨49999999,(-86602539),481020,833152,962041⟩,
  ⟨96592581,(-25881904),20372200,11761895,23523791⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_61:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((147220673/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_61_atoms freq0125 freq0125_injective (1:ℚ) (3/4:ℚ) (-3/4:ℚ) (147220673/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_62_atoms:List RationalAtom:=[⟨99999998,0,13321295,7691053,15382107⟩,
  ⟨(-86602539),49999999,48030693,(-27730533),55461067⟩,
  ⟨(-96592581),25881904,11187345,(-19377050),22374691⟩,
  ⟨25881904,(-96592581),0,10452866,10452867⟩,
  ⟨49999999,(-86602539),0,1350694,1350695⟩,
  ⟨70710677,(-70710677),127502,220840,255005⟩,
  ⟨86602539,(-49999999),10055698,17416979,20111396⟩,
  ⟨96592581,(-25881904),17277468,9975151,19950302⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_62:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((72669073/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_62_atoms freq0125 freq0125_injective (1:ℚ) (3/4:ℚ) (-1/2:ℚ) (72669073/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_63_atoms:List RationalAtom:=[⟨99999998,0,9536322,5505798,11011597⟩,
  ⟨(-86602539),49999999,22515596,(-12999385),25998771⟩,
  ⟨(-96592581),25881904,6834493,(-11837690),13668987⟩,
  ⟨(-96592581),25881904,16603067,(-9585785),19171571⟩,
  ⟨(-99999998),0,3428086,(-5937620),6856173⟩,
  ⟨(-70710677),(-70710677),(-3660206),(-6339663),7320413⟩,
  ⟨96592581,(-25881904),31438611,18151091,36302182⟩,
  ⟨96592581,(-25881904),13304029,23043255,26608059⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_63:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((73468889/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_63_atoms freq0125 freq0125_injective (1:ℚ) (3/4:ℚ) (-1/4:ℚ) (73468889/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_64_atoms:List RationalAtom:=[⟨99999998,0,53598323,30945006,61890013⟩,
  ⟨49999999,86602539,649172,0,649173⟩,
  ⟨(-86602539),49999999,28730425,(-16587519),33175038⟩,
  ⟨(-96592581),(-25881904),2467731,(-4274235),4935462⟩,
  ⟨(-86602539),(-49999999),0,(-10416667),10416668⟩,
  ⟨(-86602539),(-49999999),5210453,(-9024769),10420906⟩,
  ⟨(-70710677),(-70710677),0,(-6825920),6825921⟩,
  ⟨96592581,(-25881904),9343897,16184104,18687794⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_64:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((147000993/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_64_atoms freq0125 freq0125_injective (1:ℚ) (3/4:ℚ) (0:ℚ) (147000993/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_65_atoms:List RationalAtom:=[⟨99999998,0,48915065,28241126,56482252⟩,
  ⟨99999998,0,9253511,16027551,18507022⟩,
  ⟨49999999,86602539,18434573,0,18434574⟩,
  ⟨(-86602539),49999999,12118067,(-6996369),13992739⟩,
  ⟨(-96592581),25881904,1476477,(-852444),1704889⟩,
  ⟨(-86602539),(-49999999),7507755,(-13003813),15015510⟩,
  ⟨(-70710677),(-70710677),0,(-19441769),19441770⟩,
  ⟨(-70710677),(-70710677),2294553,(-3974282),4589106⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_65:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((3704197/2500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_65_atoms freq0125 freq0125_injective (1:ℚ) (3/4:ℚ) (1/4:ℚ) (3704197/2500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_66_atoms:List RationalAtom:=[⟨99999998,0,32389385,18700020,37400041⟩,
  ⟨99999998,0,10079838,17458792,20159677⟩,
  ⟨96592581,25881904,4108270,2371911,4743822⟩,
  ⟨49999999,86602539,31373252,0,31373253⟩,
  ⟨25881904,96592581,8874141,0,8874142⟩,
  ⟨(-96592581),25881904,2524650,(-1457607),2915215⟩,
  ⟨(-70710677),(-70710677),0,(-18625971),18625972⟩,
  ⟨(-70710677),(-70710677),10650464,(-18447144),21300928⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_66:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((9087067/6250000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_66_atoms freq0125 freq0125_injective (1:ℚ) (3/4:ℚ) (1/2:ℚ) (9087067/6250000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_67_atoms:List RationalAtom:=[⟨99999998,0,19662144,11351944,22703889⟩,
  ⟨99999998,0,12541995,21723372,25083990⟩,
  ⟨49999999,86602539,42242615,0,42242616⟩,
  ⟨25881904,96592581,11891101,0,11891102⟩,
  ⟨25881904,96592581,3512455,(-2027917),4055834⟩,
  ⟨(-70710677),(-70710677),10149690,(-17579779),20299381⟩,
  ⟨(-49999999),(-86602539),0,(-13467621),13467622⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_67:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((139744453/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_67_atoms freq0125 freq0125_injective (1:ℚ) (3/4:ℚ) (3/4:ℚ) (139744453/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_68_atoms:List RationalAtom:=[⟨99999998,0,1857536,1072449,2144898⟩,
  ⟨99999998,0,16914806,29297303,33829612⟩,
  ⟨49999999,86602539,29189075,0,29189076⟩,
  ⟨25881904,96592581,18952041,0,18952042⟩,
  ⟨25881904,96592581,18388839,(-10616801),21233603⟩,
  ⟨(-70710677),(-70710677),11546911,(-19999836),23093822⟩,
  ⟨(-70710677),(-70710677),3150793,(-1819111),3638223⟩,
  ⟨96592581,(-25881904),0,2065996,2065997⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_68:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((1:ℚ):ℝ)) ((16768411/12500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_68_atoms freq0125 freq0125_injective (1:ℚ) (3/4:ℚ) (1:ℚ) (16768411/12500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_69_atoms:List RationalAtom:=[⟨25881904,96592581,1327772,0,1327773⟩,
  ⟨25881904,96592581,13339510,7701570,15403140⟩,
  ⟨(-70710677),70710677,18310255,(-10571431),21142862⟩,
  ⟨(-86602539),49999999,53019066,(-30610572),61221145⟩,
  ⟨0,(-99999998),0,3486117,3486118⟩,
  ⟨25881904,(-96592581),0,21142862,21142863⟩,
  ⟨96592581,(-25881904),13339510,7701570,15403140⟩,
  ⟨96592581,(-25881904),663886,1149885,1327773⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_69:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1:ℚ):ℝ)) ((70227417/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_69_atoms freq0125 freq0125_injective (1:ℚ) (1:ℚ) (-1:ℚ) (70227417/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_70_atoms:List RationalAtom:=[⟨25881904,96592581,3493543,2016998,4033996⟩,
  ⟨0,99999998,6063568,0,6063569⟩,
  ⟨(-70710677),70710677,3765,(-2174),4348⟩,
  ⟨(-86602539),49999999,72066301,(-41607499),83214997⟩,
  ⟨25881904,(-96592581),0,16717617,16717618⟩,
  ⟨86602539,(-49999999),8927327,15462584,17854655⟩,
  ⟨96592581,(-25881904),7748853,4473802,8947605⟩,
  ⟨96592581,(-25881904),1696643,2938672,3393287⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_70:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((140230091/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_70_atoms freq0125 freq0125_injective (1:ℚ) (1:ℚ) (-3/4:ℚ) (140230091/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_71_atoms:List RationalAtom:=[⟨(-86602539),49999999,1273661,0,1273662⟩,
  ⟨(-86602539),49999999,60097218,(-34697145),69394290⟩,
  ⟨(-96592581),25881904,12951881,(-7477772),14955544⟩,
  ⟨25881904,(-96592581),(-3381135),5856297,6762270⟩,
  ⟨49999999,(-86602539),0,5302279,5302280⟩,
  ⟨86602539,(-49999999),2850284,4936838,5700570⟩,
  ⟨96592581,(-25881904),16726621,9657119,19314239⟩,
  ⟨96592581,(-25881904),9481469,16422385,18962938⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_71:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((35416453/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_71_atoms freq0125 freq0125_injective (1:ℚ) (1:ℚ) (-1/2:ℚ) (35416453/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_72_atoms:List RationalAtom:=[⟨(-86602539),49999999,611020,0,611021⟩,
  ⟨(-86602539),49999999,28269011,(-16321121),32642243⟩,
  ⟨(-96592581),25881904,31867786,(-18398875),36797750⟩,
  ⟨(-86602539),(-49999999),0,(-6029334),6029335⟩,
  ⟨(-70710677),(-70710677),(-204223),(-353724),408446⟩,
  ⟨(-70710677),(-70710677),0,(-6155901),6155902⟩,
  ⟨96592581,(-25881904),18257152,10540772,21081544⟩,
  ⟨96592581,(-25881904),21199253,36718184,42398507⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_72:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((146124767/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_72_atoms freq0125 freq0125_injective (1:ℚ) (1:ℚ) (-1/4:ℚ) (146124767/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_73_atoms:List RationalAtom:=[⟨99999998,0,26156718,15101588,30203177⟩,
  ⟨99999998,0,5751724,9962278,11503448⟩,
  ⟨(-86602539),49999999,25080215,(-14480069),28960138⟩,
  ⟨(-96592581),25881904,12709741,(-7337972),14675945⟩,
  ⟨(-86602539),(-49999999),13695590,(-23721458),27391181⟩,
  ⟨(-70710677),(-70710677),0,(-4599948),4599949⟩,
  ⟨(-70710677),(-70710677),1064309,(-1843437),2128618⟩,
  ⟨96592581,(-25881904),15541703,26919019,31083406⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_73:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((0:ℚ):ℝ)) ((37636471/25000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_73_atoms freq0125 freq0125_injective (1:ℚ) (1:ℚ) (0:ℚ) (37636471/25000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_74_atoms:List RationalAtom:=[⟨99999998,0,23598466,13624581,27249162⟩,
  ⟨99999998,0,17760015,30761247,35520029⟩,
  ⟨49999999,86602539,11857183,0,11857184⟩,
  ⟨(-86602539),49999999,19458312,(-11234262),22468524⟩,
  ⟨(-86602539),(-49999999),12453127,(-21569449),24906255⟩,
  ⟨(-70710677),(-70710677),0,(-2138537),2138538⟩,
  ⟨(-70710677),(-70710677),10162575,(-17602097),20325151⟩,
  ⟨96592581,(-25881904),4710322,8158516,9420644⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_74:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((153885509/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_74_atoms freq0125 freq0125_injective (1:ℚ) (1:ℚ) (1/4:ℚ) (153885509/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_75_atoms:List RationalAtom:=[⟨99999998,0,10752412,6207908,12415816⟩,
  ⟨99999998,0,23179778,40148552,46359555⟩,
  ⟨49999999,86602539,31881560,0,31881561⟩,
  ⟨(-86602539),49999999,11153062,(-6439224),12878448⟩,
  ⟨(-86602539),(-49999999),4121442,(-7138547),8242885⟩,
  ⟨(-70710677),(-70710677),0,(-1009601),1009602⟩,
  ⟨(-70710677),(-70710677),18626819,(-32262597),37253639⟩,
  ⟨96592581,(-25881904),284927,493508,569854⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_75:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((7530569/5000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_75_atoms freq0125 freq0125_injective (1:ℚ) (1:ℚ) (1/2:ℚ) (7530569/5000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_76_atoms:List RationalAtom:=[⟨99999998,0,22100609,38279378,44201219⟩,
  ⟨49999999,86602539,35169590,0,35169591⟩,
  ⟨49999999,86602539,448891,259168,518336⟩,
  ⟨25881904,96592581,17620992,0,17620993⟩,
  ⟨(-86602539),49999999,1787298,0,1787299⟩,
  ⟨(-86602539),49999999,933570,(-538997),1077994⟩,
  ⟨(-86602539),(-49999999),1120011,(-1939916),2240023⟩,
  ⟨(-70710677),(-70710677),20819039,(-36059633),41638078⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_76:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((2885071/2000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_76_atoms freq0125 freq0125_injective (1:ℚ) (1:ℚ) (3/4:ℚ) (2885071/2000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0125_77_atoms:List RationalAtom:=[⟨99999998,0,11396398,19739141,22792797⟩,
  ⟨99999998,0,0,9358449,9358450⟩,
  ⟨49999999,86602539,35750967,0,35750968⟩,
  ⟨25881904,96592581,31045601,0,31045602⟩,
  ⟨(-70710677),(-70710677),16686071,(-28901122),33372142⟩,
  ⟨(-70710677),(-70710677),4993372,(-2882925),5765850⟩,
  ⟨(-49999999),(-86602539),127591,(-220994),255182⟩,
  ⟨96592581,(-25881904),0,2907452,2907453⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0125_77:dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1:ℚ):ℝ)) ((141248461/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0125_77_atoms freq0125 freq0125_injective (1:ℚ) (1:ℚ) (1:ℚ) (141248461/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

end R533.Actual
