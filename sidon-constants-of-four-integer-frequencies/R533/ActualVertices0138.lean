module
public import R533.ActualCertifiedCells

@[expose] public section
namespace R533.Actual
def freq0138:Fin 4→ℕ:=![0,1,3,8]

theorem freq0138_injective:Function.Injective freq0138:=by decide

def v0138_0_atoms:List RationalAtom:=[⟨99999998,0,24747982,14288254,28576509⟩,
  ⟨70710677,70710677,2585613,(-4478413),5171226⟩,
  ⟨70710677,70710677,47918422,(-27665714),55331428⟩,
  ⟨(-70710677),(-70710677),0,3567618,3567619⟩,
  ⟨0,(-99999998),24747982,14288254,28576509⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_0:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1:ℚ):ℝ)) ((60611661/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_0_atoms freq0138 freq0138_injective (-1:ℚ) (0:ℚ) (-1:ℚ) (60611661/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_1_atoms:List RationalAtom:=[⟨70710677,70710677,20952431,0,20952432⟩,
  ⟨70710677,70710677,46188022,(-26666667),53333334⟩,
  ⟨0,(-99999998),11738333,6777130,13554260⟩,
  ⟨0,(-99999998),10549305,18271932,21098610⟩,
  ⟨70710677,(-70710677),7770136,0,7770137⟩,
  ⟨70710677,(-70710677),2801773,1617605,3235210⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_1:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((119944007/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_1_atoms freq0138 freq0138_injective (-1:ℚ) (0:ℚ) (-1/2:ℚ) (119944007/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_2_atoms:List RationalAtom:=[⟨70710677,70710677,40464462,0,40464463⟩,
  ⟨70710677,70710677,19378841,(-11188379),22376759⟩,
  ⟨0,99999998,0,(-9478997),9478998⟩,
  ⟨0,(-99999998),13589007,23536851,27178015⟩,
  ⟨70710677,(-70710677),21597612,0,21597613⟩,
  ⟨70710677,(-70710677),4970078,(-2869476),5738952⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_2:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((5073393/4000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_2_atoms freq0138 freq0138_injective (-1:ℚ) (0:ℚ) (-1/4:ℚ) (5073393/4000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_3_atoms:List RationalAtom:=[⟨70710677,70710677,9603848,0,9603849⟩,
  ⟨70710677,(-70710677),9603848,0,9603849⟩,
  ⟨63505002,77247099,14422696,(-23466),14422716⟩,
  ⟨(-9543079),99543605,600467,(-11622327),11637829⟩,
  ⟨(-9543079),(-99543605),600467,11622327,11637829⟩,
  ⟨63505002,(-77247099),14422696,23466,14422716⟩,
  ⟨61696775,78698841,25372989,(-8723758),26830813⟩,
  ⟨61696775,(-78698841),25372989,8723758,26830813⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_3:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((0:ℚ):ℝ)) ((124990439/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_3_atoms freq0138 freq0138_injective (-1:ℚ) (0:ℚ) (0:ℚ) (124990439/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_4_atoms:List RationalAtom:=[⟨70710677,70710677,21597612,0,21597613⟩,
  ⟨70710677,70710677,4970078,2869476,5738952⟩,
  ⟨0,99999998,13589007,(-23536851),27178015⟩,
  ⟨0,(-99999998),0,9478997,9478998⟩,
  ⟨70710677,(-70710677),40464462,0,40464463⟩,
  ⟨70710677,(-70710677),19378841,11188379,22376759⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_4:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((5073393/4000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_4_atoms freq0138 freq0138_injective (-1:ℚ) (0:ℚ) (1/4:ℚ) (5073393/4000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_5_atoms:List RationalAtom:=[⟨70710677,70710677,7770136,0,7770137⟩,
  ⟨70710677,70710677,2801773,(-1617605),3235210⟩,
  ⟨0,99999998,10549305,(-18271932),21098610⟩,
  ⟨0,99999998,11738333,(-6777130),13554260⟩,
  ⟨70710677,(-70710677),20952431,0,20952432⟩,
  ⟨70710677,(-70710677),46188022,26666667,53333334⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_5:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((119944007/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_5_atoms freq0138 freq0138_injective (-1:ℚ) (0:ℚ) (1/2:ℚ) (119944007/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_6_atoms:List RationalAtom:=[⟨99999998,0,24747982,(-14288254),28576509⟩,
  ⟨0,99999998,24747982,(-14288254),28576509⟩,
  ⟨(-70710677),70710677,0,(-3567618),3567619⟩,
  ⟨70710677,(-70710677),47918422,27665714,55331428⟩,
  ⟨70710677,(-70710677),2585613,4478413,5171226⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_6:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((0:ℚ):ℝ) ((1:ℚ):ℝ)) ((60611661/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_6_atoms freq0138 freq0138_injective (-1:ℚ) (0:ℚ) (1:ℚ) (60611661/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_7_atoms:List RationalAtom:=[⟨99999998,0,2582811,0,2582812⟩,
  ⟨99999998,0,2228368,1286549,2573098⟩,
  ⟨70710677,70710677,65228603,0,65228604⟩,
  ⟨70710677,70710677,22796098,(-13161333),26322667⟩,
  ⟨0,(-99999998),462316,266918,533837⟩,
  ⟨0,(-99999998),6701805,11607866,13403610⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_7:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((110644651/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_7_atoms freq0138 freq0138_injective (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (110644651/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_8_atoms:List RationalAtom:=[⟨70710677,70710677,74726553,0,74726554⟩,
  ⟨0,99999998,8549060,(-14807406),17098120⟩,
  ⟨0,(-99999998),8549060,14807406,17098120⟩,
  ⟨70710677,(-70710677),8175327,0,8175328⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_8:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((117098147/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_8_atoms freq0138 freq0138_injective (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (117098147/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_9_atoms:List RationalAtom:=[⟨70710677,70710677,40464462,0,40464463⟩,
  ⟨70710677,70710677,19378841,11188379,22376759⟩,
  ⟨0,99999998,13589007,(-23536851),27178015⟩,
  ⟨0,(-99999998),0,9478997,9478998⟩,
  ⟨70710677,(-70710677),21597612,0,21597613⟩,
  ⟨70710677,(-70710677),4970078,2869476,5738952⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_9:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((15854353/12500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_9_atoms freq0138 freq0138_injective (-1:ℚ) (1/4:ℚ) (0:ℚ) (15854353/12500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_10_atoms:List RationalAtom:=[⟨70710677,70710677,9114791,0,9114792⟩,
  ⟨70710677,70710677,29329526,16933410,33866820⟩,
  ⟨0,99999998,17773843,(-30785199),35547686⟩,
  ⟨0,99999998,5337523,(-3081620),6163241⟩,
  ⟨70710677,(-70710677),9114791,0,9114792⟩,
  ⟨70710677,(-70710677),29329526,16933410,33866820⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_10:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((63837089/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_10_atoms freq0138 freq0138_injective (-1:ℚ) (1/4:ℚ) (1/4:ℚ) (63837089/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_11_atoms:List RationalAtom:=[⟨70710677,70710677,11288102,0,11288103⟩,
  ⟨70710677,70710677,3987400,2302126,4604253⟩,
  ⟨0,99999998,3168537,(-5488067),6337074⟩,
  ⟨0,99999998,42987530,(-24818862),49637725⟩,
  ⟨0,(-99999998),0,5737308,5737309⟩,
  ⟨70710677,(-70710677),38568431,22267494,44534989⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_11:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((122139479/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_11_atoms freq0138 freq0138_injective (-1:ℚ) (1/4:ℚ) (1/2:ℚ) (122139479/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_12_atoms:List RationalAtom:=[⟨99999998,0,5895415,10211159,11790831⟩,
  ⟨70710677,70710677,7142434,(-4123686),8247373⟩,
  ⟨78566369,61865380,11092830,(-111024),11093386⟩,
  ⟨(-78566369),61865380,14041899,(-7920784),16121841⟩,
  ⟨99858542,(-5317060),3623344,6237727,7213728⟩,
  ⟨71866165,69535990,49139271,(-10585843),50266570⟩,
  ⟨(-77335353),63397498,7772197,(-1306765),7881287⟩,
  ⟨99502653,(-9961006),1292609,7599217,7708368⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_12:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1:ℚ):ℝ)) ((120323417/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_12_atoms freq0138 freq0138_injective (-1:ℚ) (1/2:ℚ) (-1:ℚ) (120323417/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_13_atoms:List RationalAtom:=[⟨99999998,0,11193868,19388348,22387736⟩,
  ⟨70710677,70710677,54322913,0,54322914⟩,
  ⟨70710677,70710677,19595918,(-11313708),22627417⟩,
  ⟨(-70710677),70710677,11693434,0,11693435⟩,
  ⟨(-99999998),0,0,(-2542698),2542699⟩,
  ⟨(-99999998),0,3193868,(-5531942),6387737⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_13:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((59980979/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_13_atoms freq0138 freq0138_injective (-1:ℚ) (1/2:ℚ) (-3/4:ℚ) (59980979/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_14_atoms:List RationalAtom:=[⟨99999998,0,4531624,7849003,9063248⟩,
  ⟨70710677,70710677,87894783,0,87894784⟩,
  ⟨(-70710677),70710677,3041969,0,3041970⟩,
  ⟨(-99999998),0,4531624,(-7849003),9063248⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_14:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((13632909/12500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_14_atoms freq0138 freq0138_injective (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (13632909/12500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_15_atoms:List RationalAtom:=[⟨70710677,70710677,65228603,0,65228604⟩,
  ⟨70710677,70710677,22796098,13161333,26322667⟩,
  ⟨0,99999998,6701805,(-11607866),13403610⟩,
  ⟨0,99999998,462316,(-266918),533837⟩,
  ⟨(-99999998),0,2582811,0,2582812⟩,
  ⟨(-99999998),0,2228368,(-1286549),2573098⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_15:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((110644651/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_15_atoms freq0138 freq0138_injective (-1:ℚ) (1/2:ℚ) (-1/4:ℚ) (110644651/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_16_atoms:List RationalAtom:=[⟨70710677,70710677,20952431,0,20952432⟩,
  ⟨70710677,70710677,46188022,26666667,53333334⟩,
  ⟨0,99999998,10549305,(-18271932),21098610⟩,
  ⟨0,99999998,11738333,(-6777130),13554260⟩,
  ⟨70710677,(-70710677),7770136,0,7770137⟩,
  ⟨70710677,(-70710677),2801773,(-1617605),3235210⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_16:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((0:ℚ):ℝ)) ((59972003/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_16_atoms freq0138 freq0138_injective (-1:ℚ) (1/2:ℚ) (0:ℚ) (59972003/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_17_atoms:List RationalAtom:=[⟨70710677,70710677,38568431,22267494,44534989⟩,
  ⟨0,99999998,3168537,(-5488067),6337074⟩,
  ⟨0,99999998,42987530,(-24818862),49637725⟩,
  ⟨0,(-99999998),0,5737308,5737309⟩,
  ⟨70710677,(-70710677),11288102,0,11288103⟩,
  ⟨70710677,(-70710677),3987400,2302126,4604253⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_17:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1/4:ℚ):ℝ)) ((61069739/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_17_atoms freq0138 freq0138_injective (-1:ℚ) (1/2:ℚ) (1/4:ℚ) (61069739/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_18_atoms:List RationalAtom:=[⟨70710677,70710677,17975178,10377974,20755948⟩,
  ⟨70710677,70710677,2833624,4907981,5667249⟩,
  ⟨0,99999998,5430295,0,5430296⟩,
  ⟨0,99999998,52952101,(-30571910),61143820⟩,
  ⟨70710677,(-70710677),17975178,10377974,20755948⟩,
  ⟨70710677,(-70710677),2833624,4907981,5667249⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_18:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((23884107/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_18_atoms freq0138 freq0138_injective (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (23884107/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_19_atoms:List RationalAtom:=[⟨99999998,0,12086654,0,12086655⟩,
  ⟨99999998,0,1423364,(-821779),1643559⟩,
  ⟨0,99999998,37445638,0,37445639⟩,
  ⟨0,99999998,36064380,(-20821779),41643559⟩,
  ⟨(-70710677),70710677,0,(-838399),838400⟩,
  ⟨70710677,(-70710677),12979964,22481957,25959928⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_19:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1/2:ℚ):ℝ) ((1:ℚ):ℝ)) ((59808883/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_19_atoms freq0138 freq0138_injective (-1:ℚ) (1/2:ℚ) (1:ℚ) (59808883/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_20_atoms:List RationalAtom:=[⟨99999998,0,11288890,19552931,22577780⟩,
  ⟨70710677,70710677,48485142,0,48485143⟩,
  ⟨70710677,70710677,5769908,(-3331258),6662516⟩,
  ⟨(-70710677),70710677,33585132,0,33585133⟩,
  ⟨(-70710677),70710677,870929,(-502831),1005663⟩,
  ⟨(-99999998),0,0,(-15718842),15718843⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_20:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((-1:ℚ):ℝ)) ((64017549/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_20_atoms freq0138 freq0138_injective (-1:ℚ) (3/4:ℚ) (-1:ℚ) (64017549/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_21_atoms:List RationalAtom:=[⟨99999998,0,12336928,21368187,24673857⟩,
  ⟨70710677,70710677,57462062,0,57462063⟩,
  ⟨(-70710677),70710677,17864082,0,17864083⟩,
  ⟨(-99999998),0,12336928,(-21368187),24673857⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_21:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((3116847/2500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_21_atoms freq0138 freq0138_injective (-1:ℚ) (3/4:ℚ) (-3/4:ℚ) (3116847/2500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_22_atoms:List RationalAtom:=[⟨99999998,0,3193868,5531942,6387737⟩,
  ⟨99999998,0,0,2542698,2542699⟩,
  ⟨70710677,70710677,54322913,0,54322914⟩,
  ⟨70710677,70710677,19595918,11313708,22627417⟩,
  ⟨(-70710677),70710677,11693434,0,11693435⟩,
  ⟨(-99999998),0,11193868,(-19388348),22387736⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_22:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((119961959/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_22_atoms freq0138 freq0138_injective (-1:ℚ) (3/4:ℚ) (-1/2:ℚ) (119961959/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_23_atoms:List RationalAtom:=[⟨70710677,70710677,9603848,0,9603849⟩,
  ⟨(-70710677),70710677,9603848,0,9603849⟩,
  ⟨77247099,63505002,14422696,23466,14422716⟩,
  ⟨(-77247099),63505002,14422696,(-23466),14422716⟩,
  ⟨(-99543605),(-9543079),600467,(-11622327),11637829⟩,
  ⟨99543605,(-9543079),600467,11622327,11637829⟩,
  ⟨78698841,61696775,25372989,8723758,26830813⟩,
  ⟨(-78698841),61696775,25372989,(-8723758),26830813⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_23:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1:ℚ):ℝ)) ((124990439/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_23_atoms freq0138 freq0138_injective (-1:ℚ) (1:ℚ) (-1:ℚ) (124990439/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_24_atoms:List RationalAtom:=[⟨99999998,0,0,15718842,15718843⟩,
  ⟨70710677,70710677,48485142,0,48485143⟩,
  ⟨70710677,70710677,5769908,3331258,6662516⟩,
  ⟨(-70710677),70710677,33585132,0,33585133⟩,
  ⟨(-70710677),70710677,870929,502831,1005663⟩,
  ⟨(-99999998),0,11288890,(-19552931),22577780⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_24:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((128035099/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_24_atoms freq0138 freq0138_injective (-1:ℚ) (1:ℚ) (-3/4:ℚ) (128035099/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_25_atoms:List RationalAtom:=[⟨70710677,70710677,20701968,0,20701969⟩,
  ⟨70710677,70710677,13416562,7746056,15492112⟩,
  ⟨(-70710677),70710677,6044538,0,6044539⟩,
  ⟨(-86602539),49999999,4370994,(-2523594),5047189⟩,
  ⟨(-96592581),(-25881904),0,(-3211683),3211684⟩,
  ⟨78566369,61865380,29426902,16599190,33785732⟩,
  ⟨(-78566369),61865380,15140933,151540,15141692⟩,
  ⟨(-99858542),(-5317060),10898103,(-18761508),21697070⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_25:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((3785063/3125000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_25_atoms freq0138 freq0138_injective (-1:ℚ) (1:ℚ) (-1/2:ℚ) (3785063/3125000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_26_atoms:List RationalAtom:=[⟨70710677,70710677,47918422,27665714,55331428⟩,
  ⟨70710677,70710677,2585613,4478413,5171226⟩,
  ⟨0,99999998,24747982,(-14288254),28576509⟩,
  ⟨(-99999998),0,24747982,(-14288254),28576509⟩,
  ⟨(-70710677),(-70710677),0,(-3567618),3567619⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_26:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((0:ℚ):ℝ)) ((60611661/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_26_atoms freq0138 freq0138_injective (-1:ℚ) (1:ℚ) (0:ℚ) (60611661/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_27_atoms:List RationalAtom:=[⟨70710677,70710677,12979964,22481957,25959928⟩,
  ⟨0,99999998,37445638,0,37445639⟩,
  ⟨0,99999998,36064380,(-20821779),41643559⟩,
  ⟨(-99999998),0,12086654,0,12086655⟩,
  ⟨(-99999998),0,1423364,(-821779),1643559⟩,
  ⟨(-70710677),(-70710677),0,(-838399),838400⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_27:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((14952221/12500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_27_atoms freq0138 freq0138_injective (-1:ℚ) (1:ℚ) (1/2:ℚ) (14952221/12500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_28_atoms:List RationalAtom:=[⟨0,99999998,100000000,0,100000001⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_28:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (-1:ℂ) ((1:ℚ):ℝ) ((1:ℚ):ℝ)) ((4000001/4000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_28_atoms freq0138 freq0138_injective (-1:ℚ) (1:ℚ) (1:ℚ) (4000001/4000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_29_atoms:List RationalAtom:=[⟨99999998,0,24747982,(-14288254),28576509⟩,
  ⟨0,99999998,24747982,(-14288254),28576509⟩,
  ⟨(-70710677),70710677,0,(-3567618),3567619⟩,
  ⟨70710677,(-70710677),47918422,27665714,55331428⟩,
  ⟨70710677,(-70710677),2585613,4478413,5171226⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_29:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1:ℚ):ℝ)) ((60611661/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_29_atoms freq0138 freq0138_injective (1:ℚ) (0:ℚ) (-1:ℚ) (60611661/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_30_atoms:List RationalAtom:=[⟨99999998,0,661014,0,661015⟩,
  ⟨99999998,0,39539996,(-22828427),45656855⟩,
  ⟨0,99999998,5445624,0,5445625⟩,
  ⟨0,99999998,18755386,(-10828427),21656855⟩,
  ⟨70710677,(-70710677),24249279,14000328,28000656⟩,
  ⟨70710677,(-70710677),11348701,19656527,22697403⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_30:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((24823687/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_30_atoms freq0138 freq0138_injective (1:ℚ) (0:ℚ) (-3/4:ℚ) (24823687/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_31_atoms:List RationalAtom:=[⟨99999998,0,27409603,(-15824941),31649884⟩,
  ⟨70710677,(-70710677),2765239,4789534,5530478⟩,
  ⟨(-12027013),99274118,4420401,(-2450062),5053984⟩,
  ⟨72073365,(-69321206),16574805,15314963,22567062⟩,
  ⟨99551309,(-9462375),6146300,(-537037),6169718⟩,
  ⟨99981231,(-1937293),26453774,(-5183030),26956743⟩,
  ⟨(-5954596),99822554,13938630,(-3749985),14434258⟩,
  ⟨60902398,(-79315178),2291248,7640558,7976713⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_31:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((120338867/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_31_atoms freq0138 freq0138_injective (1:ℚ) (0:ℚ) (-1/2:ℚ) (120338867/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_32_atoms:List RationalAtom:=[⟨99999998,0,49901750,0,49901751⟩,
  ⟨99999998,0,29305033,(-16919268),33838538⟩,
  ⟨0,99999998,7357978,0,7357979⟩,
  ⟨0,99999998,1260570,727790,1455581⟩,
  ⟨(-70710677),70710677,1413258,(-2447834),2826516⟩,
  ⟨70710677,(-70710677),10761412,18639312,21522824⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_32:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((116903217/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_32_atoms freq0138 freq0138_injective (1:ℚ) (0:ℚ) (-1/4:ℚ) (116903217/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_33_atoms:List RationalAtom:=[⟨99999998,0,100000000,0,100000001⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_33:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((0:ℚ):ℝ)) ((4000001/4000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_33_atoms freq0138 freq0138_injective (1:ℚ) (0:ℚ) (0:ℚ) (4000001/4000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_34_atoms:List RationalAtom:=[⟨99999998,0,27409603,15824941,31649884⟩,
  ⟨70710677,70710677,2765239,(-4789534),5530478⟩,
  ⟨99551309,9462375,6146300,537037,6169718⟩,
  ⟨72073365,69321206,16574805,(-15314963),22567062⟩,
  ⟨(-12027013),(-99274118),4420401,2450062,5053984⟩,
  ⟨99981231,1937293,26453774,5183030,26956743⟩,
  ⟨60902398,79315178,2291248,(-7640558),7976713⟩,
  ⟨(-5954596),(-99822554),13938630,3749985,14434258⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_34:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((120338867/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_34_atoms freq0138 freq0138_injective (1:ℚ) (0:ℚ) (1/2:ℚ) (120338867/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_35_atoms:List RationalAtom:=[⟨99999998,0,24747982,14288254,28576509⟩,
  ⟨70710677,70710677,2585613,(-4478413),5171226⟩,
  ⟨70710677,70710677,47918422,(-27665714),55331428⟩,
  ⟨(-70710677),(-70710677),0,3567618,3567619⟩,
  ⟨0,(-99999998),24747982,14288254,28576509⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_35:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((0:ℚ):ℝ) ((1:ℚ):ℝ)) ((60611661/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_35_atoms freq0138 freq0138_injective (1:ℚ) (0:ℚ) (1:ℚ) (60611661/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_36_atoms:List RationalAtom:=[⟨99999998,0,9298839,0,9298840⟩,
  ⟨99999998,0,12298649,(-7100628),14201257⟩,
  ⟨0,99999998,8145001,0,8145002⟩,
  ⟨0,99999998,42864251,(-24747687),49495374⟩,
  ⟨70710677,(-70710677),13508441,7799102,15598205⟩,
  ⟨70710677,(-70710677),13884820,24049213,27769640⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_36:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-1:ℚ):ℝ)) ((62254171/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_36_atoms freq0138 freq0138_injective (1:ℚ) (1/4:ℚ) (-1:ℚ) (62254171/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_37_atoms:List RationalAtom:=[⟨99999998,0,14036906,0,14036907⟩,
  ⟨99999998,0,20200858,(-11662971),23325942⟩,
  ⟨0,99999998,17667678,0,17667679⟩,
  ⟨0,99999998,29981851,(-17310030),34620060⟩,
  ⟨(-70710677),70710677,0,(-2399126),2399127⟩,
  ⟨70710677,(-70710677),18112706,31372127,36225412⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_37:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((128275159/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_37_atoms freq0138 freq0138_injective (1:ℚ) (1/4:ℚ) (-3/4:ℚ) (128275159/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_38_atoms:List RationalAtom:=[⟨99999998,0,36706203,0,36706204⟩,
  ⟨99999998,0,11730343,(-6772517),13545034⟩,
  ⟨0,99999998,30193381,0,30193382⟩,
  ⟨0,99999998,7654929,(-4419575),8839151⟩,
  ⟨(-70710677),70710677,0,(-12563235),12563236⟩,
  ⟨70710677,(-70710677),13715144,23755327,27430289⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_38:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((64638661/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_38_atoms freq0138 freq0138_injective (1:ℚ) (1/4:ℚ) (-1/2:ℚ) (64638661/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_39_atoms:List RationalAtom:=[⟨99999998,0,58413566,0,58413567⟩,
  ⟨0,99999998,17237095,0,17237096⟩,
  ⟨(-70710677),70710677,12174670,(-21087146),24349340⟩,
  ⟨70710677,(-70710677),12174670,21087146,24349340⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_39:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((12434937/10000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_39_atoms freq0138 freq0138_injective (1:ℚ) (1/4:ℚ) (-1/4:ℚ) (12434937/10000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_40_atoms:List RationalAtom:=[⟨99999998,0,49901750,0,49901751⟩,
  ⟨99999998,0,29305033,16919268,33838538⟩,
  ⟨0,99999998,7357978,0,7357979⟩,
  ⟨0,99999998,1260570,(-727790),1455581⟩,
  ⟨(-70710677),70710677,10761412,(-18639312),21522824⟩,
  ⟨70710677,(-70710677),1413258,2447834,2826516⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_40:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((7306451/6250000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_40_atoms freq0138 freq0138_injective (1:ℚ) (1/4:ℚ) (0:ℚ) (7306451/6250000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_41_atoms:List RationalAtom:=[⟨99999998,0,12086654,0,12086655⟩,
  ⟨99999998,0,1423364,(-821779),1643559⟩,
  ⟨0,99999998,37445638,0,37445639⟩,
  ⟨0,99999998,36064380,(-20821779),41643559⟩,
  ⟨(-70710677),70710677,0,(-838399),838400⟩,
  ⟨70710677,(-70710677),12979964,22481957,25959928⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_41:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1:ℚ):ℝ)) ((59808883/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_41_atoms freq0138 freq0138_injective (1:ℚ) (1/2:ℚ) (-1:ℚ) (59808883/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_42_atoms:List RationalAtom:=[⟨99999998,0,22245078,0,22245079⟩,
  ⟨99999998,0,165724,(-95681),191362⟩,
  ⟨0,99999998,52388672,0,52388673⟩,
  ⟨0,99999998,14022130,(-8095681),16191362⟩,
  ⟨(-70710677),70710677,0,(-11170187),11170188⟩,
  ⟨70710677,(-70710677),11178395,19361549,22356791⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_42:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((24908697/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_42_atoms freq0138 freq0138_injective (1:ℚ) (1/2:ℚ) (-3/4:ℚ) (24908697/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_43_atoms:List RationalAtom:=[⟨60841637,(-79361797),646837,8624534,8648757⟩,
  ⟨(-9791130),99519513,39082885,(-9111747),40130984⟩,
  ⟨(-77015409),63785785,1073517,(-10934217),10986790⟩,
  ⟨99349921,(-11383884),29266624,6269974,29930718⟩,
  ⟨(-4490201),99899138,13719013,254325,13721371⟩,
  ⟨57435708,(-81860485),(-396565),2393273,2425906⟩,
  ⟨(-9867733),99511946,6341882,(-724450),6383126⟩,
  ⟨98935551,(-14551848),10265807,3228307,10761448⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_43:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((983913/800000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_43_atoms freq0138 freq0138_injective (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (983913/800000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_44_atoms:List RationalAtom:=[⟨99999998,0,36706203,0,36706204⟩,
  ⟨99999998,0,11730343,6772517,13545034⟩,
  ⟨0,99999998,30193381,0,30193382⟩,
  ⟨0,99999998,7654929,4419575,8839151⟩,
  ⟨(-70710677),70710677,13715144,(-23755327),27430289⟩,
  ⟨70710677,(-70710677),0,12563235,12563236⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_44:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((64638661/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_44_atoms freq0138 freq0138_injective (1:ℚ) (1/2:ℚ) (-1/4:ℚ) (64638661/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_45_atoms:List RationalAtom:=[⟨99999998,0,12497988,0,12497989⟩,
  ⟨99999998,0,31327965,18087209,36174419⟩,
  ⟨0,99999998,10143640,0,10143641⟩,
  ⟨(-70710677),70710677,388267,(-224166),448333⟩,
  ⟨(-86602539),49999999,0,(-7394301),7394302⟩,
  ⟨(-9462375),99551309,10546365,921496,10586547⟩,
  ⟨(-69321206),72073365,20864158,(-19278285),28407136⟩,
  ⟨99274118,(-12027013),14231616,7888048,16271454⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_45:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((0:ℚ):ℝ)) ((7620241/6250000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_45_atoms freq0138 freq0138_injective (1:ℚ) (1/2:ℚ) (0:ℚ) (7620241/6250000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_46_atoms:List RationalAtom:=[⟨99999998,0,24357257,14062669,28125338⟩,
  ⟨86602539,49999999,1135244,0,1135245⟩,
  ⟨99981060,1946070,2241521,2071144,3051894⟩,
  ⟨77084315,63702496,8336838,(-728437),8368602⟩,
  ⟨(-78701785),61693020,18442100,(-10221760),21085432⟩,
  ⟨75281308,65823432,26428123,(-8814174),27859206⟩,
  ⟨(-78101472),62451259,10878915,(-10685738),15249125⟩,
  ⟨99218391,(-12478403),8180002,14316295,16488443⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_46:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((121363313/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_46_atoms freq0138 freq0138_injective (1:ℚ) (1/2:ℚ) (1/2:ℚ) (121363313/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_47_atoms:List RationalAtom:=[⟨99999998,0,3829684,2211069,4422139⟩,
  ⟨99999998,0,17353385,30056945,34706771⟩,
  ⟨70710677,70710677,12979296,0,12979297⟩,
  ⟨70710677,70710677,37742878,(-21790861),43581722⟩,
  ⟨(-70710677),70710677,9947797,0,9947798⟩,
  ⟨(-70710677),70710677,18146960,(-10477153),20954305⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_47:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((63296027/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_47_atoms freq0138 freq0138_injective (1:ℚ) (1/2:ℚ) (3/4:ℚ) (63296027/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_48_atoms:List RationalAtom:=[⟨99999998,0,5895415,10211159,11790831⟩,
  ⟨70710677,70710677,7142434,(-4123686),8247373⟩,
  ⟨78566369,61865380,11092830,(-111024),11093386⟩,
  ⟨(-78566369),61865380,14041899,(-7920784),16121841⟩,
  ⟨99858542,(-5317060),3623344,6237727,7213728⟩,
  ⟨71866165,69535990,49139271,(-10585843),50266570⟩,
  ⟨(-77335353),63397498,7772197,(-1306765),7881287⟩,
  ⟨99502653,(-9961006),1292609,7599217,7708368⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_48:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1/2:ℚ):ℝ) ((1:ℚ):ℝ)) ((120323417/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_48_atoms freq0138 freq0138_injective (1:ℚ) (1/2:ℚ) (1:ℚ) (120323417/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_49_atoms:List RationalAtom:=[⟨99999998,0,1096401,0,1096402⟩,
  ⟨99999998,0,2764211,1595918,3191836⟩,
  ⟨0,99999998,69840214,0,69840215⟩,
  ⟨0,99999998,18020399,(-10404082),20808165⟩,
  ⟨(-70710677),70710677,1596690,(-2765548),3193380⟩,
  ⟨70710677,(-70710677),6682086,11573712,13364172⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_49:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-1:ℚ):ℝ)) ((111494193/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_49_atoms freq0138 freq0138_injective (1:ℚ) (3/4:ℚ) (-1:ℚ) (111494193/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_50_atoms:List RationalAtom:=[⟨99999998,0,7721225,0,7721226⟩,
  ⟨0,99999998,75721225,0,75721226⟩,
  ⟨(-70710677),70710677,8278775,(-14339260),16557551⟩,
  ⟨70710677,(-70710677),8278775,14339260,16557551⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_50:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((14569697/12500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_50_atoms freq0138 freq0138_injective (1:ℚ) (3/4:ℚ) (-3/4:ℚ) (14569697/12500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_51_atoms:List RationalAtom:=[⟨99999998,0,22245078,0,22245079⟩,
  ⟨99999998,0,165724,95681,191362⟩,
  ⟨0,99999998,52388672,0,52388673⟩,
  ⟨0,99999998,14022130,8095681,16191362⟩,
  ⟨(-70710677),70710677,11178395,(-19361549),22356791⟩,
  ⟨70710677,(-70710677),0,11170187,11170188⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_51:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((24908697/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_51_atoms freq0138 freq0138_injective (1:ℚ) (3/4:ℚ) (-1/2:ℚ) (24908697/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_52_atoms:List RationalAtom:=[⟨99999998,0,14036906,0,14036907⟩,
  ⟨99999998,0,20200858,11662971,23325942⟩,
  ⟨0,99999998,17667678,0,17667679⟩,
  ⟨0,99999998,29981851,17310030,34620060⟩,
  ⟨(-70710677),70710677,18112706,(-31372127),36225412⟩,
  ⟨70710677,(-70710677),0,2399126,2399127⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_52:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((128275159/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_52_atoms freq0138 freq0138_injective (1:ℚ) (3/4:ℚ) (-1/4:ℚ) (128275159/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_53_atoms:List RationalAtom:=[⟨99999998,0,661014,0,661015⟩,
  ⟨99999998,0,39539996,22828427,45656855⟩,
  ⟨0,99999998,5445624,0,5445625⟩,
  ⟨0,99999998,18755386,10828427,21656855⟩,
  ⟨(-70710677),70710677,11348701,(-19656527),22697403⟩,
  ⟨(-70710677),70710677,24249279,(-14000328),28000656⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_53:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((0:ℚ):ℝ)) ((62059217/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_53_atoms freq0138 freq0138_injective (1:ℚ) (3/4:ℚ) (0:ℚ) (62059217/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_54_atoms:List RationalAtom:=[⟨99999998,0,3829684,2211069,4422139⟩,
  ⟨99999998,0,17353385,30056945,34706771⟩,
  ⟨70710677,70710677,9947797,0,9947798⟩,
  ⟨70710677,70710677,18146960,(-10477153),20954305⟩,
  ⟨(-70710677),70710677,12979296,0,12979297⟩,
  ⟨(-70710677),70710677,37742878,(-21790861),43581722⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_54:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((25318411/20000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_54_atoms freq0138 freq0138_injective (1:ℚ) (3/4:ℚ) (1/2:ℚ) (25318411/20000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_55_atoms:List RationalAtom:=[⟨99999998,0,15555996,26943776,31111993⟩,
  ⟨70710677,70710677,26981272,0,26981273⟩,
  ⟨70710677,70710677,15240730,(-8799240),17598480⟩,
  ⟨(-70710677),70710677,26981272,0,26981273⟩,
  ⟨(-70710677),70710677,15240730,(-8799240),17598480⟩,
  ⟨(-99999998),0,0,(-9345297),9345298⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_55:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((129616819/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_55_atoms freq0138 freq0138_injective (1:ℚ) (3/4:ℚ) (3/4:ℚ) (129616819/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_56_atoms:List RationalAtom:=[⟨99999998,0,11288890,19552931,22577780⟩,
  ⟨70710677,70710677,48485142,0,48485143⟩,
  ⟨70710677,70710677,5769908,(-3331258),6662516⟩,
  ⟨(-70710677),70710677,33585132,0,33585133⟩,
  ⟨(-70710677),70710677,870929,(-502831),1005663⟩,
  ⟨(-99999998),0,0,(-15718842),15718843⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_56:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((3/4:ℚ):ℝ) ((1:ℚ):ℝ)) ((64017549/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_56_atoms freq0138 freq0138_injective (1:ℚ) (3/4:ℚ) (1:ℚ) (64017549/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_57_atoms:List RationalAtom:=[⟨0,99999998,100000000,0,100000001⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_57:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1:ℚ):ℝ)) ((4000001/4000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_57_atoms freq0138 freq0138_injective (1:ℚ) (1:ℚ) (-1:ℚ) (4000001/4000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_58_atoms:List RationalAtom:=[⟨99999998,0,1096401,0,1096402⟩,
  ⟨99999998,0,2764211,(-1595918),3191836⟩,
  ⟨0,99999998,69840214,0,69840215⟩,
  ⟨0,99999998,18020399,10404082,20808165⟩,
  ⟨(-70710677),70710677,6682086,(-11573712),13364172⟩,
  ⟨70710677,(-70710677),1596690,2765548,3193380⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_58:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-3/4:ℚ):ℝ)) ((55747097/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_58_atoms freq0138 freq0138_injective (1:ℚ) (1:ℚ) (-3/4:ℚ) (55747097/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_59_atoms:List RationalAtom:=[⟨99999998,0,12086654,0,12086655⟩,
  ⟨99999998,0,1423364,821779,1643559⟩,
  ⟨0,99999998,37445638,0,37445639⟩,
  ⟨0,99999998,36064380,20821779,41643559⟩,
  ⟨(-70710677),70710677,12979964,(-22481957),25959928⟩,
  ⟨70710677,(-70710677),0,838399,838400⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_59:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1/2:ℚ):ℝ)) ((14952221/12500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_59_atoms freq0138 freq0138_injective (1:ℚ) (1:ℚ) (-1/2:ℚ) (14952221/12500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_60_atoms:List RationalAtom:=[⟨99999998,0,9298839,0,9298840⟩,
  ⟨99999998,0,12298649,7100628,14201257⟩,
  ⟨0,99999998,8145001,0,8145002⟩,
  ⟨0,99999998,42864251,24747687,49495374⟩,
  ⟨(-70710677),70710677,13884820,(-24049213),27769640⟩,
  ⟨(-70710677),70710677,13508441,(-7799102),15598205⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_60:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((-1/4:ℚ):ℝ)) ((15563543/12500000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_60_atoms freq0138 freq0138_injective (1:ℚ) (1:ℚ) (-1/4:ℚ) (15563543/12500000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_61_atoms:List RationalAtom:=[⟨99999998,0,24747982,14288254,28576509⟩,
  ⟨0,99999998,24747982,14288254,28576509⟩,
  ⟨(-70710677),70710677,2585613,(-4478413),5171226⟩,
  ⟨(-70710677),70710677,47918422,(-27665714),55331428⟩,
  ⟨70710677,(-70710677),0,3567618,3567619⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_61:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((0:ℚ):ℝ)) ((60611661/50000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_61_atoms freq0138 freq0138_injective (1:ℚ) (1:ℚ) (0:ℚ) (60611661/50000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_62_atoms:List RationalAtom:=[⟨86602539,49999999,4370994,2523594,5047189⟩,
  ⟨70710677,70710677,6044538,0,6044539⟩,
  ⟨(-70710677),70710677,20701968,0,20701969⟩,
  ⟨(-70710677),70710677,13416562,(-7746056),15492112⟩,
  ⟨96592581,(-25881904),0,3211683,3211684⟩,
  ⟨78566369,61865380,15140933,(-151540),15141692⟩,
  ⟨(-78566369),61865380,29426902,(-16599190),33785732⟩,
  ⟨99858542,(-5317060),10898103,18761508,21697070⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_62:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1/2:ℚ):ℝ)) ((3785063/3125000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_62_atoms freq0138 freq0138_injective (1:ℚ) (1:ℚ) (1/2:ℚ) (3785063/3125000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_63_atoms:List RationalAtom:=[⟨99999998,0,11288890,19552931,22577780⟩,
  ⟨70710677,70710677,33585132,0,33585133⟩,
  ⟨70710677,70710677,870929,(-502831),1005663⟩,
  ⟨(-70710677),70710677,48485142,0,48485143⟩,
  ⟨(-70710677),70710677,5769908,(-3331258),6662516⟩,
  ⟨(-99999998),0,0,(-15718842),15718843⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_63:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((3/4:ℚ):ℝ)) ((128035099/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_63_atoms freq0138 freq0138_injective (1:ℚ) (1:ℚ) (3/4:ℚ) (128035099/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

def v0138_64_atoms:List RationalAtom:=[⟨70710677,70710677,9603848,0,9603849⟩,
  ⟨(-70710677),70710677,9603848,0,9603849⟩,
  ⟨77247099,63505002,14422696,23466,14422716⟩,
  ⟨(-77247099),63505002,14422696,(-23466),14422716⟩,
  ⟨(-99543605),(-9543079),600467,(-11622327),11637829⟩,
  ⟨99543605,(-9543079),600467,11622327,11637829⟩,
  ⟨78698841,61696775,25372989,8723758,26830813⟩,
  ⟨(-78698841),61696775,25372989,(-8723758),26830813⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem v0138_64:dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget (1:ℂ) ((1:ℚ):ℝ) ((1:ℚ):ℝ)) ((124990439/100000000:ℚ):ℝ):=by
  convert rational_vertex_bound v0138_64_atoms freq0138 freq0138_injective (1:ℚ) (1:ℚ) (1:ℚ) (124990439/100000000:ℚ) (by decide) (by unfold vertexCost; rw[Fin.sum_univ_four]; decide +kernel) using 1 <;> norm_num

end R533.Actual
