module
public import R533.ActualSecondIntervals

@[expose] public section
namespace R533.Actual
noncomputable def iv0:ℝ:=secondY
theorem iv0_bound:realBounds iv0 (1273841165332907/2000000000000000:ℝ) (796150728333067/1250000000000000:ℝ):=by
  unfold iv0
  have h:=secondY_spec.1
  change _≤secondY ∧ secondY≤_
  change (6369205826664535/10^16:ℝ)≤secondY ∧ secondY≤6369205826664536/10^16 at h
  constructor <;> linarith[h.1,h.2]

noncomputable def iv1:ℝ:=iv0*(8:ℝ)
theorem iv1_bound:realBounds iv1 (1273841165332907/250000000000000:ℝ) (796150728333067/156250000000000:ℝ):=by
  unfold iv1
  exact realBounds_mul iv0_bound (realBounds_exact (8:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2:ℝ:=iv1*iv0
theorem iv2_bound:realBounds iv2 (3245342628993397013/1000000000000000000:ℝ) (3245342628993398033/1000000000000000000:ℝ):=by
  unfold iv2
  exact realBounds_mul iv1_bound iv0_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv3:ℝ:=iv0*(7:ℝ)
theorem iv3_bound:realBounds iv3 (8916888157330349/2000000000000000:ℝ) (5573055098331469/1250000000000000:ℝ):=by
  unfold iv3
  exact realBounds_mul iv0_bound (realBounds_exact (7:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv4:ℝ:=iv2+iv3
theorem iv4_bound:realBounds iv4 (7703786707658571513/1000000000000000000:ℝ) (7703786707658573233/1000000000000000000:ℝ):=by
  unfold iv4
  exact realBounds_add iv2_bound iv3_bound (by norm_num) (by norm_num)

noncomputable def iv5:ℝ:=iv4+(-7:ℝ)
theorem iv5_bound:realBounds iv5 (703786707658571513/1000000000000000000:ℝ) (703786707658573233/1000000000000000000:ℝ):=by
  unfold iv5
  exact realBounds_add iv4_bound (realBounds_exact (-7:ℝ)) (by norm_num) (by norm_num)

noncomputable def iv6:ℝ:=iv0*(4:ℝ)
theorem iv6_bound:realBounds iv6 (1273841165332907/500000000000000:ℝ) (796150728333067/312500000000000:ℝ):=by
  unfold iv6
  exact realBounds_mul iv0_bound (realBounds_exact (4:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv7:ℝ:=iv6*iv0
theorem iv7_bound:realBounds iv7 (811335657248349253/500000000000000000:ℝ) (1622671314496699017/1000000000000000000:ℝ):=by
  unfold iv7
  exact realBounds_mul iv6_bound iv0_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv8:ℝ:=iv0*(5:ℝ)
theorem iv8_bound:realBounds iv8 (1273841165332907/400000000000000:ℝ) (796150728333067/250000000000000:ℝ):=by
  unfold iv8
  exact realBounds_mul iv0_bound (realBounds_exact (5:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv9:ℝ:=iv7+iv8
theorem iv9_bound:realBounds iv9 (2403637113914483003/500000000000000000:ℝ) (4807274227828967017/1000000000000000000:ℝ):=by
  unfold iv9
  exact realBounds_add iv7_bound iv8_bound (by norm_num) (by norm_num)

noncomputable def iv10:ℝ:=iv9+(-3:ℝ)
theorem iv10_bound:realBounds iv10 (903637113914483003/500000000000000000:ℝ) (1807274227828967017/1000000000000000000:ℝ):=by
  unfold iv10
  exact realBounds_add iv9_bound (realBounds_exact (-3:ℝ)) (by norm_num) (by norm_num)

noncomputable def iv11:ℝ:=iv0*(8:ℝ)
theorem iv11_bound:realBounds iv11 (1273841165332907/250000000000000:ℝ) (796150728333067/156250000000000:ℝ):=by
  unfold iv11
  exact realBounds_mul iv0_bound (realBounds_exact (8:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv12:ℝ:=iv11*iv0
theorem iv12_bound:realBounds iv12 (3245342628993397013/1000000000000000000:ℝ) (3245342628993398033/1000000000000000000:ℝ):=by
  unfold iv12
  exact realBounds_mul iv11_bound iv0_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv13:ℝ:=iv0*(6:ℝ)
theorem iv13_bound:realBounds iv13 (3821523495998721/1000000000000000:ℝ) (2388452184999201/625000000000000:ℝ):=by
  unfold iv13
  exact realBounds_mul iv0_bound (realBounds_exact (6:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv14:ℝ:=iv12+iv13
theorem iv14_bound:realBounds iv14 (7066866124992118013/1000000000000000000:ℝ) (7066866124992119633/1000000000000000000:ℝ):=by
  unfold iv14
  exact realBounds_add iv12_bound iv13_bound (by norm_num) (by norm_num)

noncomputable def iv15:ℝ:=iv14+(-7:ℝ)
theorem iv15_bound:realBounds iv15 (66866124992118013/1000000000000000000:ℝ) (66866124992119633/1000000000000000000:ℝ):=by
  unfold iv15
  exact realBounds_add iv14_bound (realBounds_exact (-7:ℝ)) (by norm_num) (by norm_num)

noncomputable def iv16:ℝ:=iv15*(4:ℝ)
theorem iv16_bound:realBounds iv16 (66866124992118013/250000000000000000:ℝ) (66866124992119633/250000000000000000:ℝ):=by
  unfold iv16
  exact realBounds_mul iv15_bound (realBounds_exact (4:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv17:ℝ:=iv5*(2:ℝ)
theorem iv17_bound:realBounds iv17 (703786707658571513/500000000000000000:ℝ) (703786707658573233/500000000000000000:ℝ):=by
  unfold iv17
  exact realBounds_mul iv5_bound (realBounds_exact (2:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv18:ℝ:=-iv10
theorem iv18_bound:realBounds iv18 (-1807274227828967017/1000000000000000000:ℝ) (-903637113914483003/500000000000000000:ℝ):=by
  unfold iv18
  exact realBounds_neg iv10_bound (by norm_num) (by norm_num)

noncomputable def iv19:ℝ:=-iv0
theorem iv19_bound:realBounds iv19 (-796150728333067/1250000000000000:ℝ) (-1273841165332907/2000000000000000:ℝ):=by
  unfold iv19
  exact realBounds_neg iv0_bound (by norm_num) (by norm_num)

noncomputable def iv20:ℝ:=iv5*(2:ℝ)
theorem iv20_bound:realBounds iv20 (703786707658571513/500000000000000000:ℝ) (703786707658573233/500000000000000000:ℝ):=by
  unfold iv20
  exact realBounds_mul iv5_bound (realBounds_exact (2:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv21:ℝ:=iv20+(1:ℝ)
theorem iv21_bound:realBounds iv21 (1203786707658571513/500000000000000000:ℝ) (1203786707658573233/500000000000000000:ℝ):=by
  unfold iv21
  exact realBounds_add iv20_bound (realBounds_exact (1:ℝ)) (by norm_num) (by norm_num)

noncomputable def iv22:ℝ:=iv21+iv10
theorem iv22_bound:realBounds iv22 (526855955393263629/125000000000000000:ℝ) (4214847643146113483/1000000000000000000:ℝ):=by
  unfold iv22
  exact realBounds_add iv21_bound iv10_bound (by norm_num) (by norm_num)

noncomputable def iv23:ℝ:=iv22+iv0
theorem iv23_bound:realBounds iv23 (1212942056453140633/250000000000000000:ℝ) (4851768225812567083/1000000000000000000:ℝ):=by
  unfold iv23
  exact realBounds_add iv22_bound iv0_bound (by norm_num) (by norm_num)

noncomputable def iv24:ℝ:=iv17*iv17
theorem iv24_bound:realBounds iv24 (1981262919507566409/1000000000000000000:ℝ) (990631459753788047/500000000000000000:ℝ):=by
  unfold iv24
  exact realBounds_mul iv17_bound iv17_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv25:ℝ:=(1:ℝ)+iv24
theorem iv25_bound:realBounds iv25 (2981262919507566409/1000000000000000000:ℝ) (1490631459753788047/500000000000000000:ℝ):=by
  unfold iv25
  exact realBounds_add (realBounds_exact (1:ℝ)) iv24_bound (by norm_num) (by norm_num)

noncomputable def iv26:ℝ:=iv18*iv18
theorem iv26_bound:realBounds iv26 (130649605382991413/40000000000000000:ℝ) (163312006728739449/50000000000000000:ℝ):=by
  unfold iv26
  exact realBounds_mul iv18_bound iv18_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv27:ℝ:=iv25+iv26
theorem iv27_bound:realBounds iv27 (3123751527041175867/500000000000000000:ℝ) (3123751527041182537/500000000000000000:ℝ):=by
  unfold iv27
  exact realBounds_add iv25_bound iv26_bound (by norm_num) (by norm_num)

noncomputable def iv28:ℝ:=iv19*iv19
theorem iv28_bound:realBounds iv28 (202833914312087313/500000000000000000:ℝ) (81133565724834951/200000000000000000:ℝ):=by
  unfold iv28
  exact realBounds_mul iv19_bound iv19_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv29:ℝ:=iv27+iv28
theorem iv29_bound:realBounds iv29 (166329272067663159/25000000000000000:ℝ) (6653170882706539829/1000000000000000000:ℝ):=by
  unfold iv29
  exact realBounds_add iv27_bound iv28_bound (by norm_num) (by norm_num)

noncomputable def iv30:ℝ:=iv5*iv5
theorem iv30_bound:realBounds iv30 (247657864938445801/500000000000000000:ℝ) (61914466234611753/125000000000000000:ℝ):=by
  unfold iv30
  exact realBounds_mul iv5_bound iv5_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv31:ℝ:=(1:ℝ)+iv30
theorem iv31_bound:realBounds iv31 (747657864938445801/500000000000000000:ℝ) (186914466234611753/125000000000000000:ℝ):=by
  unfold iv31
  exact realBounds_add (realBounds_exact (1:ℝ)) iv30_bound (by norm_num) (by norm_num)

noncomputable def iv32:ℝ:=iv16*iv16
theorem iv32_bound:realBounds iv32 (35768629371692393/500000000000000000:ℝ) (71537258743388253/1000000000000000000:ℝ):=by
  unfold iv32
  exact realBounds_mul iv16_bound iv16_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv33:ℝ:=iv31+iv32
theorem iv33_bound:realBounds iv33 (391713247155069097/250000000000000000:ℝ) (1566852988620282277/1000000000000000000:ℝ):=by
  unfold iv33
  exact realBounds_add iv31_bound iv32_bound (by norm_num) (by norm_num)

noncomputable def iv34:ℝ:=iv5*iv5
theorem iv34_bound:realBounds iv34 (247657864938445801/500000000000000000:ℝ) (61914466234611753/125000000000000000:ℝ):=by
  unfold iv34
  exact realBounds_mul iv5_bound iv5_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv35:ℝ:=iv33+iv34
theorem iv35_bound:realBounds iv35 (206216871849716799/100000000000000000:ℝ) (2062168718497176301/1000000000000000000:ℝ):=by
  unfold iv35
  exact realBounds_add iv33_bound iv34_bound (by norm_num) (by norm_num)

noncomputable def iv36:ℝ:=iv35+(1:ℝ)
theorem iv36_bound:realBounds iv36 (306216871849716799/100000000000000000:ℝ) (3062168718497176301/1000000000000000000:ℝ):=by
  unfold iv36
  exact realBounds_add iv35_bound (realBounds_exact (1:ℝ)) (by norm_num) (by norm_num)

noncomputable def iv37:ℝ:=iv0*iv36
theorem iv37_bound:realBounds iv37 (1950358284408203461/1000000000000000000:ℝ) (975179142204104531/500000000000000000:ℝ):=by
  unfold iv37
  exact realBounds_mul iv0_bound iv36_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv38:ℝ:=iv29+iv37
theorem iv38_bound:realBounds iv38 (8603529167114729821/1000000000000000000:ℝ) (8603529167114748891/1000000000000000000:ℝ):=by
  unfold iv38
  exact realBounds_add iv29_bound iv37_bound (by norm_num) (by norm_num)

noncomputable def iv39:ℝ:=iv0*(8:ℝ)
theorem iv39_bound:realBounds iv39 (1273841165332907/250000000000000:ℝ) (796150728333067/156250000000000:ℝ):=by
  unfold iv39
  exact realBounds_mul iv0_bound (realBounds_exact (8:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv40:ℝ:=iv39*iv0
theorem iv40_bound:realBounds iv40 (3245342628993397013/1000000000000000000:ℝ) (3245342628993398033/1000000000000000000:ℝ):=by
  unfold iv40
  exact realBounds_mul iv39_bound iv0_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv41:ℝ:=iv0*(3:ℝ)
theorem iv41_bound:realBounds iv41 (3821523495998721/2000000000000000:ℝ) (2388452184999201/1250000000000000:ℝ):=by
  unfold iv41
  exact realBounds_mul iv0_bound (realBounds_exact (3:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv42:ℝ:=iv40+iv41
theorem iv42_bound:realBounds iv42 (5156104376992757513/1000000000000000000:ℝ) (5156104376992758833/1000000000000000000:ℝ):=by
  unfold iv42
  exact realBounds_add iv40_bound iv41_bound (by norm_num) (by norm_num)

noncomputable def iv43:ℝ:=iv42+(1:ℝ)
theorem iv43_bound:realBounds iv43 (6156104376992757513/1000000000000000000:ℝ) (6156104376992758833/1000000000000000000:ℝ):=by
  unfold iv43
  exact realBounds_add iv42_bound (realBounds_exact (1:ℝ)) (by norm_num) (by norm_num)

noncomputable def iv44:ℝ:=iv43*(4:ℝ)
theorem iv44_bound:realBounds iv44 (6156104376992757513/250000000000000000:ℝ) (6156104376992758833/250000000000000000:ℝ):=by
  unfold iv44
  exact realBounds_mul iv43_bound (realBounds_exact (4:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv45:ℝ:=1/(9:ℝ)
theorem iv45_bound:realBounds iv45 (111111111111111111/1000000000000000000:ℝ) (13888888888888889/125000000000000000:ℝ):=by
  unfold iv45
  exact realBounds_inv (realBounds_exact (9:ℝ)) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv46:ℝ:=iv44*iv45
theorem iv46_bound:realBounds iv46 (2736046389774558891/1000000000000000000:ℝ) (171002899360909969/62500000000000000:ℝ):=by
  unfold iv46
  exact realBounds_mul iv44_bound iv45_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv47:ℝ:=iv0*(8:ℝ)
theorem iv47_bound:realBounds iv47 (1273841165332907/250000000000000:ℝ) (796150728333067/156250000000000:ℝ):=by
  unfold iv47
  exact realBounds_mul iv0_bound (realBounds_exact (8:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv48:ℝ:=iv47*iv0
theorem iv48_bound:realBounds iv48 (3245342628993397013/1000000000000000000:ℝ) (3245342628993398033/1000000000000000000:ℝ):=by
  unfold iv48
  exact realBounds_mul iv47_bound iv0_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv49:ℝ:=iv0*(5:ℝ)
theorem iv49_bound:realBounds iv49 (1273841165332907/400000000000000:ℝ) (796150728333067/250000000000000:ℝ):=by
  unfold iv49
  exact realBounds_mul iv0_bound (realBounds_exact (5:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv50:ℝ:=iv48+iv49
theorem iv50_bound:realBounds iv50 (6429945542325664513/1000000000000000000:ℝ) (6429945542325666033/1000000000000000000:ℝ):=by
  unfold iv50
  exact realBounds_add iv48_bound iv49_bound (by norm_num) (by norm_num)

noncomputable def iv51:ℝ:=iv50+(-6:ℝ)
theorem iv51_bound:realBounds iv51 (429945542325664513/1000000000000000000:ℝ) (429945542325666033/1000000000000000000:ℝ):=by
  unfold iv51
  exact realBounds_add iv50_bound (realBounds_exact (-6:ℝ)) (by norm_num) (by norm_num)

noncomputable def iv52:ℝ:=1/(6:ℝ)
theorem iv52_bound:realBounds iv52 (83333333333333333/500000000000000000:ℝ) (166666666666666667/1000000000000000000:ℝ):=by
  unfold iv52
  exact realBounds_inv (realBounds_exact (6:ℝ)) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv53:ℝ:=iv51*iv52
theorem iv53_bound:realBounds iv53 (71657590387610751/1000000000000000000:ℝ) (35828795193805503/500000000000000000:ℝ):=by
  unfold iv53
  exact realBounds_mul iv51_bound iv52_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def ivX:ℝ:=iv5
theorem ivX_bound:realBounds ivX (703786707658571513/1000000000000000000:ℝ) (703786707658573233/1000000000000000000:ℝ):=iv5_bound

noncomputable def ivW:ℝ:=iv10
theorem ivW_bound:realBounds ivW (903637113914483003/500000000000000000:ℝ) (1807274227828967017/1000000000000000000:ℝ):=iv10_bound

noncomputable def ivK:ℝ:=iv16
theorem ivK_bound:realBounds ivK (66866124992118013/250000000000000000:ℝ) (66866124992119633/250000000000000000:ℝ):=iv16_bound

noncomputable def ivMass:ℝ:=iv23
theorem ivMass_bound:realBounds ivMass (1212942056453140633/250000000000000000:ℝ) (4851768225812567083/1000000000000000000:ℝ):=iv23_bound

noncomputable def ivQ:ℝ:=iv38
theorem ivQ_bound:realBounds ivQ (8603529167114729821/1000000000000000000:ℝ) (8603529167114748891/1000000000000000000:ℝ):=iv38_bound

noncomputable def ivSsq:ℝ:=iv46
theorem ivSsq_bound:realBounds ivSsq (2736046389774558891/1000000000000000000:ℝ) (171002899360909969/62500000000000000:ℝ):=iv46_bound

noncomputable def ivMean:ℝ:=iv53
theorem ivMean_bound:realBounds ivMean (71657590387610751/1000000000000000000:ℝ) (35828795193805503/500000000000000000:ℝ):=iv53_bound

theorem ivX_positive_raw:(0:ℝ) < iv5:=realBounds_gt iv5_bound (by norm_num)

theorem ivW_positive_raw:(0:ℝ) < iv10:=realBounds_gt iv10_bound (by norm_num)

theorem ivQ_positive_raw:(0:ℝ) < iv38:=realBounds_gt iv38_bound (by norm_num)

noncomputable def iv64:ℝ:=iv5*iv5
theorem iv64_bound:realBounds iv64 (247657864938445801/500000000000000000:ℝ) (61914466234611753/125000000000000000:ℝ):=by
  unfold iv64
  exact realBounds_mul iv5_bound iv5_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv65:ℝ:=iv16+(-2:ℝ)
theorem iv65_bound:realBounds iv65 (-433133875007881987/250000000000000000:ℝ) (-433133875007880367/250000000000000000:ℝ):=by
  unfold iv65
  exact realBounds_add iv16_bound (realBounds_exact (-2:ℝ)) (by norm_num) (by norm_num)

noncomputable def iv66:ℝ:=iv65*(4:ℝ)
theorem iv66_bound:realBounds iv66 (-433133875007881987/62500000000000000:ℝ) (-433133875007880367/62500000000000000:ℝ):=by
  unfold iv66
  exact realBounds_mul iv65_bound (realBounds_exact (4:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv67:ℝ:=-iv66
theorem iv67_bound:realBounds iv67 (433133875007880367/62500000000000000:ℝ) (433133875007881987/62500000000000000:ℝ):=by
  unfold iv67
  exact realBounds_neg iv66_bound (by norm_num) (by norm_num)

noncomputable def iv68:ℝ:=iv64+iv67
theorem iv68_bound:realBounds iv68 (3712728865001488737/500000000000000000:ℝ) (928182216250375727/125000000000000000:ℝ):=by
  unfold iv68
  exact realBounds_add iv64_bound iv67_bound (by norm_num) (by norm_num)

noncomputable def iv69:ℝ:=Real.sqrt iv68
theorem iv69_bound:realBounds iv69 (2724969308084584183/1000000000000000000:ℝ) (544993861616917877/200000000000000000:ℝ):=by
  unfold iv69
  exact realBounds_sqrt iv68_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv70:ℝ:=-iv5
theorem iv70_bound:realBounds iv70 (-703786707658573233/1000000000000000000:ℝ) (-703786707658571513/1000000000000000000:ℝ):=by
  unfold iv70
  exact realBounds_neg iv5_bound (by norm_num) (by norm_num)

noncomputable def iv71:ℝ:=-iv69
theorem iv71_bound:realBounds iv71 (-544993861616917877/200000000000000000:ℝ) (-2724969308084584183/1000000000000000000:ℝ):=by
  unfold iv71
  exact realBounds_neg iv69_bound (by norm_num) (by norm_num)

noncomputable def iv72:ℝ:=iv70+iv71
theorem iv72_bound:realBounds iv72 (-1714378007871581309/500000000000000000:ℝ) (-214297250983947231/62500000000000000:ℝ):=by
  unfold iv72
  exact realBounds_add iv70_bound iv71_bound (by norm_num) (by norm_num)

noncomputable def iv73:ℝ:=1/(4:ℝ)
theorem iv73_bound:realBounds iv73 (1/4:ℝ) (1/4:ℝ):=by
  unfold iv73
  exact realBounds_inv (realBounds_exact (4:ℝ)) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv74:ℝ:=iv72*iv73
theorem iv74_bound:realBounds iv74 (-171437800787158131/200000000000000000:ℝ) (-214297250983947231/250000000000000000:ℝ):=by
  unfold iv74
  exact realBounds_mul iv72_bound iv73_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv75:ℝ:=-iv5
theorem iv75_bound:realBounds iv75 (-703786707658573233/1000000000000000000:ℝ) (-703786707658571513/1000000000000000000:ℝ):=by
  unfold iv75
  exact realBounds_neg iv5_bound (by norm_num) (by norm_num)

noncomputable def iv76:ℝ:=iv75+iv69
theorem iv76_bound:realBounds iv76 (40423652008520219/20000000000000000:ℝ) (126323912526626117/62500000000000000:ℝ):=by
  unfold iv76
  exact realBounds_add iv75_bound iv69_bound (by norm_num) (by norm_num)

noncomputable def iv77:ℝ:=1/(4:ℝ)
theorem iv77_bound:realBounds iv77 (1/4:ℝ) (1/4:ℝ):=by
  unfold iv77
  exact realBounds_inv (realBounds_exact (4:ℝ)) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv78:ℝ:=iv76*iv77
theorem iv78_bound:realBounds iv78 (505295650106502737/1000000000000000000:ℝ) (126323912526626117/250000000000000000:ℝ):=by
  unfold iv78
  exact realBounds_mul iv76_bound iv77_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def ivC1:ℝ:=iv74
theorem ivC1_bound:realBounds ivC1 (-171437800787158131/200000000000000000:ℝ) (-214297250983947231/250000000000000000:ℝ):=iv74_bound

noncomputable def ivC2:ℝ:=iv78
theorem ivC2_bound:realBounds ivC2 (505295650106502737/1000000000000000000:ℝ) (126323912526626117/250000000000000000:ℝ):=iv78_bound

noncomputable def iv81:ℝ:=iv74*iv74
theorem iv81_bound:realBounds iv81 (734772988468429959/1000000000000000000:ℝ) (22961655889638529/31250000000000000:ℝ):=by
  unfold iv81
  exact realBounds_mul iv74_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv82:ℝ:=-iv81
theorem iv82_bound:realBounds iv82 (-22961655889638529/31250000000000000:ℝ) (-734772988468429959/1000000000000000000:ℝ):=by
  unfold iv82
  exact realBounds_neg iv81_bound (by norm_num) (by norm_num)

noncomputable def iv83:ℝ:=(1:ℝ)+iv82
theorem iv83_bound:realBounds iv83 (8288344110361471/31250000000000000:ℝ) (265227011531570041/1000000000000000000:ℝ):=by
  unfold iv83
  exact realBounds_add (realBounds_exact (1:ℝ)) iv82_bound (by norm_num) (by norm_num)

noncomputable def iv84:ℝ:=Real.sqrt iv83
theorem iv84_bound:realBounds iv84 (103000390587913223/200000000000000000:ℝ) (515001952939568999/1000000000000000000:ℝ):=by
  unfold iv84
  exact realBounds_sqrt iv83_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv85:ℝ:=iv78*iv78
theorem iv85_bound:realBounds iv85 (255323694016553239/1000000000000000000:ℝ) (255323694016554989/1000000000000000000:ℝ):=by
  unfold iv85
  exact realBounds_mul iv78_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv86:ℝ:=-iv85
theorem iv86_bound:realBounds iv86 (-255323694016554989/1000000000000000000:ℝ) (-255323694016553239/1000000000000000000:ℝ):=by
  unfold iv86
  exact realBounds_neg iv85_bound (by norm_num) (by norm_num)

noncomputable def iv87:ℝ:=(1:ℝ)+iv86
theorem iv87_bound:realBounds iv87 (744676305983445011/1000000000000000000:ℝ) (744676305983446761/1000000000000000000:ℝ):=by
  unfold iv87
  exact realBounds_add (realBounds_exact (1:ℝ)) iv86_bound (by norm_num) (by norm_num)

noncomputable def iv88:ℝ:=Real.sqrt iv87
theorem iv88_bound:realBounds iv88 (862946293800167503/1000000000000000000:ℝ) (431473146900084259/500000000000000000:ℝ):=by
  unfold iv88
  exact realBounds_sqrt iv87_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv89:ℝ:=iv74*iv74
theorem iv89_bound:realBounds iv89 (734772988468429959/1000000000000000000:ℝ) (22961655889638529/31250000000000000:ℝ):=by
  unfold iv89
  exact realBounds_mul iv74_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv90:ℝ:=-iv89
theorem iv90_bound:realBounds iv90 (-22961655889638529/31250000000000000:ℝ) (-734772988468429959/1000000000000000000:ℝ):=by
  unfold iv90
  exact realBounds_neg iv89_bound (by norm_num) (by norm_num)

noncomputable def iv91:ℝ:=(1:ℝ)+iv90
theorem iv91_bound:realBounds iv91 (8288344110361471/31250000000000000:ℝ) (265227011531570041/1000000000000000000:ℝ):=by
  unfold iv91
  exact realBounds_add (realBounds_exact (1:ℝ)) iv90_bound (by norm_num) (by norm_num)

noncomputable def iv92:ℝ:=Real.sqrt iv91
theorem iv92_bound:realBounds iv92 (103000390587913223/200000000000000000:ℝ) (515001952939568999/1000000000000000000:ℝ):=by
  unfold iv92
  exact realBounds_sqrt iv91_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv93:ℝ:=iv92*(-1:ℝ)
theorem iv93_bound:realBounds iv93 (-515001952939568999/1000000000000000000:ℝ) (-103000390587913223/200000000000000000:ℝ):=by
  unfold iv93
  exact realBounds_mul iv92_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv94:ℝ:=iv78*iv78
theorem iv94_bound:realBounds iv94 (255323694016553239/1000000000000000000:ℝ) (255323694016554989/1000000000000000000:ℝ):=by
  unfold iv94
  exact realBounds_mul iv78_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv95:ℝ:=-iv94
theorem iv95_bound:realBounds iv95 (-255323694016554989/1000000000000000000:ℝ) (-255323694016553239/1000000000000000000:ℝ):=by
  unfold iv95
  exact realBounds_neg iv94_bound (by norm_num) (by norm_num)

noncomputable def iv96:ℝ:=(1:ℝ)+iv95
theorem iv96_bound:realBounds iv96 (744676305983445011/1000000000000000000:ℝ) (744676305983446761/1000000000000000000:ℝ):=by
  unfold iv96
  exact realBounds_add (realBounds_exact (1:ℝ)) iv95_bound (by norm_num) (by norm_num)

noncomputable def iv97:ℝ:=Real.sqrt iv96
theorem iv97_bound:realBounds iv97 (862946293800167503/1000000000000000000:ℝ) (431473146900084259/500000000000000000:ℝ):=by
  unfold iv97
  exact realBounds_sqrt iv96_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv98:ℝ:=iv97*(-1:ℝ)
theorem iv98_bound:realBounds iv98 (-431473146900084259/500000000000000000:ℝ) (-862946293800167503/1000000000000000000:ℝ):=by
  unfold iv98
  exact realBounds_mul iv97_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def ivRoot0Re:ℝ:=iv74
theorem ivRoot0Re_bound:realBounds ivRoot0Re (-171437800787158131/200000000000000000:ℝ) (-214297250983947231/250000000000000000:ℝ):=iv74_bound

end R533.Actual
