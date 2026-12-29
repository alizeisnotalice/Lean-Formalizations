module
public import R532.ActualWWGlobalCoarseKT

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 5000000

/-- Counting measure with multiplicity on actual rounded chart labels.
Different original lines can map to the same local chart label. -/
def wwGlobalWeightedGridMeasure {α:Type*}(P:Finset α)(f:α → GridPoint)(d:ℝ):Measure (ℝ×ℝ):=
  ∑p ∈ P,Measure.dirac (wwGlobalGridCoord d (f p))

theorem wwGlobal_weighted_measure_apply {α:Type*}[DecidableEq α](P:Finset α)(f:α → GridPoint)(d:ℝ)(E:Set (ℝ×ℝ)):
    wwGlobalWeightedGridMeasure P f d E=((P.filter (fun p=>wwGlobalGridCoord d (f p) ∈ E)).card:ℝ≥0∞):=by
  induction P using Finset.induction_on with
  | empty=>simp [wwGlobalWeightedGridMeasure]
  | @insert p P hp ih=>
    unfold wwGlobalWeightedGridMeasure at ih ⊢
    rw [Finset.sum_insert hp,Measure.add_apply,ih,Measure.dirac_apply]
    by_cases h:wwGlobalGridCoord d (f p) ∈ E
    · rw [Finset.filter_insert,if_pos h,Finset.card_insert_of_notMem (fun h'=>hp (Finset.mem_of_mem_filter _ h')),
        Nat.cast_add,Nat.cast_one,Set.indicator_of_mem h,Pi.one_apply,add_comm]
    · rw [Finset.filter_insert,if_neg h,Set.indicator_of_notMem h,zero_add]

theorem wwGlobal_weighted_grid_ball {α:Type*}[DecidableEq α]{d t K:ℝ}(hd:0<d)(ht:0 ≤ t)(ht2:t ≤ 2)(hK:0 ≤ K)
    (P:Finset α)(f:α → GridPoint)
    (hKT:∀q:GridPoint,∀r:ℝ,d ≤ r → ((P.filter (fun p=>gridDist d q (f p) ≤ r)).card:ℝ) ≤ K*(r/d)^t):
    ∀q:ℝ×ℝ,∀r:ℝ,d ≤ r → 
      ((P.filter (fun p=>wwGlobalGridCoord d (f p) ∈ cfjlzEuclideanBall q r)).card:ℝ) ≤ 4*K*(r/d)^t:=by
  intro q r hr
  let q₀:GridPoint:=(⌊q.1/d⌋,⌊q.2/d⌋)
  have hr0:0<r:=hd.trans_le hr
  have hSub:P.filter (fun p=>wwGlobalGridCoord d (f p) ∈ cfjlzEuclideanBall q r)⊆P.filter (fun p=>gridDist d q₀ (f p) ≤ 2*r):=by
    intro p hp
    obtain ⟨hpP,hpB⟩:=Finset.mem_filter.mp hp
    change (gridX d (f p)-q.1)^2+(gridY d (f p)-q.2)^2<r^2 at hpB
    have hx:|gridX d (f p)-q.1| ≤ r:=by apply abs_le.mpr; constructor <;> nlinarith [sq_nonneg (gridY d (f p)-q.2)]
    have hy:|gridY d (f p)-q.2| ≤ r:=by apply abs_le.mpr; constructor <;> nlinarith [sq_nonneg (gridX d (f p)-q.1)]
    have hqX:|gridX d q₀-q.1| ≤ d:=by
      change |d*(⌊q.1/d⌋:ℤ)-q.1| ≤ d
      apply abs_le.mpr
      constructor <;> linarith [(wwGlobal_grid_floor_error hd q.1).1,(wwGlobal_grid_floor_error hd q.1).2]
    have hqY:|gridY d q₀-q.2| ≤ d:=by
      change |d*(⌊q.2/d⌋:ℤ)-q.2| ≤ d
      apply abs_le.mpr
      constructor <;> linarith [(wwGlobal_grid_floor_error hd q.2).1,(wwGlobal_grid_floor_error hd q.2).2]
    refine Finset.mem_filter.mpr ⟨hpP,?_⟩
    unfold gridDist
    apply max_le
    · have H:=abs_sub_le (gridX d q₀) q.1 (gridX d (f p))
      rw [abs_sub_comm q.1 (gridX d (f p))] at H
      linarith
    · have H:=abs_sub_le (gridY d q₀) q.2 (gridY d (f p))
      rw [abs_sub_comm q.2 (gridY d (f p))] at H
      linarith
  have hR:(2:ℝ)^t ≤ 4:=(Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2).trans_eq (by rw [Real.rpow_two];norm_num)
  have hScale:(2*r/d)^t=(2:ℝ)^t*(r/d)^t:=by rw [mul_div_assoc,Real.mul_rpow (by norm_num) (div_nonneg hr0.le hd.le)]
  exact (by exact_mod_cast Finset.card_le_card hSub : (_:ℝ) ≤ _).trans ((hKT q₀ (2*r) (by linarith)).trans (by
    rw [hScale];calc
      _ ≤ K*(4*(r/d)^t):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg (by positivity) _)) hK
      _=_:=by ring))

/-- The weighted Katz--Tao selection needed for the original WW
two-ends localization. This selects actual chart labels with fixed
absolute KT constant while counting all original lines (including
coincident chart labels) through their counting measure. -/
theorem wwGlobal_weighted_KT_select {α:Type*}[DecidableEq α](n:ℕ){t K:ℝ}(ht:0<t)(ht2:t<2)(hK:0<K)
    (P:Finset α)(f:α → GridPoint)(hBox:∀p ∈ P,inBox n (f p))
    (hKT:∀q:GridPoint,∀r:ℝ,delta n ≤ r → ((P.filter (fun p=>gridDist (delta n) q (f p) ≤ r)).card:ℝ) ≤ K*(r/delta n)^t):
    ∃Q⊆P.image f,(P.card:ℝ) ≤ 360*K*Q.card∧
      ∀q:GridPoint,∀r:ℝ,delta n ≤ r → ((Q.filter (fun p=>gridDist (delta n) q p ≤ r)).card:ℝ) ≤ 140*(r/delta n)^t:=by
  let d:=delta n
  have hd:0<d:=delta_pos _
  let E:Finset (ℝ×ℝ):=(P.image f).image (wwGlobalGridCoord d)
  let μ:=wwGlobalWeightedGridMeasure P f d
  let C:=4*K/d^t
  have hC:0<C:=by positivity
  have hE:(↑E:Set (ℝ×ℝ))⊆Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1:=by
    intro z hz
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨h1,h2,h3,h4⟩:=box_coordinates (hBox p hp)
    exact ⟨⟨h1,h2.le⟩,⟨h3,h4.le⟩⟩
  have hFrost:∀q:ℝ×ℝ,∀r:ℝ,d ≤ r → r ≤ 1 → μ (cfjlzEuclideanBall q r) ≤ ENNReal.ofReal (C*r^t):=by
    intro q r hr hr1
    have H:=wwGlobal_weighted_grid_ball hd ht.le ht2.le hK.le P f hKT q r hr
    rw [Real.div_rpow (hd.le.trans hr) hd.le] at H
    have hE':4*K*(r^t/d^t)=C*r^t:=by unfold C;ring
    rw [hE'] at H
    unfold μ
    rw [wwGlobal_weighted_measure_apply]
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal H
  obtain ⟨T,hT,hTm,hSep,hBall⟩:=cfjlzMeasure_closed_separated_points E.finite_toSet.measurableSet hE hd (delta_le_one _) hC ht ht2 hFrost
  have hMass:μ.real E=P.card:=by
    unfold μ Measure.real
    rw [wwGlobal_weighted_measure_apply]
    have he:P.filter (fun p=>wwGlobalGridCoord d (f p)∈(↑E:Set (ℝ×ℝ)))=P:=Finset.filter_true_of_mem (fun p hp=>Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hp))
    simp only [ENNReal.toReal_natCast]
    exact_mod_cast congrArg Finset.card he
  rw [hMass] at hTm
  have hCoeff:90*C*d^t=360*K:=by unfold C;field_simp [(Real.rpow_pos_of_pos hd _).ne'];ring
  rw [hCoeff] at hTm
  let Q:=(P.image f).filter (fun p=>wwGlobalGridCoord d p ∈ T)
  have hQ:Q⊆P.image f:=Finset.filter_subset _ _
  have hImage:Q.image (wwGlobalGridCoord d)=T:=by
    ext z;constructor
    · intro hz;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz;exact (Finset.mem_filter.mp hp).2
    · intro hz;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (hT hz)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,hz⟩)
  have hCard:Q.card=T.card:=by rw [←hImage,Finset.card_image_of_injective _ (wwGlobalGridCoord_inj hd)]
  refine ⟨Q,hQ,?_,?_⟩
  · rw [←hCard] at hTm
    exact ((div_le_iff₀ (by positivity:0<360*K)).mp hTm).trans_eq (by ring)
  · intro q r hr
    let V:=Q.filter (fun p=>gridDist d q p ≤ r)
    have hr0:0<r:=hd.trans_le hr
    have hPow:(2*r/d)^t ≤ 4*(r/d)^t:=by
      rw [mul_div_assoc,Real.mul_rpow (by norm_num) (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2.le).trans_eq (by rw [Real.rpow_two];norm_num)
    by_cases hr1:2*r ≤ 1
    · let z:=wwGlobalGridCoord d q
      have hSub:V.image (wwGlobalGridCoord d)⊆T.filter (fun w=>w ∈ cfjlzEuclideanBall z (2*r)):=by
        intro w hw
        obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hw
        obtain ⟨hpQ,hpd⟩:=Finset.mem_filter.mp hp
        have hx:|gridX d p-gridX d q| ≤ r:=by rw [abs_sub_comm];exact (le_max_left _ _).trans hpd
        have hy:|gridY d p-gridY d q| ≤ r:=by rw [abs_sub_comm];exact (le_max_right _ _).trans hpd
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpQ).2,?_⟩
        change (gridX d p-gridX d q)^2+(gridY d p-gridY d q)^2<(2*r)^2
        have hxx: (gridX d p-gridX d q)^2 ≤ r^2:=sq_le_sq.mpr (by rwa [abs_of_pos hr0])
        have hyy: (gridY d p-gridY d q)^2 ≤ r^2:=sq_le_sq.mpr (by rwa [abs_of_pos hr0])
        nlinarith [sq_pos_of_pos hr0]
      have hV:(V.card:ℝ) ≤ ((T.filter (fun w=>w ∈ cfjlzEuclideanBall z (2*r))).card:ℝ):=by
        rw [←Finset.card_image_of_injective V (wwGlobalGridCoord_inj hd)]
        exact_mod_cast Finset.card_le_card hSub
      exact hV.trans ((hBall z (2*r) (by linarith) hr1).trans (by nlinarith [hPow]))
    · have hWhole:T.filter (fun w=>w ∈ cfjlzEuclideanBall (1/2,1/2) 1)=T:=Finset.filter_true_of_mem (fun z hz=>cfjlzClosedSquare_ball (hE (hT hz)))
      have H:=hBall (1/2,1/2) 1 (delta_le_one _) le_rfl
      rw [hWhole] at H
      have hR:(1/d)^t ≤ (2*r/d)^t:=Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (by linarith) hd.le) ht.le
      have hV:(V.card:ℝ) ≤ T.card:=by rw [←hCard];exact_mod_cast Finset.card_filter_le _ _
      exact hV.trans (H.trans (by nlinarith [hR,hPow]))

end
end R532.OS29
