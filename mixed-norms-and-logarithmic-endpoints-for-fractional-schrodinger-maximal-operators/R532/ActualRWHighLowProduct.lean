module
public import R532.ActualRWIncidenceRow

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset FourierTransform
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 5000000

def rwHighTubeSum (T:Finset (ℤ×ℤ))(δ S:ℝ)(z:ℝ×ℝ):ℝ:=
  rwFineTubeSum T δ z.1 z.2-rwLowTubeSum T δ S z.1 z.2

theorem rwHighTubeSum_continuous (T:Finset (ℤ×ℤ))(δ S:ℝ):
    Continuous (rwHighTubeSum T δ S):=
  (rwFineTubeSum_continuous T δ).sub (rwLowTubeSum_continuous T δ S)

theorem rwHigh_product_integrable {δ S:ℝ}(hδ:0<δ)(hS:0<S)(T:Finset (ℤ×ℤ)):
    Integrable (fun z=>(rwHighTubeSum T δ S z)^2) rwGridMeasure:=by
  let H:=rwHighProfile rwFineProfile rwCoarseProfile δ S hδ hS
  have hI:=rwGridFrequencyEnergy_integrable H T δ
  have he(x y:ℝ):(rwHighTubeSum T δ S (x,y))^2=‖rwGridProfile H T δ x y‖^2:=by
    rw [rwTubeSum_split,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rfl
  have hSlice(x:ℝ):Integrable (fun y=>(rwHighTubeSum T δ S (x,y))^2):=
    (rwSchwartz_sq_integrable (rwGridProfile H T δ x)).congr (ae_of_all _ (fun y=>(he x y).symm))
  have hEq(x:ℝ):(∫y,‖(rwHighTubeSum T δ S (x,y))^2‖)=∫ξ,rwGridFrequencyEnergy H T δ x ξ:=by
    calc
      _=∫y,‖rwGridProfile H T δ x y‖^2:=by
        apply integral_congr_ae
        apply ae_of_all
        intro y
        change ‖(rwHighTubeSum T δ S (x,y))^2‖=‖rwGridProfile H T δ x y‖^2
        rw [Real.norm_of_nonneg (sq_nonneg _),he]
      _=_:=rwGridProfile_plancherel H T δ x
  unfold rwGridMeasure
  apply (integrable_prod_iff ((rwHighTubeSum_continuous T δ S).pow 2).aestronglyMeasurable).2
  exact ⟨ae_of_all _ hSlice,hI.integral_prod_left.congr (ae_of_all _ (fun x=>(hEq x).symm))⟩

theorem rwHighTubeSum_L2:
    ∃K:ℝ,0<K∧∀T:Finset (ℤ×ℤ),∀δ>0,∀S≥1,
      MemLp (rwHighTubeSum T δ S) 2 rwGridMeasure∧
      (∫z,(rwHighTubeSum T δ S z)^2 ∂rwGridMeasure)≤K*S*δ*T.card:=by
  obtain ⟨K,hK,H⟩:=rwTubeSum_high_energy
  refine ⟨K,hK,?_⟩
  intro T δ hδ S hS
  have hI:=rwHigh_product_integrable hδ (zero_lt_one.trans_le hS) T
  refine ⟨(memLp_two_iff_integrable_sq (rwHighTubeSum_continuous T δ S).aestronglyMeasurable).2 hI,?_⟩
  change (∫z,(rwHighTubeSum T δ S z)^2 ∂((volume.restrict (Ioc (0:ℝ) 1)).prod volume))≤_
  rw [integral_prod _ hI]
  exact H T δ hδ S hS

theorem rwWeightedFine_integrable {δ:ℝ}(hδ:0<δ)(P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1):
    Integrable (fun q=>rwFineTubeSum T δ q.1 q.2*rwPointField P w δ q) rwGridMeasure:=by
  apply ((rwPointField_integrable hδ P w hP).norm.const_mul (T.card:ℝ)).mono'
    ((rwFineTubeSum_continuous T δ).measurable.mul (rwPointField_measurable P w δ)).aestronglyMeasurable
  apply ae_of_all
  intro q
  change ‖rwFineTubeSum T δ q.1 q.2*rwPointField P w δ q‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (rwFineTubeSum_nonneg T δ q.1 q.2)]
  exact mul_le_mul_of_nonneg_right (rwFineTubeSum_le T δ q.1 q.2) (norm_nonneg _)

theorem rwWeightedLow_integrable {δ S:ℝ}(hδ:0<δ)(hS:0<S)(P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1):
    Integrable (fun q=>rwLowTubeSum T δ S q.1 q.2*rwPointField P w δ q) rwGridMeasure:=by
  apply ((rwPointField_integrable hδ P w hP).norm.const_mul (rwBumpMassRatio/S*T.card)).mono'
    ((rwLowTubeSum_continuous T δ S).measurable.mul (rwPointField_measurable P w δ)).aestronglyMeasurable
  apply ae_of_all
  intro q
  change ‖rwLowTubeSum T δ S q.1 q.2*rwPointField P w δ q‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (rwLowTubeSum_nonneg T δ S q.1 q.2 hS)]
  exact mul_le_mul_of_nonneg_right (rwLowTubeSum_le T δ S q.1 q.2 hS) (norm_nonneg _)

theorem rwWeightedHigh_integrable {δ S:ℝ}(hδ:0<δ)(hS:0<S)(P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1):
    Integrable (fun q=>rwHighTubeSum T δ S q*rwPointField P w δ q) rwGridMeasure:=by
  apply ((rwWeightedFine_integrable hδ P T w hP).sub (rwWeightedLow_integrable hδ hS P T w hP)).congr
  apply ae_of_all
  intro q
  change rwFineTubeSum T δ q.1 q.2*rwPointField P w δ q-rwLowTubeSum T δ S q.1 q.2*rwPointField P w δ q=rwHighTubeSum T δ S q*rwPointField P w δ q
  unfold rwHighTubeSum
  ring

theorem rwIncidence_integral_comparison {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S)
    (P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)(hW:∀p∈P,0≤w p)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hT:∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1):
    δ^2*rwFineIncidences P T w δ≤
      (∫q,rwHighTubeSum T δ (S:ℝ) q*rwPointField P w δ q ∂rwGridMeasure)+
      (rwBumpMassRatio/(S:ℝ))*(δ^2*rwCoarseIncidences P T w δ S):=by
  have hS':0<(S:ℝ):=by exact_mod_cast hS
  have hF:=rwWeightedFine_integrable hδ P T w hP
  have hL:=rwWeightedLow_integrable hδ hS' P T w hP
  have hH:=rwWeightedHigh_integrable hδ hS' P T w hP
  have hFine:δ^2*rwFineIncidences P T w δ≤
      ∫q,rwFineTubeSum T δ q.1 q.2*rwPointField P w δ q ∂rwGridMeasure:=by
    unfold rwFineIncidences
    rw [←rwPointField_integral hδ P (fun p=>w p*rwFineCount T δ p) hP]
    exact integral_mono (rwPointField_integrable hδ P _ hP) hF
      (rwFine_weighted_pointwise hδ P T w hW hP hT)
  have hLow:(∫q,rwLowTubeSum T δ (S:ℝ) q.1 q.2*rwPointField P w δ q ∂rwGridMeasure)≤
      (rwBumpMassRatio/(S:ℝ))*(δ^2*rwCoarseIncidences P T w δ S):=by
    unfold rwCoarseIncidences
    rw [←rwPointField_integral hδ P (fun p=>w p*rwCoarseCount T δ S p) hP,←integral_const_mul]
    exact integral_mono hL ((rwPointField_integrable hδ P _ hP).const_mul _)
      (rwCoarse_weighted_pointwise hδ hS P T w hW hT)
  have hEq:(∫q,rwFineTubeSum T δ q.1 q.2*rwPointField P w δ q ∂rwGridMeasure)=
      (∫q,rwHighTubeSum T δ (S:ℝ) q*rwPointField P w δ q ∂rwGridMeasure)+
      (∫q,rwLowTubeSum T δ (S:ℝ) q.1 q.2*rwPointField P w δ q ∂rwGridMeasure):=by
    rw [←integral_add hH hL]
    apply integral_congr_ae
    apply ae_of_all
    intro q
    unfold rwHighTubeSum
    ring
  rw [hEq] at hFine
  linarith only [hFine,hLow]

end
end R532
