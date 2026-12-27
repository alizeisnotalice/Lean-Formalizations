module

public import Directional.RatioShapes
public import Directional.LinePointMajorants
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Directional.ActualSchwartzDensityReceiver
public import Directional.ActualSelectionSeparation
public import Directional.ActualTheoremA
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! ## Directional.HighLinePhysical -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 3200000
variable {n:ℕ}

lemma highLine_freq_integrable (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i){g:DSpace n→ℂ}(hg:Integrable g):
    Integrable (fun ξ=>highLineSymbol r u hu ξ*g ξ):=by
  apply hg.bdd_mul_uniform
  · exact (((actualSchwartzFourier lineMajorant).continuous.comp (by fun_prop:Continuous (fun ξ:DSpace n=>r.val*⟪u,ξ⟫))).measurable.sub
      (lowLineSymbol_smooth.continuous.measurable.comp (diagonalShift_measurable _))).aestronglyMeasurable
  · exact ⟨2*(∫s:ℝ,‖lineMajorant s‖),fun ξ=>(norm_sub_le _ _).trans
      ((add_le_add (smoothLineSymbol_bound r u ξ) (lowLineSymbol_bound r u hu ξ)).trans_eq (by ring))⟩

/-- Literal high-frequency inclusion-exclusion identity on the
physical functions, applying kernels directly to inverse transforms. -/
theorem highLine_physical_inclusion (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)
    (l:CoordinatePair (n+1)→ℤ)
    (hl:∀s,(2:ℝ)^(l s)<u s.val.2/u s.val.1 ∧ u s.val.2/u s.val.1≤(2:ℝ)^(l s+1))
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f))(x:DSpace n):
    highLine r u hu f x=∑Γ∈allNonemptyPairs n,inclusionSign Γ*highLine r u hu (ratioAct Γ (fun s=>l s) f) x:=by
  have hmF:Measurable (𝓕 f):=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hfi).measurable
  nth_rw 1 [←hf.fourierInv_fourier_eq hfi hF]
  rw [highLine_inverse r u hu hmF hF]
  have hE:∀Γ:Finset (CoordinatePair (n+1)),highLine r u hu (ratioAct Γ (fun s=>l s) f) x=
      𝓕⁻ (fun ξ=>highLineSymbol r u hu ξ*(ratioProduct (Nat.succ_pos n) Γ (fun s=>l s) ξ*𝓕 f ξ)) x:=by
    intro Γ
    exact highLine_inverse r u hu ((ratioProduct_measurable _ _ _).mul hmF)
      (ratioAct_freq_integrable Γ _ hfi hF) x
  simp_rw [hE,Real.fourierInv_eq',smul_eq_mul,←integral_const_mul]
  rw [←integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with ξ
    nth_rw 1 [highLineSymbol_inclusion r u hu ξ l hl]
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun Γ _=>by ring)
  · intro Γ hΓ
    apply Integrable.const_mul
    have hi:=highLine_freq_integrable r u hu (ratioAct_freq_integrable Γ (fun s=>l s) hfi hF)
    exact hi.bdd_mul_uniform (by fun_prop:Continuous (fun ξ:DSpace n=>cexp (↑(2*π*⟪ξ,x⟫)*I))).aestronglyMeasurable
      ⟨1,fun ξ=>by rw [Complex.norm_exp];simp⟩

def directionalPointC (n:ℕ):ℝ≥0∞:=1+smoothLinePointC+lowLinePointC n
lemma directionalPointC_finite (n:ℕ):directionalPointC n≠⊤:=
  ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨by norm_num,smoothLinePointC_finite⟩,lowLinePointC_finite n⟩
lemma highLine_point_upper (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i){f:DSpace n→ℂ}(hf:Measurable f)(x:DSpace n):
    ENNReal.ofReal ‖highLine r u hu f x‖≤ directionalPointC n*augmentedLine {u} (fun y=>ENNReal.ofReal ‖f y‖) x:=by
  unfold highLine
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  refine (add_le_add (smoothLine_point_upper r u hf x) (lowLine_point_upper r u hu hf x)).trans ?_
  unfold augmentedLine
  rw [mul_add]
  exact add_le_add (mul_le_mul_left (by unfold directionalPointC;exact (le_add_left le_rfl).trans le_self_add) _)
    (mul_le_mul_left (by unfold directionalPointC;exact le_add_left le_rfl) _)

end
end Directional

end

/-! ## Directional.DyadicCells -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
variable {n:ℕ}
def dyadicLabel (x:ℝ):ℤ:=⌈Real.log x/Real.log 2⌉-1
lemma dyadicLabel_bounds {x:ℝ}(hx:0<x):(2:ℝ)^(dyadicLabel x)<x∧x≤(2:ℝ)^(dyadicLabel x+1):=by
  have h2:0<Real.log 2:=Real.log_pos (by norm_num)
  have h1:((dyadicLabel x:ℤ):ℝ)<Real.log x/Real.log 2:=by
    unfold dyadicLabel
    push_cast
    linarith [Int.ceil_lt_add_one (Real.log x/Real.log 2)]
  have h3:Real.log x/Real.log 2 ≤ ((dyadicLabel x+1:ℤ):ℝ):=by
    unfold dyadicLabel
    norm_num
    exact Int.le_ceil _
  constructor
  · apply (Real.log_lt_log_iff (by positivity) hx).1
    rw [Real.log_zpow]
    exact (lt_div_iff₀ h2).1 h1
  · apply (Real.log_le_log_iff hx (by positivity)).1
    rw [Real.log_zpow]
    exact (div_le_iff₀ h2).1 h3

def vectorLabel (u:DSpace n)(s:CoordinatePair (n+1)):ℤ:=dyadicLabel (u s.val.2/u s.val.1)
def cellLabels (S:Finset (DSpace n))(Γ:Finset (CoordinatePair (n+1))):Finset (Γ→ℤ):=
  S.image (fun u s=>vectorLabel u s.val)
def directionCell (S:Finset (DSpace n))(Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ):Set (DSpace n):=
  {u∈(↑S:Set (DSpace n))|∀s:Γ,vectorLabel u s.val=l s}
lemma directionCell_subset (S:Finset (DSpace n))(Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ):
    directionCell S Γ l⊆(↑S:Set (DSpace n)):=fun u h=>h.1
lemma directionCell_slice (S:Finset (DSpace n))(hS:∀u∈S,∀i,0<u i)
    (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ)(s:Γ):
    directionCell S Γ l⊆ratioSlice (coordForm s.val.val.1) (coordForm s.val.val.2) (l s) S:=by
  intro u hu
  have hv:=hS u hu.1
  have h:=dyadicLabel_bounds (div_pos (hv s.val.val.2) (hv s.val.val.1))
  rw [←show vectorLabel u s.val=dyadicLabel (u s.val.val.2/u s.val.val.1) from rfl, hu.2 s] at h
  refine ⟨hu.1,?_⟩
  change u s.val.val.1≠0∧(2:ℝ)^(l s)< |u s.val.val.2/u s.val.val.1|∧|u s.val.val.2/u s.val.val.1| ≤ (2:ℝ)^(l s+1)
  rw [abs_of_pos (div_pos (hv _) (hv _))]
  exact ⟨(hv _).ne',h⟩
lemma directionCell_energy (S:Finset (DSpace n))(hS:∀u∈S,∀i,0<u i)
    (Γ:Finset (CoordinatePair (n+1)))(hΓ:Γ.Nonempty)(l:Γ→ℤ){p:ℝ}(hp:1<p){B:ℝ≥0∞}
    (hB:∀s:CoordinatePair (n+1),∀l:ℤ,AllLineEnergy (ratioSlice (coordForm s.val.1) (coordForm s.val.2) l S) p B):
    AllLineEnergy (directionCell S Γ l) p B:=by
  obtain ⟨s,hs⟩:=hΓ
  let t:Γ:=⟨s,hs⟩
  intro f hf
  exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (lineMax_mono (directionCell_slice S hS Γ l t) f x)
    (by linarith:0≤ p))).trans (hB s (l t) f hf)
end
end Directional

end

/-! ## Directional.LocalizationPointwise -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2700000
variable {n:ℕ}

def ratioData (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ)(f:DSpace n→ℂ)(x:DSpace n):ℝ≥0∞:=
  ENNReal.ofReal ‖ratioAct Γ l f x‖
def cellReceiver (S:Finset (DSpace n))(Γ:Finset (CoordinatePair (n+1)))(f:DSpace n→ℂ)(x:DSpace n):ℝ≥0∞:=
  seqSup (I:=cellLabels S Γ) (fun l=>augmentedLine (directionCell S Γ l.val)) (fun l=>ratioData Γ l.val f) x

lemma cellReceiver_measurable (S:Finset (DSpace n))(Γ:Finset (CoordinatePair (n+1)))
    {f:DSpace n→ℂ}(hfi:Integrable f)(hF:Integrable (𝓕 f)):
    Measurable (cellReceiver S Γ f):=Measurable.iSup fun l=>
  augmentedLine_measurable _ (S.finite_toSet.countable.mono (directionCell_subset S Γ l.val))
    ((ratioAct_continuous Γ l.val hfi hF).measurable.norm.ennreal_ofReal)

lemma highLine_cell_bound (S:Finset (DSpace n))(Γ:Finset (CoordinatePair (n+1)))
    {u:DSpace n}(huS:u∈S)(hu:∀i,0<u i)(r:PosRadius)
    {f:DSpace n→ℂ}(hfi:Integrable f)(hF:Integrable (𝓕 f))(x:DSpace n):
    ENNReal.ofReal ‖highLine r u hu (ratioAct Γ (fun s=>vectorLabel u s.val) f) x‖≤
      directionalPointC n*cellReceiver S Γ f x:=by
  let l:cellLabels S Γ:=⟨fun s=>vectorLabel u s.val,Finset.mem_image.mpr ⟨u,huS,rfl⟩⟩
  have hCell:u∈directionCell S Γ l.val:=⟨huS,fun s=>rfl⟩
  have h:=highLine_point_upper r u hu (ratioAct_continuous Γ l.val hfi hF).measurable x
  exact h.trans (mul_le_mul_right ((augmentedLine_monoAxes (singleton_subset_iff.mpr hCell) (ratioData Γ l.val f) x).trans
    (le_iSup (fun l:cellLabels S Γ=>augmentedLine (directionCell S Γ l.val) (ratioData Γ l.val f) x) l)) _)

lemma actual_localization_pointwise (S:Finset (DSpace n))(hS:∀u∈S,∀i,0<u i)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f))
    (hpos:∀x,f x=((‖f x‖:ℝ):ℂ)){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:DSpace n):
    lineMax (↑S:Set (DSpace n)) (fun y=>ENNReal.ofReal ‖f y‖) x≤
      directionalPointC n*(coordinateStrong (n+1) (fun y=>ENNReal.ofReal ‖f y‖) x+
        ∑Γ∈allNonemptyPairs n,cellReceiver S Γ f x):=by
  unfold lineMax
  apply iSup_le
  intro u
  apply iSup_le
  intro r
  let hu:=hS u.val u.property
  let l:=vectorLabel u.val
  have hl:∀s:CoordinatePair (n+1),(2:ℝ)^(l s)<u.val s.val.2/u.val s.val.1 ∧
      u.val s.val.2/u.val s.val.1≤(2:ℝ)^(l s+1):=fun s=>dyadicLabel_bounds (div_pos (hu _) (hu _))
  refine (smoothLine_point_lower r u.val hf.measurable hpos hM x).trans ?_
  have he:smoothLine r u.val f x=
      lowLine r u.val hu f x+∑Γ∈allNonemptyPairs n,
        inclusionSign Γ*highLine r u.val hu (ratioAct Γ (fun s=>l s.val) f) x:=by
    rw [←highLine_physical_inclusion r u.val hu l hl hf hfi hF x]
    unfold highLine
    ring
  rw [he]
  refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  refine (add_le_add (lowLine_point_upper r u.val hu hf.measurable x) (ENNReal.ofReal_le_ofReal (norm_sum_le _ _))).trans ?_
  simp_rw [norm_mul,inclusionSign_norm,one_mul,ENNReal.ofReal_sum_of_nonneg (fun Γ _=>norm_nonneg _),mul_add,Finset.mul_sum]
  apply add_le_add
  · exact mul_le_mul_left (by unfold directionalPointC;exact le_add_left le_rfl) _
  · exact Finset.sum_le_sum (fun Γ _=>highLine_cell_bound S Γ u.property hu r hfi hF x)

lemma cellReceiver_energy (S:Finset (DSpace n))(hS:∀u∈S,∀i,0<u i)
    (Γ:Finset (CoordinatePair (n+1)))(hΓ:Γ.Nonempty)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤ M)
    {p:ℝ}(hp:1<p){A B:ℝ≥0∞}(hA:AllLineEnergy (↑S:Set (DSpace n)) p A)
    (hB:∀s:CoordinatePair (n+1),∀l:ℤ,AllLineEnergy (ratioSlice (coordForm s.val.1) (coordForm s.val.2) l S) p B):
    (∫⁻x,cellReceiver S Γ f x^p)≤
      directionalSequenceFactor (n+1) p A B*actualRatioC Γ p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have h:=actual_directional_sequence_bound (I:=cellLabels S Γ) (↑S:Set (DSpace n)) S.finite_toSet.countable
    (fun l=>directionCell S Γ l.val) (fun l=>directionCell_subset S Γ l.val) hp hA
    (fun l=>directionCell_energy S hS Γ hΓ l.val hp hB) (fun l=>ratioData Γ l.val f)
    (fun l=>(ratioAct_continuous Γ l.val hfi hF).measurable.norm.ennreal_ofReal)
    (fun l x=>ENNReal.ofReal_ne_top)
  change (∫⁻x,cellReceiver S Γ f x^p)≤_ at h
  have he:∀x:DSpace n,(seqSquare (fun l:cellLabels S Γ=>ratioData Γ l.val f) x)^p=
      (∑l:cellLabels S Γ,ENNReal.ofReal (‖ratioAct Γ l.val f x‖^2))^(p/2):=by
    intro x
    unfold seqSquare ratioData
    rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [he] at h
  exact h.trans ((mul_le_mul_right (actual_ratio_square Γ (cellLabels S Γ) hf hfi hF hM hp) _).trans_eq (by ring))
end
end Directional

end

/-! ## Directional.LocalizationEnergy -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 3300000
variable {n:ℕ}

def localizationTheta (p:ℝ):ℝ:=min 1 (p/2)
lemma localizationTheta_pos {p:ℝ}(hp:1<p):0<localizationTheta p:=lt_min (by norm_num) (by linarith)
lemma localizationTheta_le_one (p:ℝ):localizationTheta p≤1:=min_le_left _ _
def augmentationFactor (d:ℕ)(p:ℝ):ℝ≥0∞:=(2:ℝ≥0∞)^p*(1+coordinateEnergyC d p)
lemma augmentedEnergy_bound (d:ℕ)(p:ℝ){B:ℝ≥0∞}(hB:1≤ B):
    augmentedEnergyC d p B≤ augmentationFactor d p*B:=by
  unfold augmentedEnergyC augmentationFactor
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_right (add_le_add_right (le_mul_of_one_le_right' hB) B) _
lemma sequenceFactor_bound (d:ℕ){p:ℝ}(hp:1<p){A B:ℝ≥0∞}(hA:1≤ A)(hB:1≤ B):
    directionalSequenceFactor d p A B≤ augmentationFactor d p*B^(localizationTheta p)*A^(1-localizationTheta p):=by
  unfold directionalSequenceFactor localizationTheta
  split_ifs with h
  · rw [min_eq_left (by linarith: (1:ℝ)≤ p/2),sub_self,ENNReal.rpow_zero,ENNReal.rpow_one,mul_one]
    exact augmentedEnergy_bound d p hB
  · have hP:0≤ p/2:=by linarith
    have hQ:0≤1-p/2:=by linarith
    rw [min_eq_right (by linarith: p/2≤(1:ℝ))]
    refine (mul_le_mul' (ENNReal.rpow_le_rpow (augmentedEnergy_bound d p hB) hP)
      (ENNReal.rpow_le_rpow (augmentedEnergy_bound d p hA) hQ)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hP,ENNReal.mul_rpow_of_nonneg _ _ hQ,
      show augmentationFactor d p^(p/2)*B^(p/2)*(augmentationFactor d p^(1-p/2)*A^(1-p/2))=
        (augmentationFactor d p^(p/2)*augmentationFactor d p^(1-p/2))*B^(p/2)*A^(1-p/2) by ring,
      ←ENNReal.rpow_add_of_nonneg _ _ hP hQ,show p/2+(1-p/2)=1 by ring,ENNReal.rpow_one]
lemma localizationFactor_ge_one {p:ℝ}(hp:1<p){A B:ℝ≥0∞}(hA:1≤ A)(hB:1≤ B):
    1≤ B^(localizationTheta p)*A^(1-localizationTheta p):=by
  have a:0≤ localizationTheta p:=(localizationTheta_pos hp).le
  have b:0≤1-localizationTheta p:=sub_nonneg.mpr (localizationTheta_le_one p)
  have H:=mul_le_mul' (ENNReal.rpow_le_rpow hB a) (ENNReal.rpow_le_rpow hA b)
  simpa using H

lemma finite_ennreal_sum_rpow {I:Type*}(S:Finset I)(f:I→ℝ≥0∞){p:ℝ}(hp:0<p):
    (∑i∈S,f i)^p≤(S.card:ℝ≥0∞)^p*∑i∈S,f i^p:=by
  let B:=⨆i:S,f i
  have he:∀i∈S,f i≤ B:=fun i hi=>le_iSup (fun i:S=>f i) ⟨i,hi⟩
  have hSum:∑i∈S,f i≤(S.card:ℝ≥0∞)*B:=(Finset.sum_le_sum fun i hi=>he i hi).trans_eq (by simp [nsmul_eq_mul])
  have hB:B^p≤∑i∈S,f i^p:=by
    unfold B
    rw [ennreal_rpow_isup _ hp]
    exact iSup_le (fun i=>Finset.single_le_sum (f:=fun i=>f i^p) (fun _ _=>bot_le) i.property)
  exact (ENNReal.rpow_le_rpow hSum hp.le).trans ((ENNReal.mul_rpow_of_nonneg _ _ hp.le).le.trans
    (mul_le_mul_right hB _))

def localizationEnergyC (n:ℕ)(p:ℝ):ℝ≥0∞:=
  1+(directionalPointC n)^p*(2:ℝ≥0∞)^p*(coordinateEnergyC (n+1) p+
    ((allNonemptyPairs n).card:ℝ≥0∞)^p*augmentationFactor (n+1) p*
      ∑Γ∈allNonemptyPairs n,actualRatioC Γ p)
lemma localizationEnergyC_ge_one (n:ℕ)(p:ℝ):1≤ localizationEnergyC n p:=le_self_add
lemma augmentationFactor_finite (d:ℕ){p:ℝ}(hp:1<p):augmentationFactor d p≠⊤:=by
  unfold augmentationFactor coordinateEnergyC
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
    (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩)
lemma localizationEnergyC_finite (n:ℕ){p:ℝ}(hp:1<p):localizationEnergyC n p≠⊤:=by
  unfold localizationEnergyC
  apply ENNReal.add_ne_top.mpr
  refine ⟨by norm_num,ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (directionalPointC_finite n))
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))) ?_⟩
  apply ENNReal.add_ne_top.mpr
  refine ⟨ENNReal.pow_ne_top ENNReal.ofReal_ne_top,ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)) (augmentationFactor_finite _ hp))
    (ENNReal.sum_ne_top.mpr (fun Γ _=>actualRatioC_finite Γ hp))⟩

lemma localization_energy_complex (S:Finset (DSpace n))(hS:∀u∈S,∀i,0<u i)
    {p:ℝ}(hp:1<p){A B:ℝ≥0∞}(hA:AllLineEnergy (↑S:Set (DSpace n)) p A)
    (hB:∀s:CoordinatePair (n+1),∀l:ℤ,AllLineEnergy (ratioSlice (coordForm s.val.1) (coordForm s.val.2) l S) p B)
    (hA1:1≤ A)(hB1:1≤ B)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f))(hpos:∀x,f x=((‖f x‖:ℝ):ℂ))
    {M:ℝ}(hM:∀x,‖f x‖≤ M):
    (∫⁻x,lineMax (↑S:Set (DSpace n)) (fun y=>ENNReal.ofReal ‖f y‖) x^p)≤
      localizationEnergyC n p*B^(localizationTheta p)*A^(1-localizationTheta p)*
        (∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let F:=fun x:DSpace n=>ENNReal.ofReal ‖f x‖
  let C:=coordinateStrong (n+1) F
  let R:=fun Γ:Finset (CoordinatePair (n+1))=>cellReceiver S Γ f
  let J:=allNonemptyPairs n
  let W:=fun x=>∑Γ∈J,R Γ x
  let E:=∫⁻x:DSpace n,ENNReal.ofReal (‖f x‖^p)
  let Q:=B^(localizationTheta p)*A^(1-localizationTheta p)
  have hp0:0<p:=by linarith
  have hQ:1≤ Q:=localizationFactor_ge_one hp hA1 hB1
  have hmC:Measurable C:=coordinateStrong_measurable _ hf.measurable.norm.ennreal_ofReal
  have hmR:∀Γ,Measurable (R Γ):=fun Γ=>cellReceiver_measurable S Γ hfi hF
  have hmW:Measurable W:=Finset.measurable_sum _ (fun Γ _=>hmR Γ)
  have hC: (∫⁻x,C x^p)≤ coordinateEnergyC (n+1) p*E:=by
    have H:=coordinateStrong_energy (n+1) hp F hf.measurable.norm.ennreal_ofReal
    simp_rw [F,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le] at H
    exact H
  have hR:∀Γ∈J,(∫⁻x,R Γ x^p)≤ augmentationFactor (n+1) p*Q*actualRatioC Γ p*E:=by
    intro Γ hΓ
    have hNE:Γ.Nonempty:=Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hΓ).1
    refine (cellReceiver_energy S hS Γ hNE hf hfi hF hM hp hA hB).trans ?_
    exact mul_le_mul_left (mul_le_mul_left ((sequenceFactor_bound (n+1) hp hA1 hB1).trans_eq (by unfold Q;ring)) _) _
  have hW: (∫⁻x,W x^p)≤(J.card:ℝ≥0∞)^p*(augmentationFactor (n+1) p*Q*(∑Γ∈J,actualRatioC Γ p)*E):=by
    refine (lintegral_mono (fun x=>finite_ennreal_sum_rpow J (fun Γ=>R Γ x) hp0)).trans ?_
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun Γ _=>(hmR Γ).pow_const _),
      lintegral_finsetSum _ (fun Γ _=>(hmR Γ).pow_const _)]
    refine mul_le_mul_right ((Finset.sum_le_sum hR).trans_eq ?_) _
    simp_rw [←Finset.sum_mul,←Finset.mul_sum]
  have hP:∀x:DSpace n,lineMax (↑S:Set (DSpace n)) F x^p≤
      (directionalPointC n)^p*(2:ℝ≥0∞)^p*(C x^p+W x^p):=by
    intro x
    refine (ENNReal.rpow_le_rpow (actual_localization_pointwise S hS hf hfi hF hpos hM x) hp0.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,mul_assoc]
    exact mul_le_mul_right (ennreal_add_rpow_upper (C x) (W x) hp0.le) _
  refine (lintegral_mono hP).trans ?_
  rw [lintegral_const_mul _ (f:=fun x=>C x^p+W x^p) ((hmC.pow_const _).add (hmW.pow_const _)),lintegral_add_left (hmC.pow_const _)]
  refine (mul_le_mul_right (add_le_add hC hW) _).trans ?_
  rw [mul_assoc (localizationEnergyC n p) (B^(localizationTheta p)) (A^(1-localizationTheta p))]
  change _ ≤ localizationEnergyC n p*Q*E
  refine le_trans (b:= (directionalPointC n)^p*(2:ℝ≥0∞)^p*(coordinateEnergyC (n+1) p*Q*E+
      (J.card:ℝ≥0∞)^p*(augmentationFactor (n+1) p*Q*(∑Γ∈J,actualRatioC Γ p)*E))) ?_ ?_
  · exact mul_le_mul_right (add_le_add_left (mul_le_mul_left ((le_mul_of_one_le_right' hQ):coordinateEnergyC (n+1) p≤ coordinateEnergyC (n+1) p*Q) E) _) _
  · let K:ℝ≥0∞:=(directionalPointC n)^p*(2:ℝ≥0∞)^p*(coordinateEnergyC (n+1) p+
      (J.card:ℝ≥0∞)^p*augmentationFactor (n+1) p*(∑Γ∈J,actualRatioC Γ p))
    change _≤(1+K)*Q*E
    calc
      _=K*Q*E:=by unfold K;ring
      _≤_:=mul_le_mul_left (mul_le_mul_left (le_add_left le_rfl) _) _

def complexSchwartz (f:SchwartzMap (DSpace n) ℝ):SchwartzMap (DSpace n) ℂ where
  toFun:=fun x=>(f x:ℂ)
  smooth':=Complex.ofRealCLM.contDiff.comp f.smooth'
  decay':=by
    intro k m
    obtain ⟨C,hC,h⟩:=f.decay k m
    refine ⟨C,fun x=>?_⟩
    change ‖x‖^k*‖iteratedFDeriv ℝ m (Complex.ofRealLI ∘ f) x‖≤ C
    have hE:‖iteratedFDeriv ℝ m (Complex.ofRealLI ∘ (f:DSpace n→ℝ)) x‖=‖iteratedFDeriv ℝ m (f:DSpace n→ℝ) x‖:=
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f:= (f:DSpace n→ℝ)) (x:=x) f.smooth'.contDiffAt (by exact_mod_cast le_top)
    rw [hE]
    exact h x

/-- The actual nonnegative Schwartz single-step localization estimate.
Only the crude full-family scalar energy and exact slice energies are
inputs; all-frequency ratio and geometric majorization have been proved. -/
theorem actual_localization_single_step (S:Finset (DSpace n))(hS:∀u∈S,∀i,0<u i)
    {p:ℝ}(hp:1<p){A B:ℝ≥0∞}(hA:AllLineEnergy (↑S:Set (DSpace n)) p A)
    (hB:∀s:CoordinatePair (n+1),∀l:ℤ,AllLineEnergy (ratioSlice (coordForm s.val.1) (coordForm s.val.2) l S) p B)
    (hA1:1≤ A)(hB1:1≤ B)(f:SchwartzMap (DSpace n) ℝ)(hf:∀x,0≤ f x):
    (∫⁻x,lineMax (↑S:Set (DSpace n)) (fun y=>ENNReal.ofReal (f y)) x^p)≤
      localizationEnergyC n p*B^(min 1 (p/2))*A^(1-min 1 (p/2))*(∫⁻x,(ENNReal.ofReal (f x))^p):=by
  let g:=complexSchwartz f
  obtain ⟨M,hM,hMd⟩:=g.decay 0 0
  have hG:∀x,‖g x‖≤ M:=fun x=>by simpa using hMd x
  have hPos:∀x,g x=((‖g x‖:ℝ):ℂ):=by
    intro x
    change (f x:ℂ)=(‖(f x:ℂ)‖:ℂ)
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf x)]
  have h:=localization_energy_complex S hS hp hA hB hA1 hB1 g.continuous g.integrable (schwartz_fourier_integrable g) hPos hG
  have he:∀x,‖g x‖=f x:=fun x=>by change ‖(f x:ℂ)‖=f x;simp [Real.norm_eq_abs,abs_of_nonneg (hf x)]
  simp_rw [he,←ENNReal.ofReal_rpow_of_nonneg (hf _) (by linarith:0≤ p),localizationTheta] at h
  exact h
end
end Directional

end

/-! ## Directional.ActualEnergyBootstrap -/

@[expose] public section
namespace Directional
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ}

/-- Pass a real nonnegative Schwartz energy coefficient to a genuine
all-input energy estimate, not a restricted smooth-input norm. -/
theorem allLineEnergy_of_schwartz_energy (S:Set (EVec d))(hS:S.Countable)
    {p D:ℝ}(hp:1<p)(hD:1≤ D)
    (h:∀ f:SchwartzMap (EVec d) ℝ,(∀ x,0≤ f x)→
      (∫⁻ x,lineMax S (fun y=>ENNReal.ofReal (f y)) x^p)≤
        ENNReal.ofReal D*(∫⁻ x,ENNReal.ofReal (f x)^p)):
    AllLineEnergy S p (ENNReal.ofReal D):=by
  let C:=D^(1/p)
  have hC:1≤ C:=Real.one_le_rpow hD (by positivity)
  have he:C^p=D:=by
    dsimp [C]
    rw [←Real.rpow_mul (by linarith:0≤ D),one_div,inv_mul_cancel₀ (by linarith:p≠0),Real.rpow_one]
  have H:StrongEnergy (lineMax S) volume p C:=
    actual_strong_line_of_nonnegative_schwartz S hS hp (fun f hf=>by rw [he];exact h f hf)
  have H0:=allLineEnergy_of_strong S hp hC H
  rwa [he] at H0

/-- The set of valid real energy constants above a positive floor
is closed. Infinite input energy is treated separately. -/
def validEnergy (S:Set (EVec d))(p B:ℝ):Set ℝ:=
  {A | B≤ A ∧ AllLineEnergy S p (ENNReal.ofReal A)}

lemma validEnergy_closed (S:Set (EVec d))(p B:ℝ)(hB:0<B):
    IsClosed (validEnergy S p B):=by
  let I:Set (EVec d→ℝ≥0∞):={f | Measurable f ∧ (∫⁻ x,f x^p)≠⊤}
  let D:(EVec d→ℝ≥0∞)→Set ℝ:=fun f=>{a | (∫⁻ x,lineMax S f x^p)≤
    ENNReal.ofReal a*(∫⁻ x,f x^p)}
  have he:validEnergy S p B=Set.Ici B ∩ ⋂ f:I,D f.val:=by
    ext A
    simp only [validEnergy,mem_setOf_eq,mem_inter_iff,mem_Ici,mem_iInter,D]
    constructor
    · rintro ⟨HA,H⟩
      exact ⟨HA,fun f=>H _ f.property.1⟩
    · rintro ⟨HA,H⟩
      refine ⟨HA,?_⟩
      intro f hf
      by_cases ht:(∫⁻ x,f x^p)=⊤
      · rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hB.trans_le HA)).ne']
        exact le_top
      · exact H ⟨f,⟨hf,ht⟩⟩
  rw [he]
  refine isClosed_Ici.inter (isClosed_iInter ?_)
  intro f
  exact isClosed_le continuous_const ((ENNReal.continuous_mul_const f.property.2).comp ENNReal.continuous_ofReal)

lemma validEnergy_nonempty (S:Finset (EVec d)){p B:ℝ}(hp:1<p)(hB:0<B):
    (validEnergy (↑S:Set (EVec d)) p B).Nonempty:=by
  let A:ℝ:=B+(S.card:ℝ)*(realStrongC p)^p
  have hA:B≤ A:=le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (realStrongC_nonneg p hp) _))
  have hE:=actual_finite_line_energy S hp
  refine ⟨A,hA,?_⟩
  intro f hf
  refine (hE f hf).trans (mul_le_mul_left ?_ _)
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by dsimp [A];linarith)

/-- Bootstrap at the least actual finite energy coefficient. No
unjustified iteration or endpoint passage is used. -/
theorem actual_energy_bootstrap (S:Finset (EVec d)){p B L θ:ℝ}
    (hp:1<p)(hB:1≤ B)(hL:1≤ L)(hθ:0<θ)(hθ1:θ≤1)
    (hStep:∀ A:ℝ,B≤ A→AllLineEnergy (↑S:Set (EVec d)) p (ENNReal.ofReal A)→
      ∀ f:SchwartzMap (EVec d) ℝ,(∀ x,0≤ f x)→
      (∫⁻ x,lineMax (↑S:Set (EVec d)) (fun y=>ENNReal.ofReal (f y)) x^p)≤
        ENNReal.ofReal (L*B^θ*A^(1-θ))*(∫⁻ x,ENNReal.ofReal (f x)^p)):
    AllLineEnergy (↑S:Set (EVec d)) p (ENNReal.ofReal (L^(1/θ)*B)):=by
  let V:=validEnergy (↑S:Set (EVec d)) p B
  let A:=sInf V
  have hV:V.Nonempty:=validEnergy_nonempty S hp (by linarith)
  have hBound:BddBelow V:=⟨B,fun _ H=>H.1⟩
  have hIn:A∈V:=(validEnergy_closed _ p B (by linarith)).csInf_mem hV hBound
  have hBA:B≤ A:=hIn.1
  have hA0:0<A:=by linarith
  have hB0:0<B:=by linarith
  have hL0:0<L:=by linarith
  let C:=L*B^θ*A^(1-θ)
  have hBC:B≤ C:=by
    calc
      B=B^θ*B^(1-θ):=by rw [←Real.rpow_add hB0];simp
      _≤ B^θ*A^(1-θ):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB0.le hBA (by linarith)) (by positivity)
      _≤ L*(B^θ*A^(1-θ)):=(le_mul_iff_one_le_left (by positivity)).mpr hL
      _=C:=by dsimp [C];ring
  have hCin:C∈V:=⟨hBC,allLineEnergy_of_schwartz_energy _ S.finite_toSet.countable hp
      (hB.trans hBC) (hStep A hBA hIn.2)⟩
  have hAC:A≤ C:=csInf_le hBound hCin
  have hpA:A^(1-θ)>0:=Real.rpow_pos_of_pos hA0 _
  have hθA:A^θ≤ L*B^θ:=by
    apply le_of_mul_le_mul_right ?_ hpA
    rw [←Real.rpow_add hA0,show θ+(1-θ)=1 by ring,Real.rpow_one]
    exact hAC
  have hFinal:A≤ L^(1/θ)*B:=by
    have H:=Real.rpow_le_rpow (Real.rpow_nonneg hA0.le _) hθA (by positivity:0≤1/θ)
    rw [Real.mul_rpow hL0.le (by positivity),←Real.rpow_mul hA0.le,
      ←Real.rpow_mul hB0.le,show θ*(1/θ)=1 by field_simp,Real.rpow_one,Real.rpow_one] at H
    exact H
  intro f hf
  exact (hIn.2 f hf).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hFinal) _)

theorem actual_energy_bootstrap_strong (S:Finset (EVec d)){p C L θ:ℝ}
    (hp:1<p)(hC:1≤ C)(hL:1≤ L)(hθ:0<θ)(hθ1:θ≤1)
    (hStep:∀ A:ℝ,C^p≤ A→AllLineEnergy (↑S:Set (EVec d)) p (ENNReal.ofReal A)→
      ∀ f:SchwartzMap (EVec d) ℝ,(∀ x,0≤ f x)→
      (∫⁻ x,lineMax (↑S:Set (EVec d)) (fun y=>ENNReal.ofReal (f y)) x^p)≤
        ENNReal.ofReal (L*(C^p)^θ*A^(1-θ))*(∫⁻ x,ENNReal.ofReal (f x)^p)):
    StrongEnergy (lineMax (↑S:Set (EVec d))) volume p ((L^(1/θ))^(1/p)*C):=by
  have h:=actual_energy_bootstrap S hp (Real.one_le_rpow hC (by linarith)) hL hθ hθ1 hStep
  intro f hf hE
  have hfm:Measurable (hf.mk f):=hf.measurable_mk
  have ha:lineMax (↑S:Set (EVec d)) f=ᵐ[volume]lineMax (↑S:Set (EVec d)) (hf.mk f):=
    actual_countable_axis_ae_invariant volume S.finite_toSet.countable hf.ae_eq_mk
  refine ⟨(actual_lineMax_countable_measurable _ S.finite_toSet.countable hfm).aemeasurable.congr ha.symm,?_⟩
  have h1:(∫⁻ x,lineMax (↑S:Set (EVec d)) f x^p)=(∫⁻ x,lineMax (↑S:Set (EVec d)) (hf.mk f) x^p):=
    lintegral_congr_ae (ha.fun_comp (fun t:ℝ≥0∞=>t^p))
  have h2:(∫⁻ x,f x^p)=(∫⁻ x,(hf.mk f x)^p):=lintegral_congr_ae (hf.ae_eq_mk.fun_comp (fun t:ℝ≥0∞=>t^p))
  rw [h1,h2]
  have he:((L^(1/θ))^(1/p)*C)^p=L^(1/θ)*C^p:=by
    rw [Real.mul_rpow (by positivity) (by linarith:0≤ C),
      ←Real.rpow_mul (by positivity),show (1/p)*p=1 by field_simp,Real.rpow_one]
  rw [he]
  exact h _ hfm
end
end Directional

end

/-! ## Directional.ActualDyadicLocalization -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
variable {n:ℕ}

def actualPRPositiveC (n:ℕ)(p:ℝ):ℝ:=
  (((localizationEnergyC n p).toReal)^(1/localizationTheta p))^(1/p)
lemma actualPRPositiveC_ge_one (n:ℕ){p:ℝ}(hp:1<p):1≤ actualPRPositiveC n p:=by
  unfold actualPRPositiveC
  have hL:1≤(localizationEnergyC n p).toReal:=by
    simpa using ENNReal.toReal_mono (localizationEnergyC_finite n hp) (localizationEnergyC_ge_one n p)
  exact Real.one_le_rpow (Real.one_le_rpow hL (div_nonneg zero_le_one (localizationTheta_pos hp).le))
    (div_nonneg zero_le_one (by linarith))

/-- Source §6 actual finite dyadic localization in an open orthant.
No Fourier-multiplier theorem, interpolation statement or finite-to-
infinite assumption is a premise. -/
theorem actual_positive_dyadic_localization (n:ℕ){p:ℝ}(hp:1<p):
    FinitePositiveLocalization (n+1) p (actualPRPositiveC n p):=by
  intro S hS hpos C hC hslice
  classical
  let W:=hS.toFinset
  have hW:(↑W:Set (DSpace n))=S:=hS.coe_toFinset
  rw [←hW]
  let L:ℝ:=(localizationEnergyC n p).toReal
  have hL:1≤ L:=by
    simpa [L] using ENNReal.toReal_mono (localizationEnergyC_finite n hp) (localizationEnergyC_ge_one n p)
  refine actual_energy_bootstrap_strong W hp hC hL (localizationTheta_pos hp) (localizationTheta_le_one p) ?_
  intro A hA hEn f hf
  have hB:∀s:CoordinatePair (n+1),∀l:ℤ,AllLineEnergy (ratioSlice (coordForm s.val.1) (coordForm s.val.2) l W) p
      (ENNReal.ofReal (C^p)):=by
    intro s l
    rw [hW]
    exact allLineEnergy_of_strong _ hp hC (hslice s.val.1 s.val.2 s.property l)
  have hC1:1≤ C^p:=Real.one_le_rpow hC (by linarith)
  have hA1:1≤ A:=hC1.trans hA
  have hWpos:∀u∈W,∀i,0<u i:=by intro u hu;exact hpos u (by rw [←hW];exact hu)
  have H:=actual_localization_single_step W hWpos hp hEn hB
    (by simpa using ENNReal.ofReal_le_ofReal hA1)
    (by simpa using ENNReal.ofReal_le_ofReal hC1) f hf
  change _≤ localizationEnergyC n p*(ENNReal.ofReal (C^p))^(localizationTheta p)*
    (ENNReal.ofReal A)^(1-localizationTheta p)*(∫⁻x,(ENNReal.ofReal (f x))^p) at H
  have he:ENNReal.ofReal L=localizationEnergyC n p:=ENNReal.ofReal_toReal (localizationEnergyC_finite n hp)
  rw [←he,ENNReal.ofReal_rpow_of_nonneg (by linarith) (localizationTheta_pos hp).le,
    ENNReal.ofReal_rpow_of_nonneg (by linarith) (sub_nonneg.mpr (localizationTheta_le_one p)),
    ←ENNReal.ofReal_mul (by linarith:0≤ L),←ENNReal.ofReal_mul (by positivity:0≤ L*(C^p)^(localizationTheta p))] at H
  exact H

def actualPRC (d:ℕ)(p:ℝ):ℝ:=
  (2:ℝ)^(d+2^d+1:ℕ)*actualPRPositiveC (d-1) p
theorem actual_dyadic_localization {d:ℕ}(hd:0<d){p:ℝ}(hp:1<p):
    FiniteLocalization d p (actualPRC d p):=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd.ne'
  simpa [actualPRC] using finiteLocalization_of_positive hp (actualPRPositiveC_ge_one n hp)
    (actual_positive_dyadic_localization n hp)
lemma actualPRC_ge_one {d:ℕ}(hd:0<d){p:ℝ}(hp:1<p):1≤ actualPRC d p:=by
  unfold actualPRC
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (actualPRPositiveC_ge_one _ hp)

end
end Directional

end

/-! ## Directional.ActualAxisEquivalence -/

@[expose] public section
namespace Directional
open Set MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V]
  [MeasurableSpace V][BorelSpace V][FiniteDimensional ℝ V]

/-- Every axis represented by S is represented by T, independently of
the nonzero speed or orientation of its representative. -/
def AxisCover (S T:Set V):Prop:=∀u∈S,∃ v∈T,∃ a:ℝ,a≠0∧u=a•v
lemma axisCover_tree {S T:Set V}(hST:AxisCover S T)(h:Form V)(η:ℝ){n:ℕ}
    (hTree:HasTree h η n S):HasTree h η n T:=by
  induction n generalizing S T with
  |zero=>
    obtain ⟨u,hu,hun⟩:=hTree
    obtain ⟨v,hv,a,ha,he⟩:=hST u hu
    refine ⟨v,hv,?_⟩
    rw [he,map_smul,smul_eq_mul] at hun
    exact (mul_ne_zero_iff.mp hun).2
  |succ n ih=>
    obtain ⟨l,h0,h1⟩:=hTree
    have hCov:∀ i:ℝ,AxisCover (band h l η i S) (band h l η i T):=by
      intro i u hu
      obtain ⟨v,hv,a,ha,he⟩:=hST u hu.1
      have hn:h v≠0:=by
        have H:=hu.2.1
        rw [he,map_smul,smul_eq_mul] at H
        exact (mul_ne_zero_iff.mp H).2
      have hRatio:l u/h u=l v/h v:=by rw [he,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ ha]
      exact ⟨v,⟨hv,hn,by simpa only [hRatio] using hu.2.2⟩,a,ha,he⟩
    exact ⟨l,ih (hCov 0) h0,ih (hCov 1) h1⟩
lemma axisCover_rank_le {S T:Set V}(hST:AxisCover S T){η:ℝ}{R:ℕ}
    (hR:adaptiveWeight η T≤(R:ℕ∞)):adaptiveWeight η S≤(R:ℕ∞):=
  adaptiveWeight_le_iff.mpr (fun h hh=>(adaptiveWeight_le_iff.mp hR h) (axisCover_tree hST h η hh))
lemma axisCover_line_le {S T:Set V}(hST:AxisCover S T)(f:V→ℝ≥0∞)(x:V):
    lineMax S f x≤ lineMax T f x:=by
  rw [lineMax_as_singletons]
  refine iSup_le (fun u=>?_ )
  obtain ⟨v,hv,a,ha,he⟩:=hST u.val u.property
  rw [he,actual_lineMax_rescale _ _ _ ha]
  exact lineMax_mono (singleton_subset_iff.mpr hv) f x
lemma axisCover_allowed {S T:Set V}(hST:AxisCover S T){v:V}(h:axisAllowed S v):axisAllowed T v:=by
  obtain ⟨u,hu,b,hb,he⟩:=h
  obtain ⟨w,hw,a,ha,he'⟩:=hST u hu
  exact ⟨w,hw,b*a,mul_ne_zero hb ha,by rw [he,he',smul_smul]⟩
lemma axisCover_tube_le (μ:Measure V){S T:Set V}(hST:AxisCover S T)(f:V→ℝ≥0∞)(x:V):
    tubeMax μ S f x≤ tubeMax μ T f x:=by
  unfold tubeMax
  refine iSup_le (fun P=>?_ )
  let Q:{P:ActualTube V // tubeProper P ∧ axisAllowed T P.displacement ∧ x∈P.set 1}:=
    ⟨P.val,P.property.1,axisCover_allowed hST P.property.2.1,P.property.2.2⟩
  exact le_iSup (fun P:{P:ActualTube V // tubeProper P ∧ axisAllowed T P.displacement ∧ x∈P.set 1}=>tubeAverage μ f P.val) Q
lemma axisCover_line_eq {S T:Set V}(hST:AxisCover S T)(hTS:AxisCover T S):
    lineMax S=lineMax T:=by
  funext f x
  exact le_antisymm (axisCover_line_le hST f x) (axisCover_line_le hTS f x)
lemma axisCover_tube_eq (μ:Measure V){S T:Set V}(hST:AxisCover S T)(hTS:AxisCover T S):
    tubeMax μ S=tubeMax μ T:=by
  funext f x
  exact le_antisymm (axisCover_tube_le μ hST f x) (axisCover_tube_le μ hTS f x)

def unitAxes (S:Set V):Set V:=(fun u:V=>‖u‖⁻¹•u) '' S
lemma unitAxes_norm {S:Set V}(hS:∀u∈S,u≠0):∀u∈unitAxes S,‖u‖=1:=by
  rintro u ⟨v,hv,rfl⟩
  have hn:0<‖v‖:=norm_pos_iff.mpr (hS _ hv)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
lemma axisCover_unitAxes {S:Set V}(hS:∀u∈S,u≠0):AxisCover S (unitAxes S)∧AxisCover (unitAxes S) S:=by
  constructor
  · intro u hu
    have hn:0<‖u‖:=norm_pos_iff.mpr (hS _ hu)
    exact ⟨‖u‖⁻¹•u,⟨u,hu,rfl⟩,‖u‖,hn.ne',by rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]⟩
  · rintro u ⟨v,hv,rfl⟩
    exact ⟨v,hv,‖v‖⁻¹,inv_ne_zero (norm_ne_zero_iff.mpr (hS _ hv)),rfl⟩
end
end Directional

end

/-! ## Directional.ActualTheoremD -/

@[expose] public section
namespace Directional
open Set MeasureTheory Finset
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2500000

/-- Source structural proposition, now with actual Borsuk--Ulam. -/
theorem actual_finite_complexity {η:ℝ}(hη:0<η)(R:ℕ):
    ∀ d:ℕ,∃ C:ℕ,∀ S:Set (EVec d),adaptiveWeight η S≤(R:ℕ∞) → Complexity d C S:=
  actual_complexity_of_oddZero hη R (fun d k hk=>Borsuk.actual_oddSphereZero hk)

def dimensionLocalizationC (D:ℕ)(p:ℝ):ℝ:=2+∑ d∈Finset.range (D+1),max 1 (actualPRC d p)
lemma dimensionLocalizationC_ge_two (D:ℕ)(p:ℝ):2≤ dimensionLocalizationC D p:=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _=>zero_le_one.trans (le_max_left ..)))
lemma dimensionLocalizationC_ge (D:ℕ)(p:ℝ){d:ℕ}(hd:d≤ D):actualPRC d p≤ dimensionLocalizationC D p:=by
  have H:max 1 (actualPRC d p)≤∑ j∈Finset.range (D+1),max 1 (actualPRC j p):=
    Finset.single_le_sum (f:=fun j=>max 1 (actualPRC j p)) (fun j _=>zero_le_one.trans (le_max_left ..)) (Finset.mem_range.mpr (show d<D+1 by omega))
  unfold dimensionLocalizationC
  linarith [le_max_right (1:ℝ) (actualPRC d p)]
theorem dimensionLocalization_actual (D:ℕ){p:ℝ}(hp:1<p):
    ∀ d,2≤ d→d≤ D→FiniteLocalization d p (dimensionLocalizationC D p):=by
  intro d hd hD S hS C hC hz hs
  exact actual_strong_line_const_mono S (by linarith)
    (mul_nonneg (by linarith [actualPRC_ge_one (by omega:0<d) hp]) (by linarith))
    (mul_le_mul_of_nonneg_right (dimensionLocalizationC_ge D p hD) (by linarith))
    (actual_dyadic_localization (by omega:0<d) hp S hS C hC hz hs)

/-- Full genuine analytic theorem on a normalized direction family,
uniform over the dimension, exponent, tolerance and adaptive rank. -/
theorem actual_theorem_D_sphere {D:ℕ}(hD:2≤ D){η p:ℝ}(hη:0<η)(hp:1<p)(R:ℕ):
    ∃ C>0, ∀ S:Set (EVec D),(∀u∈S,‖u‖=1)→adaptiveWeight η S≤(R:ℕ∞)→
      S.Countable ∧
      StrongEnergy (lineMax S) volume p C ∧ StrongEnergy (tubeMax volume S) volume p C ∧
      UniformStrongLine volume S p C ∧ UniformStrongTube volume S p C :=by
  obtain ⟨b,hb⟩:=actual_finite_complexity hη R D
  let K:=dimensionLocalizationC D p
  let L:=complexityStrongC p K b
  let T:=tubeStrongC D p L
  have hK:2≤ K:=dimensionLocalizationC_ge_two D p
  have hL:1≤ L:=complexityStrongC_ge_one hp (by linarith) b
  have hT:0≤ T:=by unfold T tubeStrongC;positivity
  refine ⟨max L T,by exact lt_of_lt_of_le (by linarith:0<L) (le_max_left ..),?_⟩
  intro S hS hR
  have hRank:HasFiniteRank η S:=fun he=>by rw [he] at hR; exact (not_le_of_gt (ENat.coe_lt_top R)) hR
  have hc:=finiteRank_sphere_countable hη S hS hRank
  have hLine:StrongEnergy (lineMax S) volume p L:=actual_complexity_strong_of_localization hp hK
    (dimensionLocalization_actual D hp) le_rfl hc (hb S hR)
  letI:Nonempty (Fin D):=⟨⟨0,by omega⟩⟩
  have hTube:StrongEnergy (tubeMax volume S) volume p T:=actual_strong_tube_of_line S hp (by linarith) hLine
  let C:=max L T
  have hLineC:StrongEnergy (lineMax S) volume p C:=actual_strong_line_const_mono S (by linarith)
    (by linarith) (le_max_left ..) hLine
  have hTubeC:StrongEnergy (tubeMax volume S) volume p C:=by
    intro f hf hE
    obtain ⟨hM,hBound⟩:=hTube f hf hE
    exact ⟨hM,hBound.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow hT (le_max_right ..) (by linarith))) _)⟩
  refine ⟨hc,hLineC,hTubeC,?_ ,?_⟩
  · intro W hW
    exact actual_strong_line_subset hW W.finite_toSet.countable (by linarith) hLineC
  · intro W hW
    intro f hf hE
    obtain ⟨hM,hB⟩:=hTubeC f hf hE
    exact ⟨(actual_tubeMax_measurable volume (↑W:Set (EVec D)) f).aemeasurable,
      (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (tubeMax_mono volume hW f x) (by linarith))).trans hB⟩

/-- Source D for arbitrary nonzero representatives, including an
uncountable collection of multiples of the same axes. Countability
means the actual normalized axis family, not its arbitrary speeds. -/
theorem actual_theorem_D {D:ℕ}(hD:2≤ D){η p:ℝ}(hη:0<η)(hη1:η<1/2)(hp:1<p)(R:ℕ):
    ∃ C>0, ∀ S:Set (EVec D),(∀u∈S,u≠0)→adaptiveWeight η S≤(R:ℕ∞)→
      (unitAxes S).Countable ∧
      StrongEnergy (lineMax S) volume p C ∧ StrongEnergy (tubeMax volume S) volume p C ∧
      UniformStrongLine volume S p C ∧ UniformStrongTube volume S p C:=by
  obtain ⟨C,hC,h⟩:=actual_theorem_D_sphere hD hη hp R
  refine ⟨C,hC,?_⟩
  intro S hS hR
  have hc:=axisCover_unitAxes hS
  obtain ⟨hCount,hLine,hTube,_,_⟩:=h (unitAxes S) (unitAxes_norm hS) (axisCover_rank_le hc.2 hR)
  rw [←axisCover_line_eq hc.1 hc.2] at hLine
  rw [←axisCover_tube_eq volume hc.1 hc.2] at hTube
  refine ⟨hCount,hLine,hTube,fun W hW=>actual_strong_line_subset hW W.finite_toSet.countable (by linarith) hLine,?_⟩
  intro W hW f hf hE
  exact ⟨(actual_tubeMax_measurable volume _ f).aemeasurable,
    (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (tubeMax_mono volume hW f x) (by linarith))).trans (hTube f hf hE).2⟩

/-- Both p-norm estimates in D sum, with the same constant for every
finite subfamily and full family as the preceding exact energy statement. -/
def actualLpNorm {D:ℕ}(p:ℝ)(f:EVec D→ℝ≥0∞):ℝ≥0∞:=(∫⁻ x,f x^p)^(1/p)
lemma strongEnergy_norm {D:ℕ}(T:(EVec D→ℝ≥0∞)→EVec D→ℝ≥0∞)
    {p C:ℝ}(hp:0<p)(hC:0≤ C)(h:StrongEnergy T volume p C)
    (f:EVec D→ℝ≥0∞)(hf:AEMeasurable f volume)(hfin:(∫⁻ x,f x^p)≠⊤):
    actualLpNorm p (T f)≤ ENNReal.ofReal C*actualLpNorm p f:=by
  unfold actualLpNorm
  have H:=ENNReal.rpow_le_rpow (h f hf hfin).2 (by positivity:0≤1/p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.ofReal_rpow_of_nonneg hC hp.le,
    ←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H
  exact H

theorem actual_theorem_D_sum {D:ℕ}(hD:2≤ D){η p:ℝ}(hη:0<η)(hη1:η<1/2)(hp:1<p)(R:ℕ):
    ∃ C>0,∀ S:Set (EVec D),(∀ u∈S,u≠0)→adaptiveWeight η S≤(R:ℕ∞)→
      (unitAxes S).Countable ∧ ∀ (f:EVec D→ℝ≥0∞),AEMeasurable f volume→(∫⁻ x,f x^p)≠⊤→
      actualLpNorm p (lineMax S f)+actualLpNorm p (tubeMax volume S f)≤ ENNReal.ofReal C*actualLpNorm p f:=by
  obtain ⟨C,hC,h⟩:=actual_theorem_D hD hη hη1 hp R
  refine ⟨2*C,by positivity,?_⟩
  intro S hS hR
  obtain ⟨hCc,hL,hT,_,_⟩:=h S hS hR
  refine ⟨hCc,?_⟩
  intro f hf hfin
  calc
    _≤ ENNReal.ofReal C*actualLpNorm p f+ENNReal.ofReal C*actualLpNorm p f:=
      add_le_add (strongEnergy_norm _ (by linarith) hC.le hL f hf hfin)
        (strongEnergy_norm _ (by linarith) hC.le hT f hf hfin)
    _=ENNReal.ofReal (2*C)*actualLpNorm p f:=by rw [←add_mul,←ENNReal.ofReal_add hC.le hC.le];ring_nf
end
end Directional

end

/-! ## Directional.ActualTheoremB -/

@[expose] public section
namespace Directional
open Set MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1700000

def SomeUniformWeak {D:ℕ}(S:Set (EVec D)):Prop:=
  ∃ p C:ℝ,1≤ p ∧ 0≤ C ∧ (UniformWeakLine volume S p C ∨ UniformWeakTube volume S p C)
def AllUniformStrong {D:ℕ}(S:Set (EVec D)):Prop:=
  ∀ p:ℝ,1<p→∃ C>0,UniformStrongLine volume S p C ∧ UniformStrongTube volume S p C

theorem finiteRank_allStrong {D:ℕ}(hD:2≤ D)(S:Set (EVec D))
    (hS:∀u∈S,u≠0){η:ℝ}(hη:0<η)(hη1:η<1/2)(hR:HasFiniteRank η S):
    AllUniformStrong S:=by
  intro p hp
  let R:ℕ:=(adaptiveWeight η S).toNat
  have hR':adaptiveWeight η S≤(R:ℕ∞):=le_of_eq (ENat.coe_toNat hR).symm
  obtain ⟨C,hC,h⟩:=actual_theorem_D hD hη hη1 hp R
  exact ⟨C,hC,(h S hS hR').2.2.2⟩
theorem allStrong_someWeak {D:ℕ}(S:Set (EVec D))(h:AllUniformStrong S):SomeUniformWeak S:=by
  obtain ⟨C,hC,hL,_⟩:=h 2 (by norm_num)
  exact ⟨2,C,by norm_num,hC.le,Or.inl (actual_strongLine_implies_weak volume S (by norm_num) hC.le hL)⟩

/-- All four literal predicates of the characterization, using true
uniform finite-subfamily weak/strong bounds and arbitrary measurable
Kakeya-type tube families. -/
theorem actual_theorem_B {D:ℕ}(hD:2≤ D)(S:Set (EVec D))(hS:∀u∈S,‖u‖=1)
    {η:ℝ}(hη:0<η)(hη1:η<1/2):
    (HasFiniteRank η S↔SomeUniformWeak S) ∧
    (HasFiniteRank η S↔AllUniformStrong S) ∧
    (HasFiniteRank η S↔¬HasKakeyaType volume S):=by
  have hNon:∀u∈S,u≠0:=by
    intro u hu hz
    have H:=hS u hu
    rw [hz,norm_zero] at H;norm_num at H
  have h1:HasFiniteRank η S→AllUniformStrong S:=finiteRank_allStrong hD S hNon hη hη1
  have h2:AllUniformStrong S→SomeUniformWeak S:=allStrong_someWeak S
  have h3:SomeUniformWeak S→HasFiniteRank η S:=by
    rintro ⟨p,C,hp,hC,hW⟩
    exact actual_weak_implies_finiteRank hD S hη hη1 hp hC hW
  have h4:SomeUniformWeak S→¬HasKakeyaType volume S:=by
    rintro ⟨p,C,hp,hC,hW⟩
    exact actual_weak_excludes_Kakeya hD S hS hη hη1 hp hC hW
  have h5:¬HasKakeyaType volume S→HasFiniteRank η S:=actual_noKakeya_implies_finiteRank hD S hη hη1
  exact ⟨⟨h2.comp h1,h3⟩,⟨h1,h3.comp h2⟩,⟨h4.comp (h2.comp h1),h5⟩⟩

/-- The finite-rank class is genuinely independent of the tolerance,
with no assumption of a tolerance-transfer theorem. -/
theorem actual_finiteRank_tolerance_iff {D:ℕ}(hD:2≤ D)(S:Set (EVec D))(hS:∀u∈S,‖u‖=1)
    {η θ:ℝ}(hη:0<η)(hη1:η<1/2)(hθ:0<θ)(hθ1:θ<1/2):
    HasFiniteRank η S↔HasFiniteRank θ S:=
  (actual_theorem_B hD S hS hη hη1).1.trans (actual_theorem_B hD S hS hθ hθ1).1.symm

/-- Literal corollary: a single restricted weak estimate even for p=1
implies full strong estimates for both operators at every q>1. -/
theorem actual_single_weak_allStrong {D:ℕ}(hD:2≤ D)(S:Set (EVec D))(hS:∀u∈S,‖u‖=1)
    (h:SomeUniformWeak S):AllUniformStrong S:=
  ((actual_theorem_B hD S hS (by norm_num:0<(1/10:ℝ)) (by norm_num)).2.1).mp
    (((actual_theorem_B hD S hS (by norm_num:0<(1/10:ℝ)) (by norm_num)).1).mpr h)
end
end Directional

end

/-! ## Directional.ActualSectionGeometry -/

@[expose] public section
namespace Directional
open Set Metric
open scoped ENNReal InnerProductSpace BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}

/-- True finite-dimensional Riesz representative of an arbitrary real form. -/
def formNormal (H:Form (EVec d)):EVec d:=(InnerProductSpace.toDual ℝ (EVec d)).symm H.toContinuousLinearMap
lemma formNormal_eval (H:Form (EVec d))(u:EVec d):⟪formNormal H,u⟫_ℝ=H u:=InnerProductSpace.toDual_symm_apply
lemma formNormal_injective : Function.Injective (formNormal (d:=d)):=by
  intro H L h
  ext u
  rw [←formNormal_eval H,←formNormal_eval L,h]
lemma formNormal_ne_zero {H:Form (EVec d)}(h:H≠0):formNormal H≠0:=by
  intro he
  apply h
  ext u
  rw [←formNormal_eval,he,inner_zero_left]
  rfl

def positiveCone (S:Set (EVec d)):Set (EVec d):={x|∃u∈S,∃t:ℝ,0<t∧x=t•u}
def unitSection (ν:EVec d):Set (EVec d):={x|⟪ν,x⟫_ℝ=1}
def sectionObservation (e X₀:EVec d)(U:Set (EVec d)):Set ℝ:=(fun x=>⟪e,x-X₀⟫_ℝ) '' U

/-- Literal section-coordinate identity on an actual positive cone. -/
theorem actual_section_coordinate (S:Set (EVec d))(ν e X₀:EVec d)
    (U:Set (EVec d))(hU:U⊆positiveCone S∩unitSection ν):
    sectionObservation e X₀ U⊆quotientValues S
      ((innerSL ℝ e).toLinearMap-⟪e,X₀⟫_ℝ•(innerSL ℝ ν).toLinearMap)
      (innerSL ℝ ν).toLinearMap:=by
  intro y hy
  obtain ⟨x,hx,rfl⟩:=hy
  obtain ⟨u,hu,t,ht,rfl⟩:=(hU hx).1
  have hN:⟪ν,t•u⟫_ℝ=1:=(hU hx).2
  rw [real_inner_smul_right] at hN
  have hDen:⟪ν,u⟫_ℝ≠0:=by intro he;rw [he,mul_zero] at hN;norm_num at hN
  refine ⟨u,hu,hDen,?_⟩
  change ⟪e,t•u-X₀⟫_ℝ = (⟪e,u⟫_ℝ - ⟪e,X₀⟫_ℝ * ⟪ν,u⟫_ℝ) / ⟪ν,u⟫_ℝ
  rw [inner_sub_right,real_inner_smul_right]
  apply (eq_div_iff hDen).mpr
  calc
    _ = ⟪e,u⟫_ℝ * (t * ⟪ν,u⟫_ℝ) - ⟪e,X₀⟫_ℝ * ⟪ν,u⟫_ℝ:=by ring
    _=_:=by rw [hN,mul_one]

lemma sectionObservation_bounded (e X₀:EVec d)(U:Set (EVec d))(hU:IsCompact (closure U)):
    BoundedReal (sectionObservation e X₀ U):=by
  by_cases hn:U.Nonempty
  · have hc:Continuous (fun x:EVec d=>|⟪e,x-X₀⟫_ℝ|):=(continuous_const.inner (continuous_id.sub continuous_const)).abs
    obtain ⟨x,hx,hMax⟩:=hU.exists_isMaxOn (hn.mono subset_closure) hc.continuousOn
    refine ⟨|⟪e,x-X₀⟫_ℝ|,?_⟩
    rintro y ⟨u,hu,rfl⟩
    exact hMax (subset_closure hu)
  · rw [Set.not_nonempty_iff_eq_empty.mp hn,sectionObservation,image_empty]
    exact ⟨0,fun _ h=>False.elim (Set.notMem_empty _ h)⟩

/-- Orthogonal decomposition of two arbitrary real forms, giving the
literal affine slope formula in the source. -/
theorem actual_form_orth_decomposition (H L:Form (EVec d))(hH:H≠0):
    (∃ A:ℝ,∀u,H u≠0→L u/H u=A) ∨
    ∃ (ν e:EVec d)(A B:ℝ),‖ν‖=1 ∧ ‖e‖=1 ∧ ⟪ν,e⟫_ℝ=0 ∧ 0<B ∧
      (∀u,H u=‖formNormal H‖*⟪ν,u⟫_ℝ) ∧
      (∀u,H u≠0→L u/H u=A+B*(⟪e,u⟫_ℝ/⟪ν,u⟫_ℝ)):=by
  let h:=formNormal H
  let ν:=‖h‖⁻¹•h
  have hn:0<‖h‖:=norm_pos_iff.mpr (formNormal_ne_zero hH)
  have hν:‖ν‖=1:=norm_smul_inv_norm (formNormal_ne_zero hH)
  have hHnorm:∀u,H u=‖h‖*⟪ν,u⟫_ℝ:=by
    intro u
    rw [←formNormal_eval H]
    change ⟪h,u⟫_ℝ=‖h‖*⟪‖h‖⁻¹•h,u⟫_ℝ
    rw [real_inner_smul_left,←mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]
  let l:=formNormal L
  let α:=⟪ν,l⟫_ℝ
  let w:=l-α•ν
  have hW:⟪ν,w⟫_ℝ=0:=by
    rw [show w=l-α•ν from rfl,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hν]
    simp [α]
  by_cases hz:w=0
  · refine Or.inl ⟨α/‖h‖,?_⟩
    intro u hu
    have hL:l=α•ν:=sub_eq_zero.mp hz
    rw [←formNormal_eval L,show formNormal L=l from rfl,hL,real_inner_smul_left,hHnorm]
    have hD:⟪ν,u⟫_ℝ≠0:=by intro he;exact hu (by rw [hHnorm,he,mul_zero])
    generalize hnorm : ‖h‖ = A at hn ⊢
    generalize hinner : ⟪ν,u⟫_ℝ = B at hD ⊢
    field_simp <;> ring
  · let e:=‖w‖⁻¹•w
    have hw:0<‖w‖:=norm_pos_iff.mpr hz
    have he:‖e‖=1:=norm_smul_inv_norm hz
    have hO:⟪ν,e⟫_ℝ=0:=by
      change ⟪ν,‖w‖⁻¹ • w⟫_ℝ = 0
      rw [real_inner_smul_right,hW,mul_zero]
    refine Or.inr ⟨ν,e,α/‖h‖,‖w‖/‖h‖,hν,he,hO,div_pos hw hn,hHnorm,?_⟩
    intro u hu
    have hD:⟪ν,u⟫_ℝ≠0:=by intro he;exact hu (by rw [hHnorm,he,mul_zero])
    have hL:l=α•ν+w:=by dsimp [w];abel
    have hwE:w=‖w‖•e:=by dsimp [e];rw [smul_smul,mul_inv_cancel₀ hw.ne',one_smul]
    have hLin : ⟪w,u⟫_ℝ = ‖w‖ * ⟪e,u⟫_ℝ := calc
      _ = ⟪‖w‖ • e,u⟫_ℝ := congrArg (fun v : EVec d => ⟪v,u⟫_ℝ) hwE
      _ = _ := real_inner_smul_left .. 
    rw [←formNormal_eval L,show formNormal L=l from rfl,hL,inner_add_left,
      real_inner_smul_left,hLin,hHnorm]
    generalize hnorm : ‖h‖ = A at hn ⊢
    generalize hinner : ⟪ν,u⟫_ℝ = B at hD ⊢
    field_simp <;> ring
end
end Directional

end

/-! ## Directional.ActualScalarLift -/

@[expose] public section
namespace Directional
open Set Finset
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

def scalarVec (x:ℝ):EVec 2:=EuclideanSpace.single 0 1+x•EuclideanSpace.single 1 1
def scalarVecSet (U:Set ℝ):Set (EVec 2):=scalarVec '' U
def scalarVecH:Form (EVec 2):=coordForm 0
def scalarVecL:Form (EVec 2):=coordForm 1
@[simp] lemma scalarVecH_one (x:ℝ):scalarVecH (scalarVec x)=1:=by
  change scalarVec x 0=1
  simp [scalarVec,PiLp.ofLp_single,Pi.single_apply]
@[simp] lemma scalarVecL_eval (x:ℝ):scalarVecL (scalarVec x)=x:=by
  change scalarVec x 1=x
  simp [scalarVec,PiLp.ofLp_single,Pi.single_apply]
lemma scalarVec_form (g:Form (EVec 2))(x:ℝ):g (scalarVec x)=
    g (EuclideanSpace.single 1 1)*x+g (EuclideanSpace.single 0 1):=by
  simp [scalarVec,map_add,map_smul,smul_eq_mul]
  ring
lemma scalarVec_injective:Function.Injective scalarVec:=by
  intro a b he
  exact (scalarVecL_eval a).symm.trans ((congrArg scalarVecL he).trans (scalarVecL_eval b))
lemma scalarVec_band (l:Form (EVec 2))(η i:ℝ)(U:Set ℝ):
    band scalarVecH l η i (scalarVecSet U)=
      scalarVecSet (scalarBand (l (EuclideanSpace.single 1 1)) (l (EuclideanSpace.single 0 1)) η i U):=by
  ext v;constructor
  · rintro ⟨⟨x,hx,rfl⟩,_,h⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    rw [scalarVecH_one,div_one,scalarVec_form] at h
    exact h
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨x,hx.1,rfl⟩,by simp,?_⟩
    rw [scalarVecH_one,div_one,scalarVec_form];exact hx.2

theorem scalarTree_euclidean_iff (η:ℝ)(n:ℕ)(U:Set ℝ):
    ScalarTree η n U↔HasTree scalarVecH η n (scalarVecSet U):=by
  induction n generalizing U with
  |zero=>
    constructor
    · rintro ⟨u,hu⟩;exact ⟨scalarVec u,⟨u,hu,rfl⟩,by simp⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,_⟩;exact ⟨u,hu⟩
  |succ n ih=>
    constructor
    · rintro ⟨a,b,ha,hb⟩
      let l:=a•scalarVecL+b•scalarVecH
      have h0:l (EuclideanSpace.single 0 1)=b:=by
        change a*(EuclideanSpace.single (0:Fin 2) (1:ℝ) 1)+b*(EuclideanSpace.single (0:Fin 2) (1:ℝ) 0)=b
        simp [PiLp.ofLp_single,Pi.single_apply]
      have h1:l (EuclideanSpace.single 1 1)=a:=by
        change a*(EuclideanSpace.single (1:Fin 2) (1:ℝ) 1)+b*(EuclideanSpace.single (1:Fin 2) (1:ℝ) 0)=a
        simp [PiLp.ofLp_single,Pi.single_apply]
      refine ⟨l,?_ ,?_⟩
      · rw [scalarVec_band,h0,h1];exact (ih _).mp ha
      · rw [scalarVec_band,h0,h1];exact (ih _).mp hb
    · rintro ⟨l,ha,hb⟩
      rw [scalarVec_band] at ha hb
      exact ⟨_,_,(ih _).mpr ha,(ih _).mpr hb⟩

lemma scalarWeight_euclidean_le (η:ℝ)(U:Set ℝ)(k:ℕ):
    scalarWeight η U≤(k:ℕ∞) ↔ treeWeight scalarVecH η (scalarVecSet U)≤(k:ℕ∞):=by
  rw [scalarWeight_le_iff,treeWeight_le_iff,scalarTree_euclidean_iff]
theorem scalarWeight_euclidean (η:ℝ)(U:Set ℝ):
    scalarWeight η U=treeWeight scalarVecH η (scalarVecSet U):=by
  apply le_antisymm
  · by_cases h:treeWeight scalarVecH η (scalarVecSet U)=⊤
    · rw [h];exact le_top
    · obtain ⟨k,hk⟩:=ENat.ne_top_iff_exists.mp h
      rw [←hk]
      exact (scalarWeight_euclidean_le η U k).mpr hk.ge
  · by_cases h:scalarWeight η U=⊤
    · rw [h];exact le_top
    · obtain ⟨k,hk⟩:=ENat.ne_top_iff_exists.mp h
      rw [←hk]
      exact (scalarWeight_euclidean_le η U k).mp hk.ge

lemma scalar_two_points_tree {η:ℝ}(hη:0≤η){U:Set ℝ}{x y:ℝ}(hx:x∈U)(hy:y∈U)(hne:x≠y):
    ScalarTree η 1 U:=by
  let a:ℝ:=(y-x)⁻¹
  let b:ℝ:= -a*x
  have h0:a*x+b=0:=by dsimp [b];ring
  have h1:a*y+b=1:=by
    dsimp [a,b]
    rw [show (y-x)⁻¹*y+ -( (y-x)⁻¹)*x=(y-x)⁻¹*(y-x) by ring,
      inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm)]
  exact ⟨a,b,⟨x,hx,by rw [h0,sub_zero,abs_zero];exact hη⟩,
    ⟨y,hy,by rw [h1,sub_self,abs_zero];exact hη⟩⟩
lemma scalarWeight_subsingleton {η:ℝ}(hη:0≤η){U:Set ℝ}(hu:scalarWeight η U≤(1:ℕ∞)):U.Subsingleton:=by
  intro x hx y hy
  by_contra hne
  exact (scalarWeight_le_iff.mp hu) (scalar_two_points_tree hη hx hy hne)

lemma scalarVecSet_span {U:Set ℝ}(hU:¬U.Subsingleton):
    Submodule.span ℝ (scalarVecSet U)=⊤:=by
  unfold Set.Subsingleton at hU
  push_neg at hU
  obtain ⟨x,hx,y,hy,hne⟩:=hU
  let W:=Submodule.span ℝ (scalarVecSet U)
  have hxW:scalarVec x∈W:=Submodule.subset_span ⟨x,hx,rfl⟩
  have hyW:scalarVec y∈W:=Submodule.subset_span ⟨y,hy,rfl⟩
  have hSub:scalarVec y-scalarVec x=(y-x)•EuclideanSpace.single 1 1:=by
    unfold scalarVec
    rw [sub_smul];abel
  have h1:EuclideanSpace.single (1:Fin 2) (1:ℝ)∈W:=by
    have H:=W.smul_mem ((y-x)⁻¹) (W.sub_mem hyW hxW)
    rwa [hSub,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm),one_smul] at H
  have h0:EuclideanSpace.single (0:Fin 2) (1:ℝ)∈W:=by
    have H:=W.sub_mem hxW (W.smul_mem x h1)
    rwa [scalarVec,add_sub_cancel_right] at H
  apply top_unique
  intro u hu
  have he:u=u 0•EuclideanSpace.single 0 1+u 1•EuclideanSpace.single 1 1:=by
    ext i
    fin_cases i <;> simp [PiLp.ofLp_single,Pi.single_apply]
  rw [he]
  exact W.add_mem (W.smul_mem _ h0) (W.smul_mem _ h1)
lemma scalarVec_form_nonconstant {g:Form (EVec 2)}(hg:g≠0)
    (h:g (EuclideanSpace.single 1 1)=0):
    g (EuclideanSpace.single 0 1)≠0:=by
  intro h0
  apply hg
  ext u
  have he:u=u 0•EuclideanSpace.single 0 1+u 1•EuclideanSpace.single 1 1:=by
    ext i;fin_cases i <;> simp [PiLp.ofLp_single,Pi.single_apply]
  rw [he,map_add,map_smul,map_smul,h,h0,smul_zero,smul_zero,add_zero]
  rfl
end
end Directional

end

/-! ## Directional.ActualScalarConverse -/

@[expose] public section
namespace Directional
open Set Finset
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

lemma scalarWeight_nontrivial {η:ℝ}(hη:0≤η){U:Set ℝ}(hU:¬U.Subsingleton):
    (1:ℕ∞)<scalarWeight η U:=lt_of_not_ge (fun H=>hU (scalarWeight_subsingleton hη H))
lemma scalarWeight_of_subsingleton {η:ℝ}(hη:η<1/2){U:Set ℝ}(h:U.Subsingleton):
    scalarWeight η U≤(1:ℕ∞):=by
  by_cases hU:U.Nonempty
  · obtain ⟨u,hu⟩:=hU
    have H:U⊆{u}:=fun v hv=>h hv hu
    exact (scalarWeight_mono H).trans (scalarWeight_singleton hη)
  · rw [Set.not_nonempty_iff_eq_empty.mp hU,scalarWeight_empty];exact zero_le
lemma scalarWeight_span_of_gt_one {η:ℝ}(hη:η<1/2){U:Set ℝ}(hu:(1:ℕ∞)<scalarWeight η U):
    Submodule.span ℝ (scalarVecSet U)=⊤:=
  scalarVecSet_span (fun H=>(not_lt_of_ge (scalarWeight_of_subsingleton hη H)) hu)

/-- Actual scalar center selection. For every annulus, a uniformly
bounded family of subsets has strictly lower scalar tree weight. -/
theorem scalarWeight_annular_drop {η:ℝ}(hη:0<η)(hη1:η<1/2)
    (U:Set ℝ)(hU:(1:ℕ∞)<scalarWeight η U)(hfin:scalarWeight η U≠⊤):
    ∃ a:ℝ,∀ j:ℤ,∃ P:Fin (selectionCells η+selectionCells η)→Set ℝ,
      U∩annulus a j⊆⋃ i,P i ∧ ∀i,P i⊆U ∧ scalarWeight η (P i)<scalarWeight η U:=by
  classical
  let S:=scalarVecSet U
  let h:Fin 1→Form (EVec 2):=fun _=>scalarVecH
  have hSpan:Submodule.span ℝ S=⊤:=scalarWeight_span_of_gt_one hη1 hU
  have hUneq:¬U.Subsingleton:=fun H=>(not_lt_of_ge (scalarWeight_of_subsingleton hη1 H)) hU
  have hUn:U.Nonempty:=by
    by_contra hn
    exact hUneq (by rw [Set.not_nonempty_iff_eq_empty.mp hn];exact Set.subsingleton_empty)
  have hSn:S.Nonempty:=hUn.image _
  have hHn:∀ i u,u∈S→h i u≠0:=by
    rintro i u ⟨x,hx,rfl⟩
    simp [h]
  have hf:∀ i,treeWeight (h i) η S≠⊤:=by
    intro i
    change treeWeight scalarVecH η (scalarVecSet U)≠⊤
    rwa [←scalarWeight_euclidean]
  let W:Set (Finset (EVec 2)):={T|(↑T:Set (EVec 2))⊆S ∧
    Submodule.span ℝ (↑T:Set (EVec 2))=⊤ ∧
    treeWeight scalarVecH η (↑T:Set (EVec 2))=treeWeight scalarVecH η S}
  have hW:∀T∈W,T.Nonempty∧Submodule.span ℝ (↑T:Set (EVec 2))=⊤:=by
    intro T ht
    refine ⟨?_ ,ht.2.1⟩
    by_contra H
    have hE:T=∅:=Finset.not_nonempty_iff_eq_empty.mp H
    have h0:=ht.2.2
    have hEmpty:treeWeight scalarVecH η (∅:Set (EVec 2))=0:=le_antisymm
      (treeWeight_le_iff.mpr (by rintro ⟨u,hu,_⟩;exact hu)) (zero_le)
    rw [hE,Finset.coe_empty,hEmpty,←scalarWeight_euclidean] at h0
    exact (not_lt_of_ge (by rw [←h0];norm_num:(scalarWeight η U)≤1)) hU
  have hWn:∀i T,T∈W→∀u∈T,h i u≠0:=fun i T ht u hu=>hHn i u (ht.1 hu)
  have hNo:∀i T0 T1,T0∈W→T1∈W→∀g:Form (EVec 2),
      (∀u∈T0,|g u/h i u-0|≤η)→(∀u∈T1,|g u/h i u-1|≤η)→False:=by
    intro i T0 T1 h0 h1 g H0 H1
    exact actual_rank_witness_no_separation h η S hf hHn hSn i h0.1 h1.1 h0.2.2 h1.2.2 g H0 H1
  obtain ⟨g,hg,hSel⟩:=simultaneous_selection_of_oddZero h W hW hWn hη hNo
    (Borsuk.actual_oddSphereZero (by norm_num:1<2))
  let A:=g (EuclideanSpace.single 0 1)
  let B:=g (EuclideanSpace.single 1 1)
  have hB:B≠0:=by
    intro hb
    have hA:A≠0:=scalarVec_form_nonconstant hg hb
    obtain ⟨T,hT,hTs,hTe⟩:=actual_simultaneous_finite_witness h η S hf
    have hTW:T∈W:=⟨hT,hTs.trans hSpan,hTe 0⟩
    obtain ⟨u,hu,hAv⟩:=hSel 0 T hTW A hA
    obtain ⟨x,hx,rfl⟩:=hT hu
    change η * |A|/16 ≤ |g (scalarVec x)/scalarVecH (scalarVec x)-A| at hAv
    rw [scalarVecH_one,div_one,scalarVec_form,show g (EuclideanSpace.single 1 1)=0 from hb,zero_mul,zero_add,show g (EuclideanSpace.single 0 1)=A from rfl,sub_self,abs_zero] at hAv
    exact (not_le_of_gt (by positivity:0<η * |A|/16)) hAv
  let a:ℝ:= -A/B
  have hForm:∀ x,g (scalarVec x)=B*(x-a):=by
    intro x
    rw [scalarVec_form]
    change B*x+A=B*(x-(-A/B))
    field_simp <;> ring
  refine ⟨a,?_⟩
  intro j
  let r:ℝ:= |B| * (2:ℝ)^j
  have hr:0<r:=by positivity
  let N:=selectionCells η
  have hN:0<N:=by simp [N,selectionCells]
  have hNη:128/η≤(N:ℝ):=by
    unfold N selectionCells
    push_cast
    linarith [Nat.le_ceil (128/η)]
  obtain ⟨c,hc,hcov⟩:=annulus_windows hη hr N hN hNη
  let P:Fin (N+N)→Set ℝ:=fun i=>{x∈U| |g (scalarVec x)-c i|<η * |c i|/16}
  refine ⟨P,?_ ,?_⟩
  · intro x hx
    have hV:|g (scalarVec x)|=|B| * |x-a|:=by rw [hForm,abs_mul]
    have hLower:r≤ |g (scalarVec x)|:=by rw [hV];exact mul_le_mul_of_nonneg_left hx.2.1 (abs_nonneg _)
    have hUpper:|g (scalarVec x)|≤2*r:=by
      rw [hV,show 2*r=|B| * (2:ℝ)^(j+1) by rw [zpow_add_one₀ (by norm_num)];dsimp [r];ring]
      exact mul_le_mul_of_nonneg_left hx.2.2.le (abs_nonneg _)
    obtain ⟨i,hi⟩:=hcov _ hLower hUpper
    exact mem_iUnion.mpr ⟨i,hx.1,hi⟩
  · intro i
    have hPU:P i⊆U:=fun x hx=>hx.1
    refine ⟨hPU,?_⟩
    by_contra hno
    have hEq:scalarWeight η (P i)=scalarWeight η U:=le_antisymm (scalarWeight_mono hPU) (le_of_not_gt hno)
    let V:=scalarVecSet (P i)
    have hVsp:Submodule.span ℝ V=⊤:=scalarWeight_span_of_gt_one hη1 (hEq.symm ▸ hU)
    have hVweight:treeWeight scalarVecH η V=treeWeight scalarVecH η S:=by
      rw [←scalarWeight_euclidean,←scalarWeight_euclidean,hEq]
    obtain ⟨T,hT,hTs,hTe⟩:=actual_simultaneous_finite_witness h η V (fun i=>by
      change treeWeight scalarVecH η V≠⊤
      rw [hVweight];exact hf i)
    have hTW:T∈W:=⟨hT.trans (image_mono hPU),hTs.trans hVsp,(hTe 0).trans hVweight⟩
    obtain ⟨u,hu,hAv⟩:=hSel 0 T hTW (c i) (hc i)
    obtain ⟨x,hx,rfl⟩:=hT hu
    change η * |c i|/16≤ |g (scalarVec x)/scalarVecH (scalarVec x)-c i| at hAv
    rw [scalarVecH_one,div_one] at hAv
    exact (not_lt_of_ge hAv) hx.2

theorem scalar_annOrder_of_weight {η:ℝ}(hη:0<η)(hη1:η<1/2):
    ∀ q:ℕ,∃ K:ℕ,1≤ K ∧ ∀ U:Set ℝ,scalarWeight η U≤((q+1:ℕ):ℕ∞)→AnnOrder q K U:=by
  intro q
  induction q with
  |zero=>
    exact ⟨1,le_rfl,fun U hU=>annOrder_subsingleton 0 le_rfl (scalarWeight_subsingleton hη.le hU)⟩
  |succ q ih=>
    obtain ⟨K,hK,h⟩:=ih
    let N:=selectionCells η+selectionCells η
    let L:=N*K+1
    have hL:1≤ L:=by dsimp [L];omega
    refine ⟨L,hL,?_⟩
    intro U hU
    by_cases H:(1:ℕ∞)<scalarWeight η U
    · obtain ⟨a,ha⟩:=scalarWeight_annular_drop hη hη1 U H
        (fun ht=>by rw [ht] at hU;exact (not_le_of_gt (ENat.coe_lt_top _)) hU)
      refine ⟨fun _=>U,fun _=>a,fun u hu=>mem_iUnion.mpr ⟨⟨0,by omega⟩,hu⟩,?_⟩
      intro i j
      obtain ⟨P,hP,hPw⟩:=ha j
      have hSmall:∀ i,scalarWeight η (P i)≤((q+1:ℕ):ℕ∞):=by
        intro i
        have H:scalarWeight η (P i)<((q+1+1:ℕ):ℕ∞):=(hPw i).2.trans_le hU
        exact (ENat.lt_add_one_iff (ENat.coe_ne_top _)).mp (by simpa [ENat.coe_add] using H)
      exact annOrder_monoBound q (by dsimp [L];omega)
        (annOrder_monoSet (annOrder_finiteUnion q K N P (fun i=>h _ (hSmall i))) hP)
    · exact annOrder_subsingleton _ hL (scalarWeight_subsingleton hη.le (le_of_not_gt H))
end
end Directional

end

/-! ## Directional.ActualScalarAnnularBound -/

@[expose] public section
namespace Directional
open Set Finset
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma scalarTree_nonempty {η:ℝ}{n:ℕ}{U:Set ℝ}(h:ScalarTree η n U):U.Nonempty:=
  (scalarTree_iff_projective η 0 U).mpr (((scalarTree_iff_projective η n U).mp h).truncate (Nat.zero_le _))
lemma scalarTree_mono {η:ℝ}{n:ℕ}{U V:Set ℝ}(h:ScalarTree η n U)(hUV:U⊆V):ScalarTree η n V:=
  (scalarTree_iff_projective η n V).mpr (((scalarTree_iff_projective η n U).mp h).mono (image_mono hUV))

lemma annulus_band_general (a r M:ℝ)(hr:0<r)(N:ℕ)(hM:M≤(2:ℝ)^N):
    ∃ j:Fin (N+2)→ℤ,{x|r≤ |x-a|∧|x-a|≤ M*r}⊆⋃ i,annulus a (j i):=by
  obtain ⟨j,hj⟩:=exists_mem_Ico_zpow hr (show (1:ℝ)< 2 by norm_num)
  refine ⟨fun i=>j+i.val,?_⟩
  intro x hx
  have hxne:x≠a:=by intro he;have H:=hx.1;rw [he,sub_self,abs_zero] at H;linarith
  obtain ⟨k,hk⟩:=annulus_exists a x hxne
  have hlo:j≤ k:=by
    by_contra! h
    have H:(2:ℝ)^(k+1)≤ 2^j:=zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (H.trans (hj.1.trans hx.1))) hk.2
  have hM0:0≤ M:=by
    by_contra! h
    have H:=mul_neg_of_neg_of_pos h hr
    linarith [hx.2,abs_nonneg (x-a)]
  have hu:M*r<(2:ℝ)^(j+(N:ℤ)+1):=by
    calc
      M*r≤(2:ℝ)^N*r:=mul_le_mul_of_nonneg_right hM hr.le
      _<(2:ℝ)^N*2^(j+1):=mul_lt_mul_of_pos_left hj.2 (by positivity)
      _=_:=by rw [←zpow_natCast,←zpow_add₀ (by norm_num)];congr 1;omega
  have hhi:k≤ j+(N:ℤ)+1:=by
    by_contra! h
    have H:(2:ℝ)^(j+(N:ℤ)+1)≤ 2^k:=zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (H.trans hk.1)) (hx.2.trans_lt hu)
  let i:Fin (N+2):=⟨Int.toNat (k-j),by omega⟩
  have he:j+(i.val:ℤ)=k:=by dsimp [i];omega
  exact mem_iUnion.mpr ⟨i,by change x∈annulus a (j+(i.val:ℤ));rw [he];exact hk⟩

lemma scalar_annular_part_weight {η:ℝ}(hη:0<η)(hη1:η<1/2)(N K:ℕ)
    (hN:(1+2*η)/(1-2*η)≤(2:ℝ)^N)(a:ℝ)(P:Set ℝ)
    (hP:∀ j:ℤ,scalarWeight η (P∩annulus a j)≤(K:ℕ∞)):
    scalarWeight η P≤(((N+2)*K+1:ℕ):ℕ∞):=by
  apply scalarWeight_le_iff.mpr
  rintro ⟨α,β,h0,h1⟩
  have hα:α≠0:=by
    intro he
    obtain ⟨u,hu⟩:=scalarTree_nonempty h0
    obtain ⟨v,hv⟩:=scalarTree_nonempty h1
    have H0:=abs_le.mp hu.2
    have H1:=abs_le.mp hv.2
    rw [he,zero_mul,zero_add,sub_zero] at H0
    rw [he,zero_mul,zero_add] at H1
    linarith
  let c0:ℝ:= -β/α
  let c1:ℝ:=(1-β)/α
  have hc:|c1-c0|=1/|α|:=by
    rw [show c1-c0=1/α by dsimp [c1,c0];field_simp <;> ring,abs_div,abs_one]
  have hSep:1/(2 * |α|)≤ max |c0-a| |c1-a|:=by
    have H:|c1-c0|≤ |c1-a|+|c0-a|:=by
      rw [show c1-c0=(c1-a)+(a-c0) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_sub_comm a c0])
    rw [hc] at H
    have H0:|c1-a|+|c0-a|≤ 2*max |c0-a| |c1-a|:=by
      linarith [le_max_left |c0-a| |c1-a|,le_max_right |c0-a| |c1-a|]
    calc
      _=(1/|α|)/2:=by ring
      _≤_:=by linarith
  have child (i:ℝ)(ci:ℝ)(hci:ci=(i-β)/α)
      (hFar:1/(2 * |α|)≤ |ci-a|):
      ¬ScalarTree η ((N+2)*K) (scalarBand α β η i P):=by
    let D:= |ci-a|
    have hD:0<D:=(by positivity:0<1/(2 * |α|)).trans_le hFar
    let r:ℝ:=(1-2*η)*D
    have hr:0<r:=mul_pos (by linarith) hD
    let M:ℝ:=(1+2*η)/(1-2*η)
    obtain ⟨js,hjs⟩:=annulus_band_general a r M hr N hN
    have hC:scalarBand α β η i P⊆⋃ l:Fin (N+2),P∩annulus a (js l):=by
      intro u hu
      have hWidth:|u-ci|≤η/|α|:=by
        have he:α*(u-ci)=α*u+β-i:=by rw [hci];field_simp <;> ring
        have H:=hu.2
        rw [←he,abs_mul] at H
        exact (le_div_iff₀ (abs_pos.mpr hα)).mpr (by simpa [mul_comm] using H)
      have hWidth':|u-ci|≤ 2*η*D:=by
        apply hWidth.trans
        have H:=mul_le_mul_of_nonneg_left hFar (show 0≤ 2*η by positivity)
        have he:2*η*(1/(2 * |α|))=η/|α|:=by ring
        rwa [he] at H
      have hL:D≤ |ci-u|+|u-a|:=by
        dsimp [D];rw [show ci-a=(ci-u)+(u-a) by ring]
        exact abs_add_le _ _
      have hUp:|u-a|≤ |u-ci|+D:=by
        dsimp [D];rw [show u-a=(u-ci)+(ci-a) by ring];exact abs_add_le _ _
      rw [abs_sub_comm ci u] at hL
      have hR:r≤ |u-a|:=by dsimp [r];nlinarith
      have hM:|u-a|≤ M*r:=by
        have he:M*r=(1+2*η)*D:=by dsimp [M,r];field_simp [show 1-2*η≠0 by linarith] <;> ring
        rw [he];nlinarith
      obtain ⟨l,hl⟩:=mem_iUnion.mp (hjs ⟨hR,hM⟩)
      exact mem_iUnion.mpr ⟨l,hu.1,hl⟩
    have hWeight:scalarWeight η (scalarBand α β η i P)≤(((N+2)*K:ℕ):ℕ∞):=
      (scalarWeight_mono hC).trans (scalarWeight_finiteUnion η K (N+2) (fun l=>P∩annulus a (js l)) (fun l=>hP _))
    exact scalarWeight_le_iff.mp hWeight
  rcases le_total |c0-a| |c1-a| with hh|hh
  · rw [max_eq_right hh] at hSep
    exact child 1 c1 rfl hSep h1
  · rw [max_eq_left hh] at hSep
    exact child 0 c0 (by dsimp [c0];ring) hSep h0

theorem actual_annOrder_scalar_bound {η:ℝ}(hη:0<η)(hη1:η<1/2):
    ∀ q K:ℕ,∃ m:ℕ,∀ U:Set ℝ,AnnOrder q K U→scalarWeight η U≤(m:ℕ∞):=by
  obtain ⟨N,hN⟩:=exists_nat_ge ((1+2*η)/(1-2*η))
  have hNat:(N:ℝ)≤(2:ℝ)^N:=by exact_mod_cast (Nat.le_of_lt N.lt_two_pow_self)
  have hPow:(1+2*η)/(1-2*η)≤(2:ℝ)^N:=hN.trans hNat
  intro q K
  induction q with
  |zero=>
    refine ⟨K,?_⟩
    intro U hU
    exact (scalarWeight_finite hη1 (encard_le_coe_iff.mp hU).1).trans hU
  |succ q ih=>
    obtain ⟨m,hm⟩:=ih
    refine ⟨K*((N+2)*m+1),?_⟩
    intro U hU
    obtain ⟨P,a,hSP,hP⟩:=hU
    exact (scalarWeight_mono hSP).trans
      (scalarWeight_finiteUnion η ((N+2)*m+1) K P (fun i=>
        scalar_annular_part_weight hη hη1 N m hPow (a i) (P i) (fun j=>hm _ (hP i j))))
end
end Directional

end

/-! ## Directional.ActualFixedRank -/

@[expose] public section
namespace Directional
open Set Finset
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2100000

lemma scalarTree_finite_witness {η:ℝ}{n:ℕ}{U:Set ℝ}(h:ScalarTree η n U):
    ∃ V:Finset ℝ,(↑V:Set ℝ)⊆U ∧ ScalarTree η n (↑V:Set ℝ):=by
  classical
  induction n generalizing U with
  |zero=>
    obtain ⟨u,hu⟩:=h
    exact ⟨{u},by simpa,⟨u,by simp⟩⟩
  |succ n ih=>
    obtain ⟨a,b,h0,h1⟩:=h
    obtain ⟨P,hP,hPt⟩:=ih h0
    obtain ⟨Q,hQ,hQt⟩:=ih h1
    refine ⟨P∪Q,?_ ,a,b,?_ ,?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with h|h
      · exact (hP h).1
      · exact (hQ h).1
    · exact scalarTree_mono hPt (fun x hx=>⟨Finset.mem_union_left _ hx,(hP hx).2⟩)
    · exact scalarTree_mono hQt (fun x hx=>⟨Finset.mem_union_right _ hx,(hQ hx).2⟩)
lemma boundedReal_finset (U:Finset ℝ):BoundedReal (↑U:Set ℝ):=by
  refine ⟨∑ x∈U,|x|,?_⟩
  intro x hx
  exact Finset.single_le_sum (fun y _=>abs_nonneg y) hx

lemma scalarBand_affine_image (a b p q η i:ℝ)(U:Set ℝ):
    scalarBand p q η i ((fun x=>a*x+b) '' U)=
      (fun x=>a*x+b) '' scalarBand (p*a) (p*b+q) η i U:=by
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,h⟩
    exact ⟨x,⟨hx,by convert h using 2 <;> ring⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx.1,rfl⟩,by convert hx.2 using 2 <;> ring⟩
theorem scalarTree_affine_pull (a b η:ℝ)(n:ℕ)(U:Set ℝ):
    ScalarTree η n ((fun x=>a*x+b) '' U)→ScalarTree η n U:=by
  intro h
  induction n generalizing U with
  |zero=>obtain ⟨_,⟨x,hx,rfl⟩⟩:=h;exact ⟨x,hx⟩
  |succ n ih=>
    obtain ⟨p,q,h0,h1⟩:=h
    rw [scalarBand_affine_image] at h0 h1
    exact ⟨p*a,p*b+q,ih _ h0,ih _ h1⟩
theorem scalarWeight_affine_le (a b η:ℝ)(U:Set ℝ):
    scalarWeight η ((fun x=>a*x+b) '' U)≤ scalarWeight η U:=by
  by_cases ht:scalarWeight η U=⊤
  · rw [ht];exact le_top
  · obtain ⟨m,hm⟩:=ENat.ne_top_iff_exists.mp ht
    rw [←hm]
    exact scalarWeight_le_iff.mpr (fun H=>(scalarWeight_le_iff.mp hm.ge) (scalarTree_affine_pull a b η m U H))
theorem scalarWeight_affine_eq {a:ℝ}(ha:a≠0)(b η:ℝ)(U:Set ℝ):
    scalarWeight η ((fun x=>a*x+b) '' U)=scalarWeight η U:=by
  apply le_antisymm (scalarWeight_affine_le a b η U)
  have h:=scalarWeight_affine_le a⁻¹ (-b/a) η ((fun x=>a*x+b) '' U)
  have he:(fun x:ℝ=>a⁻¹*x+(-b/a)) '' ((fun x:ℝ=>a*x+b) '' U)=U:=by
    rw [image_image]
    have hEq:(fun x:ℝ=>a⁻¹*(a*x+b)+(-b/a))=id:=by funext x;simp only [id_eq];field_simp <;> ring
    rw [hEq,Set.image_id]
  rwa [he] at h

/-- In two dimensions every common nonzero denominator has one fixed
companion observation, spanning the entire dual space. -/
theorem two_forms_span (H:Form (EVec 2))(hH:H≠0):
    ∃ L:Form (EVec 2),∀g:Form (EVec 2),∃ a b:ℝ,∀u,g u=a*L u+b*H u:=by
  let e0:EVec 2:=EuclideanSpace.single 0 1
  let e1:EVec 2:=EuclideanSpace.single 1 1
  have hDec:∀u:EVec 2,u=u 0•e0+u 1•e1:=by
    intro u
    ext i
    fin_cases i <;> simp [e0,e1,PiLp.ofLp_single,Pi.single_apply]
  have hHf:∀u:EVec 2,H u=u 0*H e0+u 1*H e1:=fun u=>by conv_lhs=>rw [hDec u];simp [smul_eq_mul]
  by_cases h0:H e0=0
  · have h1:H e1≠0:=by
      intro hn
      apply hH
      ext u
      rw [hHf,h0,hn,mul_zero,mul_zero,add_zero];rfl
    refine ⟨coordForm 0,?_⟩
    intro g
    let b:=g e1/H e1
    let a:=g e0-b*H e0
    refine ⟨a,b,fun u=>?_⟩
    have hg: g u=u 0*g e0+u 1*g e1:=by conv_lhs=>rw [hDec u];simp [smul_eq_mul]
    change g u=a*u 0+b*H u
    rw [hg,hHf]
    have hB:b*H e1=g e1:=div_mul_cancel₀ _ h1
    dsimp [a]
    calc
      _=u 0*g e0+u 1*(b*H e1):=by rw [hB]
      _=_:=by ring
  · refine ⟨coordForm 1,?_⟩
    intro g
    let b:=g e0/H e0
    let a:=g e1-b*H e1
    refine ⟨a,b,fun u=>?_⟩
    have hg: g u=u 0*g e0+u 1*g e1:=by conv_lhs=>rw [hDec u];simp [smul_eq_mul]
    change g u=a*u 1+b*H u
    rw [hg,hHf]
    have hB:b*H e0=g e0:=div_mul_cancel₀ _ h0
    dsimp [a]
    calc
      _=u 0*(b*H e0)+u 1*g e1:=by rw [hB]
      _=_:=by ring

theorem tree_project_to_scalar {D:ℕ}(H L:Form (EVec D))
    (hSpan:∀g:Form (EVec D),∃ a b:ℝ,∀u,g u=a*L u+b*H u)
    (η:ℝ)(n:ℕ)(S:Set (EVec D))(h:HasTree H η n S):
    ScalarTree η n (quotientValues S L H):=by
  induction n generalizing S with
  |zero=>
    obtain ⟨u,hu,hn⟩:=h
    exact ⟨L u/H u,u,hu,hn,rfl⟩
  |succ n ih=>
    obtain ⟨g,h0,h1⟩:=h
    obtain ⟨a,b,hab⟩:=hSpan g
    have hc (i:ℝ):quotientValues (band H g η i S) L H⊆scalarBand a b η i (quotientValues S L H):=by
      intro x hx
      obtain ⟨u,hu,hn,he⟩:=hx
      refine ⟨⟨u,hu.1,hn,he⟩,?_⟩
      have hh:g u/H u=a*x+b:=by rw [hab,he];field_simp <;> ring
      rw [←hh];exact hu.2.2
    exact ⟨a,b,scalarTree_mono (ih _ h0) (hc 0),scalarTree_mono (ih _ h1) (hc 1)⟩

/-- The exact fixed and adaptive weights (depth-plus-one, including the
empty family) agree in ambient dimension two. -/
theorem actual_fixedWeight_eq_adaptive_two (η:ℝ)(S:Set (EVec 2)):
    fixedWeight η S=adaptiveWeight η S:=by
  apply le_antisymm (fixedWeight_le_adaptive η S)
  by_cases ht:fixedWeight η S=⊤
  · rw [ht];exact le_top
  obtain ⟨m,hm⟩:=ENat.ne_top_iff_exists.mp ht
  rw [←hm]
  apply adaptiveWeight_le_iff.mpr
  intro H h
  have hH:H≠0:=by
    obtain ⟨u,hu,hn⟩:=h.truncate (Nat.zero_le _)
    intro hz
    exact hn (by simp [hz])
  obtain ⟨L,hL⟩:=two_forms_span H hH
  have hQ:scalarWeight η (quotientValues S L H)≤ fixedWeight η S:=by
    unfold fixedWeight
    apply le_iSup_of_le L
    exact le_iSup (fun G:Form (EVec 2)=>scalarWeight η (quotientValues S L G)) H
  have hBound:scalarWeight η (quotientValues S L H)≤(m:ℕ∞):=hQ.trans hm.ge
  exact (scalarWeight_le_iff.mp hBound) (tree_project_to_scalar H L hL η m S h)

/-- Strict fixed/adaptive separation on the actual constructed family,
for all admissible tolerances. -/
theorem actual_strict_fixed_adaptive_separation {D:ℕ}(hD:3≤ D){η:ℝ}(hη:0<η)(hη1:η<1/2):
    fixedWeight η (Example.directions hD)≠⊤ ∧
    treeWeight (Example.X hD) η (Example.directions hD)=⊤ ∧
    adaptiveWeight η (Example.directions hD)=⊤:=by
  obtain ⟨m,hm⟩:=actual_annOrder_scalar_bound hη hη1 2 (Example.largeBound+1)
  have hFixed:fixedWeight η (Example.directions hD)≤(m:ℕ∞):=
    iSup_le (fun L=>iSup_le (fun H=>hm _ (Example.actual_all_forms_annOrder hD L H)))
  have hH:=Example.actual_example_fixed_denominator_infinite hD hη
  exact ⟨fun ht=>by rw [ht] at hFixed;exact (not_le_of_gt (ENat.coe_lt_top _)) hFixed,
    hH,top_unique (by rw [←hH];unfold adaptiveWeight;exact le_iSup (fun G:Form (EVec D)=>treeWeight G η (Example.directions hD)) (Example.X hD))⟩
end
end Directional

end

/-! ## Directional.ActualLiteralGaps -/

@[expose] public section
namespace Directional
open Set Finset Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 2300000

def divisionSet (a:ℝ)(v:ℕ→ℝ):Set ℝ:=insert a (range v)
/-- The component of the complement of the closed division set which
contains x: no division point is met anywhere on the connecting interval. -/
def gapComponent (D:Set ℝ)(x:ℝ):Set ℝ:={y|Disjoint (Icc (min x y) (max x y)) D}

/-- Literal complete-gap convention, including arbitrary lacunarity
parameter, arbitrary signs, retained division points, and the limit point.
Every complementary interval is tested, not only intervals between
successive terms of a sequence. -/
def LiteralGapClass (lam:ℝ):ℕ→Set ℝ→Prop
  | 0,S=>S.Subsingleton
  | q+1,S=>∃ (a:ℝ)(v:ℕ→ℝ)(l r:ℝ),
    Tendsto v atTop (𝓝 a) ∧
    (∀ n,|v (n+1)-a|≤ lam*|v n-a|) ∧
    l∈divisionSet a v ∧ r∈divisionSet a v ∧
    (∀z∈divisionSet a v,l ≤ z∧z ≤ r) ∧ S⊆Ioo l r ∧
    ∀ x∈S,x∉divisionSet a v→LiteralGapClass lam q (S∩gapComponent (divisionSet a v) x)

def LiteralGapCover (lam:ℝ)(q K:ℕ)(S:Set ℝ):Prop:=
  ∃ P:Fin K→Set ℝ,(∀ i,LiteralGapClass lam q (P i)) ∧ S⊆⋃ i,P i

lemma literalGap_mono {lam:ℝ}{q:ℕ}{S T:Set ℝ}(h:LiteralGapClass lam q T)(hST:S⊆T):
    LiteralGapClass lam q S:=by
  induction q generalizing S T with
  |zero=>exact fun _ hx _ hy => h (hST hx) (hST hy)
  |succ q ih=>
    obtain ⟨a,v,l,r,hv,hdec,hl,hr,hB,hT,hG⟩:=h
    exact ⟨a,v,l,r,hv,hdec,hl,hr,hB,hST.trans hT,
      fun x hx hn=>ih (hG x (hST hx) hn) (fun y hy=>⟨hST hy.1,hy.2⟩)⟩

lemma geoPoint_extreme (a b:ℝ)(side:Bool)(hb:0 < b):
    ∀ z∈divisionSet a (geoPoint a b side),min a (geoPoint a b side 0) ≤ z ∧ z ≤ max a (geoPoint a b side 0):=by
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl|hz
  · exact ⟨min_le_left ..,le_max_left ..⟩
  · obtain ⟨n,rfl⟩:=hz
    have hn:geoRadius b n ≤ b:=by
      have H:=radius_antitone hb.le (Nat.zero_le n)
      simpa only [geoRadius,pow_zero,mul_one] using H
    have hp:0 < geoRadius b n:=radius_pos hb n
    cases side <;> simp [geoPoint,sideSign,geoRadius,hb.le] at *
    all_goals linarith

lemma geom_strictSide_between {a b:ℝ}{side:Bool}(hb:0 < b){x:ℝ}(hx:x∈strictSide a b side):
    x∈Ioo (min a (geoPoint a b side 0)) (max a (geoPoint a b side 0)):=by
  have h1:=hx.1
  have h2:=abs_lt.mp hx.2
  cases side <;> simp [oneSide,sideSign,geoPoint,geoRadius,hb.le] at *
  all_goals constructor <;> linarith

/-- The stronger monotone geometric-gap witnesses lie in the literal
complete-gap class. -/
theorem gapClass_literal (q:ℕ){S:Set ℝ}(hS:GapClass q S):LiteralGapClass (1/2) q S:=by
  induction q generalizing S with
  |zero=>exact hS
  |succ q ih=>
    obtain ⟨a,b,side,hb,hS,hAvoid,hGap⟩:=hS
    let v:=geoPoint a b side
    let l:=min a (v 0)
    let r:=max a (v 0)
    have ha:a∈divisionSet a v:=Set.mem_insert _ _
    have hv0:v 0∈divisionSet a v:=Set.mem_insert_of_mem _ ⟨0,rfl⟩
    have hl:l∈divisionSet a v:=by rcases le_total a (v 0) with H|H <;> simp [l,min_eq_left,min_eq_right,H,ha,hv0]
    have hr:r∈divisionSet a v:=by rcases le_total a (v 0) with H|H <;> simp [r,max_eq_left,max_eq_right,H,ha,hv0]
    refine ⟨a,v,l,r,geoPoint_tendsto a b side,?_ ,hl,hr,geoPoint_extreme a b side hb,?_ ,?_⟩
    · intro n
      exact (geoPoint_lacunary hb a side n).le
    · intro x hx
      exact geom_strictSide_between hb (hS hx)
    · intro x hx hn
      obtain ⟨j,hj⟩:=geoGap_exists hb (hS hx) (hAvoid x hx)
      apply literalGap_mono (ih (hGap j))
      intro y hy
      refine ⟨hy.1,?_⟩
      have hX:=hj
      have hI:=geoGap_Ioo hb a side j
      -- Explicitly exclude either endpoint between x and y.
      cases side
      · simp only [Bool.false_eq_true,if_false] at hI
        rw [hI] at hX ⊢
        have hA:v j∈divisionSet a v:=Set.mem_insert_of_mem _ ⟨j,rfl⟩
        have hB:v (j+1)∈divisionSet a v:=Set.mem_insert_of_mem _ ⟨j+1,rfl⟩
        constructor
        · by_contra hc
          have H : y ≤ v j := le_of_not_gt hc
          exact (Set.disjoint_left.mp hy.2 (show v j∈Icc (min x y) (max x y) from
            ⟨(min_le_right ..).trans H, hX.1.le.trans (le_max_left ..)⟩)) hA
        · by_contra hc
          have H : v (j+1) ≤ y := le_of_not_gt hc
          exact (Set.disjoint_left.mp hy.2 (show v (j+1)∈Icc (min x y) (max x y) from
            ⟨(min_le_left ..).trans hX.2.le,H.trans (le_max_right ..)⟩)) hB
      · simp only [if_true] at hI
        rw [hI] at hX ⊢
        have hA:v (j+1)∈divisionSet a v:=Set.mem_insert_of_mem _ ⟨j+1,rfl⟩
        have hB:v j∈divisionSet a v:=Set.mem_insert_of_mem _ ⟨j,rfl⟩
        constructor
        · by_contra hc
          have H : y ≤ v (j+1) := le_of_not_gt hc
          exact (Set.disjoint_left.mp hy.2 (show v (j+1)∈Icc (min x y) (max x y) from
            ⟨(min_le_right ..).trans H,hX.1.le.trans (le_max_left ..)⟩)) hA
        · by_contra hc
          have H : v j ≤ y := le_of_not_gt hc
          exact (Set.disjoint_left.mp hy.2 (show v j∈Icc (min x y) (max x y) from
            ⟨(min_le_left ..).trans hX.2.le,H.trans (le_max_right ..)⟩)) hB

theorem gapCover_literal {q K:ℕ}{S:Set ℝ}(h:GapCover q K S):LiteralGapCover (1/2) q K S:=by
  obtain ⟨P,hP,hS⟩:=h
  exact ⟨P,fun i=>gapClass_literal q (hP i),hS⟩
end
end Directional

end

/-! ## Directional.ActualLiteralGapReverse -/

@[expose] public section
namespace Directional
open Set Finset Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 2300000

lemma lacunary_radius_iter {lam:ℝ}(h0:0 ≤ lam)(a:ℝ)(v:ℕ→ℝ)
    (hdec:∀n,|v (n+1)-a|≤ lam*|v n-a|)(i k:ℕ):
    |v (i+k)-a|≤ lam^k*|v i-a|:=by
  induction k with
  |zero=>simp
  |succ k ih=>
    calc
      _ ≤ lam*|v (i+k)-a|:=hdec _
      _ ≤ lam*(lam^k*|v i-a|):=mul_le_mul_of_nonneg_left ih h0
      _=lam^(k+1)*|v i-a|:=by rw [pow_succ];ring

/-- Each closed one-sided annular strip meets a uniformly bounded
number of the *actual* division points, with arbitrary sign choices. -/
theorem literal_division_strip_cover {lam:ℝ}(h0:0 ≤ lam)(h1:lam ≤ 1)
    (N:ℕ)(hN:lam^N < 1/2)(a:ℝ)(v:ℕ→ℝ)
    (hdec:∀n,|v (n+1)-a|≤ lam*|v n-a|)
    (l r R:ℝ)(hR:0 < R)(hstrip:∀ x∈Icc l r,R≤|x-a|∧|x-a|≤2*R):
    ∃ F:Finset ℝ,F.card ≤ N ∧ divisionSet a v ∩ Icc l r⊆(↑F:Set ℝ):=by
  classical
  by_cases hex:∃n:ℕ,v n∈Icc l r
  · let i:=Nat.find hex
    have hi:v i∈Icc l r:=Nat.find_spec hex
    let F:Finset ℝ:=(Finset.range N).image (fun k=>v (i+k))
    refine ⟨F,(Finset.card_image_le).trans_eq (Finset.card_range N),?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx.1 with he|he
    · subst x
      have H:=(hstrip a hx.2).1
      rw [sub_self,abs_zero] at H
      linarith
    · obtain ⟨j,rfl⟩:=he
      have hij:i ≤ j:=Nat.find_min' hex hx.2
      have hji:j < i+N:=by
        by_contra! H
        let k:=j-i
        have he:i+k=j:=by dsimp [k];omega
        have hk:N ≤ k:=by dsimp [k];omega
        have H0:=lacunary_radius_iter h0 a v hdec i k
        rw [he] at H0
        have H1:|v j-a|≤ lam^N*(2*R):=
          H0.trans (mul_le_mul (pow_le_pow_of_le_one h0 h1 hk) (hstrip _ hi).2 (abs_nonneg _) (by positivity))
        have H2:lam^N*(2*R) < R:=by nlinarith [mul_lt_mul_of_pos_right hN (by positivity:0 < 2*R)]
        exact (not_lt_of_ge (hstrip _ hx.2).1) (H1.trans_lt H2)
      have hk:j-i < N:=by omega
      exact Finset.mem_image.mpr ⟨j-i,Finset.mem_range.mpr hk,by congr 1;omega⟩
  · refine ⟨∅,by simp,?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx.1 with he|he
    · subst x;have H:=(hstrip a hx.2).1; rw [sub_self,abs_zero] at H;linarith
    · obtain ⟨j,rfl⟩:=he
      exact False.elim (hex ⟨j,hx.2⟩)

def divisionRank (F:Finset ℝ)(x:ℝ):ℕ:=(F.filter (fun z=>z < x)).card
lemma divisionRank_le (F:Finset ℝ)(x:ℝ):divisionRank F x ≤ F.card:=Finset.card_filter_le _ _
lemma divisionRank_gap {D:Set ℝ}{F:Finset ℝ}{l r x y:ℝ}
    (hFD:D∩Icc l r⊆(↑F:Set ℝ))(hx:x∈Icc l r)(hy:y∈Icc l r)
    (hxD:x∉D)(hyD:y∉D)(hxy:divisionRank F x=divisionRank F y):
    y∈gapComponent D x:=by
  change Disjoint (Icc (min x y) (max x y)) D
  apply Set.disjoint_left.mpr
  intro z hz hDz
  have hZ:z∈Icc l r:=⟨(le_min hx.1 hy.1).trans hz.1,hz.2.trans (max_le hx.2 hy.2)⟩
  have hzF:z∈F:=hFD ⟨hDz,hZ⟩
  rcases le_total x y with H|H
  · have hs:F.filter (fun z=>z < x)⊆F.filter (fun z=>z < y):=fun u hu=>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,((Finset.mem_filter.mp hu).2.trans_le H)⟩
    have he:F.filter (fun z=>z < x)=F.filter (fun z=>z < y):=
      Finset.eq_of_subset_of_card_le hs (by simpa only [divisionRank] using hxy.ge)
    rw [min_eq_left H,max_eq_right H] at hz
    have hzy:z < y:=lt_of_le_of_ne hz.2 (fun hh=>hyD (hh ▸ hDz))
    have hzX:z∈F.filter (fun z=>z < x):=he.symm ▸ Finset.mem_filter.mpr ⟨hzF,hzy⟩
    exact (not_lt_of_ge hz.1) (Finset.mem_filter.mp hzX).2
  · have hs:F.filter (fun z=>z < y)⊆F.filter (fun z=>z < x):=fun u hu=>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,((Finset.mem_filter.mp hu).2.trans_le H)⟩
    have he:F.filter (fun z=>z < y)=F.filter (fun z=>z < x):=
      Finset.eq_of_subset_of_card_le hs (by simpa only [divisionRank] using hxy.le)
    rw [min_eq_right H,max_eq_left H] at hz
    have hzx:z < x:=lt_of_le_of_ne hz.2 (fun hh=>hxD (hh ▸ hDz))
    have hzY:z∈F.filter (fun z=>z < y):=he.symm ▸ Finset.mem_filter.mpr ⟨hzF,hzx⟩
    exact (not_lt_of_ge hz.1) (Finset.mem_filter.mp hzY).2

lemma annOrder_of_card (q:ℕ){K:ℕ}(hK:1 ≤ K){S:Set ℝ}(hS:S.encard ≤ (K:ℕ∞)):AnnOrder q K S:=by
  induction q with
  |zero=>exact hS
  |succ q ih=>exact annOrder_promote q hK ih

/-- A strip with N division points is a disjoint union of at most N+1
cells of the actual full complementary-interval partition, and its
retained division points. -/
theorem annOrder_division_strip (q K N:ℕ)(S D:Set ℝ)(l r:ℝ)
    (F:Finset ℝ)(hF:F.card ≤ N)(hFD:D∩Icc l r⊆(↑F:Set ℝ))
    (hGap:∀x∈S,x∉D→AnnOrder q K (S∩gapComponent D x)):
    AnnOrder q ((N+1)*K+(N+1)) (S∩Icc l r):=by
  classical
  let Q:Fin (N+1)→Set ℝ:=fun i=>{x|x∈S∩Icc l r ∧ x∉D ∧ divisionRank F x=i.val}
  let Z:=S∩Icc l r∩D
  have hQ:∀ i,AnnOrder q K (Q i):=by
    intro i
    by_cases he:(Q i).Nonempty
    · obtain ⟨x,hx⟩:=he
      refine annOrder_monoSet (hGap x hx.1.1 hx.2.1) ?_
      intro y hy
      exact ⟨hy.1.1,divisionRank_gap hFD hx.1.2 hy.1.2 hx.2.1 hy.2.1 (hx.2.2.trans hy.2.2.symm)⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp he]
      exact annOrder_empty q K
  have hZ:AnnOrder q (N+1) Z:=by
    apply annOrder_of_card q (by omega)
    have hSub:Z⊆(↑F:Set ℝ):=fun x hx=>hFD ⟨hx.2,hx.1.2⟩
    refine (encard_le_encard hSub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (show F.card ≤ N+1 by omega)
  have hSub:S∩Icc l r⊆(⋃ i,Q i)∪Z:=by
    intro x hx
    by_cases hd:x∈D
    · exact Or.inr ⟨hx,hd⟩
    · have hr:divisionRank F x ≤ N:=(divisionRank_le F x).trans hF
      exact Or.inl (mem_iUnion.mpr ⟨⟨divisionRank F x,by omega⟩,hx,hd,rfl⟩)
  exact annOrder_monoSet (annOrder_union q (annOrder_finiteUnion q K (N+1) Q hQ) hZ) hSub

/-- General complete-gap classes, including retained division points and
arbitrary geometric decay λ, really imply uniform annular order. -/
theorem literalGap_annOrder {lam:ℝ}(h0:0 < lam)(h1:lam < 1):
    ∀ q:ℕ,∃ K:ℕ,1 ≤ K∧∀ S:Set ℝ,LiteralGapClass lam q S→AnnOrder q K S:=by
  obtain ⟨N,hN⟩:=exists_pow_lt_of_lt_one (by norm_num:0 < (1/2:ℝ)) h1
  intro q
  induction q with
  |zero=>exact ⟨1,le_rfl,fun S hs=>annOrder_subsingleton 0 le_rfl hs⟩
  |succ q ih=>
    obtain ⟨K,hK,ih⟩:=ih
    let M:=2*((N+1)*K+(N+1))
    have hM:1 ≤ M:=by dsimp [M];omega
    refine ⟨M,hM,?_⟩
    intro S hs
    obtain ⟨a,v,l,r,hv,hdec,hl,hr,hB,hS,hG⟩:=hs
    let D:=divisionSet a v
    refine ⟨fun _=>S,fun _=>a,fun x hx=>mem_iUnion.mpr ⟨⟨0,by omega⟩,hx⟩,?_⟩
    intro i j
    let R:ℝ:=(2:ℝ)^j
    have hR:0 < R:=by positivity
    have hstrip0:∀ x∈Icc (a+R) (a+2*R),R≤|x-a|∧|x-a|≤2*R:=by
      intro x hx;rw [abs_of_nonneg (by linarith [hx.1])];exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hstrip1:∀ x∈Icc (a-2*R) (a-R),R≤|x-a|∧|x-a|≤2*R:=by
      intro x hx;rw [abs_of_nonpos (by linarith [hx.2])];exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
    obtain ⟨F0,hF0,hFD0⟩:=literal_division_strip_cover h0.le h1.le N hN a v hdec _ _ R hR hstrip0
    obtain ⟨F1,hF1,hFD1⟩:=literal_division_strip_cover h0.le h1.le N hN a v hdec _ _ R hR hstrip1
    have hA:=annOrder_division_strip q K N S D (a+R) (a+2*R) F0 hF0 hFD0 (fun x hx hn=>ih _ (hG x hx hn))
    have hB:=annOrder_division_strip q K N S D (a-2*R) (a-R) F1 hF1 hFD1 (fun x hx hn=>ih _ (hG x hx hn))
    have hSub:S∩annulus a j⊆(S∩Icc (a+R) (a+2*R))∪(S∩Icc (a-2*R) (a-R)):=by
      intro x hx
      have H0:R≤|x-a|:=hx.2.1
      have H1:|x-a|≤2*R:=(annulus_upper hx.2).le
      rcases le_total a x with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at H0 H1
        exact Or.inl ⟨hx.1,by constructor <;> linarith⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at H0 H1
        exact Or.inr ⟨hx.1,by constructor <;> linarith⟩
    have H:=annOrder_union q hA hB
    exact annOrder_monoSet (by simpa [M,two_mul] using H) hSub

theorem literalGapCover_annOrder {lam:ℝ}(h0:0 < lam)(h1:lam < 1)(q K:ℕ):
    ∃ M:ℕ,∀ S:Set ℝ,LiteralGapCover lam q K S→AnnOrder q M S:=by
  obtain ⟨L,hL,h⟩:=literalGap_annOrder h0 h1 q
  exact ⟨K*L,fun S hs=>by obtain ⟨P,hP,hS⟩:=hs;exact annOrder_monoSet (annOrder_finiteUnion q L K P (fun i=>h _ (hP i))) hS⟩
end
end Directional


end

/-! ## Directional.ActualSectionCharacterization -/

@[expose] public section
namespace Directional
open Set Finset Metric
open scoped ENNReal BigOperators InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2600000
variable {D:ℕ}

/-- Uniform cover of every actual relatively compact section of the
positive cone, with all unit normals, unit tangent coordinate directions,
and all basepoints on the unit-distance section. -/
def UniformSectionCover (S:Set (EVec D))(lam:ℝ)(q K:ℕ):Prop:=
  ∀ ν e X₀:EVec D,‖ν‖=1→‖e‖=1→⟪ν,e⟫_ℝ=0→X₀∈unitSection ν→
    ∀ U:Set (EVec D),U⊆positiveCone S∩unitSection ν→IsCompact (closure U)→
      LiteralGapCover lam q K (sectionObservation e X₀ U)

theorem scalarWeight_literalCover_equiv {η:ℝ}(hη:0 < η)(hη1:η < 1/2)(F:Type*)(U:F→Set ℝ)
    (hU:∀i,BoundedReal (U i)):
    (∃ m:ℕ,∀i,scalarWeight η (U i) ≤ (m:ℕ∞))↔
      ∃ (lam:ℝ)(q K:ℕ),0 < lam ∧ lam < 1 ∧ ∀i,LiteralGapCover lam q K (U i):=by
  constructor
  · rintro ⟨m,hm⟩
    obtain ⟨K,hK,hh⟩:=scalar_annOrder_of_weight hη hη1 m
    refine ⟨1/2,m,gapBound m K,by norm_num,by norm_num,?_⟩
    intro i
    exact gapCover_literal (annOrder_complete_gap m K (hh _ ((hm i).trans (by exact_mod_cast Nat.le_succ m))) (hU i))
  · rintro ⟨lam,q,K,h0,h1,h⟩
    obtain ⟨M,hM⟩:=literalGapCover_annOrder h0 h1 q K
    obtain ⟨m,hm⟩:=actual_annOrder_scalar_bound hη hη1 q M
    exact ⟨m,fun i=>hm _ (hM _ (h i))⟩

theorem actual_fixed_finite_section_cover {η:ℝ}(hη:0 < η)(hη1:η < 1/2)(S:Set (EVec D))
    (hF:fixedWeight η S≠⊤):
    ∃ q K:ℕ,UniformSectionCover S (1/2) q K:=by
  obtain ⟨m,hm⟩:=ENat.ne_top_iff_exists.mp hF
  obtain ⟨K,hK,h⟩:=scalar_annOrder_of_weight hη hη1 m
  refine ⟨m,gapBound m K,?_⟩
  intro ν e X₀ hν he hO hX U hU hC
  let L:Form (EVec D):=(innerSL ℝ e).toLinearMap-⟪e,X₀⟫_ℝ•(innerSL ℝ ν).toLinearMap
  let H:Form (EVec D):=(innerSL ℝ ν).toLinearMap
  have hSub:sectionObservation e X₀ U⊆quotientValues S L H:=actual_section_coordinate S ν e X₀ U hU
  have hQ0:scalarWeight η (quotientValues S L H) ≤ fixedWeight η S:=by
    unfold fixedWeight
    exact le_iSup_of_le L (le_iSup (fun G : Form (EVec D) => scalarWeight η (quotientValues S L G)) H)
  have hQ:scalarWeight η (quotientValues S L H) ≤ (m:ℕ∞):=hQ0.trans hm.ge
  have hW:scalarWeight η (sectionObservation e X₀ U) ≤ ((m+1:ℕ):ℕ∞):=
    (scalarWeight_mono hSub).trans (hQ.trans (by exact_mod_cast Nat.le_succ m))
  exact gapCover_literal (annOrder_complete_gap m K (h _ hW) (sectionObservation_bounded e X₀ U hC))

def signedQuotient (S:Set (EVec D))(L H:Form (EVec D))(pos:Bool):Set ℝ:=
  {x|∃u∈S,(if pos then 0 < H u else H u < 0) ∧ x=L u/H u}

/-- Each finite witness in either sign class is realized on a genuine
finite subset of the appropriate unit-distance section. -/
theorem actual_signed_quotient_finite_section (S:Set (EVec D))(L H:Form (EVec D))
    (ν e:EVec D)(A B:ℝ)(hν:‖ν‖=1)(he:‖e‖=1)(hO:⟪ν,e⟫_ℝ=0)
    (hHnorm:0<‖formNormal H‖)
    (hH:∀u,H u=‖formNormal H‖*⟪ν,u⟫_ℝ)
    (hL:∀u,H u≠0→L u/H u=A+B*(⟪e,u⟫_ℝ/⟪ν,u⟫_ℝ))
    (pos:Bool)(T:Finset ℝ)(hT:(↑T:Set ℝ)⊆signedQuotient S L H pos):
    ∃ ν' U,‖ν'‖=1 ∧ ⟪ν',e⟫_ℝ=0 ∧ ν'∈unitSection ν' ∧
      U⊆positiveCone S∩unitSection ν' ∧ IsCompact (closure U) ∧
      (↑T:Set ℝ)⊆(fun x=> (if pos then B else -B)*x+A) '' sectionObservation e ν' U:=by
  classical
  have hU:∀ q:T,∃u∈S,(if pos then 0 < H u else H u < 0)∧q.val=L u/H u:=fun q=>hT q.property
  choose u hu hSign hEq using hU
  let ν':EVec D:=if pos then ν else -ν
  have hν':‖ν'‖=1:=by cases pos <;> simp [ν',hν]
  have hO':⟪ν',e⟫_ℝ=0:=by cases pos <;> simp [ν',hO]
  have hEν:⟪e,ν'⟫_ℝ=0:=by rw [real_inner_comm];exact hO'
  have hνS:ν'∈unitSection ν':=by unfold unitSection;rw [mem_setOf_eq,real_inner_self_eq_norm_sq,hν'];norm_num
  have hDen:∀ q:T,0<⟪ν',u q⟫_ℝ:=by
    intro q
    have hh:=hSign q
    rw [hH] at hh
    cases pos
    · change 0<⟪-ν,u q⟫_ℝ
      rw [inner_neg_left]
      have ht:‖formNormal H‖*⟪ν,u q⟫_ℝ < 0:=hh
      exact neg_pos.mpr (neg_of_mul_neg_right ht hHnorm.le)
    · change 0<⟪ν,u q⟫_ℝ
      have ht:0<‖formNormal H‖*⟪ν,u q⟫_ℝ:=hh
      exact pos_of_mul_pos_right ht hHnorm.le
  let v:T→EVec D:=fun q=>(⟪ν',u q⟫_ℝ)⁻¹•u q
  let U:=Set.range v
  have hUs:U⊆positiveCone S∩unitSection ν':=by
    rintro _ ⟨q,rfl⟩
    refine ⟨⟨u q,hu q,_,inv_pos.mpr (hDen q),rfl⟩,?_⟩
    change ⟪ν',(⟪ν',u q⟫_ℝ)⁻¹•u q⟫_ℝ=1
    rw [real_inner_smul_right,inv_mul_cancel₀ (hDen q).ne']
  have hUf:U.Finite:=Set.finite_range v
  have hUc:IsCompact (closure U):=by rw [hUf.isClosed.closure_eq];exact hUf.isCompact
  refine ⟨ν',U,hν',hO',hνS,hUs,hUc,?_⟩
  intro x hx
  let q:T:=⟨x,hx⟩
  refine ⟨⟪e,v q-ν'⟫_ℝ,⟨v q,⟨q,rfl⟩,rfl⟩,?_⟩
  have hne:H (u q)≠0:=by
    have h:=hSign q
    cases pos
    · exact ne_of_lt h
    · exact ne_of_gt h
  have hQ:=hEq q
  have hRel:=hL (u q) hne
  change (if pos then B else -B)*⟪e,v q-ν'⟫_ℝ+A=x
  rw [inner_sub_right,hEν,sub_zero]
  change (if pos then B else -B)*⟪e,(⟪ν',u q⟫_ℝ)⁻¹•u q⟫_ℝ+A=x
  rw [real_inner_smul_right]
  change x=L (u q)/H (u q) at hQ
  rw [hQ,hRel]
  cases pos
  · change -B*((⟪-ν,u q⟫_ℝ)⁻¹*⟪e,u q⟫_ℝ)+A=A+B*(⟪e,u q⟫_ℝ/⟪ν,u q⟫_ℝ)
    rw [inner_neg_left,inv_neg,div_eq_mul_inv]
    ring
  · change B*((⟪ν,u q⟫_ℝ)⁻¹*⟪e,u q⟫_ℝ)+A=A+B*(⟪e,u q⟫_ℝ/⟪ν,u q⟫_ℝ)
    rw [div_eq_mul_inv];ring

theorem actual_section_cover_fixed_finite {η lam:ℝ}(hη:0 < η)(hη1:η < 1/2)
    (h0:0 < lam)(h1:lam < 1)(S:Set (EVec D))(q K:ℕ)(hS:UniformSectionCover S lam q K):
    fixedWeight η S≠⊤:=by
  obtain ⟨M,hM⟩:=literalGapCover_annOrder h0 h1 q K
  obtain ⟨m,hm⟩:=actual_annOrder_scalar_bound hη hη1 q M
  have hAll:fixedWeight η S ≤ ((2*m+1:ℕ):ℕ∞):=by
    refine iSup_le (fun L=>iSup_le (fun H=>?_))
    change scalarWeight η (quotientValues S L H) ≤ ((2*m+1:ℕ):ℕ∞)
    by_cases hH:H=0
    · have he:quotientValues S L H=∅:=by simp [quotientValues,hH]
      rw [he,scalarWeight_empty]
      exact zero_le
    rcases actual_form_orth_decomposition H L hH with ⟨a,ha⟩|⟨ν,e,A,B,hν,he,hO,hB,hHf,hLf⟩
    · have hSub:quotientValues S L H⊆{a}:=by
        rintro x ⟨u,hu,hn,rfl⟩;exact ha u hn
      exact ((scalarWeight_mono hSub).trans (scalarWeight_singleton hη1)).trans (by exact_mod_cast (show 1 ≤ 2*m+1 by omega))
    · have hNorm:0<‖formNormal H‖:=norm_pos_iff.mpr (formNormal_ne_zero hH)
      have hSigned:∀ pos:Bool,scalarWeight η (signedQuotient S L H pos) ≤ (m:ℕ∞):=by
        intro pos
        apply scalarWeight_le_iff.mpr
        intro ht
        obtain ⟨T,hT,hTree⟩:=scalarTree_finite_witness ht
        obtain ⟨ν',U,hν',hO',hX,hU,hUc,hSub⟩:=
          actual_signed_quotient_finite_section S L H ν e A B hν he hO hNorm hHf hLf pos T hT
        have hCover:=hS ν' e ν' hν' he hO' hX U hU hUc
        have hW:=hm _ (hM _ hCover)
        have hWt:scalarWeight η (↑T:Set ℝ) ≤ (m:ℕ∞):=
          (scalarWeight_mono hSub).trans ((scalarWeight_affine_le _ A η _).trans hW)
        exact (scalarWeight_le_iff.mp hWt) hTree
      have hUnion:quotientValues S L H=signedQuotient S L H true∪signedQuotient S L H false:=by
        ext x
        constructor
        · rintro ⟨u,hu,hn,rfl⟩
          rcases lt_or_gt_of_ne hn with h|h
          · exact Or.inr ⟨u,hu,h,rfl⟩
          · exact Or.inl ⟨u,hu,h,rfl⟩
        · rintro (⟨u,hu,h,rfl⟩|⟨u,hu,h,rfl⟩)
          · exact ⟨u,hu,ne_of_gt h,rfl⟩
          · exact ⟨u,hu,ne_of_lt h,rfl⟩
      rw [hUnion]
      have hW:scalarWeight η (signedQuotient S L H true∪signedQuotient S L H false) ≤ (m:ℕ∞)+(m:ℕ∞):=
        (scalarWeight_union η _ _).trans (add_le_add (hSigned true) (hSigned false))
      exact hW.trans (by rw [←ENat.coe_add];exact_mod_cast (show m+m ≤ 2*m+1 by omega))
  exact fun ht=>by rw [ht] at hAll;exact (not_le_of_gt (ENat.coe_lt_top _)) hAll

/-- Fixed observations exactly characterize the literal section test,
with all geometric quantifiers (not just a particular chart). -/
theorem actual_section_cover_iff_fixed {η:ℝ}(hη:0 < η)(hη1:η < 1/2)(S:Set (EVec D)):
    (∃lam q K,0 < lam ∧ lam < 1 ∧ UniformSectionCover S lam q K)↔fixedWeight η S≠⊤:=by
  constructor
  · rintro ⟨lam,q,K,h0,h1,h⟩
    exact actual_section_cover_fixed_finite hη hη1 h0 h1 S q K h
  · intro h
    obtain ⟨q,K,hq⟩:=actual_fixed_finite_section_cover hη hη1 S h
    exact ⟨1/2,q,K,by norm_num,by norm_num,hq⟩

theorem actual_section_failure_hasKakeya {η:ℝ}(hD:2 ≤ D)(hη:0 < η)(hη1:η < 1/2)(S:Set (EVec D))
    (hS:¬∃lam q K,0 < lam ∧ lam < 1 ∧ UniformSectionCover S lam q K):HasKakeyaType MeasureTheory.volume S:=by
  have hF:fixedWeight η S=⊤:=by
    by_contra hn
    exact hS ((actual_section_cover_iff_fixed hη hη1 S).mpr hn)
  have hR:adaptiveWeight η S=⊤:=top_unique (hF ▸ fixedWeight_le_adaptive η S)
  exact actual_infinite_rank_hasKakeya hD S hη hη1 hR

theorem actual_section_characterization_two {η:ℝ}(hη:0 < η)(hη1:η < 1/2)(S:Set (EVec 2)):
    (∃lam q K,0 < lam ∧ lam < 1 ∧ UniformSectionCover S lam q K)↔HasFiniteRank η S:=by
  rw [actual_section_cover_iff_fixed hη hη1,actual_fixedWeight_eq_adaptive_two]
  rfl
end
end Directional

end
