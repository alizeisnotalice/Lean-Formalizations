module

public import R256.ActualPositivePullout
public import R256.ActualGoodLambdaMoment

/-! ## R256.ActualSparseWeightedFamily -/

@[expose] public section

/-! Genuine finite sparse averaging (arbitrary deterministic-level
adapted masks with disjoint good subsets). W6 for p≥2 in bilinear form
with bounded nonnegative input pair, all constants explicit and no
dependence on the number of nodes or horizon. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

def actualSparseAveraging {ι : Type*} [Fintype ι] (μ : Measure Ω)
    (filt : Filtration ℕ ‹MeasurableSpace Ω›) (n : ι→ℕ) (A : ι→Set Ω) (f : Ω→ℝ) (x : Ω) : ℝ :=
  ∑ j : ι,(A j).indicator (μ[f|filt (n j)]) x

theorem actual_sparse_node_pairing (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) (A : Set Ω) (hA : MeasurableSet[m] A)
    (f g : Ω→ℝ) (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hfn : ∀ x,0≤f x) (hgn : ∀ x,0≤g x) :
    (∫⁻ x in A,ENNReal.ofReal (μ[f|m] x*g x) ∂μ)=
      ∫⁻ x in A,ENNReal.ofReal (μ[f|m] x*μ[g|m] x) ∂μ := by
  let u := A.indicator (fun x=>max (μ[f|m] x) 0)
  have hum : Measurable[m] u := (stronglyMeasurable_condExp.measurable.max measurable_const).indicator hA
  have hu0 (x : Ω) : 0≤u x := by by_cases H : x∈A <;> simp [u,H]
  have H := actual_condExp_nonneg_pullout μ hm u g hum hu0 hgi hgn
  have hF := condExp_nonneg (μ:=μ) (m:=m) (Eventually.of_forall hfn)
  rw [←lintegral_indicator (hm _ hA),←lintegral_indicator (hm _ hA)]
  have he (v : Ω→ℝ) : A.indicator (fun x=>ENNReal.ofReal (μ[f|m] x*v x))=ᵐ[μ]
      fun x=>ENNReal.ofReal (u x*v x) := by
    filter_upwards [hF] with x hx
    change 0≤μ[f|m] x at hx
    by_cases h : x∈A <;> simp [h,u,max_eq_left hx]
  rw [lintegral_congr_ae (he g),lintegral_congr_ae (he (μ[g|m]))]
  exact H.symm

theorem actual_sparse_weighted_family_pge2 {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ ‹MeasurableSpace Ω›)
    (N : ℕ) (n : ι→ℕ) (hn : ∀ j,n j≤N)
    (A E : ι→Set Ω) (hA : ∀ j,MeasurableSet[filt (n j)] (A j))
    (hE : ∀ j,MeasurableSet (E j)) (hEA : ∀ j,E j⊆A j)
    (hd : Pairwise (Function.onFun Disjoint E))
    (hbudget : ∀ j,∀ D : Set Ω,MeasurableSet[filt (n j)] D→(1/2:ℝ≥0∞)*μ (D∩A j)≤μ (D∩E j))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    [IsFiniteMeasure (μ.withDensity (fun x=>(σ x:ℝ≥0∞)))]
    [IsFiniteMeasure (μ.withDensity (fun x=>(w x:ℝ≥0∞)))]
    {p Q T : ℝ} (hp : 2≤p) (hQ : 0≤Q) (hT : 0≤T)
    (hpow : Integrable (fun x=>(σ x:ℝ)^(2-p)) μ)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : ∀ k≤N,∀ᵐ x ∂μ,μ[fun x=>(w x:ℝ)|filt k] x*
      (μ[fun x=>(σ x:ℝ)|filt k] x)^(p-1)≤Q)
    (F G : Ω→ℝ) (hFm : Measurable F) (hGm : Measurable G)
    (hF : Integrable F (μ.withDensity (fun x=>(σ x:ℝ≥0∞))))
    (hG : Integrable G (μ.withDensity (fun x=>(w x:ℝ≥0∞))))
    (hFn : ∀ x,0≤F x) (hGn : ∀ x,0≤G x) (hFb : ∀ x,F x≤T) (hGb : ∀ x,G x≤T) :
    (∫⁻ x,ENNReal.ofReal (actualSparseAveraging μ filt n A (fun x=>(σ x:ℝ)*F x) x*((w x:ℝ)*G x)) ∂μ)≤
      ENNReal.ofReal ((2:ℝ)^(p-1)*Q)*
      ((ENNReal.ofReal (actualDoobFactor p)*(∫⁻ x,ENNReal.ofReal (F x^p)
        ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞))))^(1/p)*
      (ENNReal.ofReal (actualDoobFactor (p/(p-1)))*(∫⁻ x,ENNReal.ofReal (G x^(p/(p-1)))
        ∂μ.withDensity (fun x=>(w x:ℝ≥0∞))))^(1/(p/(p-1)))) := by
  let ν := μ.withDensity (fun x=>(σ x:ℝ≥0∞))
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let f := fun x=>(σ x:ℝ)*F x
  let g := fun x=>(w x:ℝ)*G x
  let L := fun j=>μ[f|filt (n j)]
  let R := fun j=>μ[g|filt (n j)]
  let P := fun j=>ν[F|filt (n j)]
  let B := fun j=>η[G|filt (n j)]
  let M := actualDoobMax ν filt F N
  let J := actualDoobMax η filt G N
  let Z := fun x=>ENNReal.ofReal (M x*J x*(σ x:ℝ)^(2-p))
  let C := (2:ℝ)^(p-1)*Q
  have hC : 0≤C := by dsimp [C]; positivity
  have hfi : Integrable f μ := (integrable_withDensity_iff_integrable_smul hσ).mp hF
  have hgi : Integrable g μ := (integrable_withDensity_iff_integrable_smul hw).mp hG
  have hf0 (x : Ω) : 0≤f x := mul_nonneg (σ x).coe_nonneg (hFn x)
  have hg0 (x : Ω) : 0≤g x := mul_nonneg (w x).coe_nonneg (hGn x)
  have hgm : Measurable g := hw.coe_nnreal_real.mul hGm
  have hL0 (j : ι) : ∀ᵐ x ∂μ,0≤L j x := condExp_nonneg (Eventually.of_forall hf0)
  have hR0 (j : ι) : ∀ᵐ x ∂μ,0≤R j x := condExp_nonneg (Eventually.of_forall hg0)
  have hLmeas (j:ι) : Measurable (L j) := (stronglyMeasurable_condExp.mono (filt.le (n j))).measurable
  have hnode (j:ι) :
      (∫⁻ x in A j,ENNReal.ofReal (L j x*g x) ∂μ)≤ENNReal.ofReal C*(∫⁻ x in E j,Z x ∂μ) := by
    rw [actual_sparse_node_pairing μ (filt.le (n j)) (A j) (hA j) f g hfi hgi hf0 hg0]
    have H := actual_sparse_weighted_node μ (filt.le (n j)) (A j) (E j) (hA j) (hE j) (hEA j)
      (hbudget j) σ w hσ hw hσp hwp hσi hwi hp hQ hT hpow (hAp (n j) (hn j))
      F G hF hG hFn hGn hFb hGb
    have hPB1 := actual_weighted_condExp_bdd μ (filt.le (n j)) σ hσ hσp F hF hFn hFb
    have hPB2 := actual_weighted_condExp_bdd μ (filt.le (n j)) w hw hwp G hG hGn hGb
    have hPBbd : ∀ᵐ x ∂μ,‖P j x*B j x‖≤T*T := by
      filter_upwards [hPB1,hPB2] with x h1 h2
      change 0≤P j x ∧ P j x≤T at h1
      change 0≤B j x ∧ B j x≤T at h2
      rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]
      exact mul_le_mul h1.2 h2.2 h2.1 hT
    have hPBm : AEStronglyMeasurable (fun x=>P j x*B j x) μ :=
      ((stronglyMeasurable_condExp.mul stronglyMeasurable_condExp).mono (filt.le (n j))).aestronglyMeasurable
    have hPBi : Integrable (fun x=>P j x*B j x*(σ x:ℝ)^(2-p)) μ :=
      hpow.bdd_mul hPBm hPBbd
    have hPBn : ∀ᵐ x ∂μ,0≤P j x*B j x*(σ x:ℝ)^(2-p) := by
      filter_upwards [hPB1,hPB2] with x h1 h2
      exact mul_nonneg (mul_nonneg h1.1 h2.1) (Real.rpow_nonneg (σ x).coe_nonneg _)
    have hLRn : ∀ᵐ x ∂μ,0≤L j x*R j x := by
      filter_upwards [hL0 j,hR0 j] with x h1 h2 using mul_nonneg h1 h2
    rw [←ofReal_integral_eq_lintegral_ofReal H.1 (ae_restrict_of_ae hLRn)]
    calc
      _ ≤ ENNReal.ofReal (C*(∫ x in E j,P j x*B j x*(σ x:ℝ)^(2-p) ∂μ)) :=
        ENNReal.ofReal_le_ofReal H.2
      _ = ENNReal.ofReal C*(∫⁻ x in E j,ENNReal.ofReal (P j x*B j x*(σ x:ℝ)^(2-p)) ∂μ) :=
        by rw [ENNReal.ofReal_mul hC,ofReal_integral_eq_lintegral_ofReal hPBi.integrableOn (ae_restrict_of_ae hPBn)]
      _ ≤ _ := by
        apply mul_le_mul_right
        apply lintegral_mono_ae
        apply ae_restrict_of_ae
        filter_upwards [hPB1,hPB2] with x h1 h2
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (actualDoobMax_ge ν filt F N (n j) (hn j) x)
          (actualDoobMax_ge η filt G N (n j) (hn j) x) h2.1 (actualDoobMax_nonneg ν filt F N x))
          (Real.rpow_nonneg (σ x).coe_nonneg _)
  have hsplit :
      (∫⁻ x,ENNReal.ofReal (actualSparseAveraging μ filt n A f x*g x) ∂μ)=
        ∑ j:ι,∫⁻ x in A j,ENNReal.ofReal (L j x*g x) ∂μ := by
    have he : (fun x=>ENNReal.ofReal (actualSparseAveraging μ filt n A f x*g x))=ᵐ[μ]
        fun x=>∑ j:ι,(A j).indicator (fun x=>ENNReal.ofReal (L j x*g x)) x := by
      filter_upwards [ae_all_iff.mpr hL0] with x hx
      have hh (j:ι) : 0≤(A j).indicator (L j) x*g x :=
        mul_nonneg (by by_cases H : x∈A j <;> simp [H,hx j]) (hg0 x)
      unfold actualSparseAveraging
      rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun j _=>hh j)]
      apply Finset.sum_congr rfl
      intro j _
      by_cases H : x∈A j <;> simp [H,L]
    rw [lintegral_congr_ae he,lintegral_finsetSum (f:=fun j=> (A j).indicator (fun x=>ENNReal.ofReal (L j x*g x))) (Finset.univ)
      (fun j _=>(ENNReal.measurable_ofReal.comp ((hLmeas j).mul hgm)).indicator (filt.le (n j) _ (hA j)))]
    apply Finset.sum_congr rfl
    intro j _
    exact lintegral_indicator (filt.le (n j) _ (hA j)) _
  change (∫⁻ x,ENNReal.ofReal (actualSparseAveraging μ filt n A f x*g x) ∂μ)≤_
  rw [hsplit]
  calc
    _ ≤ ∑ j:ι,ENNReal.ofReal C*(∫⁻ x in E j,Z x ∂μ) := Finset.sum_le_sum (fun j _=>hnode j)
    _ = ENNReal.ofReal C*(∑ j:ι,∫⁻ x in E j,Z x ∂μ) := by rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal C*(∫⁻ x,Z x ∂μ) := by
      apply mul_le_mul_right
      rw [←tsum_fintype (L:=.unconditional ι),←lintegral_iUnion hE hd Z]
      exact setLIntegral_le_lintegral _ _
    _ ≤ _ := mul_le_mul_right (actual_weighted_doob_holder μ filt σ w hσ hw hσp hwp
       (by linarith : 1<p) hdual F G hFm hGm hF hG hFn hGn N) _

end
end R256.Actual

end

/-! ## R256.ActualPositiveDuality -/

@[expose] public section

/-! Quantitative Lp extraction from genuine nonnegative bounded test
pairings, without assuming that the output already lies in Lp. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω]

theorem actual_positive_Lp_from_pairing (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Ω→ℝ) (hSm : Measurable S) (hSn : ∀ x,0≤S x)
    {p r : ℝ} (hpq : p.HolderConjugate r) (B : ℝ≥0∞)
    (hpair : ∀ G : Ω→ℝ,Measurable G→(∀ x,0≤G x)→(∃ T:ℝ,∀ x,G x≤T)→
      (∫⁻ x,ENNReal.ofReal (S x*G x) ∂μ)≤B*(∫⁻ x,ENNReal.ofReal (G x^r) ∂μ)^(1/r)) :
    (∫⁻ x,ENNReal.ofReal (S x^p) ∂μ)^(1/p)≤B := by
  have hp := hpq.pos
  have hr := hpq.symm.pos
  have hp1 := hpq.lt
  have hpr : p-1>0 := by linarith
  let U := fun (n:ℕ) x=>min (S x) (n:ℝ)
  let I := fun n:ℕ=>∫⁻ x,ENNReal.ofReal (U n x^p) ∂μ
  have hU0 (n:ℕ) (x:Ω) : 0≤U n x := le_min (hSn x) (Nat.cast_nonneg n)
  have hUm (n:ℕ) : Measurable (U n) := hSm.min measurable_const
  have hI (n:ℕ) : I n≤B^p := by
    let H := fun x=>U n x^(p-1)
    have hHm : Measurable H := (hUm n).pow_const _
    have hHn (x : Ω) : 0≤H x := Real.rpow_nonneg (hU0 n x) _
    have hHb : ∃ T:ℝ,∀ x,H x≤T :=
      ⟨(n:ℝ)^(p-1),fun x=>Real.rpow_le_rpow (hU0 n x) (min_le_right _ _) hpr.le⟩
    have hpow : (p-1)*r=p := by
      have hh := hpq.inv_add_inv_eq_one
      field_simp at hh ⊢
      nlinarith
    have hHp (x:Ω) : H x^r=U n x^p := by
      dsimp [H]; rw [←Real.rpow_mul (hU0 n x),hpow]
    have hIpair := hpair H hHm hHn hHb
    simp_rw [hHp] at hIpair
    have hLower : I n≤∫⁻ x,ENNReal.ofReal (S x*H x) ∂μ := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      have hEq : U n x^p=U n x*H x := by
        dsimp [H]
        by_cases H0 : U n x=0
        · simp [H0,Real.zero_rpow hp.ne']
        · nth_rewrite 2 [←Real.rpow_one (U n x)]
          rw [←Real.rpow_add (lt_of_le_of_ne (hU0 n x) (Ne.symm H0)),show 1+(p-1)=p by ring]
      rw [hEq]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hHn x)
    have hL : I n≤B*(I n)^(1/r) := hLower.trans hIpair
    have hIfin : I n≠⊤ := by
      apply ne_of_lt
      calc
        _ ≤ ∫⁻ x,ENNReal.ofReal ((n:ℝ)^p) ∂μ :=
          lintegral_mono (fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hU0 n x) (min_le_right _ _) hp.le))
        _ < ⊤ := by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
    by_cases hIz : I n=0
    · simp [hIz]
    · have hsplit : I n=(I n)^(1/p)*(I n)^(1/r) := by
        rw [←ENNReal.rpow_add _ _ hIz hIfin,one_div,one_div,hpq.inv_add_inv_eq_one,ENNReal.rpow_one]
      nth_rewrite 1 [hsplit] at hL
      have H := (ENNReal.mul_le_mul_iff_left
        (ne_of_gt (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hIz) (by positivity)))
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hIfin)).1 hL
      have HH := ENNReal.rpow_le_rpow H hp.le
      rwa [←ENNReal.rpow_mul,show 1/p*p=1 by field_simp,ENNReal.rpow_one] at HH
  have hmono : Monotone (fun n:ℕ=>fun x=>ENNReal.ofReal (U n x^p)) := by
    intro n k hnk x
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hU0 n x)
      (min_le_min le_rfl (by exact_mod_cast hnk)) hp.le)
  have hlim (x:Ω) : (⨆ n:ℕ,ENNReal.ofReal (U n x^p))=ENNReal.ofReal (S x^p) := by
    apply le_antisymm (iSup_le (fun n=>ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (hU0 n x) (min_le_left _ _) hp.le)))
    obtain ⟨n,hn⟩ := exists_nat_ge (S x)
    apply le_iSup_of_le n
    change ENNReal.ofReal (S x^p)≤ENNReal.ofReal ((min (S x) (n:ℝ))^p)
    rw [min_eq_left hn]
  have hmoment : (∫⁻ x,ENNReal.ofReal (S x^p) ∂μ)≤B^p := by
    simp_rw [←hlim]
    rw [lintegral_iSup (f:=fun n x=>ENNReal.ofReal (U n x^p)) (fun n=>ENNReal.measurable_ofReal.comp ((hUm n).pow_const p)) hmono]
    exact iSup_le hI
  have H := ENNReal.rpow_le_rpow hmoment (by positivity : 0≤1/p)
  rwa [←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H

end
end R256.Actual

end

/-! ## R256.ActualSparseWeightedNorm -/

@[expose] public section

/-! Actual W6 positive operator norm for p≥2, on bounded relative
input F (the genuine input is Sigma*F). No boundedness of the sparse
output is presumed. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

theorem actual_sigma_negative_power_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hσp : ∀ x,0<σ x)
    (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    {p : ℝ} (hp : 2≤p) (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p)) :
    Integrable (fun x=>(σ x:ℝ)^(2-p)) μ := by
  apply ((integrable_const (1:ℝ)).add hwi).mono'
    ((hσ.coe_nnreal_real.pow_const _).aestronglyMeasurable)
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (σ x).coe_nonneg _)]
  change (σ x:ℝ)^(2-p)≤1+(w x:ℝ)
  by_cases H : 1≤(σ x:ℝ)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos H (by linarith)).trans (le_add_of_nonneg_right (w x).coe_nonneg)
  · rw [hdual]
    exact (Real.rpow_le_rpow_of_exponent_ge (by exact_mod_cast hσp x) (le_of_not_ge H) (by linarith)).trans
      (le_add_of_nonneg_left (by norm_num))

theorem actualSparseAveraging_measurable {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (filt : Filtration ℕ m0) (n : ι→ℕ) (A : ι→Set Ω)
    (hA : ∀ j,MeasurableSet[filt (n j)] (A j)) (f : Ω→ℝ) :
    Measurable (actualSparseAveraging μ filt n A f) := by
  unfold actualSparseAveraging
  exact Finset.measurable_sum _ (fun j _=>(stronglyMeasurable_condExp.mono (filt.le (n j))).measurable.indicator
      (filt.le (n j) _ (hA j)))

theorem actualSparseAveraging_nonneg_ae {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (filt : Filtration ℕ m0) (n : ι→ℕ) (A : ι→Set Ω)
    (f : Ω→ℝ) (hn : ∀ x,0≤f x) : 0≤ᵐ[μ] actualSparseAveraging μ filt n A f := by
  have H (j:ι) : ∀ᵐ x ∂μ,0≤μ[f|filt (n j)] x := condExp_nonneg (Eventually.of_forall hn)
  filter_upwards [ae_all_iff.mpr H] with x hx
  change 0≤actualSparseAveraging μ filt n A f x
  unfold actualSparseAveraging
  apply Finset.sum_nonneg
  intro j _
  by_cases h : x∈A j <;> simp [h,hx j]

theorem actual_nonneg_weighted_pair (μ : Measure Ω) (w : Ω→ℝ≥0) (hw : Measurable w)
    (S G : Ω→ℝ) (hSm : Measurable S) (hGm : Measurable G) (hGn : ∀ x,0≤G x) :
    (∫⁻ x,ENNReal.ofReal (max 0 (S x)*G x) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))=
      ∫⁻ x,ENNReal.ofReal (S x*((w x:ℝ)*G x)) ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul μ (f:=fun x=>(w x:ℝ≥0∞))
    (g:=fun x=>ENNReal.ofReal (max 0 (S x)*G x)) hw.coe_nnreal_ennreal
    (ENNReal.measurable_ofReal.comp ((measurable_const.max hSm).mul hGm))]
  apply lintegral_congr
  intro x
  change (w x:ℝ≥0∞)*ENNReal.ofReal (max 0 (S x)*G x)=_
  rw [←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_mul (w x).coe_nonneg]
  by_cases H : 0≤S x
  · rw [max_eq_right H]; congr 1; ring
  · rw [max_eq_left (le_of_not_ge H),zero_mul,mul_zero,ENNReal.ofReal_zero,eq_comm,ENNReal.ofReal_eq_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge H) (mul_nonneg (w x).coe_nonneg (hGn x))

/-- All actual p≥2 finite sparse masks: the output of the positive
averaging operator, truncated only on its exceptional null set, has
the A_p-linear bound, with bounded nonnegative relative input. -/
theorem actual_sparse_weighted_norm_pge2_bounded {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (N : ℕ) (n : ι→ℕ) (hn : ∀ j,n j≤N)
    (A E : ι→Set Ω) (hA : ∀ j,MeasurableSet[filt (n j)] (A j))
    (hE : ∀ j,MeasurableSet (E j)) (hEA : ∀ j,E j⊆A j)
    (hd : Pairwise (Function.onFun Disjoint E))
    (hbudget : ∀ j,∀ D : Set Ω,MeasurableSet[filt (n j)] D→(1/2:ℝ≥0∞)*μ (D∩A j)≤μ (D∩E j))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    [IsFiniteMeasure (μ.withDensity (fun x=>(σ x:ℝ≥0∞)))]
    [IsFiniteMeasure (μ.withDensity (fun x=>(w x:ℝ≥0∞)))]
    {p Q T : ℝ} (hp : 2≤p) (hQ : 0≤Q) (hT : 0≤T)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : ∀ k≤N,∀ᵐ x ∂μ,μ[fun x=>(w x:ℝ)|filt k] x *
      (μ[fun x=>(σ x:ℝ)|filt k] x)^(p-1)≤Q)
    (F : Ω→ℝ) (hFm : Measurable F)
    (hF : Integrable F (μ.withDensity (fun x=>(σ x:ℝ≥0∞))))
    (hFn : ∀ x,0≤F x) (hFb : ∀ x,F x≤T) :
    (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A (fun x=>(σ x:ℝ)*F x) x))^p)
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      ENNReal.ofReal ((2:ℝ)^(p-1)*Q)*
      (ENNReal.ofReal (actualDoobFactor p)*(∫⁻ x,ENNReal.ofReal (F x^p)
        ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞))))^(1/p)*
      (ENNReal.ofReal (actualDoobFactor (p/(p-1))))^(1/(p/(p-1))) := by
  let ν := μ.withDensity (fun x=>(σ x:ℝ≥0∞))
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let f := fun x=>(σ x:ℝ)*F x
  let S := actualSparseAveraging μ filt n A f
  let r := p/(p-1)
  have hp1 : 1<p := by linarith
  have hpq : p.HolderConjugate r := Real.HolderConjugate.conjExponent hp1
  have hr0 := hpq.symm.pos
  have hpow := actual_sigma_negative_power_integrable μ σ w hσ hσp hwi hp hdual
  let C := ENNReal.ofReal ((2:ℝ)^(p-1)*Q)*
      (ENNReal.ofReal (actualDoobFactor p)*(∫⁻ x,ENNReal.ofReal (F x^p) ∂ν))^(1/p)*
      (ENNReal.ofReal (actualDoobFactor r))^(1/r)
  have hSm := actualSparseAveraging_measurable μ filt n A hA f
  change (∫⁻ x,ENNReal.ofReal ((max 0 (S x))^p) ∂η)^(1/p)≤C
  apply actual_positive_Lp_from_pairing η (fun x=>max 0 (S x))
    (measurable_const.max hSm) (fun x=>le_max_left _ _) hpq C
  intro G hGm hGn hGb
  obtain ⟨T',hGb'⟩ := hGb
  let T'' := max T (max 0 T')
  have hT'' : 0≤T'' := (le_max_left _ _).trans (le_max_right _ _)
  have hGbound (x:Ω) : G x≤T'' := (hGb' x).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hFbound (x:Ω) : F x≤T'' := (hFb x).trans (le_max_left _ _)
  have hGi : Integrable G η := (integrable_const T'').mono' hGm.aestronglyMeasurable
    (Eventually.of_forall (fun x=>by rw [Real.norm_of_nonneg (hGn x)];exact hGbound x))
  rw [actual_nonneg_weighted_pair μ w hw S G hSm hGm hGn]
  have H := actual_sparse_weighted_family_pge2 μ filt N n hn A E hA hE hEA hd hbudget σ w hσ hw
    hσp hwp hσi hwi hp hQ hT'' hpow hdual hAp F G hFm hGm hF hGi hFn hGn hFbound hGbound
  apply H.trans
  change ENNReal.ofReal ((2:ℝ)^(p-1)*Q)*
    ((ENNReal.ofReal (actualDoobFactor p)*(∫⁻ x,ENNReal.ofReal (F x^p) ∂ν))^(1/p)*
      (ENNReal.ofReal (actualDoobFactor r)*(∫⁻ x,ENNReal.ofReal (G x^r) ∂η))^(1/r))≤
    C*(∫⁻ x,ENNReal.ofReal (G x^r) ∂η)^(1/r)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/r)]
  dsimp [C]
  rw [←mul_assoc,←mul_assoc]

end
end R256.Actual

end

/-! ## R256.ActualSparseDualExponent -/

@[expose] public section

/-! Symmetry of the actual original-filtration sparse pairing, and
the exact dual-weight characteristic transfer for 1<p<2. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

theorem actual_sparse_pairing_sum {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (filt : Filtration ℕ m0) (n : ι→ℕ) (A : ι→Set Ω)
    (hA : ∀ j,MeasurableSet[filt (n j)] (A j))
    (f g : Ω→ℝ) (hgm : AEMeasurable g μ) (hfn : ∀ x,0≤f x) (hgn : ∀ x,0≤g x) :
    (∫⁻ x,ENNReal.ofReal (actualSparseAveraging μ filt n A f x*g x) ∂μ)=
      ∑ j:ι,∫⁻ x in A j,ENNReal.ofReal (μ[f|filt (n j)] x*g x) ∂μ := by
  let L := fun j=>μ[f|filt (n j)]
  have hL0 (j:ι) : ∀ᵐ x ∂μ,0≤L j x := condExp_nonneg (Eventually.of_forall hfn)
  have hLmeas (j:ι) : Measurable (L j) := (stronglyMeasurable_condExp.mono (filt.le (n j))).measurable
  have he : (fun x=>ENNReal.ofReal (actualSparseAveraging μ filt n A f x*g x))=ᵐ[μ]
      fun x=>∑ j:ι,(A j).indicator (fun x=>ENNReal.ofReal (L j x*g x)) x := by
    filter_upwards [ae_all_iff.mpr hL0] with x hx
    have hh (j:ι) : 0≤(A j).indicator (L j) x*g x :=
      mul_nonneg (by by_cases H : x∈A j <;> simp [H,hx j]) (hgn x)
    unfold actualSparseAveraging
    rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun j _=>hh j)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases H : x∈A j <;> simp [H,L]
  rw [lintegral_congr_ae he,lintegral_finsetSum' (f:=fun j=>(A j).indicator (fun x=>ENNReal.ofReal (L j x*g x)))
    (Finset.univ) (fun j _=>(((hLmeas j).aemeasurable.mul hgm).ennreal_ofReal).indicator (filt.le (n j) _ (hA j)))]
  apply Finset.sum_congr rfl
  intro j _
  exact lintegral_indicator (filt.le (n j) _ (hA j)) _

theorem actual_sparse_pairing_symm {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0) (n : ι→ℕ) (A : ι→Set Ω)
    (hA : ∀ j,MeasurableSet[filt (n j)] (A j))
    (f g : Ω→ℝ) (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hfn : ∀ x,0≤f x) (hgn : ∀ x,0≤g x) :
    (∫⁻ x,ENNReal.ofReal (actualSparseAveraging μ filt n A f x*g x) ∂μ)=
      ∫⁻ x,ENNReal.ofReal (actualSparseAveraging μ filt n A g x*f x) ∂μ := by
  rw [actual_sparse_pairing_sum μ filt n A hA f g hgi.aestronglyMeasurable.aemeasurable hfn hgn,
    actual_sparse_pairing_sum μ filt n A hA g f hfi.aestronglyMeasurable.aemeasurable hgn hfn]
  apply Finset.sum_congr rfl
  intro j _
  rw [actual_sparse_node_pairing μ (filt.le (n j)) (A j) (hA j) f g hfi hgi hfn hgn,
    actual_sparse_node_pairing μ (filt.le (n j)) (A j) (hA j) g f hgi hfi hgn hfn]
  simp_rw [mul_comm]

theorem actual_dual_power_weight {p : ℝ} (hp : 1<p) {σ w : ℝ}
    (hσ : 0<σ) (hdual : w=σ^(1-p)) : σ=w^(1-p/(p-1)) := by
  have hp' : p-1≠0 := ne_of_gt (sub_pos.mpr hp)
  have H : (1-p)*(1-p/(p-1))=1 := by field_simp [hp'] <;> ring
  rw [hdual,←Real.rpow_mul hσ.le,H,Real.rpow_one]

theorem actual_Ap_dual_receiver (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ m0) (σ w : Ω→ℝ≥0)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    {p Q : ℝ} (hp : 1<p) (hQ : 0≤Q) (k : ℕ)
    (hAp : ∀ᵐ x ∂μ,μ[fun x=>(w x:ℝ)|filt k] x*(μ[fun x=>(σ x:ℝ)|filt k] x)^(p-1)≤Q) :
    ∀ᵐ x ∂μ,μ[fun x=>(σ x:ℝ)|filt k] x*(μ[fun x=>(w x:ℝ)|filt k] x)^(p/(p-1)-1)≤Q^(1/(p-1)) := by
  let S := μ[fun x=>(σ x:ℝ)|filt k]
  let W := μ[fun x=>(w x:ℝ)|filt k]
  have hS : 0≤ᵐ[μ] S := condExp_nonneg (Eventually.of_forall (fun x=>(σ x).coe_nonneg))
  have hW : 0≤ᵐ[μ] W := condExp_nonneg (Eventually.of_forall (fun x=>(w x).coe_nonneg))
  filter_upwards [hAp,hS,hW] with x hx hs hw
  change W x*S x^(p-1)≤Q at hx
  change 0≤S x at hs
  change 0≤W x at hw
  change S x*W x^(p/(p-1)-1)≤Q^(1/(p-1))
  have hp' := sub_pos.mpr hp
  have H := Real.rpow_le_rpow (mul_nonneg hw (Real.rpow_nonneg hs _)) hx (one_div_nonneg.mpr hp'.le)
  rw [Real.mul_rpow hw (Real.rpow_nonneg hs _),←Real.rpow_mul hs,
    show (p-1)*(1/(p-1))=1 by field_simp [hp'.ne'],Real.rpow_one,mul_comm] at H
  rw [show p/(p-1)-1=1/(p-1) by field_simp [hp'.ne'] <;> ring]
  exact H

theorem actual_sparse_weighted_norm_plt2_bounded {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (N : ℕ) (n : ι→ℕ) (hn : ∀ j,n j≤N)
    (A E : ι→Set Ω) (hA : ∀ j,MeasurableSet[filt (n j)] (A j))
    (hE : ∀ j,MeasurableSet (E j)) (hEA : ∀ j,E j⊆A j)
    (hd : Pairwise (Function.onFun Disjoint E))
    (hbudget : ∀ j,∀ D : Set Ω,MeasurableSet[filt (n j)] D→(1/2:ℝ≥0∞)*μ (D∩A j)≤μ (D∩E j))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    [IsFiniteMeasure (μ.withDensity (fun x=>(σ x:ℝ≥0∞)))]
    [IsFiniteMeasure (μ.withDensity (fun x=>(w x:ℝ≥0∞)))]
    {p Q T : ℝ} (hp1 : 1<p) (hp2 : p<2) (hQ : 0≤Q) (hT : 0≤T)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : ∀ k≤N,∀ᵐ x ∂μ,μ[fun x=>(w x:ℝ)|filt k] x *
      (μ[fun x=>(σ x:ℝ)|filt k] x)^(p-1)≤Q)
    (F : Ω→ℝ) (hFm : Measurable F)
    (hF : Integrable F (μ.withDensity (fun x=>(σ x:ℝ≥0∞))))
    (hFn : ∀ x,0≤F x) (hFb : ∀ x,F x≤T) :
    (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A (fun x=>(σ x:ℝ)*F x) x))^p)
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      ENNReal.ofReal ((2:ℝ)^(p/(p-1)-1)*Q^(1/(p-1)))*
      (ENNReal.ofReal (actualDoobFactor p)*(∫⁻ x,ENNReal.ofReal (F x^p)
        ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞))))^(1/p)*
      (ENNReal.ofReal (actualDoobFactor (p/(p-1))))^(1/(p/(p-1))) := by
  let ν := μ.withDensity (fun x=>(σ x:ℝ≥0∞))
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let f := fun x=>(σ x:ℝ)*F x
  let S := actualSparseAveraging μ filt n A f
  let r := p/(p-1)
  have hpq : p.HolderConjugate r := Real.HolderConjugate.conjExponent hp1
  have hr0 := hpq.symm.pos
  have hp' : 0<p-1 := sub_pos.mpr hp1
  have hr2 : 2≤r := (le_div_iff₀ hp').2 (by linarith)
  have hrp : r/(r-1)=p := by
    have H : r-1=1/(p-1) := by dsimp [r]; field_simp [hp'.ne'] <;> ring
    rw [H]
    dsimp [r]
    field_simp [hp'.ne']
  let Q' := Q^(1/(p-1))
  have hQ' : 0≤Q' := Real.rpow_nonneg hQ _
  have hdual' (x : Ω) : (σ x:ℝ)=(w x:ℝ)^(1-r) :=
    actual_dual_power_weight hp1 (by exact_mod_cast hσp x) (hdual x)
  have hpow := actual_sigma_negative_power_integrable μ w σ hw hwp hσi hr2 hdual'
  have hAp' (k : ℕ) (hk : k≤N) :
      ∀ᵐ x ∂μ,μ[fun x=>(σ x:ℝ)|filt k] x*(μ[fun x=>(w x:ℝ)|filt k] x)^(r-1)≤Q' :=
    actual_Ap_dual_receiver μ filt σ w hσi hwi hp1 hQ k (hAp k hk)
  let C := ENNReal.ofReal ((2:ℝ)^(r-1)*Q')*
      (ENNReal.ofReal (actualDoobFactor p)*(∫⁻ x,ENNReal.ofReal (F x^p) ∂ν))^(1/p)*
      (ENNReal.ofReal (actualDoobFactor r))^(1/r)
  have hSm := actualSparseAveraging_measurable μ filt n A hA f
  have hfi : Integrable f μ := (integrable_withDensity_iff_integrable_smul hσ).mp hF
  have hf0 (x : Ω) : 0≤f x := mul_nonneg (σ x).coe_nonneg (hFn x)
  change (∫⁻ x,ENNReal.ofReal ((max 0 (S x))^p) ∂η)^(1/p)≤C
  apply actual_positive_Lp_from_pairing η (fun x=>max 0 (S x))
    (measurable_const.max hSm) (fun x=>le_max_left _ _) hpq C
  intro G hGm hGn hGb
  obtain ⟨T',hGb'⟩ := hGb
  let T'' := max T (max 0 T')
  have hT'' : 0≤T'' := (le_max_left _ _).trans (le_max_right _ _)
  have hGbound (x:Ω) : G x≤T'' := (hGb' x).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hFbound (x:Ω) : F x≤T'' := (hFb x).trans (le_max_left _ _)
  have hGi : Integrable G η := (integrable_const T'').mono' hGm.aestronglyMeasurable
    (Eventually.of_forall (fun x=>by rw [Real.norm_of_nonneg (hGn x)];exact hGbound x))
  let g := fun x=>(w x:ℝ)*G x
  have hgi : Integrable g μ := (integrable_withDensity_iff_integrable_smul hw).mp hGi
  have hg0 (x : Ω) : 0≤g x := mul_nonneg (w x).coe_nonneg (hGn x)
  rw [actual_nonneg_weighted_pair μ w hw S G hSm hGm hGn]
  change (∫⁻ x,ENNReal.ofReal (actualSparseAveraging μ filt n A f x*g x) ∂μ)≤_
  rw [actual_sparse_pairing_symm μ filt n A hA f g hfi hgi hf0 hg0]
  have H := actual_sparse_weighted_family_pge2 μ filt N n hn A E hA hE hEA hd hbudget w σ hw hσ
    hwp hσp hwi hσi hr2 hQ' hT'' hpow hdual' hAp' G F hGm hFm hGi hF hGn hFn hGbound hFbound
  apply H.trans
  rw [hrp]
  change ENNReal.ofReal ((2:ℝ)^(r-1)*Q')*
    ((ENNReal.ofReal (actualDoobFactor r)*(∫⁻ x,ENNReal.ofReal (G x^r) ∂η))^(1/r)*
      (ENNReal.ofReal (actualDoobFactor p)*(∫⁻ x,ENNReal.ofReal (F x^p) ∂ν))^(1/p))≤
    C*(∫⁻ x,ENNReal.ofReal (G x^r) ∂η)^(1/r)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/r)]
  dsimp [C]
  exact le_of_eq (by ac_rfl)


end
end R256.Actual

end

/-! ## R256.ActualCondExpMonotone -/

@[expose] public section

/-! Genuine positive conditional-expectation monotone convergence
for finite real integrable limits. No assumption that the chosen
versions converge on a sample-dependent exceptional set. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} {m m0 : MeasurableSpace Ω}

theorem actual_condExp_pos_mono_limit (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (f : ℕ→Ω→ℝ) (g : Ω→ℝ)
    (hfi : ∀ n,Integrable (f n) μ) (hgi : Integrable g μ)
    (hfn : ∀ n x,0≤f n x) (hgn : ∀ x,0≤g x)
    (hfmono : ∀ x,Monotone (fun n=>f n x)) (hfle : ∀ n x,f n x≤g x)
    (hflim : ∀ᵐ x ∂μ,(⨆ n:ℕ,ENNReal.ofReal (f n x))=ENNReal.ofReal (g x)) :
    (fun x=>⨆ n:ℕ,ENNReal.ofReal (μ[f n|m] x))=ᵐ[μ] fun x=>ENNReal.ofReal (μ[g|m] x) := by
  let U := fun n x=>ENNReal.ofReal (μ[f n|m] x)
  let V := fun x=>ENNReal.ofReal (μ[g|m] x)
  have hUn (n:ℕ) : 0≤ᵐ[μ] μ[f n|m] := condExp_nonneg (Eventually.of_forall (hfn n))
  have hVn : 0≤ᵐ[μ] μ[g|m] := condExp_nonneg (Eventually.of_forall hgn)
  have hUm (n:ℕ) : Measurable[m0] (U n) := ENNReal.measurable_ofReal.comp
    (stronglyMeasurable_condExp.mono hm).measurable
  have hVm : Measurable[m0] V := ENNReal.measurable_ofReal.comp
    (stronglyMeasurable_condExp.mono hm).measurable
  have hUmono (n:ℕ) : ∀ᵐ x ∂μ,U n x≤U (n+1) x := by
    filter_upwards [condExp_mono (m:=m) (hfi n) (hfi (n+1))
      (Eventually.of_forall (fun x=>hfmono x (Nat.le_succ n)))] with x hx
    exact ENNReal.ofReal_le_ofReal hx
  have hUV (n:ℕ) : ∀ᵐ x ∂μ,U n x≤V x := by
    filter_upwards [condExp_mono (m:=m) (hfi n) hgi (Eventually.of_forall (hfle n))] with x hx
    exact ENNReal.ofReal_le_ofReal hx
  have hsup : (fun x=>⨆ n,U n x)≤ᵐ[μ] V := by
    filter_upwards [ae_all_iff.mpr hUV] with x hx using iSup_le hx
  have hIntegral (n:ℕ) : (∫⁻ x,U n x ∂μ)=∫⁻ x,ENNReal.ofReal (f n x) ∂μ := by
    rw [←ofReal_integral_eq_lintegral_ofReal integrable_condExp (hUn n),
      ←ofReal_integral_eq_lintegral_ofReal (hfi n) (Eventually.of_forall (hfn n)),integral_condExp hm]
  have hVI : (∫⁻ x,V x ∂μ)=∫⁻ x,ENNReal.ofReal (g x) ∂μ := by
    rw [←ofReal_integral_eq_lintegral_ofReal integrable_condExp hVn,
      ←ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hgn),integral_condExp hm]
  have hI : (∫⁻ x,⨆ n,U n x ∂μ)=∫⁻ x,V x ∂μ := by
    rw [lintegral_iSup_ae hUm hUmono]
    simp_rw [hIntegral]
    rw [←lintegral_iSup' (fun n=>(hfi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (Eventually.of_forall (fun x n k hnk=>ENNReal.ofReal_le_ofReal (hfmono x hnk)))]
    exact (lintegral_congr_ae hflim).trans hVI.symm
  apply ae_eq_of_ae_le_of_lintegral_le hsup
  · rw [hI,←ofReal_integral_eq_lintegral_ofReal integrable_condExp hVn]
    exact ENNReal.ofReal_ne_top
  · exact hVm.aemeasurable
  · exact hI.symm.le

end
end R256.Actual

end

/-! ## R256.ActualSparseMonotone -/

@[expose] public section

/-! Actual finite sparse averaging respects monotone limits of true
nonnegative integrable terminal inputs. Thus the finite-density
weighted W6 bounded-receiver result can pass to arbitrary
integrable relative input, without assuming output integrability. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

theorem actual_sparseAveraging_mono_limit {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0) (n : ι→ℕ) (A : ι→Set Ω)
    (f : ℕ→Ω→ℝ) (g : Ω→ℝ) (hfi : ∀ k,Integrable (f k) μ) (hgi : Integrable g μ)
    (hfn : ∀ k x,0≤f k x) (hgn : ∀ x,0≤g x)
    (hfmono : ∀ x,Monotone (fun k=>f k x)) (hfle : ∀ k x,f k x≤g x)
    (hflim : ∀ᵐ x ∂μ,(⨆ k:ℕ,ENNReal.ofReal (f k x))=ENNReal.ofReal (g x)) :
    ∀ᵐ x ∂μ,Monotone (fun k=>ENNReal.ofReal (actualSparseAveraging μ filt n A (f k) x)) ∧
      (⨆ k:ℕ,ENNReal.ofReal (actualSparseAveraging μ filt n A (f k) x))=
        ENNReal.ofReal (actualSparseAveraging μ filt n A g x) := by
  let L := fun j k=>μ[f k|filt (n j)]
  let R := fun j=>μ[g|filt (n j)]
  have hL0 (j:ι) (k:ℕ) : ∀ᵐ x ∂μ,0≤L j k x := condExp_nonneg (Eventually.of_forall (hfn k))
  have hR0 (j:ι) : ∀ᵐ x ∂μ,0≤R j x := condExp_nonneg (Eventually.of_forall hgn)
  have hLmono (j:ι) (k:ℕ) : ∀ᵐ x ∂μ,L j k x≤L j (k+1) x :=
    condExp_mono (hfi k) (hfi (k+1)) (Eventually.of_forall (fun x=>hfmono x (Nat.le_succ k)))
  have hCL (j:ι) := actual_condExp_pos_mono_limit μ (filt.le (n j)) f g hfi hgi hfn hgn hfmono hfle hflim
  filter_upwards [ae_all_iff.mpr (fun j=>ae_all_iff.mpr (hL0 j)),ae_all_iff.mpr hR0,
    ae_all_iff.mpr (fun j=>ae_all_iff.mpr (hLmono j)),ae_all_iff.mpr hCL] with x h0 hr0 hmon hlim
  let d := fun j k=>ENNReal.ofReal ((A j).indicator (L j k) x)
  let e := fun j=>ENNReal.ofReal ((A j).indicator (R j) x)
  have hdmono (j:ι) : Monotone (d j) := by
    apply monotone_nat_of_le_succ
    intro k
    by_cases H : x∈A j
    · simp [d,H,hmon j k,ENNReal.ofReal_le_ofReal (hmon j k)]
    · simp [d,H]
  have he (j:ι) : (⨆ k,d j k)=e j := by
    by_cases H : x∈A j
    · simp only [d,e,indicator_of_mem H]; exact hlim j
    · simp [d,e,H]
  have hAeq (k : ℕ) : ENNReal.ofReal (actualSparseAveraging μ filt n A (f k) x)=∑ j:ι,d j k := by
    unfold actualSparseAveraging
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>by by_cases H : x∈A j <;> simp [H,h0 j k,L])]
  have hBeq : ENNReal.ofReal (actualSparseAveraging μ filt n A g x)=∑ j:ι,e j := by
    unfold actualSparseAveraging
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>by by_cases H : x∈A j <;> simp [H,hr0 j,R])]
  simp_rw [hAeq,hBeq]
  constructor
  · intro a b hab
    exact Finset.sum_le_sum (fun j _=>hdmono j hab)
  · rw [←ENNReal.finsetSum_iSup_of_monotone hdmono]
    simp_rw [he]

theorem actual_ennreal_rpow_iSup_pos (f : ℕ→ℝ≥0∞) {p : ℝ} (hp : 0<p) :
    (⨆ k,f k)^p=⨆ k,(f k)^p := by
  apply le_antisymm
  · have H : (⨆ k,f k)≤(⨆ k,(f k)^p)^(1/p) := by
      apply iSup_le
      intro k
      have h := ENNReal.rpow_le_rpow (le_iSup (fun k=>(f k)^p) k) (by positivity : 0≤1/p)
      rwa [←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at h
    have H' := ENNReal.rpow_le_rpow H hp.le
    rwa [←ENNReal.rpow_mul,show 1/p*p=1 by field_simp,ENNReal.rpow_one] at H'
  · exact iSup_le (fun k=>ENNReal.rpow_le_rpow (le_iSup f k) hp.le)

theorem actual_sparseAveraging_moment_limit {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Ω) (hν : ν≪μ)
    (filt : Filtration ℕ m0) (n : ι→ℕ) (A : ι→Set Ω) (hA : ∀ j,MeasurableSet[filt (n j)] (A j))
    (f : ℕ→Ω→ℝ) (g : Ω→ℝ) (hfi : ∀ k,Integrable (f k) μ) (hgi : Integrable g μ)
    (hfn : ∀ k x,0≤f k x) (hgn : ∀ x,0≤g x)
    (hfmono : ∀ x,Monotone (fun k=>f k x)) (hfle : ∀ k x,f k x≤g x)
    (hflim : ∀ᵐ x ∂μ,(⨆ k:ℕ,ENNReal.ofReal (f k x))=ENNReal.ofReal (g x))
    {p : ℝ} (hp : 0<p) :
    (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A g x))^p) ∂ν)=
      ⨆ k:ℕ,∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A (f k) x))^p) ∂ν := by
  let S := fun k=>actualSparseAveraging μ filt n A (f k)
  let T := actualSparseAveraging μ filt n A g
  let V := fun k x=>ENNReal.ofReal (S k x)^p
  have hce : ∀ᵐ x ∂ν,Monotone (fun k=>ENNReal.ofReal (S k x)) ∧
      (⨆ k:ℕ,ENNReal.ofReal (S k x))=ENNReal.ofReal (T x) := hν.ae_le (actual_sparseAveraging_mono_limit μ filt n A f g hfi hgi hfn hgn hfmono hfle hflim)
  have he (a:ℝ) : ENNReal.ofReal ((max 0 a)^p)=ENNReal.ofReal a^p := by
    rw [←ENNReal.ofReal_rpow_of_nonneg (le_max_left _ _) hp.le]
    congr 1
    by_cases H : 0≤a
    · rw [max_eq_right H]
    · rw [max_eq_left (le_of_not_ge H),ENNReal.ofReal_zero,ENNReal.ofReal_eq_zero.mpr (le_of_not_ge H)]
  simp_rw [he]
  have hVm (k:ℕ) : Measurable (V k) :=
    (ENNReal.measurable_ofReal.comp (actualSparseAveraging_measurable μ filt n A hA (f k))).pow_const _
  have hmono : ∀ᵐ x ∂ν,Monotone (fun k=>V k x) := hce.mono (fun x hx a b hab=>
    ENNReal.rpow_le_rpow (hx.1 hab) hp.le)
  rw [←lintegral_iSup' (fun k=>(hVm k).aemeasurable) hmono]
  apply lintegral_congr_ae
  filter_upwards [hce] with x hx
  change ENNReal.ofReal (T x)^p=(⨆ k:ℕ,ENNReal.ofReal (S k x)^p)
  rw [←hx.2,actual_ennreal_rpow_iSup_pos _ hp]

end
end R256.Actual

end

/-! ## R256.ActualSparseFiniteWeight -/

@[expose] public section

/-! Actual finite-density W6 at every 1<p<∞, arbitrary nonnegative
integrable relative input, independent of horizon/cardinality. The
bounded-input theorem is extended by actual monotone conditional
expectations and finite sparse averaging. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

def actualSparseApScale (p Q : ℝ) : ℝ :=
  if 2≤p then (2:ℝ)^(p-1)*Q else (2:ℝ)^(p/(p-1)-1)*Q^(1/(p-1))

def actualSparseFactor (p Q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (actualSparseApScale p Q)*
  (ENNReal.ofReal (actualDoobFactor p))^(1/p)*
  (ENNReal.ofReal (actualDoobFactor (p/(p-1))))^(1/(p/(p-1)))

theorem actual_sparse_relative_trunc_extend {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (n : ι→ℕ) (A : ι→Set Ω) (hA : ∀ j,MeasurableSet[filt (n j)] (A j))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ)
    {p : ℝ} (hp : 0<p) (C : ℝ≥0∞)
    (hbounded : ∀ (F : Ω→ℝ),Measurable F→Integrable F (μ.withDensity (fun x=>(σ x:ℝ≥0∞)))→
      (∀ x,0≤F x)→(∃ T:ℝ,0≤T ∧ ∀ x,F x≤T)→
      (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A (fun x=>(σ x:ℝ)*F x) x))^p)
        ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      C*(∫⁻ x,ENNReal.ofReal (F x^p) ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞)))^(1/p))
    (F : Ω→ℝ) (hFm : Measurable F)
    (hF : Integrable F (μ.withDensity (fun x=>(σ x:ℝ≥0∞))))
    (hFn : ∀ x,0≤F x) :
    (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A (fun x=>(σ x:ℝ)*F x) x))^p)
        ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      C*(∫⁻ x,ENNReal.ofReal (F x^p) ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞)))^(1/p) := by
  let ν := μ.withDensity (fun x=>(σ x:ℝ≥0∞))
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let U := fun (k:ℕ) x=>min (F x) (k:ℝ)
  let f := fun k x=>(σ x:ℝ)*U k x
  let g := fun x=>(σ x:ℝ)*F x
  let B := C*(∫⁻ x,ENNReal.ofReal (F x^p) ∂ν)^(1/p)
  have hUm (k:ℕ) : Measurable (U k) := hFm.min measurable_const
  have hU0 (k:ℕ) (x:Ω) : 0≤U k x := le_min (hFn x) (Nat.cast_nonneg k)
  have hUi (k:ℕ) : Integrable (U k) ν :=
    hF.mono' (hUm k).aestronglyMeasurable (Eventually.of_forall (fun x=>by
      rw [Real.norm_of_nonneg (hU0 k x)]; exact min_le_left _ _))
  have hgi : Integrable g μ := (integrable_withDensity_iff_integrable_smul hσ).mp hF
  have hfi (k:ℕ) : Integrable (f k) μ := (integrable_withDensity_iff_integrable_smul hσ).mp (hUi k)
  have hf0 (k:ℕ) (x:Ω) : 0≤f k x := mul_nonneg (σ x).coe_nonneg (hU0 k x)
  have hg0 (x:Ω) : 0≤g x := mul_nonneg (σ x).coe_nonneg (hFn x)
  have hfmono (x:Ω) : Monotone (fun k=>f k x) := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left (min_le_min le_rfl (by exact_mod_cast hab)) (σ x).coe_nonneg
  have hfle (k:ℕ) (x:Ω) : f k x≤g x := mul_le_mul_of_nonneg_left (min_le_left _ _) (σ x).coe_nonneg
  have hlim (x:Ω) : (⨆ k:ℕ,ENNReal.ofReal (f k x))=ENNReal.ofReal (g x) := by
    apply le_antisymm (iSup_le (fun k=>ENNReal.ofReal_le_ofReal (hfle k x)))
    obtain ⟨k,hk⟩ := exists_nat_ge (F x)
    apply le_iSup_of_le k
    dsimp [f,g,U]; rw [min_eq_left hk]
  have hM := actual_sparseAveraging_moment_limit μ η (withDensity_absolutelyContinuous μ _) filt n A hA
    f g hfi hgi hf0 hg0 hfmono hfle (Eventually.of_forall hlim) hp
  have hb (k:ℕ) : (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A (f k) x))^p) ∂η)^(1/p)≤B := by
    apply (hbounded (U k) (hUm k) (hUi k) (hU0 k) ⟨k,Nat.cast_nonneg _,fun x=>min_le_right _ _⟩).trans
    apply mul_le_mul_right
    apply ENNReal.rpow_le_rpow _ (by positivity)
    apply lintegral_mono
    intro x
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hU0 k x) (min_le_left _ _) hp.le)
  have hb' (k:ℕ) : (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A (f k) x))^p) ∂η)≤B^p := by
    have H := ENNReal.rpow_le_rpow (hb k) hp.le
    rwa [←ENNReal.rpow_mul,show 1/p*p=1 by field_simp,ENNReal.rpow_one] at H
  change (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A g x))^p) ∂η)^(1/p)≤B
  rw [hM]
  have Hb := ENNReal.rpow_le_rpow (iSup_le hb') (by positivity : 0≤1/p)
  rwa [←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at Hb

/-- Finite positive weights, arbitrary integrable nonnegative relative
input, and the exact A_p exponent of W6, for every p>1. -/
theorem actual_sparse_weighted_norm_finite {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (N : ℕ) (n : ι→ℕ) (hn : ∀ j,n j≤N)
    (A E : ι→Set Ω) (hA : ∀ j,MeasurableSet[filt (n j)] (A j))
    (hE : ∀ j,MeasurableSet (E j)) (hEA : ∀ j,E j⊆A j)
    (hd : Pairwise (Function.onFun Disjoint E))
    (hbudget : ∀ j,∀ D : Set Ω,MeasurableSet[filt (n j)] D→(1/2:ℝ≥0∞)*μ (D∩A j)≤μ (D∩E j))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    [IsFiniteMeasure (μ.withDensity (fun x=>(σ x:ℝ≥0∞)))]
    [IsFiniteMeasure (μ.withDensity (fun x=>(w x:ℝ≥0∞)))]
    {p Q : ℝ} (hp : 1<p) (hQ : 0≤Q)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : ∀ k≤N,∀ᵐ x ∂μ,μ[fun x=>(w x:ℝ)|filt k] x*
      (μ[fun x=>(σ x:ℝ)|filt k] x)^(p-1)≤Q)
    (F : Ω→ℝ) (hFm : Measurable F)
    (hF : Integrable F (μ.withDensity (fun x=>(σ x:ℝ≥0∞))))
    (hFn : ∀ x,0≤F x) :
    (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A (fun x=>(σ x:ℝ)*F x) x))^p)
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      actualSparseFactor p Q*(∫⁻ x,ENNReal.ofReal (F x^p)
        ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞)))^(1/p) := by
  have hp0 : 0<p := by linarith
  apply actual_sparse_relative_trunc_extend μ filt n A hA σ w hσ hp0 (actualSparseFactor p Q) _ F hFm hF hFn
  intro G hGm hG hGn hGb
  obtain ⟨T,hT,hGT⟩ := hGb
  by_cases H : 2≤p
  · apply (actual_sparse_weighted_norm_pge2_bounded μ filt N n hn A E hA hE hEA hd hbudget σ w hσ hw
      hσp hwp hσi hwi H hQ hT hdual hAp G hGm hG hGn hGT).trans
    unfold actualSparseFactor actualSparseApScale
    rw [if_pos H,ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/p)]
    exact le_of_eq (by ac_rfl)
  · apply (actual_sparse_weighted_norm_plt2_bounded μ filt N n hn A E hA hE hEA hd hbudget σ w hσ hw
      hσp hwp hσi hwi hp (lt_of_not_ge H) hQ hT hdual hAp G hGm hG hGn hGT).trans
    unfold actualSparseFactor actualSparseApScale
    rw [if_neg H,ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/p)]
    exact le_of_eq (by ac_rfl)

end
end R256.Actual

end

/-! ## R256.ActualWeights -/

@[expose] public section

/-! Extended nonnegative conditional expectations via real bounded truncations.
This avoids the convention that ordinary Bochner conditional expectation is zero
for a nonintegrable function; weights need not be globally integrable. -/
namespace R256.Actual
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory

variable {Ω : Type*} [m0 : MeasurableSpace Ω]

noncomputable def truncWeight (w : Ω→ℝ≥0∞) (n : ℕ) (x : Ω) : ℝ :=
  (min (w x) n).toReal

noncomputable def positiveCondExp (μ : Measure Ω) (m : MeasurableSpace Ω)
    (w : Ω→ℝ≥0∞) (x : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (μ[truncWeight w n|m] x)

theorem truncWeight_integrable (μ : Measure Ω) [IsFiniteMeasure μ] (w : Ω→ℝ≥0∞)
    (hw : Measurable w) (n : ℕ) : Integrable (truncWeight w n) μ := by
  apply Integrable.mono' (integrable_const (n:ℝ))
    (ENNReal.measurable_toReal.comp (hw.min measurable_const)).aestronglyMeasurable
  filter_upwards [] with x
  change ‖(min (w x) (n:ℝ≥0∞)).toReal‖≤(n:ℝ)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have h := ENNReal.toReal_mono (show (n:ℝ≥0∞)≠⊤ by simp)
    (min_le_right (w x) (n:ℝ≥0∞))
  simpa using h

theorem truncWeight_mono (w : Ω→ℝ≥0∞) (n : ℕ) (x : Ω) :
    truncWeight w n x ≤ truncWeight w (n+1) x := by
  apply ENNReal.toReal_mono
  · exact ne_of_lt ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top (n+1)))
  · exact min_le_min le_rfl (by exact_mod_cast Nat.le_succ n)

theorem measurable_positiveCondExp (μ : Measure Ω) (m : MeasurableSpace Ω)
    (w : Ω→ℝ≥0∞) : Measurable[m] (@positiveCondExp Ω m0 μ m w) := by
  apply Measurable.iSup
  intro n
  exact ENNReal.measurable_ofReal.comp stronglyMeasurable_condExp.measurable

theorem truncWeight_sup (w : ℝ≥0∞) :
    (⨆ n : ℕ, ENNReal.ofReal ((min w n).toReal)) = w := by
  have hm (n : ℕ) : ENNReal.ofReal ((min w n).toReal) = min w n :=
    ENNReal.ofReal_toReal (ne_of_lt ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)))
  simp_rw [hm]
  apply le_antisymm (iSup_le (fun n=>min_le_left _ _))
  by_contra! h
  have htop : (⨆ n : ℕ, min w n) < ⊤ := h.trans_le le_top
  have hnat : (⨆ n : ℕ, min w n) < ⨆ n : ℕ, (n:ℝ≥0∞) := by rwa [ENNReal.iSup_natCast]
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp hnat
  exact not_lt_of_ge (le_iSup (fun n:ℕ=>min w n) n) (lt_min h hn)

theorem positiveCondExp_setLIntegral (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ m0) (w : Ω→ℝ≥0∞) (hw : Measurable[m0] w)
    (s : Set Ω) (hs : MeasurableSet[m] s) :
    ∫⁻ x in s, @positiveCondExp Ω m0 μ m w x ∂μ = ∫⁻ x in s, w x ∂μ := by
  letI : MeasurableSpace Ω := m0
  let g : ℕ → Ω→ℝ := truncWeight w
  have hgi (n : ℕ) := truncWeight_integrable μ w hw n
  have hgn (n : ℕ) : 0 ≤ᵐ[μ] g n := ae_of_all _ (fun x=>ENNReal.toReal_nonneg)
  have hgm (n : ℕ) : μ[g n|m] ≤ᵐ[μ] μ[g (n+1)|m] :=
    condExp_mono (hgi n) (hgi (n+1)) (ae_of_all _ (truncWeight_mono w n))
  have hmeas (n : ℕ) : Measurable (fun x=>ENNReal.ofReal (μ[g n|m] x)) :=
    ENNReal.measurable_ofReal.comp (stronglyMeasurable_condExp.mono hm).measurable
  unfold positiveCondExp
  rw [lintegral_iSup_ae (f:=fun n x=>ENNReal.ofReal (μ[g n|m] x)) hmeas
    (fun n => ae_restrict_of_ae ((hgm n).mono fun x hx=>ENNReal.ofReal_le_ofReal hx))]
  have hEq (n : ℕ) :
      ∫⁻ x in s, ENNReal.ofReal (μ[g n|m] x) ∂μ =
      ∫⁻ x in s, ENNReal.ofReal (g n x) ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae (condExp_nonneg (hgn n))),
      ← ofReal_integral_eq_lintegral_ofReal (hgi n).integrableOn (ae_restrict_of_ae (hgn n)),
      setIntegral_condExp hm (hgi n) hs]
  simp_rw [hEq]
  rw [← lintegral_iSup_ae (f:=fun n x=>ENNReal.ofReal (g n x))
    (fun n=>ENNReal.measurable_ofReal.comp (ENNReal.measurable_toReal.comp (hw.min measurable_const)))
    (fun n=>ae_of_all _ (fun x=>ENNReal.ofReal_le_ofReal (truncWeight_mono w n x)))]
  exact congrArg (fun f=>∫⁻ x in s, f x ∂μ) (funext fun x=>truncWeight_sup (w x))

noncomputable def dualWeight (p : ℝ) (w : Ω→ℝ≥0∞) : Ω→ℝ≥0∞ :=
  fun x=>w x ^ (-(1/(p-1)))

noncomputable def actualAp (p : ℝ) (μ : Measure Ω) (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (w : Ω→ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t, essSup (fun x=>positiveCondExp μ (F t) w x *
    (positiveCondExp μ (F t) (dualWeight p w) x)^(p-1)) μ

noncomputable def weightMeasure (μ : Measure Ω) (w : Ω→ℝ≥0∞) : Measure Ω := μ.withDensity w

theorem positiveCondExp_one (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ m0) :
    @positiveCondExp Ω m0 μ m (fun _ => 1) = fun _ => 1 := by
  letI : MeasurableSpace Ω := m0
  funext x
  unfold positiveCondExp truncWeight
  simp_rw [condExp_const hm]
  exact truncWeight_sup 1

theorem actualAp_one (p : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ (inferInstance : MeasurableSpace Ω)) :
    actualAp p μ F (fun _ => 1) = 1 := by
  unfold actualAp dualWeight
  simp only [ENNReal.one_rpow,positiveCondExp_one μ (F.le _),mul_one,essSup_const _ (IsProbabilityMeasure.ne_zero μ)]
  simp

end R256.Actual

end

/-! ## R256.ActualApFiniteBridge -/

@[expose] public section

/-! The genuine extended positive conditional expectation used in the
paper agrees with the ordinary Bochner conditional mean on finite
integrable weights. Consequently its actual A_p characteristic controls
the real conditional products used by W6. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped NNReal ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

theorem actual_positiveCondExp_finite_eq (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ m0) (w : Ω→ℝ≥0) (hw : Measurable[m0] w) (hwi : Integrable (fun x=>(w x:ℝ)) μ) :
    @positiveCondExp Ω m0 μ m (fun x=>(w x:ℝ≥0∞))=ᵐ[μ]
      fun x=>ENNReal.ofReal (μ[fun x=>(w x:ℝ)|m] x) := by
  let f := fun n=>truncWeight (fun x=>(w x:ℝ≥0∞)) n
  have hfi (n:ℕ) := @truncWeight_integrable Ω m0 μ _ _ hw.coe_nnreal_ennreal n
  have hfle (n:ℕ) (x:Ω) : f n x≤(w x:ℝ) := by
    exact ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_left _ _)
  have hmon (x:Ω) : Monotone (fun n=>f n x) :=
    monotone_nat_of_le_succ (fun n=>truncWeight_mono _ n x)
  have H := actual_condExp_pos_mono_limit μ hm f (fun x=>(w x:ℝ)) hfi hwi
    (fun n x=>ENNReal.toReal_nonneg) (fun x=>(w x).coe_nonneg) hmon hfle
    (Eventually.of_forall (fun x=>by
      change (⨆ n:ℕ,ENNReal.ofReal ((min (w x:ℝ≥0∞) n).toReal))=ENNReal.ofReal (w x:ℝ)
      rw [truncWeight_sup,ENNReal.ofReal_coe_nnreal]))
  exact H

theorem actual_dualWeight_finite_eq (p : ℝ) (hp : 1<p)
    (σ w : Ω→ℝ≥0) (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p)) :
    dualWeight p (fun x=>(w x:ℝ≥0∞))=fun x=>(σ x:ℝ≥0∞) := by
  funext x
  unfold dualWeight
  have H : (1-p)*(-(1/(p-1)))=1 := by field_simp [(sub_pos.mpr hp).ne'] <;> ring
  change (w x:ℝ≥0∞)^(-(1/(p-1)))=(σ x:ℝ≥0∞)
  rw [←ENNReal.ofReal_coe_nnreal (p:=w x),ENNReal.ofReal_rpow_of_pos (by exact_mod_cast hwp x),
    hdual,←Real.rpow_mul (σ x).coe_nonneg,H,Real.rpow_one,ENNReal.ofReal_coe_nnreal]

theorem actual_Ap_finite_conditional (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    {p Q : ℝ} (hp : 1<p) (hQ : 0≤Q) (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q) (k : ℕ) :
    ∀ᵐ x ∂μ,μ[fun x=>(w x:ℝ)|filt k] x*(μ[fun x=>(σ x:ℝ)|filt k] x)^(p-1)≤Q := by
  let a := positiveCondExp μ (filt k) (fun x=>(w x:ℝ≥0∞))
  let b := positiveCondExp μ (filt k) (fun x=>(σ x:ℝ≥0∞))
  let W := μ[fun x=>(w x:ℝ)|filt k]
  let S := μ[fun x=>(σ x:ℝ)|filt k]
  have hc : essSup (fun x=>a x*b x^(p-1)) μ ≤ ENNReal.ofReal Q := by
    unfold actualAp at hAp
    rw [actual_dualWeight_finite_eq p hp σ w hσp hwp hdual] at hAp
    exact (le_iSup (fun k=>essSup (fun x=>positiveCondExp μ (filt k) (fun x=>(w x:ℝ≥0∞)) x*
      (positiveCondExp μ (filt k) (fun x=>(σ x:ℝ≥0∞)) x)^(p-1)) μ) k).trans hAp
  have hc' := (ENNReal.ae_le_essSup (μ:=μ) (fun x=>a x*b x^(p-1))).mono (fun x hx=>hx.trans hc)
  have hW := actual_positiveCondExp_finite_eq μ (filt.le k) w hw hwi
  have hS := actual_positiveCondExp_finite_eq μ (filt.le k) σ hσ hσi
  have hW0 : 0≤ᵐ[μ] W := condExp_nonneg (Eventually.of_forall (fun x=>(w x).coe_nonneg))
  have hS0 : 0≤ᵐ[μ] S := condExp_nonneg (Eventually.of_forall (fun x=>(σ x).coe_nonneg))
  filter_upwards [hc',hW,hS,hW0,hS0] with x hx hw' hs' hw0 hs0
  change a x=ENNReal.ofReal (W x) at hw'
  change b x=ENNReal.ofReal (S x) at hs'
  change 0≤W x at hw0
  change 0≤S x at hs0
  change a x*b x^(p-1)≤ENNReal.ofReal Q at hx
  rw [hw',hs',ENNReal.ofReal_rpow_of_nonneg hs0 (by linarith : 0≤p-1),←ENNReal.ofReal_mul hw0] at hx
  exact (ENNReal.ofReal_le_ofReal_iff hQ).1 hx

end
end R256.Actual

end

/-! ## R256.ActualSparsePhysicalInput -/

@[expose] public section

/-! Actual W6 on physical nonnegative Lp(w) input, using the original
extended characteristic, in the finite-positive-weight case. Relative
division and genuine weighted norms are checked exactly. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

theorem actual_relative_weight_moment (μ : Measure Ω) (σ w : Ω→ℝ≥0)
    (hσ : Measurable σ) (hw : Measurable w) (hσp : ∀ x,0<σ x)
    {p:ℝ} (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (f : Ω→ℝ) (hfm : Measurable f) (hfn : ∀ x,0≤f x) :
    (∫⁻ x,ENNReal.ofReal ((f x/(σ x:ℝ))^p) ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞)))=
      ∫⁻ x,ENNReal.ofReal (f x^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)) := by
  rw [lintegral_withDensity_eq_lintegral_mul μ (f:=fun x=>(σ x:ℝ≥0∞))
      (g:=fun x=>ENNReal.ofReal ((f x/(σ x:ℝ))^p)) hσ.coe_nnreal_ennreal
      (ENNReal.measurable_ofReal.comp ((hfm.div hσ.coe_nnreal_real).pow_const _)),
    lintegral_withDensity_eq_lintegral_mul μ (f:=fun x=>(w x:ℝ≥0∞))
      (g:=fun x=>ENNReal.ofReal (f x^p)) hw.coe_nnreal_ennreal (ENNReal.measurable_ofReal.comp (hfm.pow_const _))]
  apply lintegral_congr
  intro x
  change (σ x:ℝ≥0∞)*ENNReal.ofReal ((f x/(σ x:ℝ))^p)=(w x:ℝ≥0∞)*ENNReal.ofReal (f x^p)
  rw [←ENNReal.ofReal_coe_nnreal (p:=σ x),←ENNReal.ofReal_coe_nnreal (p:=w x),
    ←ENNReal.ofReal_mul (σ x).coe_nonneg,←ENNReal.ofReal_mul (w x).coe_nonneg]
  congr 1
  rw [Real.div_rpow (hfn x) (σ x).coe_nonneg,hdual,
    Real.rpow_sub (by exact_mod_cast hσp x),Real.rpow_one]
  ring

theorem actual_nonneg_integrable_of_moment (ν : Measure Ω) [IsFiniteMeasure ν]
    (F : Ω→ℝ) (hFm : Measurable F) (hFn : ∀ x,0≤F x) {p : ℝ} (hp : 1<p)
    (hI : (∫⁻ x,ENNReal.ofReal (F x^p) ∂ν)≠⊤) : Integrable F ν := by
  have hP0 (x:Ω) : 0≤F x^p := Real.rpow_nonneg (hFn x) _
  have hP : Integrable (fun x=>F x^p) ν := by
    refine ⟨(hFm.pow_const _).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hP0)]
    exact lt_top_iff_ne_top.mpr hI
  apply ((integrable_const (1:ℝ)).add hP).mono' hFm.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (hFn x)]
  change F x≤1+F x^p
  by_cases H : F x≤1
  · exact H.trans (le_add_of_nonneg_right (hP0 x))
  · have H' : F x≤F x^p := by
      nth_rewrite 1 [←Real.rpow_one (F x)]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge H) hp.le
    exact H'.trans (le_add_of_nonneg_left (by norm_num))

theorem actual_sparse_weighted_norm_physical {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (N : ℕ) (n : ι→ℕ) (hn : ∀ j,n j≤N)
    (A E : ι→Set Ω) (hA : ∀ j,MeasurableSet[filt (n j)] (A j))
    (hE : ∀ j,MeasurableSet (E j)) (hEA : ∀ j,E j⊆A j)
    (hd : Pairwise (Function.onFun Disjoint E))
    (hbudget : ∀ j,∀ D : Set Ω,MeasurableSet[filt (n j)] D→(1/2:ℝ≥0∞)*μ (D∩A j)≤μ (D∩E j))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    {p Q : ℝ} (hp : 1<p) (hQ : 0≤Q)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f : Ω→ℝ) (hfm : Measurable f) (hfn : ∀ x,0≤f x)
    (hf : (∫⁻ x,ENNReal.ofReal (f x^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A f x))^p)
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      actualSparseFactor p Q*(∫⁻ x,ENNReal.ofReal (f x^p)
        ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p) := by
  let ν := μ.withDensity (fun x=>(σ x:ℝ≥0∞))
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by
    have H := isFiniteMeasure_withDensity_ofReal hσi.2
    simpa [ENNReal.ofReal_coe_nnreal] using H.measure_univ_lt_top.ne)
  letI : IsFiniteMeasure η := isFiniteMeasure_withDensity (by
    have H := isFiniteMeasure_withDensity_ofReal hwi.2
    simpa [ENNReal.ofReal_coe_nnreal] using H.measure_univ_lt_top.ne)
  let F := fun x=>f x/(σ x:ℝ)
  have hFm : Measurable F := hfm.div hσ.coe_nnreal_real
  have hFn (x:Ω) : 0≤F x := div_nonneg (hfn x) (σ x).coe_nonneg
  have hmom := actual_relative_weight_moment μ σ w hσ hw hσp hdual f hfm hfn
  have H0 : (∫⁻ x,ENNReal.ofReal (F x^p) ∂ν)≠⊤ := hmom.trans_ne hf
  have hFi := actual_nonneg_integrable_of_moment ν F hFm hFn hp H0
  have hAp' (k:ℕ) (_ : k≤N) := actual_Ap_finite_conditional μ filt σ w hσ hw hσp hwp hσi hwi hp hQ hdual hAp k
  have H := actual_sparse_weighted_norm_finite μ filt N n hn A E hA hE hEA hd hbudget σ w hσ hw
    hσp hwp hσi hwi hp hQ hdual hAp' F hFm hFi hFn
  have hF : (fun x=>(σ x:ℝ)*F x)=f := by
    funext x
    exact mul_div_cancel₀ _ (by exact_mod_cast (hσp x).ne')
  rwa [hF,hmom] at H

end
end R256.Actual

end

/-! ## R256.ActualSparseLabels -/

@[expose] public section

/-! Split the actual generated random stopping nodes into deterministic
time labels, preserving genuine adaptedness, disjoint good masks,
and the half-mass test, without assuming an abstract sparse family. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {H : Type*} [NormedAddCommGroup H]

abbrev SparseLabel (N : ℕ) := Fin (N+1) × Fin (N+1)

def sparseLabelA (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N : ℕ) (i : SparseLabel N) : Set Ω :=
  {x|sparseStop (fun t=>m t x) (fun t=>F t x) K N i.1.val=i.2.val}

def sparseLabelE (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N : ℕ) (i : SparseLabel N) : Set Ω :=
  sparseLabelA m F K N i∩sparseGood m F K N i.1.val

theorem sparseLabelA_subset_active (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N : ℕ) (i : SparseLabel N) :
    sparseLabelA m F K N i⊆sparseActive m F K N i.1.val := by
  intro x hx
  change sparseStop (fun t=>m t x) (fun t=>F t x) K N i.1.val≤N
  change sparseStop (fun t=>m t x) (fun t=>F t x) K N i.1.val=i.2.val at hx
  rw [hx]
  exact Nat.le_of_lt_succ i.2.isLt

theorem sparseLabelE_pairwiseDisjoint (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N : ℕ) :
    Pairwise (Function.onFun Disjoint (sparseLabelE m F K N)) := by
  intro i j hij
  rw [Function.onFun,Set.disjoint_left]
  intro x hi hj
  by_cases he : i.1=j.1
  · have h1 := hi.1
    have h2 := hj.1
    change sparseStop (fun t=>m t x) (fun t=>F t x) K N i.1.val=i.2.val at h1
    change sparseStop (fun t=>m t x) (fun t=>F t x) K N j.1.val=j.2.val at h2
    rw [he] at h1
    exact hij (Prod.ext he (Fin.ext (h1.symm.trans h2)))
  · have hd := sparseGood_pairwiseDisjoint m F K N (show i.1.val≠j.1.val from fun H=>he (Fin.ext H))
    exact Set.disjoint_left.mp hd hi.2 hj.2

section Measurable
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem sparseLabelA_measurable (filt : Filtration ℕ m0)
    (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (hm : ∀ n,Measurable[filt n] (m n))
    (hF : ∀ n,Measurable[filt n] (F n)) (K : ℝ) (N : ℕ) (i : SparseLabel N) :
    MeasurableSet[filt i.2.val] (sparseLabelA m F K N i) := by
  have H := (sparseStop_isStoppingTime filt m F hm hF K N i.1.val).measurableSet_eq_of_countable i.2.val
  change MeasurableSet[filt i.2.val] {ω | (↑(sparseStop (fun t=>m t ω) (fun t=>F t ω) K N i.1.val):WithTop ℕ) = ↑i.2.val} at H
  rw [finiteNatStop_eq_set (fun ω => sparseStop (fun t=>m t ω) (fun t=>F t ω) K N i.1.val) i.2.val] at H
  exact H

theorem sparseLabelE_measurable (filt : Filtration ℕ m0)
    (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (hm : ∀ n,Measurable[filt n] (m n))
    (hF : ∀ n,Measurable[filt n] (F n)) (K : ℝ) (N : ℕ) (i : SparseLabel N) :
    MeasurableSet (sparseLabelE m F K N i) := by
  apply ((filt.le _) _ (sparseLabelA_measurable filt m F hm hF K N i)).inter
  have H (j : ℕ) : MeasurableSet (sparseActive m F K N j) := by
    have HH := (filt.le N) _ ((sparseStop_isStoppingTime filt m F hm hF K N j) N)
    change MeasurableSet {ω | (↑(sparseStop (fun t=>m t ω) (fun t=>F t ω) K N j):WithTop ℕ) ≤ ↑N} at HH
    rw [finiteNatStop_le_set (fun ω => sparseStop (fun t=>m t ω) (fun t=>F t ω) K N j) N] at HH
    exact HH
  exact (H i.1.val).diff (H (i.1.val+1))

/-- The deterministic-label budget has exactly half the mass, with
no conditional independence of the generated stopping family assumed. -/
theorem sparseLabel_half_budget (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (hm : ∀ n,Measurable[filt n] (m n))
    (hF : ∀ n,Measurable[filt n] (F n)) (K : ℝ) (N : ℕ)
    (hlocal : ∀ s≤N,∀ D : Set Ω,MeasurableSet[filt s] D→
      μ (D∩{x|sparseNext (fun t=>m t x) (fun t=>F t x) K N s≤N})≤(1/2:ℝ≥0∞)*μ D)
    (i : SparseLabel N) (D : Set Ω) (hD : MeasurableSet[filt i.2.val] D) :
    (1/2:ℝ≥0∞)*μ (D∩sparseLabelA m F K N i)≤μ (D∩sparseLabelE m F K N i) := by
  let A := sparseLabelA m F K N i
  let B := sparseActive m F K N (i.1.val+1)
  let W := {x|sparseNext (fun t=>m t x) (fun t=>F t x) K N i.2.val≤N}
  have hA : MeasurableSet[filt i.2.val] A := sparseLabelA_measurable filt m F hm hF K N i
  have hB : MeasurableSet B := by
    have HH := (filt.le N) _ ((sparseStop_isStoppingTime filt m F hm hF K N (i.1.val+1)) N)
    change MeasurableSet {ω | (↑(sparseStop (fun t=>m t ω) (fun t=>F t ω) K N (i.1.val+1)):WithTop ℕ) ≤ ↑N} at HH
    rw [finiteNatStop_le_set (fun ω => sparseStop (fun t=>m t ω) (fun t=>F t ω) K N (i.1.val+1)) N] at HH
    exact HH
  have he : D∩A∩B=D∩A∩W := by
    ext x
    constructor
    · rintro ⟨⟨hd,ha⟩,hb⟩
      refine ⟨⟨hd,ha⟩,?_⟩
      change sparseStop (fun t=>m t x) (fun t=>F t x) K N i.1.val=i.2.val at ha
      change sparseNext (fun t=>m t x) (fun t=>F t x) K N
        (sparseStop (fun t=>m t x) (fun t=>F t x) K N i.1.val)≤N at hb
      rwa [ha] at hb
    · rintro ⟨⟨hd,ha⟩,hw⟩
      refine ⟨⟨hd,ha⟩,?_⟩
      change sparseStop (fun t=>m t x) (fun t=>F t x) K N i.1.val=i.2.val at ha
      change sparseNext (fun t=>m t x) (fun t=>F t x) K N
        (sparseStop (fun t=>m t x) (fun t=>F t x) K N i.1.val)≤N
      rwa [ha]
  have hBad := hlocal i.2.val (Nat.le_of_lt_succ i.2.isLt) (D∩A) (hD.inter hA)
  change μ (D∩A∩W)≤(1/2:ℝ≥0∞)*μ (D∩A) at hBad
  rw [←he] at hBad
  have hGood : D∩sparseLabelE m F K N i=(D∩A)\(D∩A∩B) := by
    ext x
    change x∈D∩(A∩sparseGood m F K N i.1.val) ↔_
    have hs := sparseLabelA_subset_active m F K N i
    simp only [sparseGood,mem_inter_iff,mem_diff]
    change ((x∈D)∧((x∈A)∧(x∈sparseActive m F K N i.1.val ∧ x∉B)))↔_
    constructor
    · rintro ⟨h1,h2,h3,h4⟩
      exact ⟨⟨h1,h2⟩,fun H=>h4 H.2⟩
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨h1,h2,hs h2,fun H=>h3 ⟨⟨h1,h2⟩,H⟩⟩
  rw [hGood,measure_diff inter_subset_left
    (((filt.le _) _ (hD.inter hA)).inter hB).nullMeasurableSet (measure_ne_top μ _)]
  have hh : (1/2:ℝ≥0∞)=1-(1/2) := by norm_num
  rw [hh,ENNReal.sub_mul (fun _ _=>measure_ne_top μ _),one_mul]
  exact tsub_le_tsub_left hBad _
end Measurable

/-- The scalar finite sparse operator on the actual deterministic labels
is exactly the mass paid by the generated random stopping recursion. -/
theorem actual_sparse_label_sum (μ : Measure Ω) (filt : Filtration ℕ m0)
    (m : ℕ→Ω→H) (g : Ω→ℝ) (K : ℝ) (N : ℕ) (x : Ω) :
    actualSparseAveraging μ filt (fun i:SparseLabel N=>i.2.val)
      (sparseLabelA m (fun t=>μ[g|filt t]) K N) g x=
      sparseNodeMass (fun t=>m t x) (fun t=>μ[g|filt t] x) K N := by
  let τ := fun j=>sparseStop (fun t=>m t x) (fun t=>μ[g|filt t] x) K N j
  let F := fun t=>μ[g|filt t] x
  unfold actualSparseAveraging
  rw [Fintype.sum_prod_type]
  have he (j:Fin (N+1)) : (∑ s:Fin (N+1),
      (sparseLabelA m (fun t=>μ[g|filt t]) K N (j,s)).indicator (μ[g|filt s.val]) x)=
        if τ j.val≤N then F (τ j.val) else 0 := by
    by_cases h : τ j.val≤N
    · let s : Fin (N+1) := ⟨τ j.val,Nat.lt_succ_of_le h⟩
      rw [if_pos h]
      rw [Finset.sum_eq_single s]
      · simp [sparseLabelA,s,τ,F]
      · intro a ha hna
        have H : τ j.val≠a.val := by intro hh; exact hna (Fin.ext hh.symm)
        simp [sparseLabelA,←show τ j.val=sparseStop (fun t=>m t x) (fun t=>μ[g|filt t] x) K N j.val from rfl,H]
      · simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro s _
      have H : τ j.val≠s.val := by
        intro hh
        exact h (hh ▸ Nat.le_of_lt_succ s.isLt)
      simp [sparseLabelA,←show τ j.val=sparseStop (fun t=>m t x) (fun t=>μ[g|filt t] x) K N j.val from rfl,H]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun t=>if τ t≤N then F (τ t) else 0) (N+1)]
  rfl

end
end R256.Actual

end

/-! ## R256.ActualWeightedCritical -/

@[expose] public section

/-! Actual finite-weight original-filtration critical Orlicz weighted
upper estimate, conditional ONLY on the whole-class actual unweighted
weak variation theorem. Every stopping label and all deterministic and
weighted sparse bounds are implemented on the actual probability space. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

theorem actual_weightedCritical_finite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    {C K p Q : ℝ} (hC : 0≤C) (hK : 1≤K) (hKC : 4*(C+1)≤K) (hp : 1<p) (hQ : 0≤Q)
    (hweak : ∀ g : Ω→H,Integrable g μ→∀ v>0,
      μ {x | ENNReal.ofReal v<variationLux orliczPsi (fun n=>μ[g|filt n] x)}≤
        ENNReal.ofReal (C*(∫ x,‖g x‖ ∂μ)/v))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f : Ω→H) (hfm : Measurable f) (hf : Integrable f μ)
    (hfLp : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤)
    (N : ℕ) :
    (∫⁻ x,(discreteIntervalLux orliczPsi (fun t=>μ[f|filt t] x) 0 N)^p
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      ENNReal.ofReal (2*K+1)*actualSparseFactor p Q*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p) := by
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let M := fun t=>μ[f|filt t]
  let g := fun x=>‖f x‖
  let F := fun t=>μ[g|filt t]
  let A := sparseLabelA M F K N
  let E := sparseLabelE M F K N
  let n := fun i:SparseLabel N=>i.2.val
  let S := actualSparseAveraging μ filt n A g
  have hp0 : 0<p := by linarith
  have hK0 : 0<K := (by norm_num : (0:ℝ)<1).trans_le hK
  have hM (n:ℕ) : Measurable[filt n] (M n) := stronglyMeasurable_condExp.measurable
  have hF (n:ℕ) : Measurable[filt n] (F n) := stronglyMeasurable_condExp.measurable
  have hA (i:SparseLabel N) := sparseLabelA_measurable filt M F hM hF K N i
  have hE (i:SparseLabel N) := sparseLabelE_measurable filt M F hM hF K N i
  have hlocal (s:ℕ) (_ : s≤N) (D:Set Ω) (hD : MeasurableSet[filt s] D) :
      μ (D∩{x|sparseNext (fun t=>M t x) (fun t=>F t x) K N s≤N})≤(1/2:ℝ≥0∞)*μ D := by
    apply (actual_sparse_local_weak μ filt f hf M F (fun _=>EventuallyEq.rfl) (fun _=>EventuallyEq.rfl)
        hC hK0 hweak N s D hD (hF s)).trans
    apply mul_le_mul_left
    rw [show (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2) by rw [ENNReal.ofReal_div_of_pos (by norm_num : 0<(2:ℝ))]; norm_num]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hK0).2 (by linarith))
  have hbudget := sparseLabel_half_budget μ filt M F hM hF K N hlocal
  have hsparse := actual_sparse_weighted_norm_physical μ filt N n
    (fun i=>Nat.le_of_lt_succ i.2.isLt) A E hA hE (fun _=>inter_subset_left)
    (sparseLabelE_pairwiseDisjoint M F K N) hbudget σ w hσ hw hσp hwp hσi hwi hp hQ hdual hAp
    g hfm.norm (fun _=>norm_nonneg _) hfLp
  have hpoint := actual_sparseDomination_condExp μ filt f hf hK N
  have hpoint' : ∀ᵐ x ∂η,discreteIntervalLux orliczPsi (fun t=>M t x) 0 N≤
      ENNReal.ofReal (2*K+1)*ENNReal.ofReal (max 0 (S x)) := by
    have H : ∀ᵐ x ∂η,discreteIntervalLux orliczPsi (fun t=>M t x) 0 N≤ENNReal.ofReal ((2*K+1)*
        sparseNodeMass (fun t=>M t x) (fun t=>F t x) K N) :=
      (withDensity_absolutelyContinuous μ _).ae_le hpoint
    filter_upwards [H] with x hx
    rw [←actual_sparse_label_sum μ filt M g K N x] at hx
    apply hx.trans
    change ENNReal.ofReal ((2*K+1)*S x)≤_
    rw [←ENNReal.ofReal_mul (by positivity : 0≤2*K+1)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  let c := ENNReal.ofReal (2*K+1)
  have hSm := actualSparseAveraging_measurable μ filt n A hA g
  have hI : (∫⁻ x,(discreteIntervalLux orliczPsi (fun t=>M t x) 0 N)^p ∂η)≤
      c^p*(∫⁻ x,ENNReal.ofReal ((max 0 (S x))^p) ∂η) := by
    rw [←lintegral_const_mul (f:=fun x=>ENNReal.ofReal ((max 0 (S x))^p)) _
      (ENNReal.measurable_ofReal.comp ((measurable_const.max hSm).pow_const p))]
    apply lintegral_mono_ae
    filter_upwards [hpoint'] with x hx
    have H := ENNReal.rpow_le_rpow hx hp0.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,ENNReal.ofReal_rpow_of_nonneg (le_max_left _ _) hp0.le] at H
  have H := ENNReal.rpow_le_rpow hI (by positivity : 0≤1/p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/p),←ENNReal.rpow_mul,
      show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H
  apply H.trans
  change c*(∫⁻ x,ENNReal.ofReal ((max 0 (S x))^p) ∂η)^(1/p)≤_
  rw [mul_assoc]
  exact mul_le_mul_right hsparse c

/-- The same true conditional upper theorem at every discrete time,
by the increasing all-horizon Luxemburg supremum. -/
theorem actual_weightedCritical_all_horizons {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    {C K p Q : ℝ} (hC : 0≤C) (hK : 1≤K) (hKC : 4*(C+1)≤K) (hp : 1<p) (hQ : 0≤Q)
    (hweak : ∀ g : Ω→H,Integrable g μ→∀ v>0,
      μ {x | ENNReal.ofReal v<variationLux orliczPsi (fun n=>μ[g|filt n] x)}≤
        ENNReal.ofReal (C*(∫ x,‖g x‖ ∂μ)/v))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f : Ω→H) (hfm : Measurable f) (hf : Integrable f μ)
    (hfLp : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    (∫⁻ x,(variationLux orliczPsi (fun t=>μ[f|filt t] x))^p
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      ENNReal.ofReal (2*K+1)*actualSparseFactor p Q*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p) := by
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let U := fun N x=>discreteIntervalLux orliczPsi (fun t=>μ[f|filt t] x) 0 N
  let B := ENNReal.ofReal (2*K+1)*actualSparseFactor p Q*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂η)^(1/p)
  have hp0 : 0<p := by linarith
  have hUm (N:ℕ) : Measurable (U N) := (discreteIntervalLux_measurable_at filt (fun n=>μ[f|filt n])
    (fun _=>stronglyMeasurable_condExp.measurable) (a:=0) (b:=N) (r:=N) le_rfl).mono (filt.le N) le_rfl
  have hmono : Monotone (fun N x=>(U N x)^p) := by
    intro n m hnm x
    exact ENNReal.rpow_le_rpow (discreteIntervalLux_mono _ _ (fun t ht=>⟨ht.1,ht.2.trans hnm⟩)) hp0.le
  have hI (N:ℕ) : (∫⁻ x,U N x^p ∂η)≤B^p := by
    have H := actual_weightedCritical_finite μ filt hC hK hKC hp hQ hweak σ w hσ hw hσp hwp hσi hwi
      hdual hAp f hfm hf hfLp N
    have H' := ENNReal.rpow_le_rpow H hp0.le
    rwa [←ENNReal.rpow_mul,show 1/p*p=1 by field_simp,ENNReal.rpow_one] at H'
  change (∫⁻ x,(variationLux orliczPsi (fun t=>μ[f|filt t] x))^p ∂η)^(1/p)≤B
  simp_rw [actual_variationLux_eq_iSup_interval,actual_ennreal_rpow_iSup_pos _ hp0]
  change (∫⁻ x,⨆ N,U N x^p ∂η)^(1/p)≤B
  rw [lintegral_iSup (f:=fun N x=>U N x^p) (fun N=>(hUm N).pow_const p) hmono]
  have H := ENNReal.rpow_le_rpow (iSup_le hI) (by positivity : 0≤1/p)
  rwa [←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H

end
end R256.Actual

end

/-! ## R256.ActualWeightExhaustion -/

@[expose] public section

/-! Actual F0 weight exhaustion for arbitrary positive finite-valued
dual weights, not presumed globally integrable. The extended positive
conditional means identify the true finite restrictions. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

theorem actual_positiveCondExp_strict_pos (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) (w : Ω→ℝ≥0) (hw : Measurable[m0] w)
    (hwp : ∀ x,0<w x) :
    ∀ᵐ x ∂μ,0<@positiveCondExp Ω m0 μ m (fun x=>(w x:ℝ≥0∞)) x := by
  let f := truncWeight (fun x=>(w x:ℝ≥0∞)) 1
  have hfi := @truncWeight_integrable Ω m0 μ _ _ hw.coe_nnreal_ennreal 1
  have hf0 (x:Ω) : 0<f x := by
    dsimp [f,truncWeight]; rw [Nat.cast_one]
    apply ENNReal.toReal_pos (ne_of_gt (lt_min (by exact_mod_cast hwp x) (by norm_num)))
    exact ne_of_lt ((min_le_right _ _).trans_lt (by norm_num : (1:ℝ≥0∞)<⊤))
  have H := actual_condExp_masked_pos μ hm univ MeasurableSet.univ f hf0 hfi
  filter_upwards [H] with x hx
  have H' : 0<μ[f|m] x := by
    apply (show 0<μ[univ.indicator (fun _=>1:Ω→ℝ)|m] x→0<μ[f|m] x from by simpa [indicator_univ] using hx)
    simp [indicator_univ,condExp_const hm (1:ℝ)]
  exact (ENNReal.ofReal_pos.mpr H').trans_le (le_iSup (fun n=>ENNReal.ofReal (μ[truncWeight (fun x=>(w x:ℝ≥0∞)) n|m] x)) 1)

theorem actual_Ap_finite_means (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    {p Q : ℝ} (hp : 1<p) (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (k : ℕ) :
    ∀ᵐ x ∂μ,positiveCondExp μ (filt k) (fun x=>(w x:ℝ≥0∞)) x≠⊤ ∧
      positiveCondExp μ (filt k) (fun x=>(σ x:ℝ≥0∞)) x≠⊤ := by
  let W := positiveCondExp μ (filt k) (fun x=>(w x:ℝ≥0∞))
  let S := positiveCondExp μ (filt k) (fun x=>(σ x:ℝ≥0∞))
  have hc : essSup (fun x=>W x*(S x)^(p-1)) μ≤ENNReal.ofReal Q := by
    unfold actualAp at hAp
    rw [actual_dualWeight_finite_eq p hp σ w hσp hwp hdual] at hAp
    exact (le_iSup (fun k=>essSup (fun x=>positiveCondExp μ (filt k) (fun x=>(w x:ℝ≥0∞)) x*
      (positiveCondExp μ (filt k) (fun x=>(σ x:ℝ≥0∞)) x)^(p-1)) μ) k).trans hAp
  have H := (ENNReal.ae_le_essSup (μ:=μ) (fun x=>W x*(S x)^(p-1))).mono (fun x hx=>hx.trans hc)
  have hS := actual_positiveCondExp_strict_pos μ (filt.le k) σ hσ hσp
  have hW := actual_positiveCondExp_strict_pos μ (filt.le k) w hw hwp
  filter_upwards [H,hS,hW] with x hx hs hw'
  change W x*S x^(p-1)≤ENNReal.ofReal Q at hx
  change 0<S x at hs
  change 0<W x at hw'
  constructor
  · intro he
    change W x=⊤ at he
    rw [he,ENNReal.top_mul (ne_of_gt (ENNReal.rpow_pos_of_nonneg hs (by linarith)))] at hx
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hx)
  · intro he
    change S x=⊤ at he
    rw [he,ENNReal.top_rpow_of_pos (sub_pos.mpr hp),ENNReal.mul_top hw'.ne'] at hx
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hx)

def actualWeightGate (μ : Measure Ω) (filt : Filtration ℕ m0) (σ w : Ω→ℝ≥0) (N : ℕ) : Set Ω :=
  {x|positiveCondExp μ (filt 0) (fun x=>(σ x:ℝ≥0∞)) x≤(N:ℝ≥0∞)}∩
  {x|positiveCondExp μ (filt 0) (fun x=>(w x:ℝ≥0∞)) x≤(N:ℝ≥0∞)}

theorem actualWeightGate_measurable (μ : Measure Ω) (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) (N : ℕ) : MeasurableSet[filt 0] (actualWeightGate μ filt σ w N) :=
  (measurableSet_le (measurable_positiveCondExp μ (filt 0) _) measurable_const).inter
  (measurableSet_le (measurable_positiveCondExp μ (filt 0) _) measurable_const)

theorem actualWeightGate_mono (μ : Measure Ω) (filt : Filtration ℕ m0) (σ w : Ω→ℝ≥0) :
    Monotone (actualWeightGate μ filt σ w) := by
  intro N M hNM x hx
  have H : (N:ℝ≥0∞)≤(M:ℝ≥0∞) := by exact_mod_cast hNM
  exact ⟨hx.1.trans H,hx.2.trans H⟩

theorem actualWeightGate_ae_cover (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    {p Q : ℝ} (hp : 1<p) (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q) :
    ∀ᵐ x ∂μ,∃ N:ℕ,x∈actualWeightGate μ filt σ w N := by
  filter_upwards [actual_Ap_finite_means μ filt σ w hσ hw hσp hwp hp hdual hAp 0] with x hx
  let W := positiveCondExp μ (filt 0) (fun x=>(w x:ℝ≥0∞)) x
  let S := positiveCondExp μ (filt 0) (fun x=>(σ x:ℝ≥0∞)) x
  have hw' : W<⨆ n:ℕ,(n:ℝ≥0∞) := by rw [ENNReal.iSup_natCast]; exact lt_top_iff_ne_top.mpr hx.1
  have hs' : S<⨆ n:ℕ,(n:ℝ≥0∞) := by rw [ENNReal.iSup_natCast]; exact lt_top_iff_ne_top.mpr hx.2
  obtain ⟨n,hn⟩ := lt_iSup_iff.1 hw'
  obtain ⟨k,hk⟩ := lt_iSup_iff.1 hs'
  exact ⟨max n k,⟨hk.le.trans (by exact_mod_cast le_max_right n k),hn.le.trans (by exact_mod_cast le_max_left n k)⟩⟩

theorem actual_integrable_weight_on_gate (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) (A : Set Ω) (hA : MeasurableSet[m] A)
    (w : Ω→ℝ≥0) (hw : Measurable[m0] w) (N : ℕ)
    (hgate : ∀ x∈A,@positiveCondExp Ω m0 μ m (fun x=>(w x:ℝ≥0∞)) x≤N) :
    Integrable (fun x=>(w x:ℝ)) (μ.restrict A) := by
  refine ⟨hw.coe_nnreal_real.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x=>(w x).coe_nonneg))]
  simp_rw [ENNReal.ofReal_coe_nnreal]
  rw [←@positiveCondExp_setLIntegral Ω m0 μ _ m hm _ hw.coe_nnreal_ennreal A hA]
  calc
    _ ≤ ∫⁻ _ in A,(N:ℝ≥0∞) ∂μ := by
      apply setLIntegral_mono' (hm _ hA)
      exact hgate
    _ < ⊤ := by rw [lintegral_const]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

theorem actual_positiveCondExp_restrict (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ m0) (A : Set Ω) (hA : MeasurableSet[m] A) (w : Ω→ℝ≥0∞) (hw : Measurable[m0] w) :
    @positiveCondExp Ω m0 (μ.restrict A) m w=ᵐ[μ.restrict A] @positiveCondExp Ω m0 μ m w := by
  have H (n:ℕ) := condExp_restrict_ae_eq_restrict hm hA (@truncWeight_integrable Ω m0 μ _ w hw n)
  filter_upwards [ae_all_iff.mpr H] with x hx
  unfold positiveCondExp
  simp_rw [hx]

theorem actual_Ap_restrict_le (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (A : Set Ω) (hA : MeasurableSet[filt 0] A) (w : Ω→ℝ≥0∞) (hw : Measurable w)
    (p:ℝ) : actualAp p (μ.restrict A) filt w≤actualAp p μ filt w := by
  unfold actualAp
  apply iSup_le
  intro k
  have hW := actual_positiveCondExp_restrict μ (filt.le k) A ((filt.mono (Nat.zero_le k)) _ hA) w hw
  have hD := actual_positiveCondExp_restrict μ (filt.le k) A ((filt.mono (Nat.zero_le k)) _ hA)
    (dualWeight p w) (hw.pow_const _)
  rw [essSup_eq_sInf]
  apply sInf_le
  apply measure_eq_zero_iff_ae_notMem.mpr
  have H := ENNReal.ae_le_essSup (μ:=μ) (fun x=>positiveCondExp μ (filt k) w x*
      (positiveCondExp μ (filt k) (dualWeight p w) x)^(p-1))
  filter_upwards [hW,hD,ae_restrict_of_ae H] with x hw' hd' hx
  change ¬ (_ < positiveCondExp (μ.restrict A) (filt k) w x * (positiveCondExp (μ.restrict A) (filt k) (dualWeight p w) x)^(p-1))
  rw [hw',hd']
  apply not_lt_of_ge
  exact hx.trans (le_iSup (fun t=>essSup (fun x=>positiveCondExp μ (filt t) w x*
    (positiveCondExp μ (filt t) (dualWeight p w) x)^(p-1)) μ) k)

end
end R256.Actual

end

/-! ## R256.ActualLocalConditional -/

@[expose] public section

/-! Localized conditional expectation for inputs integrable only on
the actual F0 weight exhaustion. The chosen first gate cannot depend
on future martingale values, and all versions agree on each gate
outside a single genuine null set. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 100000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

def actualWeightGateIndex (μ : Measure Ω) (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) (x : Ω) : ℕ :=
  if h : ∃ N:ℕ,x∈actualWeightGate μ filt σ w N then Nat.find h else 0

theorem actualWeightGateIndex_le (μ : Measure Ω) (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) (x:Ω) {N:ℕ} (hx : x∈actualWeightGate μ filt σ w N) :
    actualWeightGateIndex μ filt σ w x≤N := by
  unfold actualWeightGateIndex
  rw [dif_pos (show ∃ k:ℕ,x∈actualWeightGate μ filt σ w k from ⟨N,hx⟩)]
  exact Nat.find_min' _ hx

theorem actualWeightGateIndex_mem (μ : Measure Ω) (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) (x:Ω) (hx : ∃ N:ℕ,x∈actualWeightGate μ filt σ w N) :
    x∈actualWeightGate μ filt σ w (actualWeightGateIndex μ filt σ w x) := by
  unfold actualWeightGateIndex
  rw [dif_pos hx]
  exact Nat.find_spec hx

theorem actualWeightGateIndex_measurable (μ : Measure Ω) (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) : Measurable[filt 0] (actualWeightGateIndex μ filt σ w) := by
  let A := actualWeightGate μ filt σ w
  let I := actualWeightGateIndex μ filt σ w
  have hlevel (N : ℕ) : {x|I x≤N}=A N∪(⋃ k:ℕ,A k)ᶜ := by
    ext x
    constructor
    · intro hx
      by_cases H : ∃ k:ℕ,x∈A k
      · left
        exact actualWeightGate_mono μ filt σ w hx (actualWeightGateIndex_mem μ filt σ w x H)
      · right
        exact fun hh=>H (mem_iUnion.mp hh)
    · intro hx
      rcases hx with hx|hx
      · exact actualWeightGateIndex_le μ filt σ w x hx
      · have H : ¬∃ k:ℕ,x∈A k := fun h=>hx (mem_iUnion.mpr h)
        change actualWeightGateIndex μ filt σ w x≤N
        rw [actualWeightGateIndex,dif_neg H]
        exact Nat.zero_le _
  have hmeas (N:ℕ) : MeasurableSet[filt 0] {x|I x≤N} := by
    rw [hlevel]
    exact (actualWeightGate_measurable μ filt σ w N).union
      (MeasurableSet.iUnion (actualWeightGate_measurable μ filt σ w)).compl
  letI : MeasurableSpace Ω := filt 0
  apply measurable_to_countable'
  intro N
  change MeasurableSet[filt 0] (I ⁻¹' {N})
  cases N with
  | zero =>
      have H : I⁻¹' {0}={x|I x≤0} := by ext x; exact ⟨fun hx=>le_of_eq hx,fun hx=>Nat.eq_zero_of_le_zero hx⟩
      rw [H]; exact hmeas 0
  | succ k =>
      have H : I⁻¹' {k+1}={x|I x≤k+1}\{x|I x≤k} := by
        ext x
        change I x=k+1 ↔ I x≤k+1 ∧ ¬I x≤k
        omega
      rw [H]; exact (hmeas (k+1)).diff (hmeas k)

def actualLocalCondExp (μ : Measure Ω) (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) (f : Ω→H) (t : ℕ) (x:Ω) : H :=
  (μ.restrict (actualWeightGate μ filt σ w (actualWeightGateIndex μ filt σ w x)))[f|filt t] x

theorem measurable_select_nat_value {E : Type*} [MeasurableSpace E]
    (I : Ω→ℕ) (hI : Measurable I) (v : ℕ→Ω→E) (hv : ∀ n,Measurable (v n)) :
    Measurable (fun x=>v (I x) x) := by
  intro B hB
  have he : (fun x=>v (I x) x) ⁻¹' B=⋃ n:ℕ,I ⁻¹' {n}∩(v n) ⁻¹' B := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨I x,⟨rfl,hx⟩⟩
    · intro hx
      obtain ⟨n,⟨hn,hx'⟩⟩ := mem_iUnion.mp hx
      have H : I x=n := hn
      change v (I x) x∈B
      rwa [H]
  rw [he]
  exact MeasurableSet.iUnion (fun n=>(hI (measurableSet_singleton n)).inter (hv n hB))

theorem actualLocalCondExp_measurable [MeasurableSpace H] [BorelSpace H]
    (μ : Measure Ω) (filt : Filtration ℕ m0) (σ w : Ω→ℝ≥0)
    (f : Ω→H) (t:ℕ) : Measurable[filt t] (actualLocalCondExp μ filt σ w f t) := by
  have hIdx : Measurable[filt t] (actualWeightGateIndex μ filt σ w) :=
    (actualWeightGateIndex_measurable μ filt σ w).mono (filt.mono (Nat.zero_le t)) le_rfl
  let v : ℕ→Ω→H := fun n=> (μ.restrict (actualWeightGate μ filt σ w n))[f|filt t]
  have hce (n:ℕ) : Measurable[filt t] (v n) :=
    (stronglyMeasurable_condExp (μ:=μ.restrict (actualWeightGate μ filt σ w n)) (m:=filt t) (f:=f)).measurable
  change Measurable[filt t] (fun x=>v (actualWeightGateIndex μ filt σ w x) x)
  exact @measurable_select_nat_value Ω (filt t) H _ (actualWeightGateIndex μ filt σ w) hIdx v hce

theorem actualLocalCondExp_agrees_gate (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ m0) (σ w : Ω→ℝ≥0) (f : Ω→H) (N t : ℕ)
    (hf : Integrable f (μ.restrict (actualWeightGate μ filt σ w N))) :
    actualLocalCondExp μ filt σ w f t=ᵐ[μ.restrict (actualWeightGate μ filt σ w N)]
      (μ.restrict (actualWeightGate μ filt σ w N))[f|filt t] := by
  let A := actualWeightGate μ filt σ w
  have hA (k:ℕ) : MeasurableSet (A k) := (filt.le 0) _ (actualWeightGate_measurable μ filt σ w k)
  have H (k:ℕ) : ∀ᵐ x ∂μ,k≤N→x∈A k→
      (μ.restrict (A k))[f|filt t] x=(μ.restrict (A N))[f|filt t] x := by
    by_cases hk : k≤N
    · have he : (μ.restrict (A N)).restrict (A k)=μ.restrict (A k) :=
        Measure.restrict_restrict_of_subset (actualWeightGate_mono μ filt σ w hk)
      have H' := condExp_restrict_ae_eq_restrict (μ:=μ.restrict (A N)) (filt.le t)
        ((filt.mono (Nat.zero_le t)) _ (actualWeightGate_measurable μ filt σ w k)) hf
      rw [he] at H'
      exact ((ae_restrict_iff' (hA k)).1 H').mono (fun _ h _=>h)
    · exact Eventually.of_forall (fun _ hk'=>False.elim (hk hk'))
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr H),ae_restrict_mem (μ:=μ) (hA N)] with x he hx
  have hm := actualWeightGateIndex_mem μ filt σ w x ⟨N,hx⟩
  exact he _ (actualWeightGateIndex_le μ filt σ w x hx) hm

/-- On globally integrable input the local conditional-expectation
realization agrees a.e. with the usual global Bochner conditional mean. -/
theorem actualLocalCondExp_agrees_global (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ m0) (σ w : Ω→ℝ≥0) (f : Ω→H) (hf : Integrable f μ) (t : ℕ)
    (hcover : ∀ᵐ x ∂μ,∃ N:ℕ,x∈actualWeightGate μ filt σ w N) :
    actualLocalCondExp μ filt σ w f t=ᵐ[μ] μ[f|filt t] := by
  let A := actualWeightGate μ filt σ w
  have H (N:ℕ) : ∀ᵐ x ∂μ,x∈A N→
      actualLocalCondExp μ filt σ w f t x=μ[f|filt t] x := by
    have hA : MeasurableSet[filt 0] (A N) := actualWeightGate_measurable μ filt σ w N
    have h1 := actualLocalCondExp_agrees_gate μ filt σ w f N t hf.integrableOn
    have h2 := condExp_restrict_ae_eq_restrict (μ:=μ) (filt.le t)
      ((filt.mono (Nat.zero_le t)) _ hA) hf
    exact (ae_restrict_iff' ((filt.le 0) _ hA)).1 (h1.trans h2)
  filter_upwards [ae_all_iff.mpr H,hcover] with x hx he
  obtain ⟨N,hN⟩ := he
  exact hx N hN

end
end R256.Actual

end

/-! ## R256.ActualWeightedExhausted -/

@[expose] public section

/-! The full F0 exhaustion of the actual critical Orlicz weighted
receiver. Weights can fail global integrability; the terminal input
only needs actual Lp(w). The locally defined conditional process
agrees on every gate and is adapted. The unweighted weak theorem
remains the sole analytic variation premise. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_hilbert_integrable_of_weightMoment (μ : Measure Ω) (σ w : Ω→ℝ≥0)
    (hσ : Measurable σ) (hw : Measurable w) (hσp : ∀ x,0<σ x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ)
    {p:ℝ} (hp : 1<p) (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (f : Ω→H) (hfm : Measurable f)
    (hfLp : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    Integrable f μ := by
  let ν := μ.withDensity (fun x=>(σ x:ℝ≥0∞))
  letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by
    have H := isFiniteMeasure_withDensity_ofReal hσi.2
    simpa [ENNReal.ofReal_coe_nnreal] using H.measure_univ_lt_top.ne)
  let F := fun x=>‖f x‖/(σ x:ℝ)
  have hFm : Measurable F := hfm.norm.div hσ.coe_nnreal_real
  have hFn (x:Ω) : 0≤F x := div_nonneg (norm_nonneg _) (σ x).coe_nonneg
  have hmom := actual_relative_weight_moment μ σ w hσ hw hσp hdual (fun x=>‖f x‖) hfm.norm (fun _=>norm_nonneg _)
  have hFi := actual_nonneg_integrable_of_moment ν F hFm hFn hp (hmom.trans_ne hfLp)
  have hgi : Integrable (fun x=>(σ x:ℝ)*F x) μ := (integrable_withDensity_iff_integrable_smul hσ).mp hFi
  have he : (fun x=>(σ x:ℝ)*F x)=fun x=>‖f x‖ := funext (fun x=>mul_div_cancel₀ _ (by exact_mod_cast (hσp x).ne'))
  rw [he] at hgi
  exact (integrable_norm_iff hfm.aestronglyMeasurable).1 hgi

/-- Arbitrary positive finite-valued dual weights, without global
integrability assumptions; actual Lp(w) input, actual original-filtration
localized conditional martingale. The original weak theorem on finite
measure spaces is the only remaining variation estimate premise. -/
theorem actual_weightedCritical_generalWeights (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ m0) {C K p Q : ℝ}
    (hC : 0≤C) (hK : 1≤K) (hKC : 4*(C+1)≤K) (hp : 1<p) (hQ : 0≤Q)
    (hweak : ∀ (ν : Measure Ω),IsFiniteMeasure ν→∀ g : Ω→H,Integrable g ν→∀ v>0,
      ν {x | ENNReal.ofReal v<variationLux orliczPsi (fun n=>ν[g|filt n] x)}≤
        ENNReal.ofReal (C*(∫ x,‖g x‖ ∂ν)/v))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f : Ω→H) (hfm : Measurable f)
    (hfLp : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    (∫⁻ x,(variationLux orliczPsi (fun t=>actualLocalCondExp μ filt σ w f t x))^p
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      ENNReal.ofReal (2*K+1)*actualSparseFactor p Q*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p) := by
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let A := actualWeightGate μ filt σ w
  let v := fun x=>(variationLux orliczPsi (fun t=>actualLocalCondExp μ filt σ w f t x))^p
  let B := ENNReal.ofReal (2*K+1)*actualSparseFactor p Q*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂η)^(1/p)
  have hp0 : 0<p := by linarith
  have hA0 (N:ℕ) : MeasurableSet[filt 0] (A N) := actualWeightGate_measurable μ filt σ w N
  have hA (N:ℕ) : MeasurableSet (A N) := (filt.le 0) _ (hA0 N)
  have hcover : ∀ᵐ x ∂η,x∈⋃ N:ℕ,A N := (withDensity_absolutelyContinuous μ _).ae_le
    ((actualWeightGate_ae_cover μ filt σ w hσ hw hσp hwp hp hdual hAp).mono (fun x hx=>mem_iUnion.mpr hx))
  have hstage (N:ℕ) : (∫⁻ x in A N,v x ∂η)≤B^p := by
    let ν := μ.restrict (A N)
    let ξ := ν.withDensity (fun x=>(w x:ℝ≥0∞))
    have hξ : η.restrict (A N)=ξ := restrict_withDensity (hA N) _
    have hσi : Integrable (fun x=>(σ x:ℝ)) ν := actual_integrable_weight_on_gate μ (filt.le 0) (A N) (hA0 N)
      σ hσ N (fun x hx=>hx.1)
    have hwi : Integrable (fun x=>(w x:ℝ)) ν := actual_integrable_weight_on_gate μ (filt.le 0) (A N) (hA0 N)
      w hw N (fun x hx=>hx.2)
    have hfMom : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂ξ)≤∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂η := by
      rw [←hξ]
      exact setLIntegral_le_lintegral _ _
    have hfMom' : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂ξ)≠⊤ :=
      ne_of_lt (hfMom.trans_lt (lt_top_iff_ne_top.mpr hfLp))
    have hfI := actual_hilbert_integrable_of_weightMoment ν σ w hσ hw hσp hσi hp hdual f hfm hfMom'
    have hAp' := (actual_Ap_restrict_le μ filt (A N) (hA0 N) (fun x=>(w x:ℝ≥0∞)) hw.coe_nnreal_ennreal p).trans hAp
    have hupper := actual_weightedCritical_all_horizons ν filt hC hK hKC hp hQ (hweak ν inferInstance)
      σ w hσ hw hσp hwp hσi hwi hdual hAp' f hfm hfI hfMom'
    have hce (t:ℕ) := actualLocalCondExp_agrees_gate μ filt σ w f N t hfI
    have hce' : ∀ᵐ x ∂ξ,∀ t,actualLocalCondExp μ filt σ w f t x=ν[f|filt t] x :=
      (withDensity_absolutelyContinuous ν _).ae_le (ae_all_iff.mpr hce)
    have hvar : (∫⁻ x in A N,v x ∂η)=
        ∫⁻ x,(variationLux orliczPsi (fun t=>ν[f|filt t] x))^p ∂ξ := by
      change (∫⁻ x,v x ∂η.restrict (A N))=_
      rw [hξ]
      apply lintegral_congr_ae
      filter_upwards [hce'] with x hx
      change (variationLux orliczPsi (fun t=>actualLocalCondExp μ filt σ w f t x))^p=_
      rw [funext hx]
    rw [hvar]
    have H := hupper.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hfMom (by positivity : 0≤1/p))
      (ENNReal.ofReal (2*K+1)*actualSparseFactor p Q))
    have H' := ENNReal.rpow_le_rpow H hp0.le
    rwa [←ENNReal.rpow_mul,show 1/p*p=1 by field_simp,ENNReal.rpow_one] at H'
  have hI : (∫⁻ x,v x ∂η)≤B^p := by
    nth_rewrite 1 [←Measure.restrict_eq_self_of_ae_mem hcover]
    rw [setLIntegral_iUnion_of_directed v (actualWeightGate_mono μ filt σ w).directed_le]
    exact iSup_le hstage
  have H := ENNReal.rpow_le_rpow hI (by positivity : 0≤1/p)
  rwa [←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H

theorem actual_weightedR_generalWeights (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ m0) {C K p Q r : ℝ}
    (hr : 2<r) (hC : 0≤C) (hK : 1≤K) (hKC : 4*(C+1)≤K) (hp : 1<p) (hQ : 0≤Q)
    (hweak : ∀ (ν : Measure Ω),IsFiniteMeasure ν→∀ g : Ω→H,Integrable g ν→∀ v>0,
      ν {x | ENNReal.ofReal v<variationLux orliczPsi (fun n=>ν[g|filt n] x)}≤
        ENNReal.ofReal (C*(∫ x,‖g x‖ ∂ν)/v))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f : Ω→H) (hfm : Measurable f)
    (hfLp : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    (∫⁻ x,(variationR r (fun t=>actualLocalCondExp μ filt σ w f t x))^p
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      ENNReal.ofReal (allGrowthC*growthA r)*(ENNReal.ofReal (2*K+1)*actualSparseFactor p Q*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)) := by
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let V := fun x=>variationLux orliczPsi (fun t=>actualLocalCondExp μ filt σ w f t x)
  let R := fun x=>variationR r (fun t=>actualLocalCondExp μ filt σ w f t x)
  let c := ENNReal.ofReal (allGrowthC*growthA r)
  have hp0 : 0<p := by linarith
  have hpoint (x:Ω) : R x≤c*V x := by
    have H := actual_endpoint_controls_all_variation r hr (fun t=>actualLocalCondExp μ filt σ w f t x)
    simpa only [psiAlpha_one_eq] using H
  have hVm : Measurable V := by
    change Measurable (fun x=>variationLux orliczPsi (fun t=>actualLocalCondExp μ filt σ w f t x))
    rw [←psiAlpha_one_eq]
    exact measurable_variationLux_PsiAlpha (α:=1) (by norm_num) _ (fun t=>(actualLocalCondExp_measurable μ filt σ w f t).mono (filt.le t) le_rfl)
  have hI : (∫⁻ x,R x^p ∂η)≤c^p*(∫⁻ x,V x^p ∂η) := by
    rw [←lintegral_const_mul (f:=fun x=>V x^p) _ (hVm.pow_const p)]
    apply lintegral_mono
    intro x
    have H := ENNReal.rpow_le_rpow (hpoint x) hp0.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at H
  have H := ENNReal.rpow_le_rpow hI (by positivity : 0≤1/p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/p),←ENNReal.rpow_mul,
    show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H
  apply H.trans
  exact mul_le_mul_right (actual_weightedCritical_generalWeights μ filt hC hK hKC hp hQ hweak σ w hσ hw
    hσp hwp hdual hAp f hfm hfLp) c

end
end R256.Actual

end

/-! ## R256.ActualLuxPathTriangle -/

@[expose] public section

/-! Actual critical Luxemburg path triangle, translation invariance and
discrete total-variation domination. These are useful for the direct
finite-martingale Gundy route to the missing unweighted weak bound. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H]

theorem discreteIntervalLux_add_paths (m z : ℕ→H) (a b : ℕ) :
    discreteIntervalLux orliczPsi (fun t=>m t+z t) a b≤
      discreteIntervalLux orliczPsi m a b+discreteIntervalLux orliczPsi z a b := by
  let U := discreteIntervalLux orliczPsi m a b
  let V := discreteIntervalLux orliczPsi z a b
  change discreteIntervalLux orliczPsi (fun t=>m t+z t) a b≤U+V
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfin
  have hU := (ENNReal.add_lt_top.mp hfin).1.ne
  have hV := (ENNReal.add_lt_top.mp hfin).2.ne
  let x := U.toReal+(ε:ℝ)/2
  let y := V.toReal+(ε:ℝ)/2
  have hx0 : 0<x := by dsimp [x]; positivity
  have hy0 : 0<y := by dsimp [y]; positivity
  have hx : U<ENNReal.ofReal x := by
    rw [←ENNReal.ofReal_toReal hU]
    exact (ENNReal.ofReal_lt_ofReal_iff hx0).2 (by dsimp [x]; exact lt_add_of_pos_right _ (by positivity))
  have hy : V<ENNReal.ofReal y := by
    rw [←ENNReal.ofReal_toReal hV]
    exact (ENNReal.ofReal_lt_ofReal_iff hy0).2 (by dsimp [y]; exact lt_add_of_pos_right _ (by positivity))
  have heq : ENNReal.ofReal (x+y)=U+V+ε := by
    rw [show x+y=U.toReal+V.toReal+(ε:ℝ) by dsimp [x,y]; ring,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hU,ENNReal.ofReal_toReal hV,ENNReal.ofReal_coe_nnreal]
  rw [←heq]
  apply discreteIntervalLux_le_of_modular _ _ (add_pos hx0 hy0)
  intro n π hπ hmem
  have hP := discreteIntervalLux_mono_modular actual_psi_monotone (by simp) m hx0 π hπ.monotone hmem hx
  have hQ := discreteIntervalLux_mono_modular actual_psi_monotone (by simp) z hy0 π hπ.monotone hmem hy
  let X := fun i : Fin n=>increment m π i
  let Y := fun i : Fin n=>increment z π i
  apply le_trans _ (psi_modular_triangle X Y (fun i=>norm_nonneg _) (fun i=>norm_nonneg _) hx0 hy0 hP hQ)
  apply Finset.sum_le_sum
  intro i hi
  apply actual_psi_monotone
    (show increment (fun t=>m t+z t) π i/(x+y)∈Ici 0 from div_nonneg (norm_nonneg _) (add_pos hx0 hy0).le)
    (show (X i+Y i)/(x+y)∈Ici 0 from div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (add_pos hx0 hy0).le)
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold increment X Y
  rw [show (m (π i.succ)+z (π i.succ))-(m (π i.castSucc)+z (π i.castSucc))=
      (m (π i.succ)-m (π i.castSucc))+(z (π i.succ)-z (π i.castSucc)) by abel]
  exact norm_add_le _ _

theorem discreteIntervalLux_translate (m : ℕ→H) (c:H) (a b:ℕ) :
    discreteIntervalLux orliczPsi (fun t=>m t+c) a b=discreteIntervalLux orliczPsi m a b := by
  unfold discreteIntervalLux
  congr with n
  congr with π
  split_ifs
  · simp [luxPartition,modular,increment,add_sub_add_right_eq_sub]
  · rfl

theorem discreteIntervalLux_le_totalVariation (m : ℕ→H) (N : ℕ) :
    discreteIntervalLux orliczPsi m 0 N≤ENNReal.ofReal (∑ n ∈ Finset.range N,‖m (n+1)-m n‖) := by
  have H := discreteIntervalLux_sum_blocks m (fun i:Fin (N+1)=>i.val) (fun _ _ h=>h)
  change discreteIntervalLux orliczPsi m 0 N≤
    ∑ i : Fin N,discreteIntervalLux orliczPsi m i.val (i.val+1) at H
  apply H.trans
  have H' := Finset.sum_le_sum (fun (i : Fin N) (_ : i∈Finset.univ)=>discreteIntervalLux_adjacent_le m i.val)
  apply H'.trans
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _),Fin.sum_univ_eq_sum_range (fun n=>‖m (n+1)-m n‖) N]
end
end R256.Actual

end

/-! ## R256.ActualBinaryPathLux -/

@[expose] public section

/-! Genuine finite discrete binary martingale path and critical
Luxemburg variation. True prefix endpoints of the energy interpolation,
exact time shifts through concatenation, and genuine discrete-to-real
partition transfer; repeated energy times are allowed. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem binaryWalk_append (v:List Bool→H) (w a b:List Bool) (x:H) :
    binaryWalk v w x (a++b)=binaryWalk v (w++a) (binaryWalk v w x a) b := by
  induction a generalizing w x with
  |nil => simp [binaryWalk]
  |cons c a ih =>
    simp only [List.cons_append,binaryWalk]
    rw [ih,show (w++[c])++a=w++c::a by simp [List.append_assoc]]

theorem binaryEnergy_append (v:List Bool→H) (w a b:List Bool) :
    binaryEnergy v w (a++b)=binaryEnergy v w a+binaryEnergy v (w++a) b := by
  induction a generalizing w with
  |nil => simp [binaryEnergy]
  |cons c a ih =>
    simp only [List.cons_append,binaryEnergy]
    rw [ih,show (w++[c])++a=w++c::a by simp [List.append_assoc]]
    ring

theorem binaryEnergy_take_mono (v:List Bool→H) (w p:List Bool) :
    Monotone (fun k:ℕ=>binaryEnergy v w (p.take k)) := by
  intro a b hab
  have he : (p.take a)++(p.take b).drop a=p.take b := by
    simpa only [List.take_take,min_eq_left hab,min_eq_right hab] using List.take_append_drop a (p.take b)
  change binaryEnergy v w (p.take a)≤binaryEnergy v w (p.take b)
  rw [←he,binaryEnergy_append]
  exact le_add_of_nonneg_right (binaryEnergy_nonneg v _ _)

theorem binaryEnergy_take_le (v:List Bool→H) (w p:List Bool) (k:ℕ) :
    binaryEnergy v w (p.take k)≤binaryEnergy v w p := by
  calc
    _≤binaryEnergy v w (p.take k)+binaryEnergy v (w++p.take k) (p.drop k) := le_add_of_nonneg_right (binaryEnergy_nonneg v _ _)
    _=_ := by rw [←binaryEnergy_append,List.take_append_drop]

def binaryPath (v:List Bool→H) (w p:List Bool) (k:ℕ) : H :=
  binaryWalk v w 0 (p.take k)

def binaryVariation (v:List Bool→H) (w p:List Bool) : ℝ≥0∞ :=
  discreteIntervalLux orliczPsi (binaryPath v w p) 0 p.length

theorem binaryPath_interp (v:List Bool→H) (w p:List Bool) (k:ℕ) :
    binaryPath v w p k=binaryInterp v w p (binaryEnergy v w (p.take k)) := by
  have H := binaryInterp_endpoint v w (p.take k) (p.drop k)
  rw [List.take_append_drop] at H
  exact H.symm

theorem binaryPath_prefix (v:List Bool→H) (w a b:List Bool) {k:ℕ} (hk:k≤a.length) :
    binaryPath v w (a++b) k=binaryPath v w a k := by
  unfold binaryPath
  rw [List.take_append_of_le_length hk]

theorem binaryPath_suffix (v:List Bool→H) (w a b:List Bool) (k:ℕ) :
    binaryPath v w (a++b) (a.length+k)=binaryPath v (w++a) b k+binaryWalk v w 0 a := by
  unfold binaryPath
  rw [List.take_append,binaryWalk_append,binaryWalk_translate]
  rw [List.take_of_length_le (by omega : a.length ≤ a.length+k),Nat.add_sub_cancel_left]
  abel

theorem binaryVariation_empty (v:List Bool→H) (w:List Bool) :
    binaryVariation v w []=0 := discreteIntervalLux_same _ _

theorem binaryVariation_prefix_mono (v:List Bool→H) (w a b:List Bool) :
    binaryVariation v w a≤binaryVariation v w (a++b) := by
  unfold binaryVariation
  rw [discreteIntervalLux_congr_on orliczPsi _ (binaryPath v w (a++b))
    (a:=0) (b:=a.length) (fun k hk=>(binaryPath_prefix v w a b hk.2).symm)]
  exact discreteIntervalLux_mono _ _ (fun k hk=>⟨hk.1,by simpa using hk.2.trans (Nat.le_add_right a.length b.length)⟩)

theorem discreteIntervalLux_shift_le (m:ℕ→H) (a N:ℕ) :
    discreteIntervalLux orliczPsi m a (a+N)≤
      discreteIntervalLux orliczPsi (fun k=>m (a+k)) 0 N := by
  unfold discreteIntervalLux
  apply iSup_le
  intro n
  apply iSup_le
  intro π
  split_ifs with hπ
  · let q := fun i:Fin (n+1)=>π i-a
    have hq (i:Fin (n+1)) : a+q i=π i := by
      have hh := (hπ.2 i).1
      change a≤π i at hh
      dsimp [q]
      omega
    have hqM : StrictMono q := by
      intro i j hij
      have hh := hπ.1 hij
      have hi := (hπ.2 i).1
      change q i<q j
      dsimp [q]
      omega
    have hqI (i:Fin (n+1)) : q i∈Icc (0:ℕ) N := by
      have H := (hπ.2 i).2
      exact ⟨Nat.zero_le _,by dsimp [q]; omega⟩
    refine le_iSup_of_le n (le_iSup_of_le q ?_)
    rw [if_pos ⟨hqM,hqI⟩]
    simp [luxPartition,modular,increment,hq]
  · exact bot_le

theorem binaryVariation_append_le (v:List Bool→H) (w a b:List Bool) :
    binaryVariation v w (a++b)≤binaryVariation v w a+binaryVariation v (w++a) b := by
  unfold binaryVariation
  rw [List.length_append]
  apply (discreteIntervalLux_subadditive _ (Nat.zero_le a.length) (Nat.le_add_right a.length b.length)).trans
  apply add_le_add
  · rw [discreteIntervalLux_congr_on orliczPsi _ (binaryPath v w a)
      (a:=0) (b:=a.length) (fun k hk=>binaryPath_prefix v w a b hk.2)]
  · apply (discreteIntervalLux_shift_le _ _ _).trans
    have H : (fun k=>binaryPath v w (a++b) (a.length+k))=
        (fun k=>binaryPath v (w++a) b k+binaryWalk v w 0 a) :=
      funext (binaryPath_suffix v w a b)
    rw [H,discreteIntervalLux_translate]

theorem binaryVariation_single_le (v:List Bool→H) (w:List Bool) (b:Bool) :
    binaryVariation v w [b]≤ENNReal.ofReal ‖v w‖ := by
  unfold binaryVariation
  apply (discreteIntervalLux_adjacent_le (binaryPath v w [b]) 0).trans
  simp [binaryPath,binaryWalk,binaryStep_norm]

theorem binaryVariation_lt_top (v:List Bool→H) (w p:List Bool) :
    binaryVariation v w p<⊤ :=
  (discreteIntervalLux_le_totalVariation (binaryPath v w p) p.length).trans_lt ENNReal.ofReal_lt_top

theorem binaryVariation_le_continuous_unit (v:List Bool→H) (w p:List Bool)
    (h:binaryEnergy v w p≤1) :
    binaryVariation v w p≤continuousLux orliczPsi (binaryInterp v w p) := by
  let U:=continuousLux orliczPsi (binaryInterp v w p)
  change _≤U
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hU
  let t:=U.toReal+(ε:ℝ)
  have ht : 0<t := by dsimp [t]; positivity
  have hfin:U≠⊤ := hU.ne
  have htU : U<ENNReal.ofReal t := by
    rw [←ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff ht).mpr (by dsimp [t]; exact lt_add_of_pos_right _ (by positivity))
  have he : ENNReal.ofReal t=U+ε := by
    dsimp [t]
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_toReal hfin,ENNReal.ofReal_coe_nnreal]
  rw [←he]
  apply discreteIntervalLux_le_of_modular _ _ ht
  intro n π hπ hI
  let q:=fun i:Fin (n+1)=>binaryEnergy v w (p.take (π i))
  have hqm : Monotone q := (binaryEnergy_take_mono v w p).comp hπ.monotone
  have hqI (i:Fin (n+1)) : q i∈Icc (0:ℝ) 1 := ⟨binaryEnergy_nonneg _ _ _,(binaryEnergy_take_le _ _ _ _).trans h⟩
  have H := psi_modular_nonstrict_of_intervalLux_lt (binaryInterp v w p)
    (a:=0) (b:=1) (binaryInterp_continuous v w p).continuousOn zero_le_one ht q hqm hqI
    (by rwa [intervalLux_unit])
  unfold modular increment
  simpa only [binaryPath_interp,q] using H

end
end R256.Actual

end
