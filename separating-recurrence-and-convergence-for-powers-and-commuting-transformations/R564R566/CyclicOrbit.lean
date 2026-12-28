module
public import R564R566.GowersComplex
public import R564R566.MultiplierCorrelation
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory
namespace PTZ.R564R566

variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]

def cyclicOrder (k K:ℕ) : ℕ := (k+2)*K

def orbitCut (V:ProbabilityAction ℤ Ω μ) {k K:ℕ}
    (f:Fin (k+1)→Ω→ℂ) (P z:ℤ) (ω:Ω) (i:Fin (k+1)) (x:ZMod (cyclicOrder k K)) : ℂ :=
  if i.val=0 ∧ K ≤ x.val then 0 else f i (V.shift ((i.val:ℤ)*z+P*(x.val:ℤ)) ω)

theorem orbitCut_measurable (V:ProbabilityAction ℤ Ω μ) {k K:ℕ}
    (f:Fin (k+1)→Ω→ℂ) (hf:∀i,Measurable (f i)) (P z:ℤ) (i:Fin (k+1)) (x:ZMod (cyclicOrder k K)) :
    Measurable (fun ω=>orbitCut V f P z ω i x) := by
  unfold orbitCut
  split
  · exact measurable_const
  · exact (hf i).comp (V.preserving _).measurable

theorem orbitCut_norm (V:ProbabilityAction ℤ Ω μ) {k K:ℕ}
    (f:Fin (k+1)→Ω→ℂ) (hf:∀i x,‖f i x‖ ≤ 1) (P z:ℤ) (ω:Ω) (i:Fin (k+1)) (x:ZMod (cyclicOrder k K)) :
    ‖orbitCut V f P z ω i x‖ ≤ 1 := by
  unfold orbitCut; split
  · simp
  · exact hf _ _

theorem cyclic_no_wrap {k K:ℕ} (i:Fin (k+1)) {x s:ZMod (cyclicOrder k K)}
    (hx:x.val < K) (hs:s.val ≤ K) :
    (x+(i.val:ℤ) • s).val=x.val+i.val*s.val := by
  have hB : x.val+i.val*s.val < cyclicOrder k K := by
    have hi:i.val ≤ k := by omega
    have h1 := Nat.mul_le_mul hi hs
    have hE : cyclicOrder k K=k*K+2*K := by simp [cyclicOrder,Nat.add_mul]
    omega
  have hq : 0 < cyclicOrder k K := by
    have hK : 0 < K := by omega
    unfold cyclicOrder
    positivity
  letI : NeZero (cyclicOrder k K) := ⟨hq.ne'⟩
  have he : x+(i.val:ℤ) • s = ((x.val+i.val*s.val:ℕ):ZMod (cyclicOrder k K)) := by
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    simp [nsmul_eq_mul]
  rw [he,ZMod.val_natCast_of_lt hB]

theorem orbit_product_cut_zero (V:ProbabilityAction ℤ Ω μ) {k K:ℕ}
    (f:Fin (k+1)→Ω→ℂ) (P z:ℤ) (ω:Ω) (x s:ZMod (cyclicOrder k K))
    (hx:K ≤ x.val) :
    (∏i:Fin (k+1),orbitCut V f P z ω i (x+(i.val:ℤ) • s))=0 := by
  apply prod_eq_zero (mem_univ (0:Fin (k+1)))
  simp [orbitCut,hx]

theorem orbit_product_identity (V:ProbabilityAction ℤ Ω μ) {k K:ℕ}
    (f:Fin (k+1)→Ω→ℂ) (P z:ℤ) (ω:Ω) (x s:ZMod (cyclicOrder k K))
    (hx:x.val < K) (hs:s.val ≤ K) :
    (∏i:Fin (k+1),orbitCut V f P z ω i (x+(i.val:ℤ) • s)) =
      powerPoint V (fun i:Fin (k+1)=>(i.val:ℤ)) f (z+P*(s.val:ℤ)) (V.shift (P*(x.val:ℤ)) ω) := by
  unfold powerPoint
  apply prod_congr rfl; intro i hi
  unfold orbitCut
  rw [cyclic_no_wrap i hx hs]
  have hcut : ¬(i.val=0 ∧ K ≤ x.val+i.val*s.val) := by
    intro h; rw [h.1,zero_mul,add_zero] at h; omega
  rw [if_neg hcut,←V.shift_add]
  congr 2
  push_cast
  ring

theorem integral_orbit_product (V:ProbabilityAction ℤ Ω μ) {k K:ℕ}
    (f:Fin (k+1)→Ω→ℂ) (P z:ℤ) (x s:ZMod (cyclicOrder k K)) (hs:s.val ≤ K) :
    (∫ω,∏i:Fin (k+1),orbitCut V f P z ω i (x+(i.val:ℤ) • s) ∂μ) =
      if x.val < K then powerCorrelation V (fun i:Fin (k+1)=>(i.val:ℤ)) f (z+P*(s.val:ℤ)) else 0 := by
  by_cases hx:x.val < K
  · rw [if_pos hx]
    simp_rw [orbit_product_identity V f P z _ x s hx hs]
    exact action_integral_shift V _ _
  · rw [if_neg hx]
    simp_rw [orbit_product_cut_zero V f P z _ x s (by omega)]
    simp

theorem meanC_eq_sum {I:Type*} [Fintype I] (f:I→ℂ) :
    meanC f=((Fintype.card I:ℂ)⁻¹)*(∑i,f i) := by
  simp [meanC,Finset.expect,NNRat.smul_def,smul_eq_mul]

theorem meanC_integrable {I:Type*} [Fintype I] (F:I→Ω→ℂ)
    (hF:∀i,Integrable (F i) μ) : Integrable (fun ω=>meanC (fun i=>F i ω)) μ := by
  simp_rw [meanC_eq_sum]
  have hh : Integrable (fun ω=>∑i,F i ω) μ := integrable_finsetSum _ fun i _=>hF i
  exact hh.const_mul _

theorem integral_meanC {I:Type*} [Fintype I] (F:I→Ω→ℂ) (hF:∀i,Integrable (F i) μ) :
    (∫ω,meanC (fun i=>F i ω) ∂μ)=meanC (fun i=>∫ω,F i ω ∂μ) := by
  simp_rw [meanC_eq_sum]
  rw [integral_const_mul,integral_finsetSum _ fun i _=>hF i]

def cyclicCorrelation (V:ProbabilityAction ℤ Ω μ) {k K:ℕ} [NeZero (cyclicOrder k K)]
    (f:Fin (k+1)→Ω→ℂ) (D:ZMod (cyclicOrder k K)→ℝ) (P z:ℤ) (ω:Ω) : ℂ :=
  cLinearCorrelation D (List.ofFn fun i:Fin (k+1)=>((i.val:ℤ),orbitCut V f P z ω i))

theorem cyclicCorrelation_cube (V:ProbabilityAction ℤ Ω μ) {k K:ℕ} [NeZero (cyclicOrder k K)] (f:Fin (k+1)→Ω→ℂ)
    (hf:∀i ω,‖f i ω‖ ≤ 1) (D:ZMod (cyclicOrder k K)→ℝ) (P z:ℤ) (ω:Ω) :
    ‖cyclicCorrelation V f D P z ω‖^(2^(k+1)) ≤ cubeEnergy D (k+1) := by
  unfold cyclicCorrelation
  have h := cLinearCorrelation_cube D (List.ofFn fun i:Fin (k+1)=>((i.val:ℤ),orbitCut V f P z ω i))
    (by intro h; have he:=congrArg List.length h; simp at he)
    (by intro a ha s; obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha; exact orbitCut_norm V f hf P z ω i s)
  simpa using h


theorem cyclic_cut_count {k K:ℕ} [NeZero (cyclicOrder k K)] (hK:0 < K) :
    ((univ:Finset (ZMod (cyclicOrder k K))).filter fun x=>x.val < K).card=K := by
  classical
  let q:=cyclicOrder k K
  have hq:0 < q := by dsimp [q,cyclicOrder];positivity
  letI:NeZero q := ⟨hq.ne'⟩
  let f : Fin K→ZMod q := fun i=>i.val
  have hval : ∀i:Fin K,(f i).val=i.val := fun i=>ZMod.val_natCast_of_lt
      (i.isLt.trans_le (by dsimp [q,cyclicOrder]; rw [Nat.add_mul]; omega))
  have hInj : Function.Injective f := fun i j he=>Fin.ext (by simpa only [hval] using congrArg ZMod.val he)
  have he : ((univ:Finset (ZMod q)).filter fun x=>x.val < K)=univ.image f := by
    ext x
    constructor
    · intro hx
      have hx' := (mem_filter.mp hx).2
      exact mem_image.mpr ⟨⟨x.val,hx'⟩,mem_univ _,ZMod.natCast_zmod_val x⟩
    · rintro hx
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _,by rw [hval]; exact i.isLt⟩
  rw [he,card_image_of_injective _ hInj,card_univ,Fintype.card_fin]

theorem integrated_cyclic_correlation (V:ProbabilityAction ℤ Ω μ) {k K:ℕ} [NeZero (cyclicOrder k K)] (hK:0 < K)
    (f:Fin (k+1)→Ω→ℂ) (hf:∀i,Measurable (f i)) (hb:∀i ω,‖f i ω‖ ≤ 1)
    (D:ZMod (cyclicOrder k K)→ℝ) (hD:∀s,s.val>K→D s=0) (P z:ℤ) :
    (∫ω,cyclicCorrelation V f D P z ω ∂μ)=
      ((K:ℂ)/(cyclicOrder k K:ℂ)^2)*
        ∑s:ZMod (cyclicOrder k K),(D s:ℂ)*powerCorrelation V (fun i:Fin (k+1)=>(i.val:ℤ)) f (z+P*(s.val:ℤ)) := by
  classical
  let q:=cyclicOrder k K
  have hq:0 < q := by dsimp [q,cyclicOrder]; positivity
  letI : NeZero q := ⟨hq.ne'⟩
  unfold cyclicCorrelation cLinearCorrelation cLinearFactors
  simp only [List.map_ofFn,List.prod_ofFn]
  let H := fun (x s:ZMod q) (ω:Ω)=>(D s:ℂ)*
    ∏ i:Fin (k+1),orbitCut V f P z ω i (x+(i.val:ℤ) • s)
  change (∫ω,meanC (fun x:ZMod q=>meanC (fun s:ZMod q=>H x s ω)) ∂μ)=_
  have hH : ∀x s,Integrable (H x s) μ := by
    intro x s
    apply Integrable.of_bound (by
      apply Measurable.aestronglyMeasurable
      exact measurable_const.mul (Finset.measurable_prod _ (fun i hi=>orbitCut_measurable V f hf P z i _))) ‖(D s:ℂ)‖
    apply ae_of_all
    intro ω
    unfold H
    rw [norm_mul,norm_prod]
    exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun i hi=>norm_nonneg _) (fun i hi=>orbitCut_norm V f hb P z ω i _))
  rw [integral_meanC _ (fun x=>meanC_integrable _ (hH x))]
  simp_rw [integral_meanC _ (hH _)]
  have hEq : ∀ x s:ZMod q,(∫ω,H x s ω ∂μ)=
      if x.val < K then (D s:ℂ)*powerCorrelation V (fun i:Fin (k+1)=>(i.val:ℤ)) f (z+P*(s.val:ℤ)) else 0 := by
    intro x s
    unfold H
    rw [integral_const_mul]
    by_cases hs:s.val ≤ K
    · rw [integral_orbit_product V f P z x s hs]
      split<;>simp
    · rw [hD s (lt_of_not_ge hs),Complex.ofReal_zero,zero_mul];split<;>simp
  simp_rw [hEq]
  rw [meanC_eq_sum]
  simp_rw [meanC_eq_sum]
  have he : ∀ x:ZMod q,(∑ s:ZMod q,if x.val < K then (D s:ℂ)*powerCorrelation V
      (fun i:Fin (k+1)=>(i.val:ℤ)) f (z+P*(s.val:ℤ)) else 0)=
      if x.val < K then ∑s:ZMod q,(D s:ℂ)*powerCorrelation V
      (fun i:Fin (k+1)=>(i.val:ℤ)) f (z+P*(s.val:ℤ)) else 0 := by
    intro x; split<;>simp
  simp_rw [he]
  rw [←mul_sum]
  have hCard : ((univ:Finset (ZMod q)).filter fun x=>x.val < K).card=K := cyclic_cut_count (k:=k) hK
  rw [←sum_filter]
  simp only [sum_const,ZMod.card,nsmul_eq_mul,hCard]
  dsimp [q]
  ring

end PTZ.R564R566
