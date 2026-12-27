module

public import R17.LipschitzIBP
public import R17.MovingBall
public import Mathlib.Algebra.Order.Group.MinMax
public import R17.BallBandGradient
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! ## R17.ProductIBP -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {d:ℕ}

lemma bounded_lipschitz_mul {f g:X d→ℝ} {Kf Kg F G:ℝ≥0}
    (hf:LipschitzWith Kf f) (hg:LipschitzWith Kg g)
    (hF:∀ x,‖f x‖≤ F) (hG:∀ x,‖g x‖≤ G) :
    LipschitzWith (F*Kg+G*Kf) (fun x=>f x*g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  have he : f x*g x-f y*g y=f x*(g x-g y)+g y*(f x-f y) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,←Real.norm_eq_abs (f x),←Real.norm_eq_abs (g y)]
  have ha:=hf.dist_le_mul x y
  have hb:=hg.dist_le_mul x y
  rw [Real.dist_eq] at ha hb
  have h1:=mul_le_mul (hF x) hb (abs_nonneg _) F.coe_nonneg
  have h2:=mul_le_mul (hG y) ha (abs_nonneg _) G.coe_nonneg
  push_cast
  nlinarith

lemma integrable_of_compact_support_bounded {f:X d→ℝ}
    (hm:AEStronglyMeasurable f volume) (hS:HasCompactSupport f)
    {B:ℝ} (hB:0≤ B) (hb:∀ x,‖f x‖≤ B):Integrable f volume := by
  have hI : Integrable ((tsupport f).indicator (fun _=>B)) volume := by
    rw [integrable_indicator_iff (show MeasurableSet (tsupport f) from isClosed_closure.measurableSet)]
    exact integrableOn_const hS.measure_lt_top.ne
  apply hI.mono' hm
  apply Eventually.of_forall
  intro x
  by_cases hx:x∈tsupport f
  · simpa [indicator_of_mem hx] using hb x
  · rw [indicator_of_notMem hx]
    have hz : f x=0 := by
      by_contra hn
      exact hx (subset_tsupport f hn)
    simp [hz]

lemma directional_derivative_norm_bound {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (v x:X d):
    ‖fderiv ℝ f x v‖≤(K:ℝ)*‖v‖ :=
  ((fderiv ℝ f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))

/-- Actual Lipschitz integration by parts for an arbitrary global bounded
Lipschitz probability weight and compactly supported Lipschitz increment.
This is the nonsmooth product identity in source Eq.(5.8). -/
theorem lipschitz_product_IBP {f g:X d→ℝ} {Kf Kg F G:ℝ≥0}
    (hf:LipschitzWith Kf f) (hg:LipschitzWith Kg g)
    (hF:∀ x,‖f x‖≤ F) (hG:∀ x,‖g x‖≤ G)
    (hS:HasCompactSupport g) (v:X d):
    (∫ x,f x*(fderiv ℝ g x v) ∂volume)=
      -(∫ x,g x*(fderiv ℝ f x v) ∂volume) := by
  have hder (h:X d→ℝ) : Measurable (fun x=>fderiv ℝ h x v) :=
    measurable_fderiv_apply_const ℝ h v
  have hSg' : HasCompactSupport (fun x=>fderiv ℝ g x v) := hS.fderiv_apply (𝕜:=ℝ) v
  have h1 : Integrable (fun x=>f x*(fderiv ℝ g x v)) volume := by
    apply integrable_of_compact_support_bounded
      (hf.continuous.measurable.mul (hder g)).aestronglyMeasurable
      hSg'.mul_left (B:=(F:ℝ)*((Kg:ℝ)*‖v‖)) (by positivity)
    intro x
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hF x) (directional_derivative_norm_bound hg v x)
      (norm_nonneg _) F.coe_nonneg
  have h2 : Integrable (fun x=>g x*(fderiv ℝ f x v)) volume := by
    apply integrable_of_compact_support_bounded
      (hg.continuous.measurable.mul (hder f)).aestronglyMeasurable
      hS.mul_right (B:=(G:ℝ)*((Kf:ℝ)*‖v‖)) (by positivity)
    intro x
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hG x) (directional_derivative_norm_bound hf v x)
      (norm_nonneg _) G.coe_nonneg
  have hP : (fun x=>fderiv ℝ (fun y=>f y*g y) x v)=ᵐ[volume]
      (fun x=>f x*(fderiv ℝ g x v)+g x*(fderiv ℝ f x v)) := by
    filter_upwards [hf.ae_differentiableAt (μ:=volume),hg.ae_differentiableAt (μ:=volume)] with x hx hy
    rw [(hx.hasFDerivAt.fun_mul hy.hasFDerivAt).fderiv]
    simp
  have h0:=integral_fderiv_zero_lipschitz
    (bounded_lipschitz_mul hf hg hF hG) hS.mul_left v
  rw [integral_congr_ae hP,integral_add h1 h2] at h0
  linarith

end
end R17

end

/-! ## R17.HatLipschitz -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ}

lemma hat_lipschitz : LipschitzWith 1 hat := by
  have H:LipschitzWith 1 (fun t:ℝ=>1-|t|):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,show 1-|x|-(1-|y|)=-(|x|-|y|) by ring,abs_neg,
      NNReal.coe_one,one_mul,Real.dist_eq]
    simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le x y
  exact H.const_max 0

lemma coordinate_scaled_hat_lipschitz {s:ℝ} (hs:0< s) (p:Fin d→ℤ) (i:Fin d) :
    LipschitzWith ⟨s⁻¹,inv_nonneg.mpr hs.le⟩ (fun x:X d=>hat (x i/s-p i)) := by
  have H : LipschitzWith ⟨s⁻¹,inv_nonneg.mpr hs.le⟩ (fun x:X d=>x i/s-(p i:ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,show x i/s-↑(p i)-(y i/s-↑(p i))=(x i-y i)/s by ring,
      abs_div,abs_of_pos hs,div_eq_inv_mul,dist_eq_norm]
    have H:=PiLp.norm_apply_le (x-y) i
    change |x i-y i|≤‖x-y‖ at H
    exact mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hs.le)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := hat_lipschitz.dist_le_mul (x i/s-(p i:ℝ)) (y i/s-(p i:ℝ))
  rw [NNReal.coe_one,one_mul] at h
  exact h.trans (H.dist_le_mul x y)

set_option backward.isDefEq.respectTransparency false in
/-- Actual d-dimensional hat Lipschitz constant d/s, obtained by
multiplying the normalized coordinate hats (each between zero and one). -/
theorem tensorHat_lipschitz {s:ℝ} (hs:0< s) (p:Fin d→ℤ) :
    LipschitzWith (d • (⟨s⁻¹,inv_nonneg.mpr hs.le⟩:ℝ≥0)) (tensorHat s p) := by
  let L:ℝ≥0:=⟨s⁻¹,inv_nonneg.mpr hs.le⟩
  let φ:Fin d→X d→ℝ:=fun i x=>hat (x i/s-p i)
  have hφ (i:Fin d): LipschitzWith L (φ i):=coordinate_scaled_hat_lipschitz hs p i
  have hbound (A:Finset (Fin d)) (x:X d):0≤∏ i∈A,φ i x ∧ ∏i∈A,φ i x≤1:=by
    exact ⟨prod_nonneg (fun i _=>hat_nonneg _),prod_le_one₀ (fun i _=>hat_nonneg _)
      (fun i _=>hat_le_one _)⟩
  have hProd : ∀ A:Finset (Fin d),LipschitzWith (A.card • L) (fun x=>∏i∈A,φ i x) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      simp only [card_empty,zero_nsmul,prod_empty]
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp
    | insert i A hi ih =>
      have H:=bounded_lipschitz_mul (F:=1) (G:=1) (hφ i) ih
        (fun x=>by
          change ‖hat (x i/s-p i)‖≤1
          rw [Real.norm_of_nonneg (hat_nonneg _)]
          exact hat_le_one _)
        (fun x=>by rw [Real.norm_of_nonneg (hbound A x).1];exact (hbound A x).2)
      simp only [one_mul] at H
      rw [card_insert_of_notMem hi,add_nsmul,one_nsmul]
      simpa [prod_insert hi] using H
  have H:=hProd univ
  have he : tensorHat s p = (fun x => ∏ i,φ i x) := by funext x; unfold tensorHat φ; rfl
  rw [he]
  rw [card_univ,Fintype.card_fin] at H
  change LipschitzWith (d • L) (fun x => ∏ i,φ i x)
  exact H

/-- A finite subfamily of actual hats has total weight at most one.
Complete partition for arbitrary positions comes from adding the two
true neighboring coordinates to the finite rectangular grid. -/
theorem finite_tensorHats_subpartition (s:ℝ) (P:Finset (Fin d→ℤ)) (x:X d):
    ∑ p∈P,tensorHat s p x≤1 := by
  let F:Fin d→Finset ℤ:=fun i=>P.image (fun p=>p i)∪{⌊x i/s⌋,⌊x i/s⌋+1}
  have hsub:P⊆Fintype.piFinset F:=by
    intro p hp
    rw [Fintype.mem_piFinset]
    intro i
    exact mem_union_left _ (mem_image_of_mem _ hp)
  have h0:∀i,⌊x i/s⌋∈F i:=fun i=>mem_union_right _ (mem_insert_self _ _)
  have h1:∀i,⌊x i/s⌋+1∈F i:=fun i=>mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>tensorHat_nonneg s p x)).trans_eq
    (tensorHat_partition_finite s F x h0 h1)

/-- At most 2^d actual product hats are active at any point. This is
not a bound on topological boundary cells, but on nonzero hats, which
is the correct count for their actual ae gradients. -/
theorem finite_active_hats_card (s:ℝ) (P:Finset (Fin d→ℤ)) (x:X d):
    (P.filter fun p=>tensorHat s p x≠0).card≤2^d := by
  let F:Fin d→Finset ℤ:=fun i=>{⌊x i/s⌋,⌊x i/s⌋+1}
  have hsub:(P.filter fun p=>tensorHat s p x≠0)⊆Fintype.piFinset F:=by
    intro p hp
    have hh := (mem_filter.mp hp).2
    rw [Fintype.mem_piFinset]
    intro i
    have hn:hat (x i/s-p i)≠0:=(prod_ne_zero_iff.mp hh) i (mem_univ _)
    by_contra hp'
    have h₀:p i≠⌊x i/s⌋:=by
      intro h;apply hp';dsimp [F];rw [h];exact mem_insert_self _ _
    have h₁:p i≠⌊x i/s⌋+1:=by
      intro h;apply hp';dsimp [F];rw [h];exact mem_insert_of_mem (mem_singleton_self _)
    exact hn (hat_grid_zero_other _ _ h₀ h₁)
  refine (card_le_card hsub).trans_eq ?_
  rw [Fintype.card_piFinset]
  have hF (i:Fin d):(F i).card=2:=by
    dsimp [F]
    rw [card_insert_of_notMem,card_singleton]
    simp
  simp_rw [hF]
  simp

end
end R17

end
/-! ## R17.GridRefinement -/

@[expose] public section

namespace R17
open Finset Set Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}

def gridCenter (s:ℝ) (p:Fin d→ℤ):X d:=WithLp.toLp 2 (fun i=>s*(p i:ℝ))

@[simp] lemma gridCenter_apply (s : ℝ) (p : Fin d → ℤ) (i : Fin d) : gridCenter s p i = s*(p i:ℝ) := by
  unfold gridCenter; rw [PiLp.toLp_apply]

def interpolationCoeff (s:ℝ) (p q:Fin d→ℤ):ℝ :=
    tensorHat s p (gridCenter (s/2) q)

lemma interpolationCoeff_nonneg (s:ℝ) (p q:Fin d→ℤ):
    0≤ interpolationCoeff s p q:=tensorHat_nonneg _ _ _

lemma childShift_injective : Function.Injective childShift := by
  intro j k
  fin_cases j <;> fin_cases k <;> norm_num [childShift]

lemma fineChild_injective (p:Fin d→ℤ):Function.Injective (fineChild p) := by
  intro a b h
  funext i
  apply childShift_injective
  have H:=congrFun h i
  exact add_left_cancel H

lemma interpolationCoeff_fineChild {s:ℝ} (hs:s≠0) (p:Fin d→ℤ)
    (j:Fin d→Fin 3):
    interpolationCoeff s p (fineChild p j)=fineWeight j := by
  unfold interpolationCoeff tensorHat fineWeight
  apply prod_congr rfl
  intro i hi
  have he: gridCenter (s/2) (fineChild p j) i/s-(p i:ℝ)=(childShift (j i):ℝ)/2:=by
    simp only [gridCenter_apply,fineChild,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    field_simp [hs]
    ring
  rw [he]
  generalize h:j i=b
  fin_cases b <;> norm_num [hat,childShift,childWeight,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),max_eq_right (by norm_num : (0:ℝ)≤1/2)]

lemma nonzero_interpolation_child {s:ℝ} (hs:0< s) {p q:Fin d→ℤ}
    (h:interpolationCoeff s p q≠0):
    ∃j:Fin d→Fin 3,fineChild p j=q := by
  have hbound:=tensorHat_support_coordinate hs h
  have hr (i:Fin d): |(q i:ℝ)-2*(p i:ℝ)|<2:=by
    have H:=hbound i
    have he:gridCenter (s/2) q i-s*(p i:ℝ)=(s/2)*((q i:ℝ)-2*(p i:ℝ)):=by
      rw [gridCenter_apply]
      ring
    rw [he,abs_mul,abs_of_pos (by positivity : 0< s/2)] at H
    exact ((mul_lt_mul_iff_of_pos_left (by positivity:0< s/2)).mp (by linarith only [H,hs]:s/2*|(q i:ℝ)-2*(p i:ℝ)|< s/2*2))
  have hInt (i:Fin d): -1≤ q i-2*p i ∧ q i-2*p i≤1:=by
    have HH:=abs_lt.mp (hr i)
    have hA : (-2:ℤ)< q i-2*p i:=by exact_mod_cast HH.1
    have hB : q i-2*p i<(2:ℤ):=by exact_mod_cast HH.2
    omega
  let j:Fin d→Fin 3:=fun i=>if q i-2*p i= -1 then 0 else if q i-2*p i=0 then 1 else 2
  refine ⟨j,?_⟩
  funext i
  unfold fineChild j
  have H:=hInt i
  split_ifs with h1 h2
  · norm_num [childShift];omega
  · norm_num [childShift];omega
  · norm_num [childShift];omega

lemma interpolationCoeff_of_not_child {s:ℝ} (hs:0< s) {p q:Fin d→ℤ}
    (h:∀j:Fin d→Fin 3,fineChild p j≠q):
    interpolationCoeff s p q=0:=by
  by_contra hh
  obtain ⟨j,hj⟩:=nonzero_interpolation_child hs hh
  exact h j hj

/-- Finite-grid actual refinement at every point where omitted fine
hats vanish. This allows one generously padded fixed lattice index
box at all scales without artificial boundary mass. -/
theorem actual_finite_refinement {s:ℝ} (hs:0< s) (p:Fin d→ℤ)
    (F:Finset (Fin d→ℤ)) (x:X d)
    (hF:∀q, q∉F→ tensorHat (s/2) q x=0):
    tensorHat s p x=∑q∈F,interpolationCoeff s p q*tensorHat (s/2) q x := by
  rw [tensorHat_refine hs.ne']
  let D:Finset (Fin d→ℤ):=Finset.univ.image (fineChild p)
  have H1 : (∑j:Fin d→Fin 3,fineWeight j*tensorHat (s/2) (fineChild p j) x)=
      ∑q∈D,interpolationCoeff s p q*tensorHat (s/2) q x:=by
    unfold D
    rw [sum_image (fun a _ b _ h=>fineChild_injective p h)]
    exact sum_congr rfl (fun j _=>by rw [interpolationCoeff_fineChild hs.ne'])
  rw [H1]
  have H2 : (∑q∈D,interpolationCoeff s p q*tensorHat (s/2) q x)=
      ∑q∈D∪F,interpolationCoeff s p q*tensorHat (s/2) q x:=by
    apply sum_subset (subset_union_left)
    intro q _ hq
    rw [interpolationCoeff_of_not_child hs (fun j hj=>hq (mem_image.mpr ⟨j,mem_univ _,hj⟩)),zero_mul]
  have H3 : (∑q∈F,interpolationCoeff s p q*tensorHat (s/2) q x)=
      ∑q∈D∪F,interpolationCoeff s p q*tensorHat (s/2) q x:=by
    apply sum_subset (subset_union_right)
    intro q _ hq
    rw [hF q hq,mul_zero]
  exact H2.trans H3.symm

end
end R17

end

/-! ## R17.ScalarCancellation -/

@[expose] public section

namespace R17
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

/-- A literal cancellation of a finite signed density. The total residual
and error norms add to the input norm, and the zero-mass error and
sign-definite remainder never create new pointwise support. -/
structure DensitySplit (μ : Measure Z) (f : Z→ℝ) where
  rem : Z→ℝ
  err : Z→ℝ
  rem_integrable : Integrable rem μ
  err_integrable : Integrable err μ
  split : ∀ x, rem x+err x=f x
  zero_err : ∫ x,err x ∂μ=0
  rem_mass : ∫ x,rem x ∂μ=∫ x,f x ∂μ
  rem_nonneg : (0≤∫ x,f x ∂μ) → ∀x,0≤ rem x
  rem_nonpos : ((∫ x,f x ∂μ)≤0) → ∀x,rem x≤0
  norm_split : ∀ x, |rem x|+|err x|=|f x|
  rem_support : Function.support rem⊆Function.support f
  err_support : Function.support err⊆Function.support f

lemma densitySplit_norm {f : Z→ℝ} (S : DensitySplit μ f) :
    (∫ x,|S.rem x| ∂μ)+(∫ x,|S.err x| ∂μ)=∫ x,|f x| ∂μ := by
  rw [←integral_add S.rem_integrable.abs S.err_integrable.abs]
  exact integral_congr_ae (Eventually.of_forall S.norm_split)

/-- Positive total mass case of the proportional cancellation in §5.1. -/
theorem density_split_nonneg {f : Z→ℝ} (hf : Integrable f μ)
    (hF : 0≤∫ x,f x ∂μ) : Nonempty (DensitySplit μ f) := by
  classical
  let p : Z→ℝ := fun x=>(|f x|+f x)/2
  let n : Z→ℝ := fun x=>(|f x|-f x)/2
  have hp : Integrable p μ := (hf.abs.add hf).div_const 2
  have hn : Integrable n μ := (hf.abs.sub hf).div_const 2
  have hp0 : ∀x,0≤ p x := by intro x; dsimp [p]; linarith [neg_abs_le (f x)]
  have hn0 : ∀x,0≤ n x := by intro x; dsimp [n]; linarith [le_abs_self (f x)]
  have hpn : ∀x,p x-n x=f x := by intro x; dsimp [p,n]; ring
  let P:=∫ x,p x ∂μ
  let N:=∫ x,n x ∂μ
  have hP : 0≤ P := integral_nonneg hp0
  have hN : 0≤ N := integral_nonneg hn0
  have hmass : P-N=∫ x,f x ∂μ := by
    dsimp [P,N]
    rw [←integral_sub hp hn]
    exact integral_congr_ae (Eventually.of_forall hpn)
  have hNP : N≤ P := by linarith
  by_cases hz:P=0
  · have hzero : ∫ x,f x ∂μ=0 := by linarith
    refine ⟨{
      rem := fun _=>0
      err := f
      rem_integrable := integrable_zero _ _ _
      err_integrable := hf
      split := by simp
      zero_err := hzero
      rem_mass := by simp [hzero]
      rem_nonneg := by simp
      rem_nonpos := by simp
      norm_split := by simp
      rem_support := by simp
      err_support := Subset.rfl }⟩
  · have hPpos : 0< P := lt_of_le_of_ne hP (Ne.symm hz)
    let c := N/P
    have hc0 : 0≤ c := div_nonneg hN hP
    have hc1 : c≤1 := (div_le_one hPpos).mpr hNP
    have hcP : c*P=N := div_mul_cancel₀ _ hz
    let r : Z→ℝ := fun x=>(1-c)*p x
    let b : Z→ℝ := fun x=>c*p x-n x
    have hr : Integrable r μ := hp.const_mul _
    have hb : Integrable b μ := (hp.const_mul _).sub hn
    have hsplit : ∀x,r x+b x=f x := by
      intro x
      dsimp [r,b]
      rw [←hpn x]
      ring
    have hbm : ∫ x,b x ∂μ=0 := by
      simp only [b, integral_sub (hp.const_mul c) hn, integral_const_mul]
      change c*P-N=0
      rw [hcP,sub_self]
    have hrm : ∫ x,r x ∂μ=∫ x,f x ∂μ := by
      have H : (∫ x,r x ∂μ)+(∫ x,b x ∂μ)=∫ x,f x ∂μ := by
        rw [←integral_add hr hb]
        exact integral_congr_ae (Eventually.of_forall hsplit)
      linarith
    have hr0 : ∀x,0≤ r x := fun x=>mul_nonneg (sub_nonneg.mpr hc1) (hp0 x)
    have hrneg : (∫ x,f x ∂μ)≤0 → ∀x,r x≤0 := by
      intro hf0 x
      have hPN : P=N := by linarith
      have hc : c=1 := by dsimp [c]; rw [←hPN,div_self hz]
      simp [r,hc]
    have hnorm : ∀x, |r x|+|b x|=|f x| := by
      intro x
      by_cases hx : 0≤ f x
      · have hp' : p x=f x := by dsimp [p]; rw [abs_of_nonneg hx]; ring
        have hn' : n x=0 := by dsimp [n]; rw [abs_of_nonneg hx,sub_self,zero_div]
        have hb0 : 0≤ b x := by rw [show b x = c*p x-n x by rfl,hn',sub_zero]; exact mul_nonneg hc0 (hp0 x)
        rw [abs_of_nonneg (hr0 x),abs_of_nonneg hb0,abs_of_nonneg hx,hsplit x]
      · have hx' : f x≤0 := le_of_not_ge hx
        have hp' : p x=0 := by dsimp [p]; rw [abs_of_nonpos hx']; ring
        have hrz : r x=0 := by simp [r,hp']
        rw [hrz,abs_zero,zero_add]
        have hb' : b x=f x := by simpa [hrz] using hsplit x
        rw [hb']
    have hrem_s : Function.support r⊆Function.support f := by
      intro x hx
      by_contra H
      have hx0 : f x=0 := by simpa [Function.mem_support] using H
      apply hx
      simp [r,p,hx0]
    have herr_s : Function.support b⊆Function.support f := by
      intro x hx
      by_contra H
      have hx0 : f x=0 := by simpa [Function.mem_support] using H
      apply hx
      simp [b,p,n,hx0]
    exact ⟨⟨r,b,hr,hb,hsplit,hbm,hrm,fun _=>hr0,hrneg,hnorm,hrem_s,herr_s⟩⟩

/-- Actual scalar cancellation for every integrable signed density. -/
theorem density_split {f : Z→ℝ} (hf : Integrable f μ) :
    Nonempty (DensitySplit μ f) := by
  by_cases hF:0≤∫ x,f x ∂μ
  · exact density_split_nonneg hf hF
  · have hF' : 0≤∫ x,-f x ∂μ := by rw [integral_neg]; linarith
    obtain ⟨S⟩:=density_split_nonneg hf.neg hF'
    refine ⟨{
      rem := fun x=>-S.rem x
      err := fun x=>-S.err x
      rem_integrable := S.rem_integrable.neg
      err_integrable := S.err_integrable.neg
      split := ?_
      zero_err := by rw [integral_neg,S.zero_err,neg_zero]
      rem_mass := by rw [integral_neg,S.rem_mass]; simp only [Pi.neg_apply,integral_neg,neg_neg]
      rem_nonneg := by intro H; exact (hF H).elim
      rem_nonpos := ?_
      norm_split := by intro x; simpa [abs_neg] using S.norm_split x
      rem_support := ?_
      err_support := ?_ }⟩
    · intro x
      have h:=S.split x
      simp only [Pi.neg_apply] at h
      linarith
    · intro _ x
      exact neg_nonpos.mpr (S.rem_nonneg hF' x)
    · intro x hx
      have ht : x ∈ Function.support S.rem := by simpa [Function.mem_support] using hx
      simpa [Function.mem_support] using S.rem_support ht
    · intro x hx
      have ht : x ∈ Function.support S.err := by simpa [Function.mem_support] using hx
      simpa [Function.mem_support] using S.err_support ht

end
end R17

end

/-! ## R17.MeasurableCancellation -/

@[expose] public section

namespace R17
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

/-- Positive total mass case of the proportional cancellation in §5.1. -/
theorem density_split_nonneg_measurable {f : Z→ℝ} (hf : Integrable f μ) (hm:Measurable f)
    (hF : 0≤∫ x,f x ∂μ) : ∃ S:DensitySplit μ f,Measurable S.rem ∧ Measurable S.err := by
  classical
  let p : Z→ℝ := fun x=>(|f x|+f x)/2
  let n : Z→ℝ := fun x=>(|f x|-f x)/2
  have hp : Integrable p μ := (hf.abs.add hf).div_const 2
  have hn : Integrable n μ := (hf.abs.sub hf).div_const 2
  have hp0 : ∀x,0≤ p x := by intro x; dsimp [p]; linarith [neg_abs_le (f x)]
  have hn0 : ∀x,0≤ n x := by intro x; dsimp [n]; linarith [le_abs_self (f x)]
  have hpn : ∀x,p x-n x=f x := by intro x; dsimp [p,n]; ring
  let P:=∫ x,p x ∂μ
  let N:=∫ x,n x ∂μ
  have hP : 0≤ P := integral_nonneg hp0
  have hN : 0≤ N := integral_nonneg hn0
  have hmass : P-N=∫ x,f x ∂μ := by
    dsimp [P,N]
    rw [←integral_sub hp hn]
    exact integral_congr_ae (Eventually.of_forall hpn)
  have hNP : N≤ P := by linarith
  by_cases hz:P=0
  · have hzero : ∫ x,f x ∂μ=0 := by linarith
    refine ⟨{
      rem := fun _=>0
      err := f
      rem_integrable := integrable_zero _ _ _
      err_integrable := hf
      split := by simp
      zero_err := hzero
      rem_mass := by simp [hzero]
      rem_nonneg := by simp
      rem_nonpos := by simp
      norm_split := by simp
      rem_support := by simp
      err_support := Subset.rfl },measurable_const,hm⟩
  · have hPpos : 0< P := lt_of_le_of_ne hP (Ne.symm hz)
    let c := N/P
    have hc0 : 0≤ c := div_nonneg hN hP
    have hc1 : c≤1 := (div_le_one hPpos).mpr hNP
    have hcP : c*P=N := div_mul_cancel₀ _ hz
    let r : Z→ℝ := fun x=>(1-c)*p x
    let b : Z→ℝ := fun x=>c*p x-n x
    have hr : Integrable r μ := hp.const_mul _
    have hb : Integrable b μ := (hp.const_mul _).sub hn
    have hsplit : ∀x,r x+b x=f x := by
      intro x
      dsimp [r,b]
      rw [←hpn x]
      ring
    have hbm : ∫ x,b x ∂μ=0 := by
      simp only [b, integral_sub (hp.const_mul c) hn, integral_const_mul]
      change c*P-N=0
      rw [hcP,sub_self]
    have hrm : ∫ x,r x ∂μ=∫ x,f x ∂μ := by
      have H : (∫ x,r x ∂μ)+(∫ x,b x ∂μ)=∫ x,f x ∂μ := by
        rw [←integral_add hr hb]
        exact integral_congr_ae (Eventually.of_forall hsplit)
      linarith
    have hr0 : ∀x,0≤ r x := fun x=>mul_nonneg (sub_nonneg.mpr hc1) (hp0 x)
    have hrneg : (∫ x,f x ∂μ)≤0 → ∀x,r x≤0 := by
      intro hf0 x
      have hPN : P=N := by linarith
      have hc : c=1 := by dsimp [c]; rw [←hPN,div_self hz]
      simp [r,hc]
    have hnorm : ∀x, |r x|+|b x|=|f x| := by
      intro x
      by_cases hx : 0≤ f x
      · have hp' : p x=f x := by dsimp [p]; rw [abs_of_nonneg hx]; ring
        have hn' : n x=0 := by dsimp [n]; rw [abs_of_nonneg hx,sub_self,zero_div]
        have hb0 : 0≤ b x := by rw [show b x = c*p x-n x by rfl,hn',sub_zero]; exact mul_nonneg hc0 (hp0 x)
        rw [abs_of_nonneg (hr0 x),abs_of_nonneg hb0,abs_of_nonneg hx,hsplit x]
      · have hx' : f x≤0 := le_of_not_ge hx
        have hp' : p x=0 := by dsimp [p]; rw [abs_of_nonpos hx']; ring
        have hrz : r x=0 := by simp [r,hp']
        rw [hrz,abs_zero,zero_add]
        have hb' : b x=f x := by simpa [hrz] using hsplit x
        rw [hb']
    have hrem_s : Function.support r⊆Function.support f := by
      intro x hx
      by_contra H
      have hx0 : f x=0 := by simpa [Function.mem_support] using H
      apply hx
      simp [r,p,hx0]
    have herr_s : Function.support b⊆Function.support f := by
      intro x hx
      by_contra H
      have hx0 : f x=0 := by simpa [Function.mem_support] using H
      apply hx
      simp [b,p,n,hx0]
    have hpm:Measurable p:=(hm.abs.add hm).div_const _
    have hnm:Measurable n:=(hm.abs.sub hm).div_const _
    exact ⟨⟨r,b,hr,hb,hsplit,hbm,hrm,fun _=>hr0,hrneg,hnorm,hrem_s,herr_s⟩,
      measurable_const.mul hpm,(measurable_const.mul hpm).sub hnm⟩

/-- Actual scalar cancellation for every integrable signed density. -/
theorem density_split_measurable {f : Z→ℝ} (hf : Integrable f μ) (hm:Measurable f) :
    ∃ S:DensitySplit μ f,Measurable S.rem ∧ Measurable S.err := by
  by_cases hF:0≤∫ x,f x ∂μ
  · exact density_split_nonneg_measurable hf hm hF
  · have hF' : 0≤∫ x,-f x ∂μ := by rw [integral_neg]; linarith
    obtain ⟨S,hSm,hSe⟩:=density_split_nonneg_measurable hf.neg hm.neg hF'
    refine ⟨{
      rem := fun x=>-S.rem x
      err := fun x=>-S.err x
      rem_integrable := S.rem_integrable.neg
      err_integrable := S.err_integrable.neg
      split := ?_
      zero_err := by rw [integral_neg,S.zero_err,neg_zero]
      rem_mass := by rw [integral_neg,S.rem_mass]; simp only [Pi.neg_apply,integral_neg,neg_neg]
      rem_nonneg := by intro H; exact (hF H).elim
      rem_nonpos := ?_
      norm_split := by intro x; simpa [abs_neg] using S.norm_split x
      rem_support := ?_
      err_support := ?_ },hSm.neg,hSe.neg⟩
    · intro x
      have h:=S.split x
      simp only [Pi.neg_apply] at h
      linarith
    · intro _ x
      exact neg_nonpos.mpr (S.rem_nonneg hF' x)
    · intro x hx
      have ht : x ∈ Function.support S.rem := by simpa [Function.mem_support] using hx
      simpa [Function.mem_support] using S.rem_support ht
    · intro x hx
      have ht : x ∈ Function.support S.err := by simpa [Function.mem_support] using hx
      simpa [Function.mem_support] using S.err_support ht

end
end R17

end

/-! ## R17.CancellationTree -/

@[expose] public section

namespace R17
open MeasureTheory Finset Set Real
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
variable {P Q:Type*} [Fintype P] [Fintype Q]

def scalarIncoming (w:P→Q→ℝ) (ρ:Q→Z→ℝ) (p:P) (x:Z):ℝ :=
  ∑ q,w p q*ρ q x

lemma incoming_integrable (w:P→Q→ℝ) {ρ:Q→Z→ℝ}
    (hr:∀q,Integrable (ρ q) μ) (p:P):
    Integrable (scalarIncoming w ρ p) μ := by
  unfold scalarIncoming
  exact integrable_finsetSum _ (fun q _=>(hr q).const_mul _)

/-- Actual parent density split after receiving fine residuals. Exact
zero-mass errors and one-sign remainder are constructed by DensitySplit
at every parent. The sum of parent norms pays no more than the child
remainder total under the true column-stochastic coefficients. -/
theorem scalar_cancellation_step (w:P→Q→ℝ) {ρ:Q→Z→ℝ}
    (hr:∀q,Integrable (ρ q) μ) (hw:∀p q,0≤ w p q)
    (hc:∀q,∑ p,w p q=1):
    ∃ S:(p:P)→DensitySplit μ (scalarIncoming w ρ p),
      (∑ p,((∫ x,|(S p).err x| ∂μ)+(∫ x,|(S p).rem x| ∂μ)))≤
      ∑ q,∫ x,|ρ q x| ∂μ := by
  have hS (p:P):Nonempty (DensitySplit μ (scalarIncoming w ρ p)) :=
    density_split (incoming_integrable w hr p)
  let S:(p:P)→DensitySplit μ (scalarIncoming w ρ p):=fun p=>Classical.choice (hS p)
  refine ⟨S,?_⟩
  have he (p:P) :
      (∫ x,|(S p).err x| ∂μ)+(∫ x,|(S p).rem x| ∂μ) =
        ∫ x,|scalarIncoming w ρ p x| ∂μ := by
    rw [add_comm,densitySplit_norm]
  simp_rw [he]
  have hbound (p:P) :
      (∫ x,|scalarIncoming w ρ p x| ∂μ)≤∑ q,w p q*(∫ x,|ρ q x| ∂μ) := by
    have hi : Integrable (fun x=>∑ q,w p q*|ρ q x|) μ :=
      integrable_finsetSum _ (fun q _=>(hr q).abs.const_mul _)
    have H := integral_mono (incoming_integrable w hr p).abs hi (fun x=>by
      unfold scalarIncoming
      refine (abs_sum_le_sum_abs _ _).trans_eq ?_
      apply sum_congr rfl;intro q hq
      rw [abs_mul,abs_of_nonneg (hw p q)])
    rw [integral_finsetSum] at H
    · simp_rw [integral_const_mul] at H
      exact H
    · exact fun q _=>(hr q).abs.const_mul _
  refine (sum_le_sum fun p _=>hbound p).trans_eq ?_
  exact sum_refinement_columns w (fun q=>∫ x,|ρ q x| ∂μ) hc

/-- Exact global scalar cancellation accounting for finitely many
successive levels, once the actual one-step density splits are taken.
No geometric growth in N is lost. -/
theorem cancellation_telescoping (Rem Err:ℕ→ℝ) {V:ℝ}
    (hR:∀k,0≤ Rem k) (hE:∀k,0≤ Err k)
    (h0:Err 0+Rem 0≤ V)
    (hstep:∀k,Err (k+1)+Rem (k+1)≤ Rem k) :
    ∀ k, (∑ l∈range (k+1),Err l)+Rem k≤ V := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [sum_range_succ]
    linarith [hstep k]

/-- Geometric upper majorant for the square-root scale tail charge (sqrt (1/2) < 3/4), uniform over N. This is the
scalar sum in source (5.4) after the true column transport. -/
theorem geometric_half_charge (E:ℕ→ℝ) (N:ℕ) (hE:∀k,0≤ E k) :
    (∑ l∈range N, E l*(∑ k∈range (l+1),(3/4:ℝ)^(l-k)))≤
      4*∑ l∈range N,E l := by
  rw [mul_sum]
  apply sum_le_sum
  intro l hl
  have hG:(∑ k∈range (l+1),(3/4:ℝ)^(l-k))≤4:=by
    have hs : (∑ k∈range (l+1),(3/4:ℝ)^(l-k)) =
        ∑ k∈range (l+1),(3/4:ℝ)^k:=by
      simpa using (sum_range_reflect (fun k=>(3/4:ℝ)^k) (l+1))
    rw [hs]
    have H:=geom_sum_mul (3/4:ℝ) (l+1)
    nlinarith [pow_nonneg (by norm_num : 0≤(3/4:ℝ)) (l+1)]
  nlinarith [mul_le_mul_of_nonneg_left hG (hE l)]

end
end R17

end

/-! ## R17.MultiscaleCancellation -/

@[expose] public section

namespace R17
open MeasureTheory Set Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {Y:Type*} [MeasurableSpace Y] (μ:Measure Y)
variable {I:Type*} [Fintype I]

structure ActualDensity where
  val:Y→ℝ
  measurable_val:Measurable val
  integrable_val:Integrable val μ

def actualDensitySplit (f:ActualDensity μ):DensitySplit μ f.val :=
  Classical.choose (density_split_measurable f.integrable_val f.measurable_val)
lemma actualSplit_rem_measurable (f:ActualDensity μ):Measurable (actualDensitySplit μ f).rem :=
  (Classical.choose_spec (density_split_measurable f.integrable_val f.measurable_val)).1
lemma actualSplit_err_measurable (f:ActualDensity μ):Measurable (actualDensitySplit μ f).err :=
  (Classical.choose_spec (density_split_measurable f.integrable_val f.measurable_val)).2

def actualResidual (f:ActualDensity μ):ActualDensity μ:=
  ⟨(actualDensitySplit μ f).rem,actualSplit_rem_measurable μ f,(actualDensitySplit μ f).rem_integrable⟩
def actualError (f:ActualDensity μ):ActualDensity μ:=
  ⟨(actualDensitySplit μ f).err,actualSplit_err_measurable μ f,(actualDensitySplit μ f).err_integrable⟩

def transportDensity (w:I→I→ℝ) (f:I→ActualDensity μ) (p:I):ActualDensity μ:=
  ⟨fun y=>∑q,w p q*(f q).val y,
    Finset.measurable_sum _ (fun q _=>measurable_const.mul (f q).measurable_val),
    integrable_finsetSum _ (fun q _=>(f q).integrable_val.const_mul _)⟩

/-- Reverse-time indexing: level 0 is finest and k+1 is its genuine
parent grid. Every returned object is an actual measurable signed
density, with a genuine integrable value. -/
def cancellationInput (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ):ℕ→I→ActualDensity μ
  | 0 => f₀
  | k+1 => transportDensity μ (w k) (fun q=>actualResidual μ (cancellationInput w f₀ k q))

def cancellationResidual (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ) (k:ℕ) (p:I):ActualDensity μ:=
  actualResidual μ (cancellationInput μ w f₀ k p)
def cancellationError (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ) (k:ℕ) (p:I):ActualDensity μ:=
  actualError μ (cancellationInput μ w f₀ k p)

def rawMultiscaleDensity (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ):ℕ→I→ActualDensity μ
  | 0 => f₀
  | k+1 => transportDensity μ (w k) (rawMultiscaleDensity w f₀ k)

/-- The zero-total-mass property is retained at every cancellation step,
and the one-sign residual carries exactly the transported raw mass. -/
theorem cancellationError_zero (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ) (k:ℕ) (p:I):
    (∫y,(cancellationError μ w f₀ k p).val y ∂μ)=0:=
  (actualDensitySplit μ _).zero_err

theorem cancellationResidual_mass (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ):
    ∀k p,(∫ y,(cancellationResidual μ w f₀ k p).val y ∂μ)=
      ∫y,(rawMultiscaleDensity μ w f₀ k p).val y ∂μ := by
  intro k
  induction k with
  | zero =>
    intro p
    exact (actualDensitySplit μ (f₀ p)).rem_mass
  | succ k ih =>
    intro p
    rw [show (∫y,(cancellationResidual μ w f₀ (k+1) p).val y ∂μ)=
      ∫y,(cancellationInput μ w f₀ (k+1) p).val y ∂μ from (actualDensitySplit μ _).rem_mass]
    change (∫y,∑q,w k p q*(cancellationResidual μ w f₀ k q).val y ∂μ)=
      ∫y,∑q,w k p q*(rawMultiscaleDensity μ w f₀ k q).val y ∂μ
    rw [integral_finsetSum _ (fun q _=>(cancellationResidual μ w f₀ k q).integrable_val.const_mul _),
      integral_finsetSum _ (fun q _=>(rawMultiscaleDensity μ w f₀ k q).integrable_val.const_mul _)]
    simp_rw [integral_const_mul,ih]

lemma cancellationResidual_sign (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ) (k:ℕ) (p:I)
    (h:0≤∫y,(rawMultiscaleDensity μ w f₀ k p).val y ∂μ):
    ∀y,0≤(cancellationResidual μ w f₀ k p).val y := by
  rw [←cancellationResidual_mass μ w f₀ k p] at h
  have H : 0≤∫y,(cancellationInput μ w f₀ k p).val y ∂μ :=
    (show (∫y,(cancellationResidual μ w f₀ k p).val y ∂μ)=_ from (actualDensitySplit μ _).rem_mass) ▸ h
  exact (actualDensitySplit μ _).rem_nonneg H

/-- Actual support nesting of all errors and remainders along the
literal parent coefficient transport. -/
theorem cancellation_support (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ)
    (S:ℕ→I→Set Y) (hS:∀p,Function.support (f₀ p).val⊆S 0 p)
    (hNest:∀k p q,w k p q≠ 0 → S k q⊆S (k+1) p):
    ∀k p,Function.support (cancellationResidual μ w f₀ k p).val⊆S k p ∧
      Function.support (cancellationError μ w f₀ k p).val⊆S k p := by
  have hi : ∀k p,Function.support (cancellationInput μ w f₀ k p).val⊆S k p := by
    intro k
    induction k with
    | zero => exact hS
    | succ k ih =>
      intro p y hy
      by_contra hnot
      apply hy
      change ∑q,w k p q*(cancellationResidual μ w f₀ k q).val y=0
      apply sum_eq_zero
      intro q _
      by_cases hw:w k p q=0
      · simp [hw]
      · have hz:(cancellationResidual μ w f₀ k q).val y=0:=by
          exact not_not.mp (fun hne=>hnot (hNest k p q hw (ih q ((actualDensitySplit μ _).rem_support hne))))
        rw [hz,mul_zero]
  intro k p
  exact ⟨(actualDensitySplit μ _).rem_support.trans (hi k p),(actualDensitySplit μ _).err_support.trans (hi k p)⟩

def totalDensityNorm (f:I→ActualDensity μ):ℝ:=∑p,∫ y,|(f p).val y| ∂μ

lemma totalDensityNorm_nonneg (f:I→ActualDensity μ):0≤ totalDensityNorm μ f:=
  sum_nonneg fun p _=>integral_nonneg fun _=>abs_nonneg _

lemma totalDensityNorm_split (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ) (k:ℕ):
    totalDensityNorm μ (cancellationResidual μ w f₀ k)+totalDensityNorm μ (cancellationError μ w f₀ k)=
      totalDensityNorm μ (cancellationInput μ w f₀ k) := by
  unfold totalDensityNorm
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  exact densitySplit_norm (actualDensitySplit μ _)

lemma totalDensityNorm_transport (w:I→I→ℝ) (f:I→ActualDensity μ)
    (hw:∀p q,0≤ w p q) (hc:∀q,∑p,w p q=1):
    totalDensityNorm μ (transportDensity μ w f)≤ totalDensityNorm μ f:=by
  unfold totalDensityNorm
  have hbound (p:I):(∫y,|(transportDensity μ w f p).val y| ∂μ)≤∑q,w p q*(∫y,|(f q).val y| ∂μ) := by
    have H:=integral_mono (transportDensity μ w f p).integrable_val.abs
      (integrable_finsetSum _ (fun q _=>(f q).integrable_val.abs.const_mul (w p q)))
      (fun y=>by
        change |∑q,w p q*(f q).val y|≤∑q,w p q*|(f q).val y|
        refine (abs_sum_le_sum_abs _ _).trans_eq ?_
        apply sum_congr rfl
        intro q _
        rw [abs_mul,abs_of_nonneg (hw p q)])
    rw [integral_finsetSum _ (fun q _=>(f q).integrable_val.abs.const_mul (w p q))] at H
    simp_rw [integral_const_mul] at H
    exact H
  refine (sum_le_sum fun p _=>hbound p).trans_eq ?_
  exact sum_refinement_columns w (fun q=>∫y,|(f q).val y| ∂μ) hc

/-- Full finite multiscale scalar error budget, not just a one-level
conditional split: the actual recursive cancellation and its total
variation are constructed in this file. -/
theorem full_cancellation_budget (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ)
    (hw:∀k p q,0≤ w k p q) (hc:∀k q,∑p,w k p q=1):
    ∀N,(∑k∈range (N+1),totalDensityNorm μ (cancellationError μ w f₀ k))+
      totalDensityNorm μ (cancellationResidual μ w f₀ N)≤ totalDensityNorm μ f₀ := by
  apply cancellation_telescoping
  · exact fun _=>totalDensityNorm_nonneg μ _
  · exact fun _=>totalDensityNorm_nonneg μ _
  · have H:=totalDensityNorm_split μ w f₀ 0
    change _+_=totalDensityNorm μ f₀ at H
    linarith
  · intro k
    have H:=totalDensityNorm_split μ w f₀ (k+1)
    have H':=totalDensityNorm_transport μ (w k) (cancellationResidual μ w f₀ k) (hw k) (hc k)
    change totalDensityNorm μ (cancellationInput μ w f₀ (k+1))≤_ at H'
    linarith

end
end R17

end

/-! ## R17.MarkovRows -/

@[expose] public section

namespace R17
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 850000

variable {ι : Type*} [Fintype ι]

def rowPush (u : ι→ℝ) (P : ι→ι→ℝ) : ι→ℝ :=
  fun j => ∑ i,u i*P i j

def RowStochastic (P : ι→ι→ℝ) : Prop :=
  (∀ i j,0≤ P i j) ∧ (∀ i,∑ j,P i j=1)

def rowL1 (u v : ι→ℝ) : ℝ := ∑ i,|u i-v i|

theorem rowPush_nonneg {u : ι→ℝ} {P : ι→ι→ℝ}
    (hu : ∀i,0≤ u i) (hP : RowStochastic P) :
    ∀j,0≤ rowPush u P j := by
  intro j
  exact sum_nonneg (fun i _ => mul_nonneg (hu i) (hP.1 i j))

theorem rowPush_mass (u : ι→ℝ) {P : ι→ι→ℝ}
    (hP : RowStochastic P) : (∑ j,rowPush u P j)=∑ i,u i := by
  unfold rowPush
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [←mul_sum,hP.2 i,mul_one]

theorem rowL1_triangle (u v w : ι→ℝ) :
    rowL1 u w≤ rowL1 u v+rowL1 v w := by
  unfold rowL1
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  simpa [sub_add_sub_cancel] using abs_add_le (u i-v i) (v i-w i)

/-- Actual L1 contraction for stochastic rows; no stochastic positivity
assumed of the difference vector. -/
theorem rowPush_contract (u v : ι→ℝ) {P : ι→ι→ℝ} (hP:RowStochastic P) :
    rowL1 (rowPush u P) (rowPush v P)≤ rowL1 u v := by
  unfold rowL1 rowPush
  calc
    (∑ j, |(∑ i,u i*P i j)-(∑ i,v i*P i j)|)
        ≤ ∑ j,∑ i,|u i-v i| *P i j := by
      apply sum_le_sum
      intro j hj
      rw [←sum_sub_distrib]
      simp_rw [←sub_mul]
      exact (abs_sum_le_sum_abs _ _).trans_eq (by
        apply sum_congr rfl;intro i hi
        rw [abs_mul,abs_of_nonneg (hP.1 i j)])
    _ = ∑ i,|u i-v i| := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [←mul_sum,hP.2 i,mul_one]

/-- Difference of two row arrays after averaging by a fixed nonnegative
marginal; this is the exact inequality in the path-neighborhood proof. -/
theorem rowPush_compare_rows {v : ι→ℝ} (hv : ∀i,0≤ v i) (P Q : ι→ι→ℝ) :
    rowL1 (rowPush v P) (rowPush v Q) ≤
      ∑ i,v i * (∑ j,|P i j-Q i j|) := by
  unfold rowL1 rowPush
  calc
    (∑ j,|(∑ i,v i*P i j)-(∑ i,v i*Q i j)|) ≤
        ∑ j,∑ i,v i*|P i j-Q i j| := by
      apply sum_le_sum
      intro j hj
      rw [←sum_sub_distrib]
      simp_rw [←mul_sub]
      exact (abs_sum_le_sum_abs _ _).trans_eq (by
        apply sum_congr rfl;intro i hi
        rw [abs_mul,abs_of_nonneg (hv i)])
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl;intro i hi
      rw [mul_sum]

theorem rowPush_joint (u : ι→ℝ) {v : ι→ℝ} (hv : ∀i,0≤ v i)
    {P : ι→ι→ℝ} (hP : RowStochastic P) (Q : ι→ι→ℝ) :
    rowL1 (rowPush u P) (rowPush v Q) ≤
      rowL1 u v+∑ i,v i*(∑ j,|P i j-Q i j|) := by
  exact (rowL1_triangle _ (rowPush v P) _).trans
    (add_le_add (rowPush_contract u v hP) (rowPush_compare_rows hv P Q))

def marginals (P : ℕ→ι→ι→ℝ) (u : ι→ℝ) : ℕ→ι→ℝ
  | 0 => u
  | k+1 => rowPush (marginals P u k) (P k)

theorem marginals_nonneg (P : ℕ→ι→ι→ℝ) (u : ι→ℝ)
    (hu : ∀i,0≤ u i) (hP : ∀n,RowStochastic (P n)) :
    ∀ k i,0 ≤ marginals P u k i := by
  intro k
  induction k with
  | zero => exact hu
  | succ k ih => exact rowPush_nonneg ih (hP k)

theorem marginals_mass (P : ℕ→ι→ι→ℝ) (u : ι→ℝ)
    (hP : ∀n,RowStochastic (P n)) :
    ∀ k,(∑ i,marginals P u k i)=∑ i,u i := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change (∑ i,rowPush (marginals P u k) (P k) i)=_
    rw [rowPush_mass _ (hP k),ih]

/-- Real Markov path comparison, iterating the actual rows from two
spatial points, with the comparison marginal inserted at each level. -/
theorem marginals_compare (P Q : ℕ→ι→ι→ℝ) (u : ι→ℝ)
    (hu : ∀i,0≤ u i) (hP : ∀n,RowStochastic (P n)) (hQ : ∀n,RowStochastic (Q n)) :
    ∀ k,rowL1 (marginals P u k) (marginals Q u k) ≤
      ∑ l∈range k,∑ i,marginals Q u l i*(∑ j,|P l i j-Q l i j|) := by
  intro k
  induction k with
  | zero => simp [marginals,rowL1]
  | succ k ih =>
    change rowL1 (rowPush (marginals P u k) (P k)) (rowPush (marginals Q u k) (Q k))≤_
    rw [sum_range_succ]
    exact (rowPush_joint _ (marginals_nonneg Q u hu hQ k) (hP k) (Q k)).trans
      (add_le_add_left ih _)

end
end R17

end

/-! ## R17.DirectionTransition -/

@[expose] public section

namespace R17
open Real Metric Set Finset
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}

def replaceRoot (τ:ℝ) (n θ:X d):ℝ :=
  min 1 (max 0 (‖n-θ‖-τ)/τ)
def replaceProbability (τ:ℝ) (n θ:X d):ℝ := (replaceRoot τ n θ)^2

lemma replaceRoot_nonneg {τ:ℝ} (hτ:0<τ) (n θ:X d):
    0≤ replaceRoot τ n θ:=le_min (by norm_num) (div_nonneg (le_max_left _ _) hτ.le)
lemma replaceRoot_le_one (τ:ℝ) (n θ:X d):replaceRoot τ n θ≤1:=min_le_left _ _
lemma replaceProbability_nonneg (τ:ℝ) (n θ:X d):
    0≤ replaceProbability τ n θ:=sq_nonneg _
lemma replaceProbability_le_one {τ:ℝ} (hτ:0<τ) (n θ:X d):
    replaceProbability τ n θ≤1:=by
  unfold replaceProbability
  nlinarith [replaceRoot_nonneg hτ n θ,replaceRoot_le_one τ n θ]

lemma replaceProbability_zero {τ:ℝ} (hτ:0<τ) {n θ:X d} (h:‖n-θ‖≤τ):
    replaceProbability τ n θ=0:=by
  simp [replaceProbability,replaceRoot,max_eq_left (sub_nonpos.mpr h)]

lemma replaceProbability_full {τ:ℝ} (hτ:0<τ) {n θ:X d} (h:2*τ≤‖n-θ‖):
    replaceProbability τ n θ=1 := by
  have h':1≤ max 0 (‖n-θ‖-τ)/τ:=(le_div_iff₀ hτ).2
    ((by linarith:1*τ≤‖n-θ‖-τ).trans (le_max_right _ _))
  simp [replaceProbability,replaceRoot,min_eq_left h']

lemma replaceRoot_modulus {τ:ℝ} (hτ:0<τ) (n θ θ':X d):
    |replaceRoot τ n θ-replaceRoot τ n θ'|≤‖θ-θ'‖/τ := by
  unfold replaceRoot
  refine (abs_min_sub_min_le_max 1 _ 1 _).trans ?_
  simp only [sub_self,abs_zero]
  rw [max_eq_right (abs_nonneg _),←sub_div,abs_div,abs_of_pos hτ]
  apply div_le_div_of_nonneg_right _ hτ.le
  have H:=abs_max_sub_max_le_max (0:ℝ) (‖n-θ‖-τ) 0 (‖n-θ'‖-τ)
  refine H.trans ?_
  rw [sub_self,abs_zero,sub_sub_sub_cancel_right,max_eq_right (abs_nonneg _)]
  have H':=abs_norm_sub_norm_le (n-θ) (n-θ')
  rw [show n-θ-(n-θ')=θ'-θ by abel,norm_sub_rev θ' θ] at H'
  exact H'

/-- Actual squared replacement comparison in the source rule. -/
theorem replaceProbability_compare {τ:ℝ} (hτ:0<τ) (n θ θ':X d):
    replaceProbability τ n θ≤2*replaceProbability τ n θ'+2*(‖θ-θ'‖/τ)^2 := by
  have H:=((le_abs_self (replaceRoot τ n θ-replaceRoot τ n θ')).trans
    (replaceRoot_modulus hτ n θ θ'))
  have hx:=replaceRoot_nonneg hτ n θ
  have hy:=replaceRoot_nonneg hτ n θ'
  have hd:0≤‖θ-θ'‖/τ:=by positivity
  have H2 : (replaceRoot τ n θ)^2≤(replaceRoot τ n θ'+‖θ-θ'‖/τ)^2:=by
    nlinarith [mul_nonneg (show 0≤ replaceRoot τ n θ'+‖θ-θ'‖/τ-replaceRoot τ n θ by linarith)
      (show 0≤ replaceRoot τ n θ'+‖θ-θ'‖/τ+replaceRoot τ n θ by positivity)]
  unfold replaceProbability
  nlinarith [sq_nonneg (replaceRoot τ n θ'-‖θ-θ'‖/τ)]

variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z]

def pointMass (i j:I):ℝ:=if j=i then 1 else 0

lemma pointMass_nonneg (i j:I):0≤ pointMass i j:=by unfold pointMass;split_ifs <;> norm_num
lemma pointMass_sum (i:I):∑j,pointMass i j=1:=by simp [pointMass]

def replacementRow (τ:ℝ) (lab:I→X d) (θ:Z→X d) (ν:Z→I) (φ:Z→ℝ) (n j:I):ℝ :=
    ∑ z,φ z*((1-replaceProbability τ (lab n) (θ z))*pointMass n j+
      replaceProbability τ (lab n) (θ z)*pointMass (ν z) j)

def replacementRate (τ:ℝ) (lab:I→X d) (θ:Z→X d) (φ:Z→ℝ) (n:I):ℝ :=
    ∑z,φ z*replaceProbability τ (lab n) (θ z)

theorem replacementRow_stochastic {τ:ℝ} (hτ:0<τ) (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (φ:Z→ℝ) (hφ:∀z,0≤φ z) (hs:∑z,φ z=1):
    RowStochastic (replacementRow τ lab θ ν φ) := by
  constructor
  · intro n j
    unfold replacementRow
    apply sum_nonneg
    intro z _
    exact mul_nonneg (hφ z) (add_nonneg
      (mul_nonneg (sub_nonneg.mpr (replaceProbability_le_one hτ _ _)) (pointMass_nonneg _ _))
      (mul_nonneg (replaceProbability_nonneg _ _ _) (pointMass_nonneg _ _)))
  · intro n
    unfold replacementRow
    rw [sum_comm]
    simp_rw [←mul_sum,sum_add_distrib,←mul_sum,pointMass_sum,mul_one,sub_add_cancel,mul_one]
    exact hs

lemma replacementRate_nonneg {τ:ℝ} (lab:I→X d) (θ:Z→X d) (φ:Z→ℝ) (hφ:∀z,0≤φ z) (n:I):
    0≤ replacementRate τ lab θ φ n :=
  sum_nonneg fun z _=>mul_nonneg (hφ z) (replaceProbability_nonneg _ _ _)

lemma replacementRate_le_one {τ:ℝ} (hτ:0<τ) (lab:I→X d) (θ:Z→X d)
    (φ:Z→ℝ) (hφ:∀z,0≤φ z) (hs:∑z,φ z=1) (n:I):
    replacementRate τ lab θ φ n≤1:=by
  unfold replacementRate
  calc
    _≤∑ z,φ z*1:=sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (replaceProbability_le_one hτ _ _) (hφ z)
    _=1:=by simpa using hs

/-- A positive replacement cannot retain the same label when every
chosen label lies within the source net tolerance τ/16. -/
lemma replacement_not_same {τ:ℝ} (hτ:0<τ) (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (hν:∀z,‖lab (ν z)-θ z‖≤τ/16) (n:I) (z:Z)
    (hp:0< replaceProbability τ (lab n) (θ z)):ν z≠n := by
  intro he
  have H:=hν z
  rw [he] at H
  rw [replaceProbability_zero hτ (H.trans (by linarith))] at hp
  exact (lt_irrefl _) hp

theorem replacementRow_diagonal {τ:ℝ} (hτ:0<τ) (lab:I→X d) (θ:Z→X d) (ν:Z→I) (φ:Z→ℝ)
    (hν:∀z,‖lab (ν z)-θ z‖≤τ/16) (hs:∑z,φ z=1) (n:I):
    replacementRow τ lab θ ν φ n n=1-replacementRate τ lab θ φ n:=by
  have he (z:Z):replaceProbability τ (lab n) (θ z)*pointMass (ν z) n=0 := by
    by_cases h:ν z=n
    · have H:=hν z
      rw [h] at H
      rw [replaceProbability_zero hτ (H.trans (by linarith)),zero_mul]
    · simp [pointMass,Ne.symm h]
  unfold replacementRow replacementRate
  simp only [he,add_zero,show pointMass n n=1 from by simp [pointMass],mul_one,mul_sub,sum_sub_distrib,hs]

end
end R17

end

/-! ## R17.CancellationExpansion -/

@[expose] public section

namespace R17
open MeasureTheory Set Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {Y:Type*} [MeasurableSpace Y] (μ:Measure Y)
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Literal matrix composition of consecutive parent interpolation
coefficients, with identity at equal levels (reverse indexing). -/
def composedCoeff (w:ℕ→I→I→ℝ):ℕ→ℕ→I→I→ℝ
  | 0,l,p,q=>if l=0 then pointMass p q else 0
  | k+1,l,p,q=>if l=k+1 then pointMass p q else ∑t,w k p t*composedCoeff w k l t q

lemma composedCoeff_same (w:ℕ→I→I→ℝ) (k:ℕ) (p q:I):
    composedCoeff w k k p q=pointMass p q:=by cases k <;> simp [composedCoeff]

lemma composedCoeff_succ {w:ℕ→I→I→ℝ} {k l:ℕ} (hl:l≤ k) (p q:I):
    composedCoeff w (k+1) l p q=∑t,w k p t*composedCoeff w k l t q:=by
  rw [composedCoeff,if_neg (by omega)]

lemma composedCoeff_nonneg (w:ℕ→I→I→ℝ) (hw:∀k p q,0≤ w k p q):
    ∀k l p q,0≤ composedCoeff w k l p q:=by
  intro k
  induction k with
  | zero =>
    intro l p q
    unfold composedCoeff
    split_ifs
    · exact pointMass_nonneg _ _
    · norm_num
  | succ k ih =>
    intro l p q
    rw [composedCoeff]
    split_ifs
    · exact pointMass_nonneg _ _
    · exact sum_nonneg fun t _=>mul_nonneg (hw k p t) (ih l t q)

lemma pointMass_column (q:I):(∑p,pointMass p q)=1:=by
  simp [pointMass,eq_comm]

lemma composedCoeff_column (w:ℕ→I→I→ℝ) (hc:∀k q,∑p,w k p q=1):
    ∀k l,l≤ k→∀q,(∑p,composedCoeff w k l p q)=1:=by
  intro k
  induction k with
  | zero =>
    intro l hl q
    have h:l=0:=by omega
    subst l
    simp_rw [composedCoeff_same,pointMass_column]
  | succ k ih =>
    intro l hl q
    by_cases he:l=k+1
    · subst l
      simp_rw [composedCoeff_same,pointMass_column]
    · have h:l≤ k:=by omega
      simp_rw [composedCoeff_succ h]
      rw [sum_comm]
      simp_rw [←sum_mul,hc,one_mul]
      exact ih l h q

lemma composedCoeff_identity_apply (w:ℕ→I→I→ℝ) (k:ℕ) (f:I→ℝ) (p:I):
    (∑q,composedCoeff w k k p q*f q)=f p:=by
  simp_rw [composedCoeff_same,pointMass,ite_mul,one_mul,zero_mul]
  simp

/-- Exact source decomposition through every descendant error:
the raw transported signed density at level k equals its one-sign
residual plus every earlier actual zero-mass density with the
true composed refinement coefficient. -/
theorem full_cancellation_expansion (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ):
    ∀k p y,(rawMultiscaleDensity μ w f₀ k p).val y=
      (cancellationResidual μ w f₀ k p).val y+
        ∑l∈range (k+1),∑q,composedCoeff w k l p q*(cancellationError μ w f₀ l q).val y := by
  intro k
  induction k with
  | zero =>
    intro p y
    rw [sum_range_succ,sum_range_zero,zero_add,composedCoeff_identity_apply]
    exact ((actualDensitySplit μ (f₀ p)).split y).symm
  | succ k ih =>
    intro p y
    rw [sum_range_succ,composedCoeff_identity_apply]
    have Hsplit: (cancellationResidual μ w f₀ (k+1) p).val y+
      (cancellationError μ w f₀ (k+1) p).val y=
        (cancellationInput μ w f₀ (k+1) p).val y:=(actualDensitySplit μ _).split y
    have Hraw:(rawMultiscaleDensity μ w f₀ (k+1) p).val y=
      ∑t,w k p t*(rawMultiscaleDensity μ w f₀ k t).val y:=rfl
    rw [Hraw]
    simp_rw [ih,mul_add,sum_add_distrib]
    change (cancellationInput μ w f₀ (k+1) p).val y+
      (∑t,w k p t*(∑l∈range (k+1),∑q,composedCoeff w k l t q*(cancellationError μ w f₀ l q).val y)) = _
    rw [←Hsplit]
    have H :
      (∑t,w k p t*(∑l∈range (k+1),∑q,composedCoeff w k l t q*(cancellationError μ w f₀ l q).val y))=
       ∑l∈range (k+1),∑q,composedCoeff w (k+1) l p q*(cancellationError μ w f₀ l q).val y := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro l hl
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      have hle:l≤ k:=by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hl
      rw [composedCoeff_succ hle,sum_mul]
      apply sum_congr rfl
      intro t _
      ring
    rw [H]
    ring

end
end R17

end

/-! ## R17.FiniteGridBox -/

@[expose] public section

namespace R17
open Finset Set Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ}

def gridBox (d M:ℕ):Finset (Fin d→ℤ):=
  Fintype.piFinset (fun _=>Finset.Icc (-(M:ℤ)) (M:ℤ))

lemma gridBox_mem {M:ℕ} {p:Fin d→ℤ}:
    p∈gridBox d M↔∀i,-(M:ℤ)≤ p i∧p i≤(M:ℤ) := by
  unfold gridBox
  rw [Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]

/-- Finite padded grid contains every nonzero tensor hat at each point
within its closed coordinate cube. This includes points on the box
boundary; only nonzero hats, not merely all neighboring indices, matter. -/
theorem omitted_grid_hat_zero {s:ℝ} (hs:0< s) {M:ℕ} {x:X d}
    (hx:∀i,|x i|≤ s*(M:ℝ)) {q:Fin d→ℤ} (hq:q∉gridBox d M):
    tensorHat s q x=0:=by
  by_contra hh
  apply hq
  rw [gridBox_mem]
  intro i
  have H:=abs_lt.mp (tensorHat_support_coordinate hs hh i)
  have Hx:=abs_le.mp (hx i)
  have ht : (-(M:ℝ)-1)<(q i:ℝ)∧(q i:ℝ)<(M:ℝ)+1:=by
    constructor
    · apply (mul_lt_mul_iff_of_pos_left hs).mp
      nlinarith only [H.2,Hx.1]
    · apply (mul_lt_mul_iff_of_pos_left hs).mp
      nlinarith only [H.1,Hx.2]
  have ht1 : -(M:ℤ)-1< q i:=by exact_mod_cast ht.1
  have ht2 : q i<(M:ℤ)+1:=by exact_mod_cast ht.2
  omega

lemma gridCenter_bounded {s t:ℝ} (hs:0< s) (ht:0≤ t) (h: t≤ s)
    {M:ℕ} {p:Fin d→ℤ} (hp:p∈gridBox d M) :
    ∀i,|gridCenter t p i|≤ s*(M:ℝ):=by
  intro i
  have H: |(p i:ℝ)|≤(M:ℝ):=abs_le.mpr
    ⟨by exact_mod_cast ((gridBox_mem.mp hp) i).1,by exact_mod_cast ((gridBox_mem.mp hp) i).2⟩
  unfold gridCenter
  rw [abs_mul,abs_of_nonneg ht]
  exact (mul_le_mul_of_nonneg_left H ht).trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

lemma gridBox_partition_interior {s:ℝ} (hs:0< s) {M:ℕ} {x:X d}
    (hx:∀i,|x i|< s*(M:ℝ)):
    (∑p∈gridBox d M,tensorHat s p x)=1:=by
  unfold gridBox
  apply tensorHat_partition_finite
  · intro i
    rw [Finset.mem_Icc]
    have H: |x i/s|<(M:ℝ):=by rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs]; simpa only [mul_comm] using hx i
    have hh:=abs_lt.mp H
    constructor
    · rw [Int.le_floor]
      exact_mod_cast hh.1.le
    · apply le_of_lt
      rw [Int.floor_lt]
      exact_mod_cast hh.2
  · intro i
    rw [Finset.mem_Icc]
    have H: |x i/s|<(M:ℝ):=by rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs]; simpa only [mul_comm] using hx i
    have hh:=abs_lt.mp H
    have hf:-(M:ℤ)≤⌊x i/s⌋:=by rw [Int.le_floor];exact_mod_cast hh.1.le
    have hf':⌊x i/s⌋<(M:ℤ):=by rw [Int.floor_lt];exact_mod_cast hh.2
    omega

lemma interpolationBox_column {s:ℝ} (hs:0< s) {M:ℕ} (hM:0< M)
    (q:↥(gridBox d M)):
    (∑ p:↥(gridBox d M),interpolationCoeff s p.1 q.1)=1:=by
  change (∑p∈(gridBox d M).attach,interpolationCoeff s p.1 q.1)=1
  rw [sum_attach (gridBox d M) (fun p=>interpolationCoeff s p q.1)]
  unfold interpolationCoeff
  have H:∀i,|gridCenter (s/2) q.1 i|< s*(M:ℝ):=by
    intro i
    have Hn:=gridCenter_bounded (by positivity:0< s/2) (by positivity:0≤ s/2) le_rfl q.2 i
    refine Hn.trans_lt ?_
    exact mul_lt_mul_of_pos_right (by linarith) (show (0:ℝ)<(M:ℝ) by exact_mod_cast hM)
  exact gridBox_partition_interior hs H

lemma tensorHat_grid_exact {s:ℝ} (hs:s≠0) (p q:Fin d→ℤ):
    tensorHat s p (gridCenter s q)=if q=p then 1 else 0 := by
  unfold tensorHat
  have he : ∀i,gridCenter s q i/s-(p i:ℝ)=((q i-p i:ℤ):ℝ):=by
    intro i
    rw [gridCenter_apply,mul_div_cancel_left₀ _ hs,Int.cast_sub]
  simp_rw [he]
  by_cases h:p=q
  · subst q
    simp [hat]
  · rw [if_neg (Ne.symm h)]
    obtain ⟨i,hi⟩:=Function.ne_iff.mp h
    have habs:(1:ℝ)≤ |((q i-p i:ℤ):ℝ)|:=by
      have H:(1:ℤ)≤ |q i-p i|:=by
        by_cases hle:p i≤ q i
        · rw [abs_of_nonneg (by omega)]
          omega
        · rw [abs_of_nonpos (by omega)]
          omega
      exact_mod_cast H
    apply prod_eq_zero (mem_univ i)
    exact hat_eq_zero_of_one_le_abs habs

def physicalScale (s₀:ℝ) (k:ℕ):ℝ:=s₀*(2:ℝ)^k

lemma physicalScale_pos {s₀:ℝ} (hs:0< s₀) (k:ℕ):0< physicalScale s₀ k:=by unfold physicalScale;positivity
lemma physicalScale_succ (s₀:ℝ) (k:ℕ):physicalScale s₀ (k+1)/2=physicalScale s₀ k:=by
  unfold physicalScale
  rw [pow_succ]
  ring
lemma physicalScale_mono {s₀:ℝ} (hs:0< s₀) {k l:ℕ} (h:l≤ k):
    physicalScale s₀ l≤ physicalScale s₀ k:=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hs.le

def actualGridWeight (s₀:ℝ) (M:ℕ) (k:ℕ) (p q:↥(gridBox d M)):ℝ :=
    interpolationCoeff (physicalScale s₀ (k+1)) p.1 q.1

lemma actualGridWeight_columns {s₀:ℝ} (hs:0< s₀) {M:ℕ} (hM:0< M) (k:ℕ) (q:↥(gridBox d M)):
    (∑p,actualGridWeight s₀ M k p q)=1:=
  interpolationBox_column (physicalScale_pos hs _) hM q

/-- Matrix compositions of the actual finite adjacent-level weights are
exactly the parent hats evaluated at descendant centers. Every omitted
fine-grid term is zero by the proved closed-box support property. -/
theorem actualGrid_composedCoeff {s₀:ℝ} (hs:0< s₀) (M:ℕ):
    ∀k l,l≤ k→ ∀p q:↥(gridBox d M),
      composedCoeff (actualGridWeight s₀ M) k l p q=
        tensorHat (physicalScale s₀ k) p.1 (gridCenter (physicalScale s₀ l) q.1):=by
  intro k
  induction k with
  | zero =>
    intro l hl p q
    have h:l=0:=by omega
    subst l
    rw [composedCoeff_same,tensorHat_grid_exact (physicalScale_pos hs _).ne']
    unfold pointMass
    by_cases hqp : q = p
    · subst q; simp
    · have hn : q.val ≠ p.val := fun he => hqp (Subtype.ext he)
      rw [if_neg hqp,if_neg hn]
  | succ k ih =>
    intro l hl p q
    by_cases h:l=k+1
    · subst l
      rw [composedCoeff_same,tensorHat_grid_exact (physicalScale_pos hs _).ne']
      unfold pointMass
      by_cases hqp : q = p
      · subst q; simp
      · have hn : q.val ≠ p.val := fun he => hqp (Subtype.ext he)
        rw [if_neg hqp,if_neg hn]
    have hle:l≤ k:=by omega
    rw [composedCoeff_succ hle]
    simp_rw [ih l hle,actualGridWeight]
    change (∑t∈(gridBox d M).attach,interpolationCoeff (physicalScale s₀ (k+1)) p.1 t.1*
      tensorHat (physicalScale s₀ k) t.1 (gridCenter (physicalScale s₀ l) q.1))=_
    rw [sum_attach (gridBox d M) (fun t=>interpolationCoeff (physicalScale s₀ (k+1)) p.1 t*
      tensorHat (physicalScale s₀ k) t (gridCenter (physicalScale s₀ l) q.1))]
    have H:=actual_finite_refinement (physicalScale_pos hs (k+1)) p.1 (gridBox d M)
      (gridCenter (physicalScale s₀ l) q.1) (fun v hv=>omitted_grid_hat_zero (div_pos (physicalScale_pos hs (k+1)) (by norm_num))
        (gridCenter_bounded (div_pos (physicalScale_pos hs (k+1)) (by norm_num)) (physicalScale_pos hs l).le
          (by rw [physicalScale_succ]; exact physicalScale_mono hs hle) q.2) hv)
    rw [physicalScale_succ] at H
    exact H.symm

end
end R17

end

/-! ## R17.ActualGridMeasure -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ} [Nonempty (Fin d)]

abbrev LatticeIndex (d M:ℕ):=↥(gridBox d M)

def gridVector (s:ℝ) (p:Fin d→ℤ) (v:X d→X d):X d :=
  ∫ y,tensorHat s p y • v y ∂volume

def gridMass (s:ℝ) (p:Fin d→ℤ) (v:X d→X d):ℝ := ‖gridVector s p v‖

def gridDirection (e:X d) (s:ℝ) (p:Fin d→ℤ) (v:X d→X d):X d :=
  if gridMass s p v=0 then e else (gridMass s p v)⁻¹ • gridVector s p v

lemma gridDirection_unit (e:X d) (he:‖e‖=1) (s:ℝ) (p:Fin d→ℤ) (v:X d→X d):
    ‖gridDirection e s p v‖=1 := by
  unfold gridDirection
  split_ifs with h
  · exact he
  · unfold gridMass at h ⊢
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ h]

lemma gridDirection_vector (e:X d) (s:ℝ) (p:Fin d→ℤ) (v:X d→X d):
    gridMass s p v • gridDirection e s p v=gridVector s p v := by
  unfold gridDirection
  split_ifs with h
  · rw [h,zero_smul]
    exact (norm_eq_zero.mp h).symm
  · rw [smul_smul,mul_inv_cancel₀ h,one_smul]

lemma gridMass_nonneg (s:ℝ) (p:Fin d→ℤ) (v:X d→X d):
    0≤ gridMass s p v:=norm_nonneg _

lemma tensorHat_smul_integrable {v:X d→X d} (hv:Integrable v volume)
    {s:ℝ} (hs:0< s) (p:Fin d→ℤ):
    Integrable (fun y=>tensorHat s p y • v y) volume := by
  have hm:Measurable (tensorHat s p):=(tensorHat_lipschitz hs p).continuous.measurable
  apply hv.norm.mono' (hm.aestronglyMeasurable.smul hv.aestronglyMeasurable)
  apply Eventually.of_forall
  intro y
  change ‖tensorHat s p y • v y‖ ≤ ‖v y‖
  rw [norm_smul,Real.norm_of_nonneg (tensorHat_nonneg _ _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by unfold tensorHat; exact prod_le_one₀ (fun i _=>hat_nonneg _) (fun i _=>hat_le_one _))

/-- Actual Bochner vector moments obey the finite dyadic refinement,
provided the original support is inside the padded fine-grid box.
The locality condition applies only to the genuine vector field. -/
theorem actual_gridVector_refine {v:X d→X d} (hv:Integrable v volume)
    {s₀:ℝ} (hs:0< s₀) {M:ℕ} (hbox:∀y, v y≠0→∀i,|y i|≤ s₀*(M:ℝ))
    (k:ℕ) (p:LatticeIndex d M):
    gridVector (physicalScale s₀ (k+1)) p.1 v=
      ∑q:LatticeIndex d M,actualGridWeight s₀ M k p q • gridVector (physicalScale s₀ k) q.1 v := by
  unfold gridVector
  have H (q:LatticeIndex d M):Integrable (fun y=>tensorHat (physicalScale s₀ k) q.1 y • v y) volume:=
    tensorHat_smul_integrable hv (physicalScale_pos hs _) _
  have H' (q:LatticeIndex d M):Integrable (fun y=>actualGridWeight s₀ M k p q •
    (tensorHat (physicalScale s₀ k) q.1 y • v y)) volume:=(H q).fun_smul _
  simp_rw [←integral_smul]
  rw [←integral_finsetSum _ (fun q _=>H' q)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy:v y=0
  · simp [hy]
  · have hbox':∀i,|y i|≤ physicalScale s₀ k*(M:ℝ) :=
      fun i=>(hbox y hy i).trans (mul_le_mul_of_nonneg_right
        (by simpa [physicalScale] using (physicalScale_mono hs (l:=0) (k:=k) (by omega)))
        (Nat.cast_nonneg _))
    have Hf:=actual_finite_refinement (physicalScale_pos hs (k+1)) p.1 (gridBox d M) y
      (fun q hq=>omitted_grid_hat_zero (div_pos (physicalScale_pos hs _) (by norm_num))
        (by rw [physicalScale_succ];exact hbox') hq)
    rw [physicalScale_succ] at Hf
    change tensorHat (physicalScale s₀ (k+1)) p.1 y • v y=
      ∑i:LatticeIndex d M,actualGridWeight s₀ M k p i • (tensorHat (physicalScale s₀ k) i.1 y • v y)
    rw [Hf]
    simp_rw [smul_smul]
    rw [Finset.sum_smul]
    change (∑q∈gridBox d M,(interpolationCoeff (physicalScale s₀ (k+1)) p.1 q*
      tensorHat (physicalScale s₀ k) q y) • v y)=_
    change _=(∑q∈(gridBox d M).attach,
        (actualGridWeight s₀ M k p q*tensorHat (physicalScale s₀ k) q.1 y) • v y)
    unfold actualGridWeight
    rw [sum_attach (gridBox d M) (fun q=>(interpolationCoeff (physicalScale s₀ (k+1)) p.1 q*
      tensorHat (physicalScale s₀ k) q y) • v y)]

/-- Actual finite grid total variation budget. The norm of each genuine
vector moment is bounded by the corresponding absolute integral and the
finite nonnegative hats have pointwise sum at most one. -/
theorem gridMass_sum_le {v:X d→X d} (hv:Integrable v volume)
    {s:ℝ} (hs:0< s) (M:ℕ):
    (∑p:LatticeIndex d M,gridMass s p.1 v)≤∫ y,‖v y‖ ∂volume := by
  have H (p:LatticeIndex d M):gridMass s p.1 v≤∫y,tensorHat s p.1 y*‖v y‖ ∂volume:=by
    unfold gridMass gridVector
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae (Eventually.of_forall _)
    intro y
    rw [norm_smul,Real.norm_of_nonneg (tensorHat_nonneg _ _ _)]
  refine (sum_le_sum fun p _=>H p).trans ?_
  have hI(p:LatticeIndex d M):Integrable (fun y=>tensorHat s p.1 y*‖v y‖) volume:=by
    convert (tensorHat_smul_integrable hv hs p.1).norm using 1
    funext y
    rw [norm_smul,Real.norm_of_nonneg (tensorHat_nonneg _ _ _)]
  rw [←integral_finsetSum _ (fun p _=>hI p)]
  refine integral_mono (integrable_finsetSum _ (fun p _=>hI p)) hv.norm ?_
  intro y
  change (∑p:LatticeIndex d M,tensorHat s p.1 y*‖v y‖)≤‖v y‖
  rw [←sum_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  change (∑p∈(gridBox d M).attach,tensorHat s p.1 y)≤1
  rw [sum_attach (gridBox d M) (fun p=>tensorHat s p y)]
  exact finite_tensorHats_subpartition s _ y

end
end R17

end

/-! ## R17.SpatialCharge -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {P Q E:Type*} [Fintype P] [Fintype Q] [DecidableEq P]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact weighted fiber sum bound for a finite spatial parent association
with bounded multiplicity. -/
theorem parentMultiplicity_bound (p:Q→P) (D:P→ℝ) (N:ℕ)
    (hD:∀p,0≤ D p) (hN:∀a,(univ.filter fun q=>p q=a).card≤ N):
    (∑ q,D (p q))≤(N:ℝ)*∑ a,D a := by
  have he : (∑ q,D (p q))=∑ a,∑q∈univ.filter (fun q=>p q=a),D a := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    rw [sum_ite_eq]
    simp
  rw [he,mul_sum]
  apply sum_le_sum
  intro a ha
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN a) (hD a)

/-- Source §4 spatial direction charge: each comparison chooses an
actual no-smaller cell sharing a parent with both interpolation weights
bounded below. With bounded parent multiplicity, the entire angular
charge is paid by the true global mass defect; no pairwise angle cost
is double-counted without a factor. -/
theorem spatial_direction_charge (w:P→Q→ℝ) (a:Q→ℝ) (θ:Q→E)
    (A:P→ℝ) (θp:P→E) (p:Q→P) (v:Q→Q) (N:ℕ) {c:ℝ}
    (hc:0< c) (hw:∀p q,0≤ w p q) (ha:∀q,0≤ a q)
    (hunit:∀q,‖θ q‖=1) (hunitp:∀p,‖θp p‖=1)
    (hvec:∀p,(∑q,(w p q*a q) • θ q)=A p • θp p)
    (hcol:∀q,∑p,w p q=1)
    (hlarge:∀q,a q≤ a (v q))
    (h1:∀q,c≤ w (p q) q) (h2:∀q,c≤ w (p q) (v q))
    (hmul:∀a,(univ.filter fun q=>p q=a).card≤ N):
    (∑ q,a q*‖θ (v q)-θ q‖^2)≤
      (8*(N:ℝ)/c)*((∑q,a q)-(∑p,A p)) := by
  let Δ:P→ℝ:=fun p=>∑q,w p q*a q*‖θ q-θp p‖^2
  have hΔ(p:P):0≤Δ p:=
    sum_nonneg fun q _=>mul_nonneg (mul_nonneg (hw p q) (ha q)) (sq_nonneg _)
  have hq(q:Q):a q*‖θ (v q)-θ q‖^2≤(4/c)*Δ (p q):=by
    have H:=direction_pair_charge (ha q) (hlarge q) hc.le (h1 q) (h2 q)
      (θ q) (θ (v q)) (θp (p q))
    have hD1:w (p q) q*a q*‖θ q-θp (p q)‖^2≤Δ (p q):=
      single_le_sum (fun z _=>mul_nonneg (mul_nonneg (hw (p q) z) (ha z)) (sq_nonneg ‖θ z-θp (p q)‖)) (mem_univ q)
    have hD2:w (p q) (v q)*a (v q)*‖θ (v q)-θp (p q)‖^2≤Δ (p q):=
      single_le_sum (fun z _=>mul_nonneg (mul_nonneg (hw (p q) z) (ha z)) (sq_nonneg ‖θ z-θp (p q)‖)) (mem_univ (v q))
    rw [norm_sub_rev] at H
    have hB : c*(a q*‖θ (v q)-θ q‖^2)≤4*Δ (p q):=by nlinarith
    rw [show (4/c)*Δ (p q)=4*Δ (p q)/c by ring]
    exact (le_div_iff₀ hc).mpr (by linarith)
  have H0 := sum_le_sum (s:=(univ:Finset Q)) (fun q _=>hq q)
  rw [←mul_sum] at H0
  have H1:=parentMultiplicity_bound p Δ N hΔ hmul
  have H2:=mul_le_mul_of_nonneg_left H1 (div_nonneg (by norm_num :0≤(4:ℝ)) hc.le)
  have Hdef:=global_refinement_defect w a θ A θp hcol hunit hunitp hvec
  change (∑q,a q)-(∑p,A p)=(1/2:ℝ)*∑p,Δ p at Hdef
  refine H0.trans (H2.trans_eq ?_)
  rw [Hdef]
  ring

end
end R17

end

/-! ## R17.GridSpatialGeometry -/

@[expose] public section

namespace R17
open Set Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ}

def coordNeighbor (L:ℕ) (p q:Fin d→ℤ):Prop :=
  ∀i,|(p i-q i)|≤(L:ℤ)

lemma coordNeighbor_refl (L:ℕ) (p:Fin d→ℤ):coordNeighbor L p p:=by
  unfold coordNeighbor
  simp
lemma coordNeighbor_symm {L:ℕ} {p q:Fin d→ℤ} (h:coordNeighbor L p q):coordNeighbor L q p:=by
  intro i
  rw [abs_sub_comm]
  exact h i
lemma coordNeighbor_trans {L T:ℕ} {p q r:Fin d→ℤ} (h:coordNeighbor L p q) (h':coordNeighbor T q r):
    coordNeighbor (L+T) p r:=by
  intro i
  have H:=abs_add_le (p i-q i) (q i-r i)
  rw [sub_add_sub_cancel] at H
  have h1:=h i
  have h2:=h' i
  exact H.trans (by omega)

def nearest11 (q:Fin d→ℤ):Fin d→ℤ:=fun i=>(q i+1024)/2048

lemma nearest11_interval (q:Fin d→ℤ) (i:Fin d):
    -1024≤ q i-2048*nearest11 q i ∧ q i-2048*nearest11 q i≤1023:=by
  have h1:=Int.emod_nonneg (q i+1024) (by decide: (2048:ℤ)≠0)
  have h2:=Int.emod_lt_of_pos (q i+1024) (by decide:0<(2048:ℤ))
  have h3:=Int.emod_add_mul_ediv (q i+1024) 2048
  unfold nearest11
  omega

lemma nearest11_mem {M:ℕ} {q:Fin d→ℤ} (hq:q∈gridBox d M):
    nearest11 q∈gridBox d M:=by
  rw [gridBox_mem] at hq ⊢
  intro i
  have H:=nearest11_interval q i
  have Hq:=hq i
  omega

def nearest11Index {M:ℕ} (q:↥(gridBox d M)):↥(gridBox d M):=
  ⟨nearest11 q.1,nearest11_mem q.2⟩

/-- The exact integer lattice coarse-parent fibre cardinal bound.
Encoding each of d remainders as an element of Fin 2048 proves the
bound without enumerating the entire finite grid. -/
theorem nearest11_fiber_card {M:ℕ} (p:↥(gridBox d M)):
    (univ.filter (fun q:↥(gridBox d M)=>nearest11Index q=p)).card≤2048^d := by
  let S:=univ.filter (fun q:↥(gridBox d M)=>nearest11Index q=p)
  let F:S→Fin d→Fin 2048:=fun q i=>⟨(q.1.1 i-2048*p.1 i+1024).toNat,by
    have h:=congrArg Subtype.val (mem_filter.mp q.2).2
    have H:=congrFun h i
    have Hi:=nearest11_interval q.1.1 i
    change nearest11 q.1.1 i=p.1 i at H
    rw [H] at Hi
    omega⟩
  have hF:Function.Injective F:=by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have Ha:=congrFun (congrArg Subtype.val (mem_filter.mp a.2).2) i
    have Hb:=congrFun (congrArg Subtype.val (mem_filter.mp b.2).2) i
    change nearest11 a.1.1 i=p.1 i at Ha
    change nearest11 b.1.1 i=p.1 i at Hb
    have H1:=nearest11_interval a.1.1 i
    have H2:=nearest11_interval b.1.1 i
    rw [Ha] at H1
    rw [Hb] at H2
    have HH:=congrArg Fin.val (congrFun h i)
    change (a.1.1 i-2048*p.1 i+1024).toNat=(b.1.1 i-2048*p.1 i+1024).toNat at HH
    omega
  have H:=Fintype.card_le_of_injective F hF
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using H

lemma neighbor208_coarse_hat_lower {M:ℕ} {q w:↥(gridBox d M)} (hqw:coordNeighbor 208 q.1 w.1)
    {s:ℝ} (hs:0< s):
    (1/3:ℝ)^d≤ tensorHat (s*2048) (nearest11Index q).1 (gridCenter s w.1) := by
  unfold tensorHat
  have H : ∀i, (1/3:ℝ)≤ hat (gridCenter s w.1 i/(s*2048)-((nearest11Index q).1 i:ℝ)) := by
    intro i
    have Hq:=nearest11_interval q.1 i
    have Hw:=abs_le.mp (hqw i)
    have Hq1 : (-1024:ℝ)≤(q.1 i:ℝ)-2048*(nearest11 q.1 i:ℝ):=by exact_mod_cast Hq.1
    have Hq2 : (q.1 i:ℝ)-2048*(nearest11 q.1 i:ℝ)≤1023:=by exact_mod_cast Hq.2
    have Hw1 : (-208:ℝ)≤(q.1 i:ℝ)-(w.1 i:ℝ):=by exact_mod_cast Hw.1
    have Hw2 : (q.1 i:ℝ)-(w.1 i:ℝ)≤208:=by exact_mod_cast Hw.2
    have he:gridCenter s w.1 i/(s*2048)-((nearest11Index q).1 i:ℝ)=
      ((w.1 i:ℝ)-2048*(nearest11 q.1 i:ℝ))/2048:=by
      unfold gridCenter nearest11Index
      field_simp [hs.ne'] <;> ring
    unfold hat
    rw [he]
    apply le_trans _ (le_max_right _ _)
    rw [abs_div,abs_of_pos (by norm_num:0<(2048:ℝ))]
    have HH:|(w.1 i:ℝ)-2048*(nearest11 q.1 i:ℝ)|≤1232:=abs_le.mpr (by constructor <;> linarith)
    linarith
  have Hprod:=prod_le_prod₀ (s:=(univ:Finset (Fin d))) (fun i _=>(by norm_num : 0≤(1/3:ℝ))) (fun i _=>H i)
  simpa [Fintype.card_fin] using Hprod

end
end R17

end

/-! ## R17.GridCancellation -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def gridScalarDensity {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s:ℝ} (hs:0< s) (p:Fin d→ℤ):ActualDensity (volume:Measure (X d)):=
  ⟨fun y=>tensorHat s p y*f y,
    (tensorHat_lipschitz hs p).continuous.measurable.mul hf,
    hI.norm.mono' ((tensorHat_lipschitz hs p).continuous.measurable.mul hf).aestronglyMeasurable
      (Eventually.of_forall fun y=>by
        rw [norm_mul,Real.norm_of_nonneg (tensorHat_nonneg _ _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by
          unfold tensorHat
          exact prod_le_one₀ (fun i _=>hat_nonneg _) (fun i _=>hat_le_one _)))⟩

def gridFineDensities {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M:ℕ):LatticeIndex d M→ActualDensity (volume:Measure (X d)):=
  fun p=>gridScalarDensity hf hI hs p.1

lemma gridScalar_raw_identity {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M:ℕ)
    (hbox:∀y,f y≠0→ ∀i,|y i|≤ s₀*(M:ℝ)):
    ∀k p y,(rawMultiscaleDensity volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k p).val y=
      tensorHat (physicalScale s₀ k) p.1 y*f y:=by
  intro k
  induction k with
  | zero =>
    intro p y
    simp [rawMultiscaleDensity,gridFineDensities,gridScalarDensity,physicalScale]
  | succ k ih =>
    intro p y
    change (∑q:LatticeIndex d M,actualGridWeight s₀ M k p q*
      (rawMultiscaleDensity volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y)=_
    simp_rw [ih,actualGridWeight,←mul_assoc,←sum_mul]
    by_cases hy:f y=0
    · simp [hy]
    · have Hbox:∀i,|y i|≤ physicalScale s₀ k*(M:ℝ) :=
        fun i=>(hbox y hy i).trans (mul_le_mul_of_nonneg_right
          (by simpa [physicalScale] using (physicalScale_mono hs (l:=0) (k:=k) (by omega)))
          (Nat.cast_nonneg _))
      have H:=actual_finite_refinement (physicalScale_pos hs (k+1)) p.1 (gridBox d M) y
        (fun q hq=>omitted_grid_hat_zero (div_pos (physicalScale_pos hs _) (by norm_num))
          (by rw [physicalScale_succ];exact Hbox) hq)
      rw [physicalScale_succ] at H
      change (∑q∈(gridBox d M).attach,interpolationCoeff (physicalScale s₀ (k+1)) p.1 q.1*
        tensorHat (physicalScale s₀ k) q.1 y)*f y=_
      rw [sum_attach (gridBox d M) (fun q=>interpolationCoeff (physicalScale s₀ (k+1)) p.1 q*
        tensorHat (physicalScale s₀ k) q y),←H]

lemma actualGrid_support_nesting {s₀:ℝ} (hs:0< s₀) {M:ℕ} (k:ℕ)
    (p q:LatticeIndex d M) (h:actualGridWeight s₀ M k p q≠0):
    Function.support (tensorHat (physicalScale s₀ k) q.1)⊆
      Function.support (tensorHat (physicalScale s₀ (k+1)) p.1) := by
  obtain ⟨j,hj⟩:=nonzero_interpolation_child (physicalScale_pos hs (k+1)) h
  have H:=fineHat_support_subset (physicalScale_pos hs (k+1)) p.1 j
  rwa [hj,physicalScale_succ] at H

/-- Exact support of every scalar residual and every zero-mass error
is nested in the actual finite grid's tensor hat support. -/
theorem actualGrid_cancellation_support {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M:ℕ):
    ∀k p,Function.support (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k p).val
      ⊆Function.support (tensorHat (physicalScale s₀ k) p.1) ∧
    Function.support (cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k p).val
      ⊆Function.support (tensorHat (physicalScale s₀ k) p.1) := by
  apply cancellation_support
  · intro p y hy
    change tensorHat (physicalScale s₀ 0) p.1 y≠0
    change tensorHat s₀ p.1 y*f y≠0 at hy
    rw [physicalScale,pow_zero,mul_one]
    exact fun h=>hy (by rw [h,zero_mul])
  · exact fun k p q h=>actualGrid_support_nesting hs k p q h

/-- Source §5.1 decomposition with the genuine nonnegative parent-hat
coefficients all the way to the selected finest scale. This is a
pointwise identity for actual measurable integrable signed densities,
and all descendant errors have zero integral by construction. -/
theorem actualGrid_cancellation_expansion {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M:ℕ)
    (hbox:∀y,f y≠0→ ∀i,|y i|≤ s₀*(M:ℝ)) (k:ℕ) (p:LatticeIndex d M) (y:X d):
    tensorHat (physicalScale s₀ k) p.1 y*f y=
      (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k p).val y+
      ∑l∈range (k+1),∑q:LatticeIndex d M,
        tensorHat (physicalScale s₀ k) p.1 (gridCenter (physicalScale s₀ l) q.1)*
        (cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) l q).val y := by
  rw [←gridScalar_raw_identity hf hI hs M hbox k p y]
  rw [full_cancellation_expansion]
  congr 1
  apply sum_congr rfl
  intro l hl
  have hle:l≤ k:=by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hl
  simp_rw [actualGrid_composedCoeff hs M k l hle]

/-- Genuine total scalar cancellation budget through all N levels.
The initial finest hats cost at most ∫|f|; the actual interpolation
columns sum to one at all levels, including the padded boundary. -/
theorem actualGrid_total_cancellation {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M:ℕ) (hM:0< M) (N:ℕ):
    (∑k∈range (N+1),totalDensityNorm volume
      (cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k))+
      totalDensityNorm volume
        (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) N)≤
      ∫y,|f y| ∂volume := by
  refine (full_cancellation_budget volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M)
    (fun _ _ _=>interpolationCoeff_nonneg _ _ _) (actualGridWeight_columns hs hM) N).trans ?_
  unfold totalDensityNorm gridFineDensities gridScalarDensity
  simp_rw [abs_mul,abs_of_nonneg (tensorHat_nonneg _ _ _)]
  have hfi (p:LatticeIndex d M):Integrable (fun y=>tensorHat s₀ p.1 y*|f y|) volume:=
    (gridScalarDensity hf.abs hI.abs hs p.1).integrable_val
  rw [←integral_finsetSum _ (fun p _=>hfi p)]
  apply integral_mono (integrable_finsetSum _ (fun p _=>hfi p)) hI.abs
  intro y
  change (∑p:LatticeIndex d M,tensorHat s₀ p.1 y*|f y|)≤|f y|
  rw [←sum_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  change (∑p∈(gridBox d M).attach,tensorHat s₀ p.1 y)≤1
  rw [sum_attach (gridBox d M) (fun p=>tensorHat s₀ p y)]
  exact finite_tensorHats_subpartition _ _ _

end
end R17

end
/-! ## R17.AverageDerivative -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ} [Nonempty (Fin d)]

def unitAvgDerivative (g : X d→ℝ) (c : X d) (r : ℝ) : X d →L[ℝ] ℝ :=
  ((volume (ball (0:X d) 1)).toReal)⁻¹ •
    ∫ u in ball (0:X d) 1,fderiv ℝ g (c+r • u) ∂volume

theorem contDiff_derivative_bounded {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hS:HasCompactSupport g) :
    ∃ B:ℝ,0≤ B ∧ ∀ x,‖fderiv ℝ g x‖≤ B := by
  obtain ⟨B,hB⟩ := (hS.fderiv (𝕜:=ℝ)).exists_bound_of_continuous
    (hg.continuous_fderiv (by norm_num))
  exact ⟨max B 0,le_max_right _ _,fun x=>(hB x).trans (le_max_left _ _)⟩

lemma derivative_avg_integrable {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (c:X d) (r:ℝ) :
    IntegrableOn (fun u=>fderiv ℝ g (c+r • u)) (ball 0 1) volume :=
  (((hg.continuous_fderiv (by norm_num)).comp
      (show Continuous (fun u:X d=>c+r • u) by fun_prop)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

/-- Actual derivative of the rescaled moving-center average, from the
genuine Bochner integral differentiation theorem. -/
theorem unitAvg_hasFDerivAt {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) (c:X d) (r:ℝ) :
    HasFDerivAt (fun x=>unitAvg g x r) (unitAvgDerivative g c r) c := by
  have hgC := hg.continuous
  obtain ⟨B,hB,hbound⟩ := contDiff_derivative_bounded hg hS
  let μ:Measure (X d):=volume.restrict (ball 0 1)
  let F:X d→X d→ℝ:=fun x u=>g (x+r • u)
  let F':X d→X d→(X d→L[ℝ]ℝ):=fun x u=>fderiv ℝ g (x+r • u)
  have hder : ∀ x u, HasFDerivAt (fun z=>F z u) (F' x u) x := by
    intro x u
    have h := (hg.differentiable (by norm_num) (x+r • u)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const (r • u))
    simpa [F,F',Function.comp_def,Pi.add_apply,id_eq,ContinuousLinearMap.comp_id] using h
  have H : HasFDerivAt (fun x=>∫u,F x u ∂μ) (∫u,F' c u ∂μ) c := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=μ)
      (F':=F') (s:=ball c 1) (bound:=fun _=>B) (ball_mem_nhds c one_pos)
    · exact Eventually.of_forall fun x=> (show Continuous (F x) by
        dsimp [F];fun_prop).aestronglyMeasurable
    · exact ((show Continuous (F c) by dsimp [F];fun_prop).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    · exact (show Continuous (F' c) by
        dsimp [F']
        exact (hg.continuous_fderiv (by norm_num)).comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall fun u x _=> hbound _
    · exact integrableOn_const measure_ball_lt_top.ne
    · exact Eventually.of_forall fun u x _=> hder x u
  have H' := H.const_smul ((volume (ball (0:X d) 1)).toReal)⁻¹
  convert H' using 1
  · funext x
    simp only [unitAvg,R136.ballAvg,F,μ,div_eq_inv_mul,Pi.smul_apply,smul_eq_mul]
  · unfold unitAvgDerivative F' μ; rfl

theorem unitAvgDerivative_apply {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (c:X d) (r:ℝ) (v:X d) :
    unitAvgDerivative g c r v =
      (volume (ball (0:X d) 1)).toReal⁻¹ * ∫ u in ball (0:X d) 1,
        fderiv ℝ g (c+r • u) v ∂volume := by
  rw [unitAvgDerivative]
  simp only [_root_.smul_apply, smul_eq_mul]
  rw [ContinuousLinearMap.integral_apply (derivative_avg_integrable hg c r)]

theorem continuous_unitAvgDerivative {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (r:ℝ) :
    Continuous (fun c=>unitAvgDerivative g c r) := by
  unfold unitAvgDerivative
  have hSet : ball (0:X d) 1=ᵐ[(volume:Measure (X d))] closedBall 0 1 :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 1).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  have he : (fun c:X d=>∫ u in ball (0:X d) 1,fderiv ℝ g (c+r • u) ∂volume) =
      fun c:X d=>∫ u in closedBall (0:X d) 1,fderiv ℝ g (c+r • u) ∂volume := by
    funext c
    exact setIntegral_congr_set hSet
  have H : Continuous (fun c:X d=>∫ u in closedBall (0:X d) 1,fderiv ℝ g (c+r • u) ∂volume) := by
    apply continuous_parametric_integral_of_continuous (μ:=(volume:Measure (X d)))
      (f:=fun c:X d=>fun u:X d=>fderiv ℝ g (c+r • u)) _ (isCompact_closedBall _ _)
    exact (hg.continuous_fderiv (by norm_num)).comp (by fun_prop)
  rw [←he] at H
  exact H.const_smul ((volume (ball (0:X d) 1)).toReal)⁻¹

/-- Actual fundamental-theorem identity along every chosen center velocity;
the integrand is the literal mean directional derivative, not a law/model. -/
theorem unitAvg_move_FTC {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hS:HasCompactSupport g)
    (c v:X d) (r t:ℝ) :
    unitAvg g (c+t • v) r-unitAvg g c r =
      intervalIntegral (fun l : ℝ=>unitAvgDerivative g (c+l • v) r v) 0 t volume := by
  let F:ℝ→ℝ:=fun l=>unitAvg g (c+l • v) r
  let F':ℝ→ℝ:=fun l=>unitAvgDerivative g (c+l • v) r v
  have hd : ∀ l,HasDerivAt F (F' l) l := by
    intro l
    have hp : HasDerivAt (fun z:ℝ=>c+z • v) v l := by
      have hs := (hasDerivAt_id l).smul_const v
      simpa using hs.const_add c
    exact (unitAvg_hasFDerivAt hg hS (c+l • v) r).comp_hasDerivAt l hp
  have hc : Continuous F' := by
    dsimp [F']
    exact ((continuous_unitAvgDerivative hg r).comp (by fun_prop)).clm_apply continuous_const
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _=>hd x) (hc.intervalIntegrable 0 t)
  simpa [F,F'] using H.symm

end
end R17

end

