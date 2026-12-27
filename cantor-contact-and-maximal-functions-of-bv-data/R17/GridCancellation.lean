module

public import R17.HatLipschitz
public import R17.BallBandGradient
public import R17.PotentialKernel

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
