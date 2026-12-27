module

public import R17.LipschitzIBP
public import R17.BallBandGradient
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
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

/-! ## R17.MarkovGradient -/

@[expose] public section

namespace R17
open Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} {ι : Type*} [Fintype ι]

/-- Differentiate the TRUE finite transition at a position where every
input marginal and transition row is differentiable, then bound the l¹
sum of derivative norms without differentiating later path factors.
This is the grouped-history derivative bound of source §5 in one step. -/
theorem rowPush_gradient {m:ι→X d→ℝ} {P:ι→ι→X d→ℝ} {x:X d}
    (hm:∀i,DifferentiableAt ℝ (m i) x)
    (hP:∀i j,DifferentiableAt ℝ (P i j) x)
    (hn:∀i,0 ≤ m i x) (hs:RowStochastic (fun i j=>P i j x)) :
    (∑ j,‖fderiv ℝ (fun z=>rowPush (fun i=>m i z) (fun i j=>P i j z) j) x‖)≤
      (∑ i,‖fderiv ℝ (m i) x‖)+(∑ i,m i x*∑ j,‖fderiv ℝ (P i j) x‖) := by
  let D:ι→(X d→L[ℝ]ℝ):=fun i=>fderiv ℝ (m i) x
  let E:ι→ι→(X d→L[ℝ]ℝ):=fun i j=>fderiv ℝ (P i j) x
  have hder (j:ι) : fderiv ℝ (fun z=>rowPush (fun i=>m i z) (fun i j=>P i j z) j) x =
      ∑ i,(m i x • E i j + P i j x • D i) := by
    apply HasFDerivAt.fderiv
    unfold rowPush
    exact HasFDerivAt.fun_sum fun i hi=>(hm i).hasFDerivAt.fun_mul (hP i j).hasFDerivAt
  simp_rw [hder]
  calc
    _ ≤ ∑ j,∑ i,(m i x*‖E i j‖ + P i j x*‖D i‖) := by
      apply sum_le_sum
      intro j hj
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro i hi
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (hn i),Real.norm_of_nonneg (hs.1 i j)]
    _ = _ := by
      rw [sum_comm]
      simp_rw [sum_add_distrib,←mul_sum,←sum_mul,hs.2,one_mul]
      simp [D,E,add_comm]

/-- Spatial transition probabilities and all finite marginals are
genuine differentiable functions at points of simultaneous differentiability.
The complete derivative cost telescope follows by induction. -/
theorem marginals_gradient (P:ℕ→ι→ι→X d→ℝ) (u:ι→ℝ) {x:X d}
    (hu:∀i,0≤ u i) (hs:∀n,RowStochastic (fun i j=>P n i j x))
    (hd:∀n i j,DifferentiableAt ℝ (P n i j) x) :
    ∀ k,(∑ j,‖fderiv ℝ (fun z=>marginals (fun n i j=>P n i j z) u k j) x‖)≤
      ∑ l∈range k,∑ i,marginals (fun n i j=>P n i j x) u l i*
        ∑ j,‖fderiv ℝ (P l i j) x‖ := by
  have hdiff : ∀ k j,DifferentiableAt ℝ (fun z=>marginals (fun n i j=>P n i j z) u k j) x := by
    intro k
    induction k with
    | zero =>
      intro j
      exact differentiableAt_const _
    | succ k ih =>
      intro j
      change DifferentiableAt ℝ (fun z=>∑ i,
        marginals (fun n i j=>P n i j z) u k i*P k i j z) x
      exact DifferentiableAt.fun_sum fun i hi=>(ih i).fun_mul (hd k i j)
  intro k
  induction k with
  | zero => simp [marginals]
  | succ k ih =>
    have H:=rowPush_gradient
      (m:=fun i z=>marginals (fun n i j=>P n i j z) u k i)
      (P:=fun i j z=>P k i j z) (x:=x) (hdiff k) (hd k)
      (marginals_nonneg (fun n i j=>P n i j x) u hu hs k) (hs k)
    change (∑ j,‖fderiv ℝ (fun z=>rowPush
      (marginals (fun n i j=>P n i j z) u k) (fun i j=>P k i j z) j) x‖)≤_
    rw [sum_range_succ]
    exact H.trans (add_le_add_left ih _)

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

/-! ## R17.RunStartMarginals -/

@[expose] public section

namespace R17
open Real Metric Set Finset MeasureTheory Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Actual finite Markov state augmented by the starting time of its
current constant-label run. Staying retains that starting time,
changing resets it to the current time index. -/
def runStartRow (r:J) (P:I→I→ℝ) (a b:J×I):ℝ :=
  if b.1=(if b.2=a.2 then a.1 else r) then P a.2 b.2 else 0

def labelProjection (u:J×I→ℝ) (i:I):ℝ:=∑j,u (j,i)

lemma runStartRow_column (r:J) (P:I→I→ℝ) (a:J×I) (i:I):
    (∑j:J,runStartRow r P a (j,i))=P a.2 i := by
  change (∑j:J,if j=(if i=a.2 then a.1 else r) then P a.2 i else 0)=P a.2 i
  rw [sum_ite_eq']; simp

lemma runStartRow_stochastic (r:J) {P:I→I→ℝ} (hP:RowStochastic P):
    RowStochastic (runStartRow r P):=by
  constructor
  · intro a b
    unfold runStartRow
    split_ifs <;> first | exact hP.1 _ _ | norm_num
  · intro a
    rw [Fintype.sum_prod_type,sum_comm]
    simp_rw [runStartRow_column]
    exact hP.2 _

/-- Grouping by current label exactly forgets the start-time state.
This is a literal finite sum equality, not a probabilistic assumption. -/
lemma runStartPush_projection (r:J) (P:I→I→ℝ) (u:J×I→ℝ) (i:I):
    labelProjection (rowPush u (runStartRow r P)) i=
      rowPush (labelProjection u) P i:=by
  unfold labelProjection rowPush
  rw [sum_comm]
  simp_rw [←mul_sum,runStartRow_column]
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [←sum_mul]

lemma runStartRow_differentiable (r:J) {P:I→I→X d→ℝ} {x:X d}
    (hP:∀i j,DifferentiableAt ℝ (P i j) x) (a b:J×I):
    DifferentiableAt ℝ (fun y=>runStartRow r (fun i j=>P i j y) a b) x := by
  by_cases h:b.1=(if b.2=a.2 then a.1 else r)
  · simpa [runStartRow,h] using hP a.2 b.2
  · simp [runStartRow,h]

lemma runStartRow_derivative_sum (r:J) (P:I→I→X d→ℝ) (x:X d) (a:J×I):
    (∑b:J×I,‖fderiv ℝ (fun y=>runStartRow r (fun i j=>P i j y) a b) x‖)=
      ∑i,‖fderiv ℝ (P a.2 i) x‖ := by
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro i hi
  have H:∀j:J,‖fderiv ℝ (fun y=>runStartRow r (fun i j=>P i j y) a (j,i)) x‖=
      if j=(if i=a.2 then a.1 else r) then ‖fderiv ℝ (P a.2 i) x‖ else 0 := by
    intro j
    by_cases h:j=(if i=a.2 then a.1 else r)
    · simp only [runStartRow,h,if_true]
    · simp [runStartRow,h,fderiv_const_apply]
  simp_rw [H]
  simp

def actualRunMarginal (r:ℕ→J) (P:ℕ→I→I→X d→ℝ)
    (u:J×I→ℝ) (k:ℕ) (b:J×I) (x:X d):ℝ :=
    marginals (fun l=>runStartRow (r l) (fun i j=>P l i j x)) u k b

/-- The actual grouped-history marginal has exactly the original Markov
label marginal at each spatial point. -/
theorem actualRunMarginal_projection (r:ℕ→J) (P:ℕ→I→I→X d→ℝ)
    (u:J×I→ℝ) (x:X d):
    ∀k i,labelProjection (fun b=>actualRunMarginal r P u k b x) i=
      marginals (fun l i j=>P l i j x) (labelProjection u) k i:=by
  intro k
  induction k with
  | zero => intro i;rfl
  | succ k ih =>
    intro i
    change labelProjection (rowPush (fun b=>actualRunMarginal r P u k b x) (runStartRow (r k) (fun i j=>P k i j x))) i=_
    rw [runStartPush_projection]
    unfold rowPush
    simp_rw [ih]
    rfl

/-- True source grouped-history derivative budget, with no growth in the
number of possible starting times. The augmented-state derivative cost
is exactly that of its original label row, and label marginals agree. -/
theorem actualRunMarginal_gradient (r:ℕ→J) (P:ℕ→I→I→X d→ℝ)
    (u:J×I→ℝ) {x:X d} (hu:∀b,0≤ u b)
    (hs:∀k,RowStochastic (fun i j=>P k i j x)) (hd:∀k i j,DifferentiableAt ℝ (P k i j) x) (N:ℕ):
    (∑b:J×I,‖fderiv ℝ (actualRunMarginal r P u N b) x‖)≤
      ∑l∈range N,∑i,marginals (fun k j j'=>P k j j' x) (labelProjection u) l i*
        ∑j,‖fderiv ℝ (P l i j) x‖ := by
  let Q:=fun (k:ℕ) (a b:J×I) (y:X d)=>runStartRow (r k) (fun i j=>P k i j y) a b
  have H:=marginals_gradient Q u hu (fun k=>runStartRow_stochastic _ (hs k))
    (fun k a b=>runStartRow_differentiable _ (hd k) a b) N
  change _≤_ at H
  refine H.trans_eq ?_
  apply sum_congr rfl
  intro l hl
  simp_rw [Q,runStartRow_derivative_sum]
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [←sum_mul]
  apply sum_congr rfl
  intro i hi
  change labelProjection (fun b=>actualRunMarginal r P u l b x) i * _ = _
  rw [actualRunMarginal_projection]

end
end R17

end

/-! ## R17.RunCompletion -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {I:Type*} [Fintype I] [DecidableEq I]

def timeTag (N k:ℕ):Fin (N+1):=⟨min k N,by omega⟩

lemma timeTag_val {N k:ℕ} (hk:k≤ N):(timeTag N k).val=k:=min_eq_left hk

/-- Actual time-start and label marginals for an arbitrary finite
transition system. k=0 means the first (forced) transition has occurred. -/
def runMass (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ) (k:ℕ) (i:Fin (N+1)) (n:I):ℝ:=
  marginals (fun l=> runStartRow (timeTag N l) (P l)) u (k+1) (i,n)

lemma runMass_nonneg (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0≤ u a) (hP:∀k,RowStochastic (P k)) (k:ℕ) (i:Fin (N+1)) (n:I):
    0≤ runMass N P u k i n:=
  marginals_nonneg _ u hu (fun l=> runStartRow_stochastic _ (hP l)) _ _

lemma runMass_mass (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hP:∀k,RowStochastic (P k)) (hum:∑a,u a=1) (k:ℕ):
    (∑i:Fin (N+1),∑n:I,runMass N P u k i n)=1:=by
  rw [←Fintype.sum_prod_type (fun a:Fin (N+1)×I=> runMass N P u k a.1 a.2)]
  exact (marginals_mass _ u (fun l=> runStartRow_stochastic _ (hP l)) (k+1)).trans hum

lemma runMass_succ (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ) (k:ℕ) (i:Fin (N+1)) (n:I):
    runMass N P u (k+1) i n=
      ∑a:Fin (N+1)×I,runMass N P u k a.1 a.2*runStartRow (timeTag N (k+1)) (P (k+1)) a (i,n):=rfl

/-- New runs cannot be born retroactively. A fixed already-present
start/label mass only loses its off-diagonal transitions. -/
lemma runMass_retain (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    {k:ℕ} (hk:k< N) {i:Fin (N+1)} (hi:i.val≤ k) (n:I):
    runMass N P u (k+1) i n=runMass N P u k i n*P (k+1) n n:=by
  rw [runMass_succ,sum_eq_single (i,n)]
  · simp [runStartRow]
  · intro a _ ha
    have hrow:runStartRow (timeTag N (k+1)) (P (k+1)) a (i,n)=0:=by
      by_cases hna:n=a.2
      · have hia:i≠a.1:=fun H=> ha (Prod.ext H.symm hna.symm)
        simp [runStartRow,hna,hia]
      · have hit:i≠timeTag N (k+1):=by
          intro H
          have hv:=congrArg Fin.val H
          rw [timeTag_val (by omega)] at hv
          omega
        simp [runStartRow,hna,hit]
    rw [hrow,mul_zero]
  · simp

lemma runMass_future_zero (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0< a.1.val→ u a=0):
    ∀k≤ N,∀i:Fin (N+1),k< i.val→∀n,runMass N P u k i n=0:=by
  intro k
  induction k with
  | zero=>
    intro _ i hi n
    unfold runMass marginals rowPush
    apply sum_eq_zero
    intro a ha
    by_cases h:a.1.val=0
    · have hrow:runStartRow (timeTag N 0) (P 0) a (i,n)=0:=by
        by_cases hn:n=a.2
        · have H:i≠a.1:=by intro H;have hv:=congrArg Fin.val H;omega
          simp [runStartRow,hn,H]
        · have H:i≠timeTag N 0:=by
            intro H
            have hv:=congrArg Fin.val H
            rw [timeTag_val (Nat.zero_le _)] at hv
            omega
          simp [runStartRow,hn,H]
      rw [hrow,mul_zero]
    · rw [marginals,hu a (by omega),zero_mul]
  | succ k ih=>
    intro hk i hi n
    rw [runMass_succ]
    apply sum_eq_zero
    intro a ha
    by_cases h:k< a.1.val
    · rw [ih (by omega) a.1 h a.2,zero_mul]
    · have hrow:runStartRow (timeTag N (k+1)) (P (k+1)) a (i,n)=0:=by
        by_cases hn:n=a.2
        · have H:i≠a.1:=by intro H;have hv:=congrArg Fin.val H;omega
          simp [runStartRow,hn,H]
        · have H:i≠timeTag N (k+1):=by
            intro H
            have hv:=congrArg Fin.val H
            rw [timeTag_val hk] at hv
            omega
          simp [runStartRow,hn,H]
      rw [hrow,mul_zero]

/-- Terminal completion of a run: its mass drops only at a genuine
label replacement, and the last unfinished run is closed at N. -/
def completionMass (N:ℕ) (b:ℕ→ Fin (N+1)→ I→ℝ) (k:ℕ) (i:Fin (N+1)) (n:I):ℝ:=
  if i.val≤ k then if k=N then b k i n else b k i n-b (k+1) i n else 0

lemma runMass_completion_nonneg (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0≤ u a) (hP:∀k,RowStochastic (P k))
    {k:ℕ} (hk:k≤ N) (i:Fin (N+1)) (n:I):
    0≤ completionMass N (runMass N P u) k i n:=by
  unfold completionMass
  split_ifs with hi he
  · exact runMass_nonneg N P u hu hP _ _ _
  · rw [runMass_retain N P u (lt_of_le_of_ne hk he) hi]
    apply sub_nonneg.mpr
    have Hp:P (k+1) n n≤1:=(single_le_sum (fun j _=>(hP (k+1)).1 n j) (mem_univ n)).trans_eq ((hP (k+1)).2 n)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left Hp (runMass_nonneg N P u hu hP k i n)
  · exact le_rfl

/-- An already-existing run's remaining completion mass telescopes
exactly to its current marginal. This removes any need to enumerate
or differentiate complete histories. -/
theorem completionMass_tail (N:ℕ) (b:ℕ→ Fin (N+1)→ I→ℝ) {l:ℕ}
    (hl:l≤ N) (i:Fin (N+1)) (hi:i.val≤ l) (n:I):
    (∑k∈Icc l N,completionMass N b k i n)=b l i n:=by
  cases N with
  | zero=>
    have h:l=0:=by omega
    subst l
    simp [completionMass,hi]
  | succ N=>
    rw [sum_Icc_succ_top hl]
    have H:∀k∈Icc l N,completionMass (N+1) b k i n=b k i n-b (k+1) i n:=by
      intro k hk
      have hk':=mem_Icc.mp hk
      unfold completionMass
      rw [if_pos (hi.trans hk'.1),if_neg (by omega)]
    rw [sum_congr rfl H,completionMass,if_pos (hi.trans hl),if_pos rfl]
    have he:Icc l N=Ico l (N+1):=by ext k;simp only [mem_Icc,mem_Ico];omega
    rw [he]
    simp_rw [show ∀k,b k i n-b (k+1) i n=-(b (k+1) i n-b k i n) by intro k;ring,
      sum_neg_distrib]
    rw [sum_Ico_sub (fun k=>b k i n) hl]
    ring

/-- At each specified time t, the total completion mass of runs
covering t is exactly one (one such run in every actual history).
This is recovered solely by the genuine start marginals. -/
theorem completionMass_cover (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hP:∀k,RowStochastic (P k)) (hu:∀a,0< a.1.val→ u a=0) (hum:∑a,u a=1)
    {t:ℕ} (ht:t≤ N):
    (∑i:Fin (N+1),∑n:I,if i.val≤ t then ∑k∈Icc t N,completionMass N (runMass N P u) k i n else 0)=1:=by
  have H:∀i:Fin (N+1),∀n:I,(if i.val≤ t then ∑k∈Icc t N,completionMass N (runMass N P u) k i n else 0)=runMass N P u t i n:=by
    intro i n
    by_cases hi:i.val≤ t
    · rw [if_pos hi,completionMass_tail N _ ht i hi]
    · rw [if_neg hi,runMass_future_zero N P u hu t ht i (by omega)]
  simp_rw [H]
  exact runMass_mass N P u hP hum t

end
end R17

end

/-! ## R17.MaximumAssembly -/

@[expose] public section

namespace R17
open Finset Set MeasureTheory Real Filter
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} {ι:Type*} [DecidableEq ι]

/-- Actual maximum of a finite nonempty family of functions, not an
abstract selected-component assumption. -/
def finiteMaximum (I:Finset ι) (G:ι→X d→ℝ) (x:X d):ℝ :=
  sSup ((fun i=>G i x) '' (I:Set ι))

lemma max_bddAbove {I:Finset ι} (G:ι→X d→ℝ) (x:X d) :
    BddAbove ((fun i=>G i x) '' (I:Set ι)):= (I.finite_toSet.image _).bddAbove

lemma finiteMaximum_ge {I:Finset ι} (G:ι→X d→ℝ) (x:X d) {i:ι} (hi:i∈I) :
    G i x≤ finiteMaximum I G x :=
  le_csSup (max_bddAbove G x) ⟨i,hi,rfl⟩

lemma finiteMaximum_exists_active {I:Finset ι} (hI:I.Nonempty) (G:ι→X d→ℝ) (x:X d) :
    ∃i∈I,finiteMaximum I G x=G i x := by
  obtain ⟨i,hi,hmax⟩:=I.exists_max_image (fun i=>G i x) hI
  refine ⟨i,hi,le_antisymm ?_ (finiteMaximum_ge G x hi)⟩
  apply csSup_le ( (show (I:Set ι).Nonempty from hI).image _ )
  rintro t ⟨j,hj,rfl⟩
  exact hmax j hj

theorem finiteMaximum_lipschitz {I:Finset ι} (hI:I.Nonempty) {G:ι→X d→ℝ}
    {K:ℝ≥0} (hG:∀i∈I,LipschitzWith K (G i)) :
    LipschitzWith K (finiteMaximum I G) := by
  have haux (x y:X d):finiteMaximum I G x-finiteMaximum I G y≤(K:ℝ)*dist x y := by
    obtain ⟨i,hi,hmax⟩:=finiteMaximum_exists_active hI G x
    have H:=finiteMaximum_ge G y hi
    have HDist:|G i x-G i y|≤(K:ℝ)*dist x y:=by
      simpa [Real.dist_eq] using (hG i hi).dist_le_mul x y
    linarith [(le_abs_self _).trans HDist]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  apply abs_le.mpr
  constructor
  · have hh := haux y x
    rw [dist_comm] at hh
    linarith only [hh]
  · exact haux x y

def reverseConeError (n p:X d) (γ:ℝ):ℝ:=
  if @inner ℝ _ _ n p ≤ γ*‖p‖ then ‖p‖ else 0

lemma reverseConeError_nonneg (n p:X d) (γ:ℝ):0≤ reverseConeError n p γ:=by
  unfold reverseConeError;split_ifs <;> positivity

lemma cone_component_bound {n p:X d} (hn:‖n‖=1) {γ:ℝ} (hγ:0≤γ) :
    γ*‖p‖≤@inner ℝ _ _ n p+(1+γ)*reverseConeError n p γ := by
  unfold reverseConeError
  split_ifs with H
  · have h := abs_real_inner_le_norm n p
    rw [hn,one_mul] at h
    linarith [(abs_le.mp h).1]
  · rw [mul_zero,add_zero]
    exact le_of_not_ge H

/-- The actual maximum's gradient is controlled by the signed derivative
in a common direction and the TRUE selected components' reverse cone
errors, as used for each constant segment of a direction history. -/
theorem finiteMaximum_cone_bound [Nonempty (Fin d)] {I:Finset ι} (hI:I.Nonempty)
    {G:ι→X d→ℝ} {x p n:X d} {p_i:ι→X d}
    (hmax:HasGradientAt (finiteMaximum I G) p x)
    (hgrad:∀i∈I,HasGradientAt (G i) (p_i i) x)
    (hn:‖n‖=1) {γ:ℝ} (hγ:0≤γ) :
    γ*‖p‖≤@inner ℝ _ _ n p+(1+γ)*∑ i∈I,reverseConeError n (p_i i) γ := by
  obtain ⟨i,hi,he⟩:=finiteMaximum_exists_active hI G x
  have hp := equal_gradient_of_touching hmax (hgrad i hi) (fun y=>finiteMaximum_ge G y hi) he
  have hC:=cone_component_bound (p:=p) hn hγ
  have hB : reverseConeError n p γ≤∑ i∈I,reverseConeError n (p_i i) γ := by
    rw [hp]
    exact single_le_sum (fun j _=>reverseConeError_nonneg n (p_i j) γ) hi
  linarith [mul_le_mul_of_nonneg_left hB (show 0≤1+γ by linarith)]

/-- Shared-radius gate: actual increment of a running maximum is bounded
by the corresponding oscillation whenever both components contain the
same reference average. -/
theorem max_increment_shared {a b W v:ℝ} (ha:W≤ a) (hb:W≤ b)
    (hV:b-W≤ v):
    0 ≤ max a b-a ∧ max a b-a≤ v := by
  constructor
  · exact sub_nonneg.mpr (le_max_left _ _)
  · rw [sub_le_iff_le_add]
    apply max_le
    · have hv:0≤ v:=by linarith
      linarith
    · linarith

end
end R17

end

/-! ## R17.RunCompletionReceiver -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Signed receiver: summing a completed-run reward computed as a
sum of its running increments equals summing those increments
against the true time-start marginals. No positivity on rewards. -/
theorem completionMass_increment_receiver (N:ℕ) (b:ℕ→Fin (N+1)→I→ℝ)
    (i:Fin (N+1)) (n:I) (f:ℕ→ℝ):
    (∑k∈Icc i.val N,completionMass N b k i n*(∑l∈Icc i.val k,f l))=
      ∑l∈Icc i.val N,b l i n*f l:=by
  let A:=Icc i.val N
  have H:∀k∈A,Icc i.val k=A.filter (fun l=>l≤ k):=by
    intro k hk
    have hk':=mem_Icc.mp hk
    ext l
    simp only [A,mem_Icc,mem_filter]
    omega
  calc
    _=∑k∈A,∑l∈A,completionMass N b k i n*(if l≤ k then f l else 0):=by
      apply sum_congr rfl
      intro k hk
      rw [H k hk,sum_filter,mul_sum]
    _=∑l∈A,∑k∈A,completionMass N b k i n*(if l≤ k then f l else 0):=sum_comm
    _=∑l∈A,b l i n*f l:=by
      apply sum_congr rfl
      intro l hl
      let W:=A.filter (fun k=>l≤ k)
      have he:W=Icc l N:=by
        have HH:=mem_Icc.mp hl
        ext k
        simp only [W,A,mem_filter,mem_Icc]
        omega
      simp_rw [mul_ite,mul_zero]
      rw [←sum_filter,←sum_mul]
      change (∑k∈W,completionMass N b k i n)*f l=_
      rw [he,completionMass_tail N b (mem_Icc.mp hl).2 i (mem_Icc.mp hl).1]

variable {d:ℕ} [Nonempty (Fin d)]

def blockMaximum (G:ℕ→X d→ℝ) (i k:ℕ):X d→ℝ:=
  finiteMaximum (Icc i k) G

lemma blockMaximum_self (G:ℕ→X d→ℝ) (i:ℕ):blockMaximum G i i=G i:=by
  funext x
  unfold blockMaximum finiteMaximum
  rw [Icc_self]
  simp

lemma blockMaximum_ge (G:ℕ→X d→ℝ) {i k j:ℕ} (hij:i≤ j) (hjk:j≤ k) (x:X d):
    G j x≤ blockMaximum G i k x:=finiteMaximum_ge G x (mem_Icc.mpr ⟨hij,hjk⟩)

lemma blockMaximum_le_full (G:ℕ→X d→ℝ) {i k N:ℕ} (hik:i≤ k) (hk:k≤ N) (x:X d):
    blockMaximum G i k x≤ blockMaximum G 0 N x:=by
  obtain ⟨j,hj,he⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr hik) G x
  unfold blockMaximum
  rw [he]
  exact finiteMaximum_ge G x (mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hj).2.trans hk⟩)

lemma blockMaximum_gradient_eq_cover (G:ℕ→X d→ℝ) {i k t N:ℕ} {x p q:X d}
    (hit:i≤ t) (htk:t≤ k) (hk:k≤ N)
    (hmax:HasGradientAt (blockMaximum G 0 N) p x)
    (hblock:HasGradientAt (blockMaximum G i k) q x)
    (ht:blockMaximum G 0 N x=G t x):
    p=q:=by
  apply equal_gradient_of_touching hmax hblock
  · exact fun y=>blockMaximum_le_full G (hit.trans htk) hk y
  · exact le_antisymm (by rw [ht];exact blockMaximum_ge G hit htk x) (blockMaximum_le_full G (hit.trans htk) hk x)

/-- The maximum gradient is paid by the expected completed-run cone
charge. The proof uses only one actual active component t and the
exact run coverage probability; no combinatorial run partition is
assumed, and ties are handled by the actual differentiable maximum. -/
theorem fullMaximum_completion_cone (N:ℕ) (P:ℕ→I→I→ℝ)
    (u:Fin (N+1)×I→ℝ) (hu:∀a,0≤ u a)
    (hu0:∀a,0< a.1.val→u a=0) (hum:∑a,u a=1) (hP:∀k,RowStochastic (P k))
    (G:ℕ→X d→ℝ) (lab:I→X d) (hlab:∀n,‖lab n‖=1)
    {x:X d} (p:ℕ→X d) (q:ℕ→ℕ→X d)
    (hg:∀j≤ N,HasGradientAt (G j) (p j) x)
    (hq:∀i k,i≤ k→k≤ N→HasGradientAt (blockMaximum G i k) (q i k) x)
    {γ:ℝ} (hγ:0≤γ):
    γ*‖q 0 N‖≤∑i:Fin (N+1),∑n:I,∑k∈Icc i.val N,
      completionMass N (runMass N P u) k i n*
        (@inner ℝ _ _ (lab n) (q i.val k)+(1+γ)*∑l∈Icc i.val k,reverseConeError (lab n) (p l) γ):=by
  let D:=completionMass N (runMass N P u)
  let E:=fun i k n=>@inner ℝ _ _ (lab n) (q i k)+(1+γ)*∑l∈Icc i k,reverseConeError (lab n) (p l) γ
  obtain ⟨t,ht,hact⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr (Nat.zero_le N)) G x
  have htN: t≤ N:=(mem_Icc.mp ht).2
  have hc:∀i:Fin (N+1),∀n k,i.val≤ k→k≤ N→γ*‖q i.val k‖≤ E i.val k n:=by
    intro i n k hik hk
    exact finiteMaximum_cone_bound (nonempty_Icc.mpr hik)
      (hq i.val k hik hk) (fun j hj=>hg j ((mem_Icc.mp hj).2.trans hk)) (hlab n) hγ
  have hn:∀i:Fin (N+1),∀n k,i.val≤ k→k≤ N→0≤ D k i n*E i.val k n:=by
    intro i n k hik hk
    apply mul_nonneg (runMass_completion_nonneg N P u hu hP hk i n)
    exact (mul_nonneg hγ (norm_nonneg _)).trans (hc i n k hik hk)
  have Hcover: (∑i:Fin (N+1),∑n:I,∑k∈Icc i.val N,
      if i.val≤ t∧t≤ k then D k i n else 0)=1:=by
    have H:=completionMass_cover N P u hP hu0 hum htN
    refine (sum_congr rfl (fun i _=>sum_congr rfl (fun n _=>?_))).trans H
    by_cases hi:i.val≤ t
    · simp only [hi,true_and,if_true]
      rw [←sum_filter]
      have he:(Icc i.val N).filter (fun k=>t≤ k)=Icc t N:=by
        ext k
        simp only [mem_Icc,mem_filter]
        omega
      rw [he]
    · simp [hi]
  have hpoint:∀i:Fin (N+1),∀n k,i.val≤ k→k≤ N→
      (if i.val≤ t∧t≤ k then D k i n else 0)*(γ*‖q 0 N‖)≤ D k i n*E i.val k n:=by
    intro i n k hik hk
    by_cases H:i.val≤ t∧t≤ k
    · rw [if_pos H,blockMaximum_gradient_eq_cover G H.1 H.2 hk
        (hq 0 N (Nat.zero_le _) le_rfl) (hq i.val k hik hk) hact]
      exact mul_le_mul_of_nonneg_left (hc i n k hik hk) (runMass_completion_nonneg N P u hu hP hk i n)
    · rw [if_neg H,zero_mul]
      exact hn i n k hik hk
  have HH:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun n _=>
    sum_le_sum (s:=Icc i.val N) (fun k hk=>hpoint i n k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)))
  simp_rw [←sum_mul] at HH
  rw [Hcover,one_mul] at HH
  exact HH

end
end R17

end

/-! ## R17.LayercakeStrong -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2400000

variable {X₀:Type*} [MeasurableSpace X₀] {μ:Measure X₀} [SFinite μ]

lemma power_layercake {f:X₀→ℝ} (hf:Measurable f) (hfn:∀x,0≤ f x)
    {p:ℝ} (hp:1< p):
    (∫⁻ x,ENNReal.ofReal (f x^p) ∂μ)=
      ∫⁻ t in Ioi (0:ℝ), μ {x|t< f x}*ENNReal.ofReal (p*t^(p-1)) ∂volume := by
  have hfI : ∀t:ℝ,0< t→IntervalIntegrable (fun x:ℝ=>p*x^(p-1)) volume 0 t :=
    fun t ht=>(intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=t)
      (by linarith : -1< p-1)).const_mul p
  have hfN : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),0≤ p*t^(p-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (by linarith) (Real.rpow_nonneg ht.le _)
  have H:=lintegral_comp_eq_lintegral_meas_lt_mul μ (Eventually.of_forall hfn)
    hf.aemeasurable hfI hfN
  have he (x:X₀) : intervalIntegral (fun t:ℝ=>p*t^(p-1)) 0 (f x) volume=f x^p:=by
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith : -1< p-1))]
    have hz:p-1+1=p:=by ring
    rw [hz,Real.zero_rpow (by linarith:p≠0),sub_zero]
    field_simp [show p≠0 by linarith]
  simpa only [he] using H

lemma truncated_power_integral {p a:ℝ} (hp:1< p) (ha:0≤ a) :
    (∫⁻ t in Set.Ioc 0 a,ENNReal.ofReal (t^(p-2)) ∂volume)=
      ENNReal.ofReal (a^(p-1)/(p-1)) := by
  have hI:= (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=a)
    (by linarith : -1< p-2)).1
  have hN:∀ᵐ t ∂(volume:Measure ℝ).restrict (Set.Ioc 0 a),0≤ t^(p-2):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  rw [←ofReal_integral_eq_lintegral_ofReal hI hN,
    ←intervalIntegral.integral_of_le ha,integral_rpow (Or.inl (by linarith:-1< p-2))]
  rw [show p-2+1=p-1 by ring,Real.zero_rpow (by linarith:p-1≠0),sub_zero]

/-- Actual strong L^p receiver for a weak tail bound after truncation.
The proof is on literal measures via layer cake and Tonelli, all
exponents and constants explicit, including p→1+. -/
theorem strong_from_truncated_tail {f G:X₀→ℝ}
    (hf:Measurable f) (hg:Measurable G) (hfn:∀x,0≤ f x) (hgn:∀x,0≤ G x)
    {p C:ℝ} (hp:1< p) (hC:0≤ C)
    (hTail:∀t:ℝ,0< t→μ {x|t< G x}≤
      ENNReal.ofReal (C/t)*(∫⁻x in {x|t/2< f x},ENNReal.ofReal (f x) ∂μ)):
    (∫⁻x,ENNReal.ofReal (G x^p) ∂μ)≤
      ENNReal.ofReal (C*p*(2:ℝ)^(p-1)/(p-1))*
        ∫⁻x,ENNReal.ofReal (f x^p) ∂μ := by
  let ν:Measure ℝ:=volume.restrict (Ioi 0)
  have hpp:0< p:=by linarith
  let A:ℝ→X₀→ℝ≥0∞:=fun t x=>({x:X₀|t/2< f x}).indicator
    (fun x=>ENNReal.ofReal (f x)*ENNReal.ofReal (t^(p-2))) x
  have hAm : Measurable (Function.uncurry A) := by
    have hS : MeasurableSet {q:ℝ×X₀|q.1/2< f q.2}:=
      measurableSet_lt (measurable_fst.div_const 2) (hf.comp measurable_snd)
    exact (((hf.comp measurable_snd).ennreal_ofReal.mul
      ((measurable_fst.pow_const (p-2)).ennreal_ofReal)).indicator hS)
  rw [power_layercake hg hgn hp]
  have hbound : (∫⁻ t,μ {x:X₀|t< G x}*ENNReal.ofReal (p*t^(p-1)) ∂ν)≤
      ∫⁻t,ENNReal.ofReal (C*p)*(∫⁻x,A t x ∂μ) ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0:0< t:=ht
    refine mul_le_mul_left (hTail t ht0) _ |>.trans_eq ?_
    have he: (C/t)*(p*t^(p-1))=C*p*t^(p-2):=by
      have h := Real.rpow_sub ht0 (p-1) 1
      rw [Real.rpow_one] at h
      rw [show p-1-1=p-2 by ring] at h
      rw [h]
      field_simp <;> ring
    have hAint : (∫⁻x,A t x ∂μ)=
        (∫⁻x in {x|t/2< f x},ENNReal.ofReal (f x) ∂μ)*ENNReal.ofReal (t^(p-2)) := by
      unfold A
      rw [lintegral_indicator (measurableSet_lt measurable_const hf),
        lintegral_mul_const _ hf.ennreal_ofReal]
    rw [hAint]
    have h1:ENNReal.ofReal (C/t)*ENNReal.ofReal (p*t^(p-1))=
        ENNReal.ofReal (C*p)*ENNReal.ofReal (t^(p-2)):=by
      rw [←ENNReal.ofReal_mul (div_nonneg hC ht0.le),he,
        ENNReal.ofReal_mul (mul_nonneg hC hpp.le)]
    calc
      _ = (ENNReal.ofReal (C/t)*ENNReal.ofReal (p*t^(p-1)))*
            (∫⁻x in {x|t/2< f x},ENNReal.ofReal (f x) ∂μ) := by ac_rfl
      _ = _ := by rw [h1];ac_rfl
  refine hbound.trans_eq ?_
  rw [lintegral_const_mul _ hAm.lintegral_prod_right,
      lintegral_lintegral_swap hAm.aemeasurable]
  have he (x:X₀):(∫⁻ t,A t x ∂ν)=
      ENNReal.ofReal ((2:ℝ)^(p-1)/(p-1))*ENNReal.ofReal (f x^p) := by
    have hEq : (fun t:ℝ=>A t x)=
        fun t=>ENNReal.ofReal (f x)*({t:ℝ|t/2< f x}).indicator
          (fun t=>ENNReal.ofReal (t^(p-2))) t := by
      funext t
      by_cases ht:t/2< f x
      · simp [A,ht]
      · simp [A,ht]
    have hmeas : Measurable (fun t:ℝ=>({t:ℝ|t/2< f x}).indicator
        (fun t=>ENNReal.ofReal (t^(p-2))) t) :=
      ((measurable_id.pow_const (p-2)).ennreal_ofReal.indicator
        (measurableSet_lt (measurable_id.div_const (2:ℝ)) measurable_const) : _)
    rw [hEq,lintegral_const_mul _ hmeas]
    have hSet : MeasurableSet {t:ℝ|t/2< f x}:=measurableSet_lt (measurable_id.div_const (2:ℝ)) measurable_const
    rw [lintegral_indicator hSet]
    have hs : {t:ℝ|t/2< f x} ∩ Ioi 0=Set.Ioo 0 (2*f x) := by
      ext t
      simp only [mem_inter_iff,mem_setOf_eq,mem_Ioi,mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    rw [show ν.restrict {t:ℝ|t/2< f x}=volume.restrict (Set.Ioo 0 (2*f x)) by
      unfold ν;rw [Measure.restrict_restrict hSet,hs]]
    rw [restrict_Ioo_eq_restrict_Ioc, truncated_power_integral hp (mul_nonneg (by norm_num) (hfn x))]
    have hreal : f x*((2*f x)^(p-1)/(p-1))=(2:ℝ)^(p-1)/(p-1)*f x^p := by
      by_cases hz:f x=0
      · simp [hz,Real.zero_rpow (by linarith:p≠0)]
      · have hfp:0< f x:=lt_of_le_of_ne (hfn x) (Ne.symm hz)
        rw [Real.mul_rpow (by norm_num:0≤(2:ℝ)) (hfn x)]
        have he' := Real.rpow_add hfp (1:ℝ) (p-1)
        rw [Real.rpow_one,show 1+(p-1)=p by ring] at he'
        calc
          _ = ((2:ℝ)^(p-1)/(p-1))*(f x*f x^(p-1)) := by ring
          _ = _ := by rw [he']
    rw [←ENNReal.ofReal_mul (hfn x),hreal,
      ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith))]
  simp_rw [he]
  rw [lintegral_const_mul _ ((hf.pow_const _).ennreal_ofReal),←mul_assoc,
    ←ENNReal.ofReal_mul (mul_nonneg hC hpp.le)]
  congr 1
  ring

end
end R17

end

/-! ## R17.RadialPower -/

@[expose] public section

namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter Module
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual nonnegative radial integral formula with genuine Euclidean
Haar/polar normalization. Unlike a Bochner identity, this remains
valid before any integrability assertion, and so can establish it. -/
theorem radial_lintegral (f:ℝ→ℝ≥0∞) (hf:Measurable f):
    (∫⁻ x:X d,f ‖x‖ ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*
        ∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^(d-1))*f t ∂volume := by
  let μ:Measure (X d):=volume
  let k:=d-1
  have hdim : finrank ℝ (X d)=d:=finrank_euclideanSpace_fin
  have H1 : (∫⁻ x:X d,f ‖x‖ ∂μ)=
      ∫⁻ x:({(0:X d)}ᶜ:Set (X d)),f ‖x.1‖ ∂(μ.comap (↑)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x=>f ‖x‖),
      restrict_compl_singleton]
  let F:sphere (0:X d) 1 × Ioi (0:ℝ)→ℝ≥0∞:=fun p=>f p.2
  have hF:Measurable F:=hf.comp (measurable_subtype_coe.comp measurable_snd)
  have H2 : (∫⁻ x:({(0:X d)}ᶜ:Set (X d)),f ‖x.1‖ ∂(μ.comap (↑)))=
      ∫⁻ p,F p ∂(μ.toSphere.prod (volumeIoiPow k)) := by
    have H:=μ.measurePreserving_homeomorphUnitSphereProd
    rw [hdim] at H
    simpa only [F,homeomorphUnitSphereProd_apply_snd_coe,k] using H.lintegral_comp_emb (Homeomorph.measurableEmbedding _) F
  have H3 : (∫⁻ p,F p ∂(μ.toSphere.prod (volumeIoiPow k)))=
      μ.toSphere univ*(∫⁻ t:Ioi (0:ℝ),f t ∂volumeIoiPow k) := by
    rw [lintegral_prod F hF.aemeasurable]
    change (∫⁻ a:sphere (0:X d) 1,∫⁻ t:Ioi (0:ℝ),f t ∂volumeIoiPow k ∂μ.toSphere)=_
    rw [lintegral_const,mul_comm]
  have H4 : (∫⁻ t:Ioi (0:ℝ),f t ∂volumeIoiPow k)=
      ∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^k)*f t ∂volume := by
    unfold volumeIoiPow
    exact (lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun t:Ioi (0:ℝ)=>ENNReal.ofReal ((t:ℝ)^k)) from (measurable_subtype_coe.pow_const k).ennreal_ofReal)
      (show Measurable (fun t:Ioi (0:ℝ)=>f (t:ℝ)) from hf.comp measurable_subtype_coe)).trans <|
      lintegral_subtype_comap measurableSet_Ioi (fun t=>ENNReal.ofReal (t^k)*f t)
  change (∫⁻ x:X d,f ‖x‖ ∂μ)=_
  rw [H1,H2,H3,H4,Measure.toSphere_apply_univ,hdim]

/-- Actual punctured-ball radial power integral. The exponent may be
negative, and finiteness is derived from the precise q+d>0 threshold. -/
theorem radial_power_inside {q R:ℝ} (hR:0< R) (hq:0< q+(d:ℝ)) :
    (∫⁻x in {x:X d|0<‖x‖ ∧ ‖x‖< R},ENNReal.ofReal (‖x‖^q) ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*
        ENNReal.ofReal (R^(q+(d:ℝ))/(q+(d:ℝ))) := by
  let f:ℝ→ℝ≥0∞:=(Ioo 0 R).indicator (fun t=>ENNReal.ofReal (t^q))
  have hf:Measurable f:=((measurable_id.pow_const q).ennreal_ofReal.indicator measurableSet_Ioo)
  have he : (∫⁻x in {x:X d|0<‖x‖ ∧ ‖x‖< R},ENNReal.ofReal (‖x‖^q) ∂volume)=
    ∫⁻x:X d,f ‖x‖ ∂volume := by
    rw [←lintegral_indicator (show MeasurableSet {x:X d|0<‖x‖ ∧ ‖x‖< R} from
      (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const))]
    apply lintegral_congr
    intro x
    change ({x:X d|‖x‖∈Ioo 0 R}).indicator (fun x=>ENNReal.ofReal (‖x‖^q)) x=
      (Ioo 0 R).indicator (fun t=>ENNReal.ofReal (t^q)) ‖x‖
    by_cases hx:‖x‖∈Ioo 0 R
    · rw [indicator_of_mem (show x∈{x:X d|‖x‖∈Ioo 0 R} from hx),indicator_of_mem hx]
    · rw [indicator_of_notMem (show x∉{x:X d|‖x‖∈Ioo 0 R} from hx),indicator_of_notMem hx]
  rw [he,radial_lintegral f hf]
  congr 1
  have hh : (fun t:ℝ=>ENNReal.ofReal (t^(d-1))*f t)=
      (Ioo 0 R).indicator (fun t=>ENNReal.ofReal (t^(d-1))*ENNReal.ofReal (t^q)) := by
    funext t
    by_cases ht:t∈Ioo 0 R
    · simp [f,indicator_of_mem ht]
    · simp [f,indicator_of_notMem ht]
  rw [hh,lintegral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self,restrict_Ioo_eq_restrict_Ioc]
  have hd:d≠0 := by obtain ⟨i⟩:=‹Nonempty (Fin d)›; exact Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  have hcast : ((d-1:ℕ):ℝ)=(d:ℝ)-1:=by rw [Nat.cast_sub (by omega)];norm_num
  have hI : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 R),
      ENNReal.ofReal (t^(d-1))*ENNReal.ofReal (t^q)=ENNReal.ofReal (t^(q+(d:ℝ)-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [←ENNReal.ofReal_mul (pow_nonneg ht.1.le _),←Real.rpow_natCast,
      ←Real.rpow_add ht.1,hcast]
    congr 2
    ring
  rw [lintegral_congr_ae hI]
  have hInt:=truncated_power_integral (p:=q+(d:ℝ)+1) (a:=R) (by linarith) hR.le
  rw [show q+(d:ℝ)+1-2=q+(d:ℝ)-1 by ring,
    show q+(d:ℝ)+1-1=q+(d:ℝ) by ring] at hInt
  exact hInt

/-- True exterior integral of a sufficiently decaying radial power,
including its exact dimension-dependent coefficient. -/
theorem radial_power_outside {q R:ℝ} (hR:0< R) (hq:q+(d:ℝ)<0):
    (∫⁻x in {x:X d|R<‖x‖},ENNReal.ofReal (‖x‖^q) ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*
        ENNReal.ofReal (-R^(q+(d:ℝ))/(q+(d:ℝ))) := by
  let f:ℝ→ℝ≥0∞:=(Ioi R).indicator (fun t=>ENNReal.ofReal (t^q))
  have hf:Measurable f:=((measurable_id.pow_const q).ennreal_ofReal.indicator measurableSet_Ioi)
  have he : (∫⁻x in {x:X d|R<‖x‖},ENNReal.ofReal (‖x‖^q) ∂volume)=
    ∫⁻x:X d,f ‖x‖ ∂volume := by
    rw [←lintegral_indicator (show MeasurableSet {x:X d|R<‖x‖} from measurableSet_lt measurable_const measurable_norm)]
    apply lintegral_congr
    intro x
    change ({x:X d|‖x‖∈Ioi R}).indicator (fun x=>ENNReal.ofReal (‖x‖^q)) x=
      (Ioi R).indicator (fun t=>ENNReal.ofReal (t^q)) ‖x‖
    by_cases hx:‖x‖∈Ioi R
    · rw [indicator_of_mem (show x∈{x:X d|‖x‖∈Ioi R} from hx),indicator_of_mem hx]
    · rw [indicator_of_notMem (show x∉{x:X d|‖x‖∈Ioi R} from hx),indicator_of_notMem hx]
  rw [he,radial_lintegral f hf]
  congr 1
  have hh : (fun t:ℝ=>ENNReal.ofReal (t^(d-1))*f t)=
      (Ioi R).indicator (fun t=>ENNReal.ofReal (t^(d-1))*ENNReal.ofReal (t^q)) := by
    funext t
    by_cases ht:t∈Ioi R
    · simp [f,indicator_of_mem ht]
    · simp [f,indicator_of_notMem ht]
  rw [hh,lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hR.le)]
  have hd:d≠0 := by obtain ⟨i⟩:=‹Nonempty (Fin d)›; exact Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  have hcast : ((d-1:ℕ):ℝ)=(d:ℝ)-1:=by rw [Nat.cast_sub (by omega)];norm_num
  have hI : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioi R),
      ENNReal.ofReal (t^(d-1))*ENNReal.ofReal (t^q)=ENNReal.ofReal (t^(q+(d:ℝ)-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0:0< t:=hR.trans ht
    rw [←ENNReal.ofReal_mul (pow_nonneg ht0.le _),←Real.rpow_natCast,
      ←Real.rpow_add ht0,hcast]
    congr 2
    ring
  rw [lintegral_congr_ae hI,←ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt (by linarith:q+(d:ℝ)-1 < -1) hR)]
  · rw [integral_Ioi_rpow_of_lt (by linarith:q+(d:ℝ)-1 < -1) hR,
      show q+(d:ℝ)-1+1=q+(d:ℝ) by ring]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hR.trans ht).le _

end
end R17

end

/-! ## R17.PotentialNorm -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ} [Nonempty (Fin d)]

def potentialExponent (d:ℕ):ℝ := (d:ℝ)/((d:ℝ)-2⁻¹)

lemma potentialExponent_gt_one (hd:1≤ d) : 1< potentialExponent d := by
  have hd' : (1:ℝ)≤ d:=by exact_mod_cast hd
  unfold potentialExponent
  exact (lt_div_iff₀ (by linarith)).2 (by norm_num <;> linarith)

lemma potentialExponent_identities (hd:1≤ d):
    let p:=potentialExponent d
    (1-(d:ℝ))*p+(d:ℝ)=p/2 ∧ -(d:ℝ)*p+(d:ℝ)= -p/2 := by
  have hd' : (1:ℝ)≤ d:=by exact_mod_cast hd
  dsimp only
  have H : potentialExponent d*((d:ℝ)-2⁻¹)=d :=
    div_mul_cancel₀ _ (by norm_num <;> linarith)
  norm_num at H
  constructor <;> nlinarith [H]

/-- Translation-invariant punctured-ball moment identity centered at any
actual point y, not a formal radial surrogate. -/
theorem radial_power_inside_translate {q R:ℝ} (hR:0< R) (hq:0< q+(d:ℝ))
    (y:X d) :
    (∫⁻x in {x:X d|0<‖x-y‖ ∧ ‖x-y‖< R},ENNReal.ofReal (‖x-y‖^q) ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*
        ENNReal.ofReal (R^(q+(d:ℝ))/(q+(d:ℝ))) := by
  let F:X d→ℝ≥0∞:=({x:X d|0<‖x‖ ∧ ‖x‖< R} : Set (X d)).indicator
    (fun x=>ENNReal.ofReal (‖x‖^q))
  have hF : Measurable F := (measurable_norm.pow_const q).ennreal_ofReal.indicator
    ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const))
  have hmeas : MeasurableSet {x:X d|0<‖x-y‖ ∧ ‖x-y‖< R}:=
    (measurableSet_lt measurable_const (measurable_id.sub measurable_const).norm).inter
      (measurableSet_lt (measurable_id.sub measurable_const).norm measurable_const)
  rw [←lintegral_indicator hmeas]
  change (∫⁻ x:X d,({x:X d|0<‖x-y‖ ∧ ‖x-y‖< R}:Set (X d)).indicator
    (fun x=>ENNReal.ofReal (‖x-y‖^q)) x ∂volume)=_
  have he : (fun x:X d=>({x:X d|0<‖x-y‖ ∧ ‖x-y‖< R}:Set (X d)).indicator
    (fun x=>ENNReal.ofReal (‖x-y‖^q)) x)=(fun x=>F (x+(-y))) := by
    funext x
    unfold F
    simp only [sub_eq_add_neg]
    by_cases hx : 0<‖x + -y‖ ∧ ‖x + -y‖< R
    · rw [indicator_of_mem (show x∈{x:X d|0<‖x+ -y‖∧‖x+ -y‖< R} from hx)]
      rw [indicator_of_mem (show x+ -y∈{x:X d|0<‖x‖∧‖x‖< R} from hx)]
    · rw [indicator_of_notMem (show x∉{x:X d|0<‖x+ -y‖∧‖x+ -y‖< R} from hx)]
      rw [indicator_of_notMem (show x+ -y∉{x:X d|0<‖x‖∧‖x‖< R} from hx)]
  rw [he]
  have H := (measurePreserving_add_right (volume:Measure (X d)) (-y)).lintegral_comp_emb
    (measurableEmbedding_addRight _) F
  change (∫⁻x:X d,F (x+ -y) ∂volume)=∫⁻x:X d,F x ∂volume at H
  rw [H]
  unfold F
  rw [lintegral_indicator (show MeasurableSet {x:X d|0<‖x‖∧‖x‖< R} from
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const))]
  exact radial_power_inside hR hq

/-- Translation-invariant exterior radial power integral. -/
theorem radial_power_outside_translate {q R:ℝ} (hR:0< R) (hq:q+(d:ℝ)<0)
    (y:X d) :
    (∫⁻x in {x:X d|R<‖x-y‖},ENNReal.ofReal (‖x-y‖^q) ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*
        ENNReal.ofReal (-R^(q+(d:ℝ))/(q+(d:ℝ))) := by
  let F:X d→ℝ≥0∞:=({x:X d|R<‖x‖}:Set (X d)).indicator
    (fun x=>ENNReal.ofReal (‖x‖^q))
  have hmeas : MeasurableSet {x:X d|R<‖x-y‖}:=
    measurableSet_lt measurable_const (measurable_id.sub measurable_const).norm
  rw [←lintegral_indicator hmeas]
  have he : (fun x:X d=>({x:X d|R<‖x-y‖}:Set (X d)).indicator
    (fun x=>ENNReal.ofReal (‖x-y‖^q)) x)=(fun x=>F (x+(-y))) := by
    funext x
    unfold F
    simp only [sub_eq_add_neg]
    by_cases hx : R<‖x + -y‖
    · rw [indicator_of_mem (show x∈{x:X d|R<‖x+ -y‖} from hx)]
      rw [indicator_of_mem (show x+ -y∈{x:X d|R<‖x‖} from hx)]
    · rw [indicator_of_notMem (show x∉{x:X d|R<‖x+ -y‖} from hx)]
      rw [indicator_of_notMem (show x+ -y∉{x:X d|R<‖x‖} from hx)]
  rw [he]
  have H := (measurePreserving_add_right (volume:Measure (X d)) (-y)).lintegral_comp_emb
    (measurableEmbedding_addRight _) F
  change (∫⁻x:X d,F (x+ -y) ∂volume)=∫⁻x:X d,F x ∂volume at H
  rw [H]
  unfold F
  rw [lintegral_indicator (show MeasurableSet {x:X d|R<‖x‖} from
    measurableSet_lt measurable_const measurable_norm)]
  exact radial_power_outside hR hq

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

/-! ## R17.CenterAveraging -/

@[expose] public section

namespace R17
open MeasureTheory Metric Set Real Filter
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ} [Nonempty (Fin d)]

/-- A literal center in the admissible closed ball gives an available
average, using the rescaled center parameter. -/
theorem band_ge_center {g:X d→ℝ} (hg:Continuous g) {J:Set ℝ}
    (hJ:IsCompact J) (α:ℝ) (x c:X d) {r:ℝ} (hr:0< r) (hrJ:r∈J)
    (h:‖x-c‖≤ r*α) :
    unitAvg g c r≤ signedBand J α g x := by
  let b:=r⁻¹ • (x-c)
  have hb:‖b‖≤α:=by
    dsimp [b]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (inv_mul_le_iff₀ hr).mpr h
  have Hp : (r,b)∈bandParam J α := ⟨hrJ,by simpa [mem_closedBall,dist_zero_right] using hb⟩
  have he : x-r • b=c := by simp [b,smul_smul,hr.ne']
  have H:=band_ge_value g hg hJ α x Hp
  simpa [bandValue,he] using H

/-- Genuine center trajectory for the source's smoothing velocities. -/
def velocity (w b : X d) (ε:ℝ) (z:X d) : X d:=w+ε • (b-z)

/-- Pointwise difference of ACTUAL band values controls the moving-center
difference, then the literal derivative integral. This proves the
path geometry/FTC part of §3 for every admissible averaging velocity. -/
theorem band_move_one_velocity {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) {J:Set ℝ} (hJ:IsCompact J) {α r t ε:ℝ}
    (hr:0< r) (hrJ:r∈J) (ht:0≤ t) (he:0≤ε) (hle:t*ε≤ r)
    {x b w z:X d} (hb:‖b‖≤α) (hz:‖z‖≤α)
    (hm:signedBand J α g x=unitAvg g (x-r • b) r) :
    (intervalIntegral (fun l : ℝ=>unitAvgDerivative g
        ((x-r • b)+l • velocity w b ε z) r (velocity w b ε z)) 0 t volume) ≤
      signedBand J α g (x+t • w)-signedBand J α g x := by
  rw [←unitAvg_move_FTC hg hS]
  apply sub_le_sub _ (le_of_eq hm)
  apply band_ge_center hg.continuous hJ α _ _ hr hrJ
  have H:=translated_center_admissible hr he ht hle hb hz (w:=w)
  have hh : x+t • w-(x-r • b+t • velocity w b ε z)=
      r • b+t • w-t • (w+ε • (b-z)) := by unfold velocity; abel
  rw [hh]
  exact H

/-- Probability average over a true nonempty compact interior center ball.
This law is a genuine restricted normalized Lebesgue measure. -/
def centerLaw (d:ℕ) (ρ:ℝ):Measure (X d) :=
  (volume (closedBall (0:X d) ρ))⁻¹ • volume.restrict (closedBall 0 ρ)

theorem centerLaw_probability (d:ℕ) {ρ:ℝ} (hρ:0<ρ) :
    IsProbabilityMeasure (centerLaw d ρ) := by
  constructor
  unfold centerLaw
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  have hp : volume (closedBall (0:X d) ρ)≠0 :=
    ((measure_ball_pos (volume:Measure (X d)) 0 hρ).trans_le
      (measure_mono ball_subset_closedBall)).ne'
  exact ENNReal.inv_mul_cancel hp measure_closedBall_lt_top.ne

theorem centerLaw_ae_mem (d:ℕ) (ρ:ℝ) :
    ∀ᵐ z ∂centerLaw d ρ, z∈closedBall (0:X d) ρ := by
  unfold centerLaw
  have h : ∀ᵐ z ∂(volume : Measure (X d)).restrict (closedBall 0 ρ), z∈closedBall 0 ρ :=
    ae_restrict_mem measurableSet_closedBall
  exact Measure.ae_smul_measure h _

/-- Actual shifted average inequality integrated over a probability law
of admissible interior points. This is a theorem for the continuum
center band itself, no assumed maximal gradient inequality. -/
theorem band_move_probability {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) {J:Set ℝ} (hJ:IsCompact J) {α r t ε:ℝ}
    (hr:0< r) (hrJ:r∈J) (ht:0≤ t) (he:0≤ε) (hle:t*ε≤ r)
    {x b w:X d} (hb:‖b‖≤α)
    (hm:signedBand J α g x=unitAvg g (x-r • b) r)
    (ν:Measure (X d)) [IsProbabilityMeasure ν]
    (hz:∀ᵐ z ∂ν,‖z‖≤α) :
    (∫ z, intervalIntegral (fun l : ℝ=>unitAvgDerivative g
        ((x-r • b)+l • velocity w b ε z) r (velocity w b ε z)) 0 t volume ∂ν) ≤
      signedBand J α g (x+t • w)-signedBand J α g x := by
  have H : (fun z:X d=>intervalIntegral (fun l : ℝ=>unitAvgDerivative g
      ((x-r • b)+l • velocity w b ε z) r (velocity w b ε z)) 0 t volume) =
    fun z=>unitAvg g ((x-r • b)+t • velocity w b ε z) r-unitAvg g (x-r • b) r := by
    funext z
    exact (unitAvg_move_FTC hg hS (x-r • b) (velocity w b ε z) r t).symm
  rw [H]
  -- actual boundedness of g supplies integrability for any probability law
  obtain ⟨B,hB⟩:=hS.exists_bound_of_continuous hg.continuous
  have hB0 : 0≤ B := (norm_nonneg (g 0)).trans (hB 0)
  have hAvg : ∀ c:X d, |unitAvg g c r|≤ B := by
    intro c
    unfold unitAvg R136.ballAvg
    rw [abs_div,abs_of_nonneg ENNReal.toReal_nonneg]
    apply (div_le_iff₀ (unitVolume_real_pos d)).mpr
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hM : (∫ u in ball (0:X d) 1,‖g (c+r • u)‖ ∂volume)≤
        ∫ _u in ball (0:X d) 1,B ∂volume := by
      apply setIntegral_mono_on
      · have hgC : Continuous (fun u : X d => g (c+r • u)) := hg.continuous.comp (by fun_prop)
        exact (hgC.norm.continuousOn.integrableOn_compact
            (isCompact_closedBall (0:X d) 1)).mono_set ball_subset_closedBall
      · exact integrableOn_const measure_ball_lt_top.ne
      · exact measurableSet_ball
      · exact fun u _=>hB _
    simpa [setIntegral_const,smul_eq_mul,Measure.real_def,mul_comm] using hM
  have hC : Continuous (fun z:X d=>unitAvg g ((x-r • b)+t • velocity w b ε z) r-
      unitAvg g (x-r • b) r) := by
    apply Continuous.sub _ continuous_const
    exact (continuous_unitAvg g hg.continuous).comp
      (show Continuous (fun z:X d=>((x-r • b)+t • velocity w b ε z,r)) by unfold velocity;fun_prop)
  have hI : Integrable (fun z:X d=>unitAvg g ((x-r • b)+t • velocity w b ε z) r-
      unitAvg g (x-r • b) r) ν := by
    apply (integrable_const (2*B)).mono' hC.aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hAvg ((x-r • b)+t • velocity w b ε z),hAvg (x-r • b)])
  have hmon : ∀ᵐ z ∂ν,unitAvg g ((x-r • b)+t • velocity w b ε z) r-
        unitAvg g (x-r • b) r ≤ signedBand J α g (x+t • w)-signedBand J α g x := by
    filter_upwards [hz] with z hz'
    rw [unitAvg_move_FTC hg hS]
    exact band_move_one_velocity hg hS hJ hr hrJ ht he hle hb hz' hm
  simpa [integral_const, Measure.real_def,measure_univ,ENNReal.toReal_one] using integral_mono_ae hI (integrable_const _) hmon

end
end R17

end

/-! ## R17.KernelTranslation -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}

lemma integral_translate_abs_eq (f:X d→ℝ) (h:X d):
    (∫ x,|f (x+h)| ∂volume)=∫ x,|f x| ∂volume := by
  exact (measurePreserving_add_right (volume:Measure (X d)) h).integral_comp
    (measurableEmbedding_addRight _) (fun x=>|f x|)

/-- Actual L¹ translation modulus of a compactly supported Lipschitz density.
Both the small-translation and large-translation bounds hold globally. -/
theorem compact_lip_L1_translation {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f) :
    ∃ C:ℝ,0≤ C ∧ ∀ h:X d,
      (∫ x,|f (x+h)-f x| ∂volume)≤ C*min 1 ‖h‖ := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:X d)).mp hS.isBounded
  let W:=closedBall (0:X d) (R+1)
  let C₁:ℝ:=(volume W).toReal*(K:ℝ)
  let C₂:ℝ:=2*∫ x,|f x| ∂volume
  have h1 : 0≤ C₁:=mul_nonneg ENNReal.toReal_nonneg K.coe_nonneg
  have h2 :0≤ C₂:=mul_nonneg (by norm_num) (integral_nonneg fun _=>abs_nonneg _)
  refine ⟨max C₁ C₂,h1.trans (le_max_left _ _),?_⟩
  intro h
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hi:Integrable (fun x=>f (x+h)) volume :=
    ((measurePreserving_add_right (volume:Measure (X d)) h).integrable_comp_emb
      (measurableEmbedding_addRight _)).mpr hfi
  have hdiff:Integrable (fun x=>|f (x+h)-f x|) volume := (hi.sub hfi).abs
  by_cases hh:‖h‖≤1
  · rw [min_eq_right hh]
    have hs : ∀ x, |f (x+h)-f x|≤ W.indicator (fun _=>(K:ℝ)*‖h‖) x := by
      intro x
      by_cases hx:x∈W
      · rw [indicator_of_mem hx]
        exact by simpa [Real.dist_eq,dist_eq_norm] using hf.dist_le_mul (x+h) x
      · rw [indicator_of_notMem hx]
        have hn : R+1<‖x‖ := lt_of_not_ge (by intro H;apply hx;simpa [W] using H)
        have hxR : x∉closedBall (0:X d) R := by
          intro H
          have h' : ‖x‖≤ R:=by simpa using H
          linarith
        have hyR : x+h∉closedBall (0:X d) R := by
          intro H
          have h':‖x+h‖≤ R:=by simpa using H
          have ht:‖x‖≤‖x+h‖+‖h‖:=by simpa using norm_sub_le (x+h) h
          linarith
        have hx0 : f x=0 := by
          by_contra hfn
          exact hxR (hR (subset_tsupport f hfn))
        have hy0 : f (x+h)=0 := by
          by_contra hfn
          exact hyR (hR (subset_tsupport f hfn))
        simp [hx0,hy0]
    have hI : Integrable (W.indicator (fun _=>(K:ℝ)*‖h‖)) volume := by
      rw [integrable_indicator_iff (show MeasurableSet W from measurableSet_closedBall)]
      exact integrableOn_const measure_closedBall_lt_top.ne
    have hmono:=integral_mono hdiff hI hs
    rw [integral_indicator (show MeasurableSet W from measurableSet_closedBall),setIntegral_const,
      smul_eq_mul] at hmono
    have H:(∫ x,|f (x+h)-f x| ∂volume)≤ C₁*‖h‖:=by
      simpa [C₁,Measure.real_def,mul_assoc] using hmono
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [min_eq_left (le_of_not_ge hh),mul_one]
    have hmono := integral_mono hdiff (hi.abs.add hfi.abs) (fun x=>abs_sub _ _)
    change (∫ x,|f (x+h)-f x| ∂volume)≤(∫ x,|f (x+h)|+|f x| ∂volume) at hmono
    rw [integral_add hi.abs hfi.abs,integral_translate_abs_eq] at hmono
    exact (show (∫ x,|f (x+h)-f x| ∂volume)≤ C₂ by dsimp [C₂];linarith).trans (le_max_right _ _)

/-- Actual spatial kernel after averaging translations in a centre
velocity. κ can be discontinuous; compact Lipschitz density permits
the needed translated-kernel estimate without differentiating κ. -/
def centerKernel (f κ:X d→ℝ) (u:ℝ) (y:X d):ℝ :=
    ∫ z,f z*κ (y+u • z) ∂volume

theorem centerKernel_shift_identity (f κ:X d→ℝ) {u:ℝ} (hu:u≠0)
    (y h:X d):
    centerKernel f κ u (y+h)=∫ z,f (z-u⁻¹ • h)*κ (y+u • z) ∂volume := by
  let k:=u⁻¹ • h
  let H:X d→ℝ:=fun z=>f (z-k)*κ (y+u • z)
  have hc : (fun z=>f z*κ (y+h+u • z))=(fun z=>H (z+k)) := by
    funext z
    dsimp [H,k]
    rw [add_sub_cancel_right,smul_add,smul_smul,mul_inv_cancel₀ hu,one_smul]
    congr 1
    abel
  unfold centerKernel
  rw [hc]
  exact (measurePreserving_add_right (volume:Measure (X d)) k).integral_comp
    (measurableEmbedding_addRight _) H

theorem centerKernel_integrable {f κ:X d→ℝ} {B:ℝ} (hB:0≤ B)
    (hκ:Measurable κ) (hKb:∀z,‖κ z‖≤ B) (hf:Integrable f volume)
    (u:ℝ) (y:X d):
    Integrable (fun z=>f z*κ (y+u • z)) volume := by
  apply (hf.norm.mul_const B).mono'
  · exact (hf.aestronglyMeasurable.mul (hκ.comp (by fun_prop)).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hKb _) (norm_nonneg _)

theorem centerKernel_modulus {f κ:X d→ℝ} {K:ℝ≥0} {B:ℝ}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (hκ:Measurable κ) (hB:0≤ B) (hKb:∀ y,‖κ y‖≤ B) :
    ∃ C:ℝ,0≤ C ∧ ∀ {u:ℝ},u≠0 → ∀ y h:X d,
      |centerKernel f κ u (y+h)-centerKernel f κ u y|≤
        B*C*min 1 (‖h‖/|u|) := by
  obtain ⟨C,hC,hmod⟩ := compact_lip_L1_translation hf hS
  refine ⟨C,hC,?_⟩
  intro u hu y h
  rw [centerKernel_shift_identity f κ hu,centerKernel]
  let k:=u⁻¹ • h
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hi:Integrable (fun z=>f (z-k)) volume := by
    simpa only [sub_eq_add_neg,Function.comp_def] using
      ((measurePreserving_add_right (volume:Measure (X d)) (-k)).integrable_comp_emb
        (measurableEmbedding_addRight _)).mpr hfi
  have h1:=centerKernel_integrable hB hκ hKb hi u y
  have h2:=centerKernel_integrable hB hκ hKb hfi u y
  rw [←integral_sub h1 h2,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI : Integrable (fun z=>|f (z-k)-f z| *B) volume :=
    (hi.sub hfi).abs.mul_const B
  have hdiff:Integrable (fun z=>‖f (z-k)*κ (y+u • z)-f z*κ (y+u • z)‖) volume :=
    (h1.sub h2).norm
  have hm:=integral_mono hdiff hI (fun z=>by
    rw [←sub_mul,norm_mul,Real.norm_eq_abs (f (z-k)-f z)]
    exact mul_le_mul_of_nonneg_left (hKb _) (abs_nonneg _))
  rw [integral_mul_const] at hm
  have he : ‖-k‖=‖h‖/|u| := by
    dsimp [k]
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_inv,div_eq_inv_mul]
  have hh := hmod (-k)
  rw [he] at hh
  have H := mul_le_mul_of_nonneg_right hh hB
  have heq : (fun z=>|f (z+-k)-f z|)=(fun z=>|f (z-k)-f z|) := by funext z;simp only [sub_eq_add_neg]
  rw [heq] at H
  exact hm.trans (by linarith)

end
end R17

end

/-! ## R17.SweptKernel -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}

/-- Total-mass size bound, using actual Bochner integral and no regularity
of the averaging kernel except measurable boundedness. -/
theorem centerKernel_abs_le {f κ:X d→ℝ} {B:ℝ}
    (hf:Integrable f volume) (hκ:Measurable κ) (hB:0≤ B) (hKb:∀ y,‖κ y‖≤ B)
    (u:ℝ) (y:X d) :
    |centerKernel f κ u y|≤ B*(∫ z,‖f z‖ ∂volume) := by
  rw [←Real.norm_eq_abs,centerKernel]
  have hI:=centerKernel_integrable hB hκ hKb hf u y
  refine (norm_integral_le_integral_norm _).trans ?_
  have hm := integral_mono hI.norm (hf.norm.mul_const B) (fun z=>by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hKb _) (norm_nonneg _))
  rw [integral_mul_const,mul_comm] at hm
  exact hm

lemma centerKernel_measurable_param {f κ:X d→ℝ} (hf:Measurable f) (hκ:Measurable κ):
    Measurable (fun p:ℝ×X d=>centerKernel f κ p.1 p.2) := by
  have h : Measurable (fun q:(ℝ×X d)×X d=> f q.2*κ (q.1.2+q.1.1 • q.2)) := by
    exact (hf.comp measurable_snd).mul (hκ.comp (by fun_prop))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- The literal kernel integrated along admissible trajectories, with
signed centre velocity already absorbed in v. -/
def sweptKernel (f κ:X d→ℝ) (ε:ℝ) (v y:X d) (t:ℝ):ℝ :=
  ∫ l in Ioc 0 t,centerKernel f κ (ε*l) (y+l • v) ∂volume

lemma sweptKernel_integrable {f κ:X d→ℝ} {B:ℝ} (hf:Integrable f volume)
    (hfm:Measurable f) (hκ:Measurable κ) (hB:0≤ B) (hKb:∀y,‖κ y‖≤ B)
    (ε:ℝ) (v y:X d) (t:ℝ):
    IntegrableOn (fun l:ℝ=>centerKernel f κ (ε*l) (y+l • v)) (Ioc 0 t) volume := by
  apply (integrableOn_const (C:=B*(∫z,‖f z‖ ∂volume)) measure_Ioc_lt_top.ne).mono'
  · exact ((centerKernel_measurable_param hfm hκ).comp
      (show Measurable (fun l:ℝ=>(ε*l,y+l • v)) by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun l=>by
      rw [Real.norm_eq_abs];exact centerKernel_abs_le hf hκ hB hKb (ε*l) _

/-- Uniform one-half-Hölder modulus of the actual time-integrated
centre-smoothed kernel. The proof splits at λ=√‖h‖ (equivalent to the
source's min(1,‖h‖/λ) integral), and uses no fictitious derivative of κ. -/
theorem sweptKernel_half_holder {f κ:X d→ℝ} {K:ℝ≥0} {B ε:ℝ}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (hκ:Measurable κ) (hB:0≤ B) (hKb:∀y,‖κ y‖≤ B) (he:0<ε):
    ∃ C:ℝ,0≤ C ∧ ∀ v y h:X d,∀{t:ℝ},0≤ t → t≤1 →
      |sweptKernel f κ ε v (y+h) t-sweptKernel f κ ε v y t|≤
      B*C*(1+ε⁻¹)*Real.sqrt ‖h‖ := by
  obtain ⟨C,hC,hmod⟩:=centerKernel_modulus hf hS hκ hB hKb
  refine ⟨C,hC,?_⟩
  intro v y h t ht ht1
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hfm := hf.continuous.measurable
  let A:ℝ→ℝ := fun l=>centerKernel f κ (ε*l) (y+h+l • v)
  let A':ℝ→ℝ := fun l=>centerKernel f κ (ε*l) (y+l • v)
  have hI := sweptKernel_integrable hfi hfm hκ hB hKb ε v (y+h) t
  have hI' := sweptKernel_integrable hfi hfm hκ hB hKb ε v y t
  let ρ:=Real.sqrt ‖h‖
  have hρ:0≤ρ:=Real.sqrt_nonneg _
  have hρ2:ρ^2=‖h‖:=Real.sq_sqrt (norm_nonneg _)
  let F:ℝ→ℝ:=fun l=>(Ioc 0 ρ).indicator (fun _=>B*C) l+B*C*(ρ/ε)
  have hF : IntegrableOn F (Ioc 0 t) volume := by
    apply Integrable.add
    · apply Integrable.integrableOn
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · exact integrableOn_const measure_Ioc_lt_top.ne
  have hdom : ∀ l∈Ioc 0 t,‖A l-A' l‖≤ F l := by
    intro l hl
    have hlp:0< l:=hl.1
    have he' : 0<ε*l:=mul_pos he hlp
    have HH := hmod he'.ne' (y+l • v) h
    rw [show y+l • v+h=y+h+l • v by abel,abs_of_pos he'] at HH
    change |A l-A' l|≤_ at HH
    rw [Real.norm_eq_abs]
    refine HH.trans ?_
    by_cases hx:l≤ρ
    · dsimp [F]
      rw [indicator_of_mem (show l∈Ioc 0 ρ from ⟨hlp,hx⟩)]
      have H := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (‖h‖/(ε*l))) (mul_nonneg hB hC)
      linarith [mul_nonneg (mul_nonneg hB hC) (div_nonneg hρ he.le)]
    · dsimp [F]
      rw [indicator_of_notMem (show l∉Ioc 0 ρ from fun h=>hx h.2),zero_add]
      have H : ‖h‖/(ε*l)≤ρ/ε:=by
        apply (div_le_div_iff₀ he' he).mpr
        rw [←hρ2]
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hx) (mul_nonneg he.le hρ)]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans H) (mul_nonneg hB hC)
  have hm:=setIntegral_mono_on (hI.sub hI').norm hF measurableSet_Ioc hdom
  unfold sweptKernel
  rw [←integral_sub hI hI',←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (hm.trans ?_)
  have hcut : (∫ l in Ioc 0 t,(Ioc 0 ρ).indicator (fun _=>B*C) l ∂volume)≤ B*C*ρ := by
    have hJ: Integrable ((Ioc 0 ρ).indicator (fun _=>B*C)) volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact integrableOn_const measure_Ioc_lt_top.ne
    have hp:0≤ᵐ[(volume:Measure ℝ)] (Ioc 0 ρ).indicator (fun _=>B*C) :=
      Eventually.of_forall fun l=>indicator_nonneg (fun _ _=>mul_nonneg hB hC) l
    have H := setIntegral_le_integral (s:=Ioc 0 t) hJ hp
    have Htot:(∫ x,(Ioc 0 ρ).indicator (fun _=>B*C) x ∂volume)=B*C*ρ := by
      rw [integral_indicator measurableSet_Ioc,setIntegral_const,Measure.real_def,
        Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤ρ-0),sub_zero,smul_eq_mul]
      ring
    exact H.trans_eq Htot
  have hconst : (∫ _l in Ioc 0 t,B*C*(ρ/ε) ∂volume)≤ B*C*(ρ/ε) := by
    rw [setIntegral_const,Measure.real_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤ t-0),sub_zero,
      smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) ht1
  unfold F
  rw [integral_add]
  · have heq : B*C*(1+ε⁻¹)*ρ=B*C*ρ+B*C*(ρ/ε) := by ring
    rw [heq];linarith
  · apply Integrable.integrableOn
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const measure_Ioc_lt_top.ne
  · exact integrableOn_const measure_Ioc_lt_top.ne

end
end R17

end

/-! ## R17.KernelExplicit -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ}

/-- Explicit modulus constant controlled by the real support radius,
Lipschitz modulus and L¹ norm; this is essential for uniformity across
the actual maximizing centers and velocities. -/
def translationConstant (f:X d→ℝ) (K:ℝ≥0) (R:ℝ):ℝ :=
  max ((volume (closedBall (0:X d) (R+1))).toReal*(K:ℝ)) (2*∫ x,|f x| ∂volume)

theorem compact_lip_L1_translation_explicit {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (R:ℝ) (hR:tsupport f⊆closedBall 0 R) :
    ∀ h:X d,
      (∫ x,|f (x+h)-f x| ∂volume)≤ translationConstant f K R*min 1 ‖h‖ := by
  let W:=closedBall (0:X d) (R+1)
  let C₁:ℝ:=(volume W).toReal*(K:ℝ)
  let C₂:ℝ:=2*∫ x,|f x| ∂volume
  change ∀ h:X d, (∫ x,|f (x+h)-f x| ∂volume)≤ max C₁ C₂*min 1 ‖h‖
  intro h
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hi:Integrable (fun x=>f (x+h)) volume :=
    ((measurePreserving_add_right (volume:Measure (X d)) h).integrable_comp_emb
      (measurableEmbedding_addRight _)).mpr hfi
  have hdiff:Integrable (fun x=>|f (x+h)-f x|) volume := (hi.sub hfi).abs
  by_cases hh:‖h‖≤1
  · rw [min_eq_right hh]
    have hs : ∀ x, |f (x+h)-f x|≤ W.indicator (fun _=>(K:ℝ)*‖h‖) x := by
      intro x
      by_cases hx:x∈W
      · rw [indicator_of_mem hx]
        exact by simpa [Real.dist_eq,dist_eq_norm] using hf.dist_le_mul (x+h) x
      · rw [indicator_of_notMem hx]
        have hn : R+1<‖x‖ := lt_of_not_ge (by intro H;apply hx;simpa [W] using H)
        have hxR : x∉closedBall (0:X d) R := by
          intro H
          have h' : ‖x‖≤ R:=by simpa using H
          linarith
        have hyR : x+h∉closedBall (0:X d) R := by
          intro H
          have h':‖x+h‖≤ R:=by simpa using H
          have ht:‖x‖≤‖x+h‖+‖h‖:=by simpa using norm_sub_le (x+h) h
          linarith
        have hx0 : f x=0 := by
          by_contra hfn
          exact hxR (hR (subset_tsupport f hfn))
        have hy0 : f (x+h)=0 := by
          by_contra hfn
          exact hyR (hR (subset_tsupport f hfn))
        simp [hx0,hy0]
    have hI : Integrable (W.indicator (fun _=>(K:ℝ)*‖h‖)) volume := by
      rw [integrable_indicator_iff (show MeasurableSet W from measurableSet_closedBall)]
      exact integrableOn_const measure_closedBall_lt_top.ne
    have hmono:=integral_mono hdiff hI hs
    rw [integral_indicator (show MeasurableSet W from measurableSet_closedBall),setIntegral_const,
      smul_eq_mul] at hmono
    have H:(∫ x,|f (x+h)-f x| ∂volume)≤ C₁*‖h‖:=by
      simpa [C₁,Measure.real_def,mul_assoc] using hmono
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [min_eq_left (le_of_not_ge hh),mul_one]
    have hmono := integral_mono hdiff (hi.abs.add hfi.abs) (fun x=>abs_sub _ _)
    change (∫ x,|f (x+h)-f x| ∂volume)≤(∫ x,|f (x+h)|+|f x| ∂volume) at hmono
    rw [integral_add hi.abs hfi.abs,integral_translate_abs_eq] at hmono
    exact (show (∫ x,|f (x+h)-f x| ∂volume)≤ C₂ by dsimp [C₂];linarith).trans (le_max_right _ _)

theorem centerKernel_modulus_explicit {f κ:X d→ℝ} {K:ℝ≥0} {B:ℝ}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (hκ:Measurable κ) (hB:0≤ B) (hKb:∀ y,‖κ y‖≤ B) :
    ∀ (R:ℝ),tsupport f⊆closedBall 0 R → ∀ {u:ℝ},u≠0 → ∀ y h:X d,
      |centerKernel f κ u (y+h)-centerKernel f κ u y|≤
        B*translationConstant f K R*min 1 (‖h‖/|u|) := by
  intro R hR
  have hmod:=compact_lip_L1_translation_explicit hf hS R hR
  intro u hu y h
  rw [centerKernel_shift_identity f κ hu,centerKernel]
  let k:=u⁻¹ • h
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hi:Integrable (fun z=>f (z-k)) volume := by
    simpa only [sub_eq_add_neg,Function.comp_def] using
      ((measurePreserving_add_right (volume:Measure (X d)) (-k)).integrable_comp_emb
        (measurableEmbedding_addRight _)).mpr hfi
  have h1:=centerKernel_integrable hB hκ hKb hi u y
  have h2:=centerKernel_integrable hB hκ hKb hfi u y
  rw [←integral_sub h1 h2,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI : Integrable (fun z=>|f (z-k)-f z| *B) volume :=
    (hi.sub hfi).abs.mul_const B
  have hdiff:Integrable (fun z=>‖f (z-k)*κ (y+u • z)-f z*κ (y+u • z)‖) volume :=
    (h1.sub h2).norm
  have hm:=integral_mono hdiff hI (fun z=>by
    rw [←sub_mul,norm_mul,Real.norm_eq_abs (f (z-k)-f z)]
    exact mul_le_mul_of_nonneg_left (hKb _) (abs_nonneg _))
  rw [integral_mul_const] at hm
  have he : ‖-k‖=‖h‖/|u| := by
    dsimp [k]
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_inv,div_eq_inv_mul]
  have hh := hmod (-k)
  rw [he] at hh
  have H := mul_le_mul_of_nonneg_right hh hB
  have heq : (fun z=>|f (z+-k)-f z|)=(fun z=>|f (z-k)-f z|) := by funext z;simp only [sub_eq_add_neg]
  rw [heq] at H
  exact hm.trans (by linarith)


theorem sweptKernel_half_holder_explicit {f κ:X d→ℝ} {K:ℝ≥0} {B ε:ℝ}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (hκ:Measurable κ) (hB:0≤ B) (hKb:∀y,‖κ y‖≤ B) (he:0<ε):
    ∀ (R:ℝ),tsupport f⊆closedBall 0 R → ∀ v y h:X d,∀{t:ℝ},0≤ t → t≤1 →
      |sweptKernel f κ ε v (y+h) t-sweptKernel f κ ε v y t|≤
      B*translationConstant f K R*(1+ε⁻¹)*Real.sqrt ‖h‖ := by
  intro R hR
  let C:=translationConstant f K R
  have hC:0≤ C := by
    dsimp [C,translationConstant]
    exact (mul_nonneg ENNReal.toReal_nonneg K.coe_nonneg).trans (le_max_left _ _)
  have hmod : ∀ {u:ℝ},u≠0 → ∀ y h:X d,
      |centerKernel f κ u (y+h)-centerKernel f κ u y|≤ B*C*min 1 (‖h‖/|u|) :=
    centerKernel_modulus_explicit hf hS hκ hB hKb R hR
  intro v y h t ht ht1
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hfm := hf.continuous.measurable
  let A:ℝ→ℝ := fun l=>centerKernel f κ (ε*l) (y+h+l • v)
  let A':ℝ→ℝ := fun l=>centerKernel f κ (ε*l) (y+l • v)
  have hI := sweptKernel_integrable hfi hfm hκ hB hKb ε v (y+h) t
  have hI' := sweptKernel_integrable hfi hfm hκ hB hKb ε v y t
  let ρ:=Real.sqrt ‖h‖
  have hρ:0≤ρ:=Real.sqrt_nonneg _
  have hρ2:ρ^2=‖h‖:=Real.sq_sqrt (norm_nonneg _)
  let F:ℝ→ℝ:=fun l=>(Ioc 0 ρ).indicator (fun _=>B*C) l+B*C*(ρ/ε)
  have hF : IntegrableOn F (Ioc 0 t) volume := by
    apply Integrable.add
    · apply Integrable.integrableOn
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · exact integrableOn_const measure_Ioc_lt_top.ne
  have hdom : ∀ l∈Ioc 0 t,‖A l-A' l‖≤ F l := by
    intro l hl
    have hlp:0< l:=hl.1
    have he' : 0<ε*l:=mul_pos he hlp
    have HH := hmod he'.ne' (y+l • v) h
    rw [show y+l • v+h=y+h+l • v by abel,abs_of_pos he'] at HH
    change |A l-A' l|≤_ at HH
    rw [Real.norm_eq_abs]
    refine HH.trans ?_
    by_cases hx:l≤ρ
    · dsimp [F]
      rw [indicator_of_mem (show l∈Ioc 0 ρ from ⟨hlp,hx⟩)]
      have H := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (‖h‖/(ε*l))) (mul_nonneg hB hC)
      linarith [mul_nonneg (mul_nonneg hB hC) (div_nonneg hρ he.le)]
    · dsimp [F]
      rw [indicator_of_notMem (show l∉Ioc 0 ρ from fun h=>hx h.2),zero_add]
      have H : ‖h‖/(ε*l)≤ρ/ε:=by
        apply (div_le_div_iff₀ he' he).mpr
        rw [←hρ2]
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hx) (mul_nonneg he.le hρ)]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans H) (mul_nonneg hB hC)
  have hm:=setIntegral_mono_on (hI.sub hI').norm hF measurableSet_Ioc hdom
  unfold sweptKernel
  rw [←integral_sub hI hI',←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (hm.trans ?_)
  have hcut : (∫ l in Ioc 0 t,(Ioc 0 ρ).indicator (fun _=>B*C) l ∂volume)≤ B*C*ρ := by
    have hJ: Integrable ((Ioc 0 ρ).indicator (fun _=>B*C)) volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact integrableOn_const measure_Ioc_lt_top.ne
    have hp:0≤ᵐ[(volume:Measure ℝ)] (Ioc 0 ρ).indicator (fun _=>B*C) :=
      Eventually.of_forall fun l=>indicator_nonneg (fun _ _=>mul_nonneg hB hC) l
    have H := setIntegral_le_integral (s:=Ioc 0 t) hJ hp
    have Htot:(∫ x,(Ioc 0 ρ).indicator (fun _=>B*C) x ∂volume)=B*C*ρ := by
      rw [integral_indicator measurableSet_Ioc,setIntegral_const,Measure.real_def,
        Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤ρ-0),sub_zero,smul_eq_mul]
      ring
    exact H.trans_eq Htot
  have hconst : (∫ _l in Ioc 0 t,B*C*(ρ/ε) ∂volume)≤ B*C*(ρ/ε) := by
    rw [setIntegral_const,Measure.real_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤ t-0),sub_zero,
      smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) ht1
  unfold F
  rw [integral_add]
  · have heq : B*C*(1+ε⁻¹)*ρ=B*C*ρ+B*C*(ρ/ε) := by ring
    rw [heq];linarith
  · apply Integrable.integrableOn
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const measure_Ioc_lt_top.ne
  · exact integrableOn_const measure_Ioc_lt_top.ne

end
end R17

end

/-! ## R17.PotentialKernel -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual segment representation kernel of source §5.3. This definition
uses a fixed spatial bump, not the more convenient translation-invariant
approximation; its singularity on the diagonal is harmless. -/
def potentialIntegral (ψ:X d→ℝ) (x y:X d):ℝ :=
    ∫ t in Ioc (0:ℝ) 1, t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x)) ∂volume

def potentialKernel (ψ:X d→ℝ) (x y:X d):X d :=
    potentialIntegral ψ x y • (x-y)

lemma potentialIntegral_measurable {ψ:X d→ℝ} (hψ:Measurable ψ):
    Measurable (fun p:X d×X d=>potentialIntegral ψ p.1 p.2) := by
  have H:Measurable (fun p:(X d×X d)×ℝ=>p.2^(-(d:ℝ)-1)*
      ψ (p.1.1+p.2⁻¹ • (p.1.2-p.1.1))) :=
    (measurable_snd.pow_const _).mul (hψ.comp (measurable_fst.fst.add
      (measurable_snd.inv.smul (measurable_fst.snd.sub measurable_fst.fst))))
  exact (H.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 1))).measurable

lemma potentialKernel_measurable {ψ:X d→ℝ} (hψ:Measurable ψ):
    Measurable (fun p:X d×X d=>potentialKernel ψ p.1 p.2) :=
  (potentialIntegral_measurable hψ).smul (measurable_fst.sub measurable_snd)

/-- A genuinely integrable improper kernel integral controlled from a
strict cutoff. This avoids invoking an integrable representation
before the singularity has been dealt with. -/
lemma cutoff_integral_bound {F:ℝ→ℝ} (hF:Measurable F) {a q B:ℝ}
    (ha:0< a) (hq:q< -1) (hB:0≤ B)
    (hz:∀t∈Ioc (0:ℝ) 1,t≤ a→F t=0)
    (hb:∀t∈Ioc (0:ℝ) 1,a< t→|F t|≤ B*t^q) :
    IntegrableOn F (Ioc (0:ℝ) 1) volume ∧
    |∫ t in Ioc (0:ℝ) 1,F t ∂volume|≤ B*(-a^(q+1)/(q+1)) := by
  let G:ℝ→ℝ:=(Ioi a).indicator (fun t=>B*t^q)
  have hGi:Integrable G volume:=by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt hq ha).const_mul B
  have hGn:∀t,0≤ G t:=fun t=>indicator_nonneg (fun v hv=>mul_nonneg hB (Real.rpow_nonneg (ha.trans (show a< v from hv)).le _)) t
  have hdom : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),‖F t‖≤ G t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    by_cases h:a< t
    · rw [show G t=B*t^q from indicator_of_mem h _]
      exact hb t ht h
    · rw [hz t ht (le_of_not_gt h),abs_zero]
      exact hGn t
  have hFi:IntegrableOn F (Ioc (0:ℝ) 1) volume:=hGi.integrableOn.mono' hF.aestronglyMeasurable hdom
  refine ⟨hFi,?_⟩
  have H := (norm_integral_le_integral_norm F).trans (integral_mono_ae hFi.norm hGi.integrableOn hdom)
  rw [Real.norm_eq_abs] at H
  refine H.trans ?_
  calc
    (∫ t in Ioc (0:ℝ) 1,G t ∂volume)≤∫ t,G t ∂volume :=
      setIntegral_le_integral hGi (Eventually.of_forall hGn)
    _ = B*(-a^(q+1)/(q+1)) := by
      unfold G
      rw [integral_indicator measurableSet_Ioi,integral_const_mul,integral_Ioi_rpow_of_lt hq ha]

lemma potential_bump_zero {ψ:X d→ℝ} {R:ℝ}
    (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R) {x y:X d}
    (hx:‖x‖≤ R) {t a:ℝ} (ht:0< t) (hta:t≤ a)
    (hcut:2*R*a<‖x-y‖) : ψ (x+t⁻¹ • (y-x))=0 := by
  by_contra hne
  have hs:=hS (subset_tsupport ψ hne)
  have hnorm : ‖x+t⁻¹ • (y-x)‖≤ R := by simpa using hs
  have H := norm_sub_le (x+t⁻¹ • (y-x)) x
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),norm_sub_rev] at H
  have H' : t⁻¹*‖x-y‖≤2*R := by linarith
  rw [inv_mul_eq_div,div_le_iff₀ ht] at H'
  exact (not_lt_of_ge (H'.trans (mul_le_mul_of_nonneg_left hta (by positivity)))) hcut

/-- Scalar coefficient has the exact r^{-d} bound from the actual
fixed bump and nonzero-distance lower time cutoff. -/
lemma potentialIntegral_estimate {ψ:X d→ℝ} (hψ:Measurable ψ) {B R:ℝ}
    (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤ B) {x y:X d} (hx:‖x‖≤ R) (hxy:x≠y) :
    IntegrableOn (fun t:ℝ=>t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x))) (Ioc 0 1) volume ∧
    |potentialIntegral ψ x y|≤ B*((‖x-y‖/(4*R))^(-(d:ℝ)))/(d:ℝ) := by
  have hd:0<(d:ℝ) := by
    obtain ⟨i⟩:=‹Nonempty (Fin d)›
    exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  let a:=‖x-y‖/(4*R)
  have hr:0<‖x-y‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have ha:0< a:=div_pos hr (by positivity)
  have hcut:2*R*a<‖x-y‖:=by
    dsimp [a]
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith only [mul_pos hr hR])
  have hF : Measurable (fun t:ℝ=>t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x))) :=
    (measurable_id.pow_const _).mul (hψ.comp (measurable_const.add (measurable_id.inv.smul measurable_const)))
  have hB' : ∀ t∈Ioc (0:ℝ) 1,a< t→
      |t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x))|≤ B*t^(-(d:ℝ)-1) := by
    intro t ht _
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg ht.1.le _),mul_comm B]
    exact mul_le_mul_of_nonneg_left (hbound _) (Real.rpow_nonneg ht.1.le _)
  have H:=cutoff_integral_bound hF ha (show -(d:ℝ)-1< -1 by linarith) hB
    (fun t ht hta=>by rw [potential_bump_zero hR hS hx ht.1 hta hcut,mul_zero]) hB'
  refine ⟨H.1,?_⟩
  unfold potentialIntegral
  refine H.2.trans_eq ?_
  rw [show -(d:ℝ)-1+1= -(d:ℝ) by ring,neg_div_neg_eq]
  ring

end
end R17

end
