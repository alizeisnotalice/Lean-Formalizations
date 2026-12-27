module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Order.PiLex
public import Mathlib.Tactic
public import Directional.ActualSchwartzDensityReceiver
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Directional.TubeScaling
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Directional.AnnularCombineRegional
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Directional.ActualSectionCharacterization
public import Directional.BoxFourier
public import Directional.RatioShapes
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Directional.LinePointMajorants
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Directional.ActualTheoremA

/-! ## Directional.ActualPivotGeometry -/

@[expose] public section
namespace Directional
open InnerProductSpace
open Set Finset Submodule InnerProductSpace
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ} {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V]

def gramCoeff (f:Fin d→V)(i j:Fin d):ℝ:=
  ⟪gramSchmidt ℝ f i,f j⟫_ℝ/‖gramSchmidt ℝ f i‖^2

lemma gramSchmidt_prefix (f g:Fin d→V)(i:Fin d)(h:∀j ≤ i,f j=g j):
    gramSchmidt ℝ f i=gramSchmidt ℝ g i:=by
  revert h
  apply (wellFounded_lt (α:=Fin d)).induction i
  intro i ih h
  rw [gramSchmidt_def ℝ f i,gramSchmidt_def ℝ g i,h i le_rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj':j < i:=Finset.mem_Iio.mp hj
  rw [ih j hj' (fun k hk=>h k (hk.trans hj'.le))]

/-- A future Gram–Schmidt vector, residualized against an earlier
prefix: the inner product with the next original orthogonalized
vector is unchanged. -/
lemma gramSchmidt_swapped_inner (f g:Fin d→V)(i:Fin d)
    (h:∀j < i,f j=g j):
    ⟪gramSchmidt ℝ f i,gramSchmidt ℝ g i⟫_ℝ=⟪gramSchmidt ℝ f i,g i⟫_ℝ:=by
  rw [gramSchmidt_def ℝ g i]
  rw [inner_sub_right,inner_sum]
  have hz:∑ k∈Finset.Iio i,⟪gramSchmidt ℝ f i,(ℝ ∙ gramSchmidt ℝ g k).starProjection (g i)⟫_ℝ=0:=by
    apply Finset.sum_eq_zero
    intro k hk
    have hki:k < i:=Finset.mem_Iio.mp hk
    rw [←gramSchmidt_prefix f g k (fun j hj=>h j (hj.trans_lt hki)),starProjection_singleton,
      real_inner_smul_right,gramSchmidt_orthogonal ℝ f hki.ne',mul_zero]
  rw [hz,sub_zero]

/-- Lexicographically minimizing all pivot scores over the finitely many
permutations gives the pointwise pivot selection in the paper. -/
def pivotScore (f:Fin d→V)(u:V)(σ:Equiv.Perm (Fin d))(i:Fin d):ℝ:=
  |⟪f (σ i),u⟫_ℝ| / ‖gramSchmidt ℝ (f∘σ) i‖
def PivotGood (f:Fin d→V)(u:V)(σ:Equiv.Perm (Fin d)):Prop:=
  ∀i j,i < j→|gramCoeff (f∘σ) i j| * |⟪f (σ i),u⟫_ℝ|≤ |⟪f (σ j),u⟫_ℝ|

theorem actual_pivot_exists (f:Fin d→V)(hf:LinearIndependent ℝ f)(u:V):
    ∃ σ:Equiv.Perm (Fin d),PivotGood f u σ:=by
  classical
  let score:Equiv.Perm (Fin d)→Lex (Fin d→ℝ):=fun σ=>toLex (pivotScore f u σ)
  let U:Finset (Equiv.Perm (Fin d)):=Finset.univ
  obtain ⟨σ,hσ,hσmin⟩:=Finset.exists_mem_eq_inf' (show U.Nonempty from ⟨1,Finset.mem_univ _⟩) score
  have hmin:∀ τ,score σ ≤ score τ:=by
    intro τ
    rw [←hσmin]
    exact Finset.inf'_le score (show τ∈U from Finset.mem_univ _)
  refine ⟨σ,?_⟩
  intro i j hij
  let τ:Equiv.Perm (Fin d):=(Equiv.swap i j).trans σ
  have hprefix:∀k < i,(f∘σ) k=(f∘τ) k:=by
    intro k hk
    change f (σ k)=f (σ (Equiv.swap i j k))
    rw [Equiv.swap_apply_of_ne_of_ne hk.ne (hk.trans hij).ne]
  have hτi:τ i=σ j:=by simp [τ]
  have hScoreEq:∀k < i,pivotScore f u τ k=pivotScore f u σ k:=by
    intro k hk
    unfold pivotScore
    rw [←gramSchmidt_prefix (f∘σ) (f∘τ) k (fun l hl=>hprefix l (hl.trans_lt hk))]
    change |⟪(f∘τ) k,u⟫_ℝ| / ‖gramSchmidt ℝ (f∘σ) k‖=_
    rw [←hprefix k hk]
    rfl
  have hPi:pivotScore f u σ i ≤ pivotScore f u τ i:=by
    by_contra! H
    exact (not_lt_of_ge (hmin τ)) (show score τ < score σ from ⟨i,fun k hk=>hScoreEq k hk,H⟩)
  have hFσ:LinearIndependent ℝ (f∘σ):=hf.comp _ σ.injective
  have hFτ:LinearIndependent ℝ (f∘τ):=hf.comp _ τ.injective
  let n:=‖gramSchmidt ℝ (f∘σ) i‖
  let m:=‖gramSchmidt ℝ (f∘τ) i‖
  have hn:0 < n:=norm_pos_iff.mpr (gramSchmidt_ne_zero _ hFσ)
  have hm:0 < m:=norm_pos_iff.mpr (gramSchmidt_ne_zero _ hFτ)
  have hP:|⟪f (σ i),u⟫_ℝ| / n≤ |⟪f (σ j),u⟫_ℝ| / m:=by
    simpa [pivotScore,n,m,hτi] using hPi
  have hInner:⟪gramSchmidt ℝ (f∘σ) i,f (σ j)⟫_ℝ=
      ⟪gramSchmidt ℝ (f∘σ) i,gramSchmidt ℝ (f∘τ) i⟫_ℝ:=by
    have H:=gramSchmidt_swapped_inner (f∘σ) (f∘τ) i hprefix
    rw [show (f∘τ) i=f (σ j) from congrArg f hτi] at H
    exact H.symm
  have hCoeff:|gramCoeff (f∘σ) i j|≤ m/n:=by
    rw [gramCoeff,abs_div,abs_of_nonneg (sq_nonneg ‖gramSchmidt ℝ (f∘σ) i‖)]
    change |⟪gramSchmidt ℝ (f∘σ) i,f (σ j)⟫_ℝ| / n^2 ≤ m/n
    rw [hInner]
    change |⟪gramSchmidt ℝ (f∘σ) i,gramSchmidt ℝ (f∘τ) i⟫_ℝ| / n^2 ≤ m/n
    apply (div_le_div_iff₀ (sq_pos_of_pos hn) hn).mpr
    have H:=abs_real_inner_le_norm (gramSchmidt ℝ (f∘σ) i) (gramSchmidt ℝ (f∘τ) i)
    change _ ≤ n*m at H
    nlinarith [mul_le_mul_of_nonneg_right H hn.le]
  calc
    _ ≤ (m/n) * |⟪f (σ i),u⟫_ℝ|:=mul_le_mul_of_nonneg_right hCoeff (abs_nonneg _)
    _ ≤ _:=by
      have H:=(div_le_div_iff₀ hn hm).mp hP
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hn).mpr (by nlinarith)

/-- Quantitative upper comparison of unnormalized Gram–Schmidt
evaluations on a pivot region. -/
theorem pivot_upper (f:Fin d→V)(u:V)(σ:Equiv.Perm (Fin d))
    (h:PivotGood f u σ)(j:Fin d):
    |⟪gramSchmidt ℝ (f∘σ) j,u⟫_ℝ|≤(2:ℝ)^j.val * |⟪f (σ j),u⟫_ℝ|:=by
  apply (wellFounded_lt (α:=Fin d)).induction j
  intro j ih
  have hg:gramSchmidt ℝ (f∘σ) j=(f∘σ) j-∑ i∈Finset.Iio j,gramCoeff (f∘σ) i j•gramSchmidt ℝ (f∘σ) i:=by
    have H:=gramSchmidt_def'' ℝ (f∘σ) j
    change (f∘σ) j=gramSchmidt ℝ (f∘σ) j+∑ i∈Finset.Iio j,gramCoeff (f∘σ) i j•gramSchmidt ℝ (f∘σ) i at H
    exact eq_sub_of_add_eq H.symm
  rw [hg,inner_sub_left,sum_inner]
  calc
    _≤ |⟪(f∘σ) j,u⟫_ℝ|+|∑ i∈Finset.Iio j,⟪gramCoeff (f∘σ) i j•gramSchmidt ℝ (f∘σ) i,u⟫_ℝ|:=abs_sub _ _
    _≤ |⟪(f∘σ) j,u⟫_ℝ|+∑ i∈Finset.Iio j,|⟪gramCoeff (f∘σ) i j•gramSchmidt ℝ (f∘σ) i,u⟫_ℝ|:=
      add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
    _≤ |⟪f (σ j),u⟫_ℝ|+∑ i∈Finset.Iio j,(2:ℝ)^i.val * |⟪f (σ j),u⟫_ℝ|:=by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro i hi
      have hij:=Finset.mem_Iio.mp hi
      rw [real_inner_smul_left,abs_mul]
      calc
        _≤ |gramCoeff (f∘σ) i j| * ((2:ℝ)^i.val * |⟪f (σ i),u⟫_ℝ|):=
          mul_le_mul_of_nonneg_left (ih i hij) (abs_nonneg _)
        _=(2:ℝ)^i.val*(|gramCoeff (f∘σ) i j| * |⟪f (σ i),u⟫_ℝ|):=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_left (h i j hij) (by positivity)
    _=_:=by
      rw [←Finset.sum_mul]
      have he:∑ i∈Finset.Iio j,(2:ℝ)^i.val=∑ n∈Finset.range j.val,(2:ℝ)^n:=by
        refine Finset.sum_bij (fun i _=>i.val) ?_ ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.mpr (show i.val < j.val from (Finset.mem_Iio.mp hi : i < j))
        · intro a ha b hb hab
          exact Fin.ext hab
        · intro n hn
          have hlt:=Finset.mem_range.mp hn
          exact ⟨⟨n,hlt.trans j.isLt⟩,Finset.mem_Iio.mpr hlt,rfl⟩
        · intro i hi
          rfl
      rw [he,geom_sum_eq (by norm_num:(2:ℝ)≠1)]
      ring
end
end Directional

end

/-! ## Directional.ActualGramExpansion -/

@[expose] public section
namespace Directional
open InnerProductSpace
open Set Finset
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V]

/-- The exact lower-triangular expansion of each Gram–Schmidt residual
in the original basis, diagonal coefficient 1. -/
def gramExpansion (f:Fin d→V)(i j:Fin d):ℝ:=
  (if i=j then 1 else 0)-∑ k:Finset.Iio i,gramCoeff f k.val i*gramExpansion f k.val j
termination_by i
decreasing_by exact (Finset.mem_Iio.mp k.property : k.val < i)
lemma gramExpansion_eq (f:Fin d→V)(i j:Fin d):
    gramExpansion f i j=(if i=j then 1 else 0)-∑ k∈Finset.Iio i,gramCoeff f k i*gramExpansion f k j:=by
  rw [←Finset.sum_attach,Finset.attach_eq_univ,gramExpansion]

lemma gramExpansion_upper_zero (f:Fin d→V)(i j:Fin d)(hij:i < j):
    gramExpansion f i j=0:=by
  revert hij
  apply (wellFounded_lt (α:=Fin d)).induction i
  intro i ih hij
  rw [gramExpansion_eq,if_neg hij.ne]
  have H:∑k∈Finset.Iio i,gramCoeff f k i*gramExpansion f k j=0:=by
    apply Finset.sum_eq_zero
    intro k hk
    have hki:=Finset.mem_Iio.mp hk
    rw [ih k hki (hki.trans hij),mul_zero]
  rw [H,sub_zero]
lemma gramExpansion_diag (f:Fin d→V)(i:Fin d):gramExpansion f i i=1:=by
  rw [gramExpansion_eq,if_pos rfl]
  have h:∑ k∈Finset.Iio i,gramCoeff f k i*gramExpansion f k i=0:=by
    apply Finset.sum_eq_zero
    intro k hk
    rw [gramExpansion_upper_zero f k i (Finset.mem_Iio.mp hk),mul_zero]
  rw [h,sub_zero]

theorem gramExpansion_actual (f:Fin d→V)(i:Fin d):
    gramSchmidt ℝ f i=∑ j:Fin d,gramExpansion f i j•f j:=by
  classical
  apply (wellFounded_lt (α:=Fin d)).induction i
  intro i ih
  have H:gramSchmidt ℝ f i=f i-∑k∈Finset.Iio i,gramCoeff f k i•gramSchmidt ℝ f k:=by
    have HH:=gramSchmidt_def'' ℝ f i
    change f i=gramSchmidt ℝ f i+∑ k∈Finset.Iio i,gramCoeff f k i•gramSchmidt ℝ f k at HH
    exact eq_sub_of_add_eq HH.symm
  rw [H]
  have he:∑ k∈Finset.Iio i,gramCoeff f k i•gramSchmidt ℝ f k=
      ∑ j:Fin d,(∑ k∈Finset.Iio i,gramCoeff f k i*gramExpansion f k j)•f j:=by
    calc
      _=∑ k∈Finset.Iio i,gramCoeff f k i•(∑j:Fin d,gramExpansion f k j•f j):=by
        apply Finset.sum_congr rfl
        intro k hk;rw [ih k (Finset.mem_Iio.mp hk)]
      _=∑ k∈Finset.Iio i,∑ j:Fin d,(gramCoeff f k i*gramExpansion f k j)•f j:=by
        simp_rw [Finset.smul_sum,smul_smul]
      _=∑ j:Fin d,∑ k∈Finset.Iio i,(gramCoeff f k i*gramExpansion f k j)•f j:=Finset.sum_comm
      _=_:=by simp_rw [Finset.sum_smul]
  rw [he]
  have hsum:(∑ j:Fin d,(if i=j then (1:ℝ) else 0)•f j)=f i:=by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji;simp [Ne.symm hji]
    · simp
  rw [←hsum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←sub_smul,←gramExpansion_eq]
theorem gramExpansion_eval (f:Fin d→V)(i:Fin d)(u:V):
    ⟪gramSchmidt ℝ f i,u⟫_ℝ=∑ j:Fin d,gramExpansion f i j*⟪f j,u⟫_ℝ:=by
  rw [gramExpansion_actual,sum_inner]
  simp_rw [real_inner_smul_left]

/-- A cancellation of the residual below half its own original
coordinate forces two comparable nonzero summands in its exact
triangular expansion. -/
theorem gramCancellation_pair (hd:0 < d)(f:Fin d→V)(u:V)(j:Fin d)
    (hu:∀i,⟪f i,u⟫_ℝ≠0)
    (hBad:|⟪gramSchmidt ℝ f j,u⟫_ℝ| < |⟪f j,u⟫_ℝ| / 2):
    ∃ i l:Fin d,i≠l ∧ gramExpansion f j i≠0 ∧ gramExpansion f j l≠0 ∧
      |gramExpansion f j i| / (2*(d:ℝ) * |gramExpansion f j l|)≤
        |⟪f l,u⟫_ℝ/⟪f i,u⟫_ℝ| ∧
      |⟪f l,u⟫_ℝ/⟪f i,u⟫_ℝ|≤ |gramExpansion f j i| / |gramExpansion f j l|:=by
  classical
  let a:Fin d→ℝ:=gramExpansion f j
  let A:Fin d→ℝ:=fun i=>a i*⟪f i,u⟫_ℝ
  let M:ℝ:=2*(d:ℝ)
  have hM:0 < M:=by positivity
  let m:ℝ:=Finset.univ.sup' (show (Finset.univ:Finset (Fin d)).Nonempty from ⟨⟨0,hd⟩,Finset.mem_univ _⟩) (fun i=>|A i|)
  obtain ⟨i,_,hi⟩:=Finset.exists_mem_eq_sup' (show (Finset.univ:Finset (Fin d)).Nonempty from ⟨⟨0,hd⟩,Finset.mem_univ _⟩) (fun i=>|A i|)
  have hI:m=|A i|:=hi
  have hMax:∀ k,|A k|≤ m:=fun k=>Finset.le_sup' (fun i=>|A i|) (Finset.mem_univ k)
  have hAj:|A j|=|⟪f j,u⟫_ℝ|:=by dsimp [A,a];rw [gramExpansion_diag,one_mul]
  have hm:0 < m:=by
    have H:=hMax j
    rw [hAj] at H
    exact (abs_pos.mpr (hu j)).trans_le H
  have hi0:a i≠0:=by intro h;rw [hI,show A i=0 by simp [A,h],abs_zero] at hm;exact lt_irrefl _ hm
  by_cases hex:∃ l:Fin d,l≠i∧m/M≤ |A l|
  · obtain ⟨l,hli,hl⟩:=hex
    have hl0:a l≠0:=by
      intro he;rw [show A l=0 by simp [A,he],abs_zero] at hl
      exact (not_le_of_gt (div_pos hm hM)) hl
    refine ⟨i,l,hli.symm,hi0,hl0,?_ ,?_⟩
    · rw [abs_div,div_le_div_iff₀ (by positivity) (abs_pos.mpr (hu i))]
      have H:=hl
      rw [div_le_iff₀ hM,hI] at H
      change _≤ |A l| * M at H
      simp only [A,abs_mul] at H
      dsimp [M] at H
      nlinarith
    · rw [abs_div,div_le_div_iff₀ (abs_pos.mpr (hu i)) (abs_pos.mpr hl0)]
      have H:=hMax l
      rw [hI] at H
      simpa [A,abs_mul,mul_comm] using H
  · push_neg at hex
    let R:=∑ l∈Finset.univ.erase i,A l
    have hR:|R|≤ m/2:=by
      calc
        _≤∑ l∈Finset.univ.erase i,|A l|:=Finset.abs_sum_le_sum_abs _ _
        _≤∑ l∈Finset.univ.erase i,m/M:=Finset.sum_le_sum (fun l hl=>(hex l (Finset.mem_erase.mp hl).1).le)
        _=((d-1:ℕ):ℝ)*(m/M):=by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
        _ ≤ m/2:=by
          have hD:((d-1:ℕ):ℝ) ≤ d:=by exact_mod_cast Nat.sub_le d 1
          have H:=mul_le_mul_of_nonneg_right hD (div_nonneg hm.le hM.le)
          exact H.trans_eq (by dsimp [M];field_simp [show (d:ℝ)≠0 by positivity] <;> ring)
    have hSum:⟪gramSchmidt ℝ f j,u⟫_ℝ=A i+R:=by
      rw [gramExpansion_eval]
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have H:=abs_sub (A i+R) R
    rw [add_sub_cancel_right,←hI,←hSum] at H
    have H0:=hMax j
    rw [hAj] at H0
    linarith
end
end Directional

end

/-! ## Directional.ActualOrthogonalComplexity -/

@[expose] public section
namespace Directional
open InnerProductSpace
open Set Finset
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

def vectorForm {d:ℕ}(v:EVec d):Form (EVec d):=(innerSL ℝ v).toLinearMap
@[simp] lemma vectorForm_apply {d:ℕ}(v u:EVec d):vectorForm v u=⟪v,u⟫_ℝ:=rfl

/-- Literal orthogonal complexity. Unlike ordinary complexity, it has
no arbitrary linear-image constructor that could trivialize the
orthogonal requirement. A slice acts in an actual containing
Euclidean subspace, with one orthonormal basis for all coordinate pairs. -/
inductive OrthComplexity:(d:ℕ)→ℕ→Set (EVec d)→Prop
  | axis {d b:ℕ}(S:Set (EVec d))(v:EVec d)(h:∀u∈S,∃a:ℝ,u=a•v):OrthComplexity d b S
  | widen {d b:ℕ}{S:Set (EVec d)}(h:OrthComplexity d b S):OrthComplexity d (b+1) S
  | union {d b:ℕ}{S T:Set (EVec d)}(hS:OrthComplexity d b S)(hT:OrthComplexity d b T):OrthComplexity d (b+1) (S∪T)
  | slice {d m b:ℕ}(hm:2 ≤ m)(f:Fin m→EVec d)(hf:Orthonormal ℝ f)(S:Set (EVec d))
      (hspan:S⊆Submodule.span ℝ (Set.range f))
      (hz:∀i,OrthComplexity d b (coordinateZero (fun j=>vectorForm (f j)) i S))
      (hs:∀i j:Fin m,i < j→∀l:ℤ,OrthComplexity d b (ratioSlice (vectorForm (f i)) (vectorForm (f j)) l S)):
      OrthComplexity d (b+1) S

lemma orth_empty (d b:ℕ):OrthComplexity d b ∅:=OrthComplexity.axis _ 0 (fun _ h=>False.elim (Set.notMem_empty _ h))
lemma orth_widen {d b c:ℕ}{S:Set (EVec d)}(h:OrthComplexity d b S)(hbc:b ≤ c):OrthComplexity d c S:=by
  induction c,hbc using Nat.le_induction with
  |base=>exact h
  |succ c hc ih=>exact OrthComplexity.widen ih
theorem orth_hereditary {d b:ℕ}{S:Set (EVec d)}(h:OrthComplexity d b S){T:Set (EVec d)}(hT:T⊆S):OrthComplexity d b T:=by
  induction h generalizing T with
  |axis S v h=>exact OrthComplexity.axis T v (fun u hu=>h u (hT hu))
  |widen h ih=>exact OrthComplexity.widen (ih hT)
  |@union b S1 S2 h1 h2 ih1 ih2=>
    have he:T=(T∩S1)∪(T∩S2):=by
      ext x;constructor
      · intro hx;exact (hT hx).elim (fun hx'=>Or.inl ⟨hx,hx'⟩) (fun hx'=>Or.inr ⟨hx,hx'⟩)
      · rintro (hx|hx) <;> exact hx.1
    rw [he]
    exact OrthComplexity.union (ih1 inter_subset_right) (ih2 inter_subset_right)
  |@slice m b hm f hf S hspan hz hs ihz ihs=>
    exact OrthComplexity.slice hm f hf T (hT.trans hspan)
      (fun i=>ihz i (fun _ h=>⟨hT h.1,h.2⟩))
      (fun i j hij l=>ihs i j hij l (fun _ h=>⟨hT h.1,h.2⟩))
lemma orth_finset_union {d b:ℕ}{I:Type*}(K:Finset I)(F:I→Set (EVec d))
    (hF:∀i∈K,OrthComplexity d b (F i)):
    OrthComplexity d (b+K.card) (⋃ i∈K,F i):=by
  classical
  induction K using Finset.induction_on with
  |empty=>simpa using orth_empty d b
  |insert a K ha ih=>
    have he:(⋃i∈insert a K,F i)=F a∪⋃i∈K,F i:=by ext x;simp [Finset.mem_insert,or_and_right,exists_or]
    rw [he,Finset.card_insert_of_notMem ha]
    exact OrthComplexity.union (orth_widen (hF a (Finset.mem_insert_self ..)) (Nat.le_add_right b K.card))
      (ih (fun i hi=>hF i (Finset.mem_insert_of_mem hi)))
lemma orth_fintype_cover {d b:ℕ}{I:Type*}[Fintype I](F:I→Set (EVec d))(hF:∀ i,OrthComplexity d b (F i))
    {S:Set (EVec d)}(hSub:S⊆⋃ i,F i):OrthComplexity d (b+Fintype.card I) S:=by
  have H:=orth_finset_union (Finset.univ:Finset I) F (fun i _=>hF i)
  simp only [Finset.card_univ,Finset.mem_univ,iUnion_true] at H
  exact orth_hereditary H hSub
lemma orth_ratioInterval {d:ℕ}(H G:Form (EVec d))(S:Set (EVec d)){b N:ℕ}{r M:ℝ}
    (hr:0 < r)(hM:M ≤ (2:ℝ)^N)(hOld:∀ l,OrthComplexity d b (ratioSlice H G l S)):
    OrthComplexity d (b+(N+2)) (ratioInterval H G r M S):=by
  obtain ⟨a,ha⟩:=dyadic_band_indices hr N hM
  have HH:=orth_fintype_cover (fun i=>ratioSlice H G (a i) S) (fun i=>hOld _) (S:=ratioInterval H G r M S) (by
    intro u hu
    obtain ⟨i,hi⟩:=ha _ hu.2.2.1 hu.2.2.2
    exact mem_iUnion.mpr ⟨i,hu.1,hu.2.1,hi.1,hi.2⟩)
  simpa using HH
lemma orth_ratioSlice_reverse {d:ℕ}(H G:Form (EVec d))(S:Set (EVec d)){b:ℕ}
    (hOld:∀l,OrthComplexity d b (ratioSlice H G l S))(l:ℤ):
    OrthComplexity d (b+3) (ratioSlice G H l S):=by
  have hR:0 < (2:ℝ)^l:=by positivity
  have hSub:ratioSlice G H l S⊆ratioInterval G H ((2:ℝ)^l) 2 S:=fun u hu=>
    ⟨hu.1,hu.2.1,hu.2.2.1.le,by
      rw [mul_comm,←zpow_add_one₀ (by norm_num:(2:ℝ)≠0)]
      exact hu.2.2.2⟩
  have H':ratioSlice G H l S⊆ratioInterval H G (1/(2*(2:ℝ)^l)) 2 S:=
    hSub.trans (ratioInterval_reverse G H S hR (by norm_num))
  have hC:=orth_ratioInterval H G S (show 0 < 1/(2*(2:ℝ)^l) by positivity) (N:=1) (M:=2) (by norm_num) hOld
  exact orth_hereditary hC H'
end
end Directional

end

/-! ## Directional.ActualOrthogonalStep -/

@[expose] public section
namespace Directional
open InnerProductSpace
open Set Finset
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
variable {d m:ℕ}

lemma eval_ratio_comparison {C x y a b:ℝ}
    (hC:0 < C)(hx:0 < x)(hy:0 < y)(ha:0 < a)(hb:0 < b)
    (ha0:x/2 ≤ a)(ha1:a ≤ C*x)(hb0:y/2 ≤ b)(hb1:b ≤ C*y):
    (y/x)/(2*C) ≤ b/a∧b/a ≤ (2*C)*(y/x):=by
  constructor
  · calc
      _=(y/2)/(C*x):=by field_simp [hx.ne',hC.ne'] <;> ring <;> simp
      _ ≤ b/(C*x):=div_le_div_of_nonneg_right hb0 (by positivity)
      _ ≤ b/a:=div_le_div_of_nonneg_left hb.le ha ha1
  · calc
      _ ≤ (C*y)/a:=div_le_div_of_nonneg_right hb1 ha.le
      _ ≤ (C*y)/(x/2):=div_le_div_of_nonneg_left (by positivity) (by positivity) ha0
      _=_:=by field_simp [hx.ne',hC.ne'] <;> ring

def pivotRemainder (f:Fin m→EVec d)(σ:Equiv.Perm (Fin m))(S:Set (EVec d)):Set (EVec d):=
  {u∈S|PivotGood f u σ ∧ ∀i,⟪f (σ i),u⟫_ℝ≠0}

def pivotRetained (f:Fin m→EVec d)(σ:Equiv.Perm (Fin m))(S:Set (EVec d)):Set (EVec d):=
  {u∈pivotRemainder f σ S|∀i,|⟪f (σ i),u⟫_ℝ| / 2≤|⟪gramSchmidt ℝ (f∘σ) i,u⟫_ℝ|}

lemma gramNormed_ratio (f:Fin m→EVec d)(hf:LinearIndependent ℝ f)(u:EVec d)(i j:Fin m)
    (hU:⟪gramSchmidt ℝ f i,u⟫_ℝ≠0):
    |⟪gramSchmidtNormed ℝ f j,u⟫_ℝ/⟪gramSchmidtNormed ℝ f i,u⟫_ℝ|=
      (‖gramSchmidt ℝ f i‖/‖gramSchmidt ℝ f j‖)*
        (|⟪gramSchmidt ℝ f j,u⟫_ℝ| / |⟪gramSchmidt ℝ f i,u⟫_ℝ|):=by
  simp only [gramSchmidtNormed,real_inner_smul_left,abs_div,abs_mul,abs_inv,abs_of_nonneg (norm_nonneg _)]
  field_simp [norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hf),
    norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j hf),abs_ne_zero.mpr hU] <;> simp [RCLike.ofReal_real_eq_id,abs_of_nonneg (norm_nonneg _)] <;> ring

/-- One pivot region is decomposed by exceptional old bands and one
genuine orthonormal basis, using only uniform complexity overhead. -/
theorem orth_pivot_region (f:Fin m→EVec d)(hf:LinearIndependent ℝ f)(hm:2 ≤ m)
    (S:Set (EVec d))(hspan:S⊆Submodule.span ℝ (Set.range f))(σ:Equiv.Perm (Fin m))(b:ℕ)
    (hOld:∀i j,i≠j→∀l:ℤ,OrthComplexity d b (ratioSlice (vectorForm (f i)) (vectorForm (f j)) l S)):
    OrthComplexity d (b+(2*m+6)+m*m*m+1) (pivotRemainder f σ S):=by
  classical
  let F:=f∘σ
  let e:=gramSchmidtNormed ℝ F
  have hF:LinearIndependent ℝ F:=hf.comp _ σ.injective
  have he:Orthonormal ℝ e:=gramSchmidtNormed_orthonormal hF
  have hSpanE:Submodule.span ℝ (Set.range e)=Submodule.span ℝ (Set.range f):=by
    rw [show e=gramSchmidtNormed ℝ F from rfl,span_gramSchmidtNormed_range,span_gramSchmidt]
    congr 1
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨σ i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨σ.symm i,by simp [F]⟩
  let G:=pivotRetained f σ S
  have hGS:G⊆S:=fun u hu=>hu.1.1
  have hGN:∀u∈G,∀i,⟪gramSchmidt ℝ F i,u⟫_ℝ≠0:=by
    intro u hu i h0
    have H:=hu.2 i
    change |⟪F i,u⟫_ℝ| / 2≤|⟪gramSchmidt ℝ F i,u⟫_ℝ| at H
    rw [h0,abs_zero] at H
    exact (not_le_of_gt (div_pos (abs_pos.mpr (hu.1.2.2 i)) (by norm_num))) H
  have hEN:∀u∈G,∀i,⟪e i,u⟫_ℝ≠0:=by
    intro u hu i
    rw [show e i=‖gramSchmidt ℝ F i‖⁻¹•gramSchmidt ℝ F i from rfl,real_inner_smul_left]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hF))) (hGN u hu i)
  let C:ℝ:=(2:ℝ)^m
  have hC:0 < C:=by positivity
  let N:=2*m+3
  have hSlice:∀i j:Fin m,i < j→∀l:ℤ,
      OrthComplexity d (b+(2*m+5)) (ratioSlice (vectorForm (e i)) (vectorForm (e j)) l G):=by
    intro i j hij l
    let a:=‖gramSchmidt ℝ F i‖
    let c:=‖gramSchmidt ℝ F j‖
    have ha:0 < a:=norm_pos_iff.mpr (gramSchmidt_ne_zero _ hF)
    have hc:0 < c:=norm_pos_iff.mpr (gramSchmidt_ne_zero _ hF)
    let r:ℝ:=(2:ℝ)^l*c/(2*C*a)
    have hr:0 < r:=by positivity
    let M:ℝ:=(2:ℝ)^N
    have hCover:ratioSlice (vectorForm (e i)) (vectorForm (e j)) l G⊆
        ratioInterval (vectorForm (F i)) (vectorForm (F j)) r M S:=by
      intro u hu
      have huG:u∈G:=hu.1
      let x:=|⟪F i,u⟫_ℝ|
      let y:=|⟪F j,u⟫_ℝ|
      let X:=|⟪gramSchmidt ℝ F i,u⟫_ℝ|
      let Y:=|⟪gramSchmidt ℝ F j,u⟫_ℝ|
      have hx:0 < x:=abs_pos.mpr (huG.1.2.2 i)
      have hy:0 < y:=abs_pos.mpr (huG.1.2.2 j)
      have hX:0 < X:=abs_pos.mpr (hGN u huG i)
      have hY:0 < Y:=abs_pos.mpr (hGN u huG j)
      have h0:x/2 ≤ X:=huG.2 i
      have h1:y/2 ≤ Y:=huG.2 j
      have h2:X ≤ C*x:=(pivot_upper f u σ huG.1.2.1 i).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) i.isLt.le) hx.le)
      have h3:Y ≤ C*y:=(pivot_upper f u σ huG.1.2.1 j).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) j.isLt.le) hy.le)
      have hR:=eval_ratio_comparison hC hx hy hX hY h0 h2 h1 h3
      have hEr:|⟪e j,u⟫_ℝ/⟪e i,u⟫_ℝ|=(a/c)*(Y/X):=
        gramNormed_ratio F hF u i j (hGN u huG i)
      have hLo:(2:ℝ)^l < (a/c)*(Y/X):=by
        rw [←hEr];exact hu.2.2.1
      have hHi:(a/c)*(Y/X) ≤ (2:ℝ)^(l+1):=by
        rw [←hEr];exact hu.2.2.2
      have hLower:r ≤ y/x:=by
        have H:=mul_le_mul_of_nonneg_left hR.2 (div_nonneg ha.le hc.le)
        have H0:=hLo.le.trans H
        have H1:(2:ℝ)^l*c ≤ a*((2*C)*(y/x)):=by
          apply (le_div_iff₀ hc).mp
          convert H0 using 1 <;> ring
        exact (div_le_iff₀ (by positivity:0 < 2*C*a)).mpr (by nlinarith)
      have hUpper:y/x ≤ M*r:=by
        have H:=mul_le_mul_of_nonneg_left hR.1 (div_nonneg ha.le hc.le)
        have H0:=H.trans hHi
        have H1:y/x ≤ 2*C*c/a*(2:ℝ)^(l+1):=by
          rw [show (a/c)*((y/x)/(2*C))=(y/x)/(2*C*c/a) by field_simp <;> ring] at H0
          exact (div_le_iff₀ (by positivity:0 < 2*C*c/a)).mp H0 |>.trans_eq (by ring)
        have heq:M*r=2*C*c/a*(2:ℝ)^(l+1):=by
          have hM0:M=8*C^2:=by
            dsimp [M,N,C]
            rw [pow_add,Nat.mul_comm 2 m,pow_mul]
            norm_num
            ring
          rw [hM0,zpow_add_one₀ (by norm_num)]
          dsimp [r]
          field_simp [ha.ne',hC.ne'] <;> ring
        rwa [heq]
      refine ⟨hGS huG,huG.1.2.2 i,?_⟩
      simp only [vectorForm_apply,abs_div]
      exact ⟨hLower,hUpper⟩
    have hC':OrthComplexity d (b+(N+2)) (ratioInterval (vectorForm (F i)) (vectorForm (F j)) r M S):=
      orth_ratioInterval _ _ S hr le_rfl (fun l=>hOld (σ i) (σ j) (fun H=>hij.ne (σ.injective H)) l)
    exact orth_hereditary hC' hCover
  have hGood:OrthComplexity d (b+(2*m+6)) G:=by
    apply OrthComplexity.slice hm e he G (fun u hu=>hSpanE.symm ▸ hspan (hGS hu))
    · intro i
      have he0:coordinateZero (fun i=>vectorForm (e i)) i G=∅:=by
        ext x;constructor
        · intro hx;exact False.elim (hEN x hx.1 i hx.2)
        · intro hx;exact False.elim hx
      rw [he0];exact orth_empty d _
    · exact hSlice
  -- Exceptional pieces in a fixed permutation part: all come from
  -- pairs of comparable old summands, each in a ratio interval of
  -- bounded multiplicative width.
  let O:Fin m×Fin m×Fin m→Set (EVec d):=fun q=>
    if q.2.1≠q.2.2 ∧ gramExpansion F q.1 q.2.1≠0 ∧ gramExpansion F q.1 q.2.2≠0 then
      ratioInterval (vectorForm (F q.2.1)) (vectorForm (F q.2.2))
        (|gramExpansion F q.1 q.2.1| / (2*(m:ℝ)*|gramExpansion F q.1 q.2.2|)) (2*m) S
    else ∅
  have hM:(2*(m:ℝ)) ≤ (2:ℝ)^(2*m):=by
    have H:=Nat.two_mul_sq_add_one_le_two_pow_two_mul m
    have H':2*m ≤ 2*m^2+1:=by nlinarith
    exact_mod_cast H'.trans H
  have hO:∀ q,OrthComplexity d (b+(2*m+2)) (O q):=by
    intro q
    unfold O;split_ifs with hq
    · exact orth_ratioInterval _ _ S (div_pos (abs_pos.mpr hq.2.1)
        (mul_pos (by positivity) (abs_pos.mpr hq.2.2))) hM
        (fun l=>hOld (σ q.2.1) (σ q.2.2) (fun H=>hq.1 (σ.injective H)) l)
    · exact orth_empty d _
  have hCov:pivotRemainder f σ S⊆G∪⋃ q,O q:=by
    intro u hu
    by_cases hG:u∈G
    · exact Or.inl hG
    · have hb:∃j:Fin m,|⟪gramSchmidt ℝ F j,u⟫_ℝ| < |⟪F j,u⟫_ℝ| / 2:=by
        by_contra! hh
        exact hG ⟨hu,hh⟩
      obtain ⟨j,hj⟩:=hb
      obtain ⟨p,q,hpq,hp0,hq0,hLo,hHi⟩:=gramCancellation_pair (by omega:0 < m) F u j hu.2.2 hj
      apply Or.inr
      refine mem_iUnion.mpr ⟨(j,p,q),?_⟩
      let a:=gramExpansion F j p
      let c:=gramExpansion F j q
      have hr:2*(m:ℝ)*(|a| / (2*(m:ℝ)*|c|))=|a| / |c|:=by field_simp [abs_ne_zero.mpr hq0,show (m:ℝ)≠0 by positivity] <;> ring
      change u∈(if p≠q∧a≠0∧c≠0 then ratioInterval (vectorForm (F p)) (vectorForm (F q))
        (|a| / (2*(m:ℝ)*|c|)) (2*m) S else ∅)
      rw [if_pos ⟨hpq,hp0,hq0⟩]
      exact ⟨hu.1,hu.2.2 p,hLo,by rwa [hr]⟩
  have hU:=orth_fintype_cover O hO (S:=⋃ q,O q) Subset.rfl
  have hU':OrthComplexity d (b+(2*m+2)+m*m*m) (⋃ q,O q):=by
    simpa [Fintype.card_prod,mul_assoc] using hU
  exact orth_hereditary (OrthComplexity.union
    (orth_widen hGood (by omega : b+(2*m+6) ≤ b+(2*m+6)+m*m*m))
    (orth_widen hU' (by omega : b+(2*m+2)+m*m*m ≤ b+(2*m+6)+m*m*m))) hCov
end
end Directional

end

/-! ## Directional.ActualOrthogonalFinish -/

@[expose] public section
namespace Directional
open InnerProductSpace
open Set Finset
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
variable {d m:ℕ}

def orthStepCost (m:ℕ):ℕ:=3+(2*m+6)+m*m*m+1+m.factorial+m+1
lemma orthStepCost_mono :Monotone orthStepCost:=by
  intro i j hij
  unfold orthStepCost
  gcongr
lemma orthStepCost_pos (m:ℕ):0 < orthStepCost m:=by unfold orthStepCost;omega

theorem actual_orthogonal_step (f:Fin m→EVec d)(hf:LinearIndependent ℝ f)(hm:2 ≤ m)
    (S:Set (EVec d))(hspan:S⊆Submodule.span ℝ (Set.range f))(b:ℕ)
    (hzero:∀ i,OrthComplexity d b (coordinateZero (fun j=>vectorForm (f j)) i S))
    (hslice:∀i j:Fin m,i < j→∀l:ℤ,OrthComplexity d b (ratioSlice (vectorForm (f i)) (vectorForm (f j)) l S)):
    OrthComplexity d (b+orthStepCost m) S:=by
  classical
  have hOld:∀i j,i≠j→∀l:ℤ,OrthComplexity d (b+3) (ratioSlice (vectorForm (f i)) (vectorForm (f j)) l S):=by
    intro i j hij l
    rcases lt_or_gt_of_ne hij with h|h
    · exact orth_widen (hslice i j h l) (by omega)
    · exact orth_ratioSlice_reverse _ _ S (hslice j i h) l
  let Z:=⋃ i:Fin m,coordinateZero (fun j=>vectorForm (f j)) i S
  have hZ:OrthComplexity d (b+m) Z:=by
    have H:=orth_fintype_cover (fun i=>coordinateZero (fun j=>vectorForm (f j)) i S) hzero (S:=Z) Subset.rfl
    simpa using H
  let P:Equiv.Perm (Fin m)→Set (EVec d):=fun σ=>pivotRemainder f σ S
  have hP:∀σ,OrthComplexity d ((b+3)+(2*m+6)+m*m*m+1) (P σ):=
    fun σ=>orth_pivot_region f hf hm S hspan σ (b+3) hOld
  have hPU:=orth_fintype_cover P hP (S:=⋃ σ,P σ) Subset.rfl
  have hPU':OrthComplexity d ((b+3)+(2*m+6)+m*m*m+1+m.factorial) (⋃σ,P σ):=by
    simpa [Fintype.card_perm] using hPU
  have hCov:S⊆Z∪⋃σ,P σ:=by
    intro u hu
    by_cases h0:∃i,⟪f i,u⟫_ℝ=0
    · obtain ⟨i,hi⟩:=h0
      exact Or.inl (mem_iUnion.mpr ⟨i,hu,hi⟩)
    · obtain ⟨σ,hσ⟩:=actual_pivot_exists f hf u
      exact Or.inr (mem_iUnion.mpr ⟨σ,hu,hσ,fun i hi=>h0 ⟨σ i,hi⟩⟩)
  let B:ℕ:=b+orthStepCost m-1
  have hB:B+1=b+orthStepCost m:=by dsimp [B];have H:=orthStepCost_pos m;omega
  rw [←hB]
  exact orth_hereditary (OrthComplexity.union
    (orth_widen hZ (by dsimp [B,orthStepCost];omega))
    (orth_widen hPU' (by dsimp [B,orthStepCost];omega))) hCov

/-- The actual Riesz vectors of an arbitrary coordinate chart on an
injectively embedded Euclidean subspace. Their Gram basis is taken
inside that containing subspace, not in a new nonorthogonal metric. -/
theorem actual_chart_vectors {d m:ℕ}(A:EVec m→ₗ[ℝ] EVec d)(hA:Function.Injective A)
    (U:EVec m≃ₗ[ℝ]EVec m):
    ∃ f:Fin m→EVec d,LinearIndependent ℝ f ∧
      Submodule.span ℝ (Set.range f)=LinearMap.range A ∧
      ∀i u,⟪f i,A u⟫_ℝ=coordForm i (U u):=by
  classical
  let W:=LinearMap.range A
  let T:EVec m≃ₗ[ℝ]W:=LinearEquiv.ofInjective A hA
  let g:Fin m→(W→ₗ[ℝ]ℝ):=fun i=>((coordForm i).comp U.toLinearMap).comp T.symm.toLinearMap
  let v:Fin m→W:=fun i=>(InnerProductSpace.toDual ℝ W).symm (g i).toContinuousLinearMap
  let f:Fin m→EVec d:=fun i=>(v i:EVec d)
  have hEval:∀ i w:_,⟪v i,w⟫_ℝ=g i w:=fun i w=>InnerProductSpace.toDual_symm_apply
  have hEvalA:∀ i u,⟪f i,A u⟫_ℝ=coordForm i (U u):=by
    intro i u
    change ⟪(v i:EVec d),(T u:EVec d)⟫_ℝ=_
    rw [←Submodule.coe_inner,hEval]
    change coordForm i (U (T.symm (T u)))=_
    rw [LinearEquiv.symm_apply_apply]
  have hv:LinearIndependent ℝ v:=by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha j
    let z:W:=T (U.symm (EuclideanSpace.single j 1))
    have hz:∀i,⟪v i,z⟫_ℝ=if i=j then 1 else 0:=by
      intro i
      rw [hEval]
      change coordForm i (U (T.symm (T (U.symm (EuclideanSpace.single j 1)))))=_
      rw [LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]
      simp [coordForm]
    have H:=congrArg (fun w:W=>⟪w,z⟫_ℝ) ha
    change ⟪∑i,a i•v i,z⟫_ℝ=⟪(0:W),z⟫_ℝ at H
    rw [sum_inner,inner_zero_left] at H
    have hTerm : ∀ i : Fin m, ⟪a i • v i,z⟫_ℝ = if i=j then a i else 0 := by
      intro i
      calc
        _ = a i * ⟪v i,z⟫_ℝ := real_inner_smul_left (v i) z (a i)
        _ = _ := by rw [hz]; split_ifs <;> simp
    simpa only [hTerm,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using H
  have hRank:Module.finrank ℝ W=m:=by
    rw [←LinearEquiv.finrank_eq T,finrank_euclideanSpace_fin]
  have hSpanV:Submodule.span ℝ (Set.range v)=⊤:=hv.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin,hRank])
  have hSpanF:Submodule.span ℝ (Set.range f)=W:=by
    have H:=congrArg (Submodule.map W.subtype) hSpanV
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype] at H
    change Submodule.span ℝ ((fun a:W=>(a:EVec d)) '' Set.range v)=W at H
    rw [←Set.range_comp] at H
    exact H
  exact ⟨f,hv.map' W.subtype (LinearMap.ker_eq_bot.mpr Subtype.coe_injective),hSpanF,hEvalA⟩

/-- Uniform orthogonal complexity for the literal ordinary complexity
proof tree, including true nonorthogonal coordinate maps into subspaces. -/
theorem actual_complexity_orthogonal_embedded {m b:ℕ}{S:Set (EVec m)}(h:Complexity m b S):
    ∀ (d:ℕ)(A:EVec m→ₗ[ℝ]EVec d),Function.Injective A→
      OrthComplexity d (b*orthStepCost d) (A '' S):=by
  induction h with
  |@axis m b S v hv=>
    intro d A hA
    exact OrthComplexity.axis _ (A v) (by rintro _ ⟨u,hu,rfl⟩;obtain ⟨a,rfl⟩:=hv u hu;exact ⟨a,map_smul A a v⟩)
  |@widen m b S h ih=>
    intro d A hA
    exact orth_widen (ih d A hA) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  |@union m b S T hs ht ihs iht=>
    intro d A hA
    rw [image_union]
    apply orth_widen (OrthComplexity.union (ihs d A hA) (iht d A hA))
    rw [Nat.succ_mul]
    have H:=orthStepCost_pos d
    omega
  |@linearImage m k b B hB S hS ih=>
    intro d A hA
    rw [image_image]
    exact ih d (A.comp B) (hA.comp hB)
  |@slice m b hm U S hz hs ihz ihs=>
    intro d A hA
    obtain ⟨f,hf,hSpan,hEval⟩:=actual_chart_vectors A hA U
    have hSpanA:A '' S⊆Submodule.span ℝ (Set.range f):=by
      rw [hSpan]
      rintro _ ⟨u,hu,rfl⟩;exact ⟨u,rfl⟩
    have hZero:∀i,OrthComplexity d (b*orthStepCost d) (coordinateZero (fun j=>vectorForm (f j)) i (A '' S)):=by
      intro i
      have he:A '' coordinateZero (fun j=>(coordForm j).comp U.toLinearMap) i S=
          coordinateZero (fun j=>vectorForm (f j)) i (A '' S):=by
        ext x;constructor
        · rintro ⟨u,hu,rfl⟩
          exact ⟨⟨u,hu.1,rfl⟩,by rw [vectorForm_apply,hEval];exact hu.2⟩
        · rintro ⟨⟨u,hu,rfl⟩,h0⟩
          exact ⟨u,⟨hu,by rw [vectorForm_apply,hEval] at h0;exact h0⟩,rfl⟩
      rw [←he]
      exact ihz i d A hA
    have hSlice:∀i j:Fin m,i < j→∀l:ℤ,OrthComplexity d (b*orthStepCost d)
        (ratioSlice (vectorForm (f i)) (vectorForm (f j)) l (A '' S)):=by
      intro i j hij l
      have he:A '' ratioSlice ((coordForm i).comp U.toLinearMap) ((coordForm j).comp U.toLinearMap) l S=
          ratioSlice (vectorForm (f i)) (vectorForm (f j)) l (A '' S):=by
        ext x;constructor
        · rintro ⟨u,hu,rfl⟩
          refine ⟨⟨u,hu.1,rfl⟩,?_⟩
          simp only [vectorForm_apply,hEval,LinearMap.comp_apply] at *
          exact hu.2
        · rintro ⟨⟨u,hu,rfl⟩,h0⟩
          refine ⟨u,⟨hu,?_⟩,rfl⟩
          simp only [vectorForm_apply,hEval,LinearMap.comp_apply] at *
          exact h0
      rw [←he]
      exact ihs i j hij l d A hA
    have hM:m ≤ d:=by simpa only [finrank_euclideanSpace_fin] using LinearMap.finrank_le_finrank_of_injective hA
    apply orth_widen (actual_orthogonal_step f hf hm (A '' S) hSpanA _ hZero hSlice)
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (orthStepCost_mono hM) _
theorem actual_complexity_orthogonal {d b:ℕ}{S:Set (EVec d)}(h:Complexity d b S):
    OrthComplexity d (b*orthStepCost d) S:=by
  simpa using actual_complexity_orthogonal_embedded h d LinearMap.id Function.injective_id
end
end Directional

end

/-! ## Directional.ActualCompactSegmentReceiver -/

@[expose] public section
namespace Directional
open InnerProductSpace
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
variable {X V:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][FiniteDimensional ℝ X]
  [MeasurableSpace X][BorelSpace X]
  [NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V]
  [MeasurableSpace V][BorelSpace V]

lemma compact_thickening_volume (μ:Measure X)[μ.IsAddHaarMeasure]
    {K:Set X}(hK:IsCompact K)(hKp:0 < μ.real K){γ:ℝ}(hγ:0 < γ):
    ∃ ρ > 0, μ.real (thickening ρ K) ≤ (1+γ)*μ.real K:=by
  have hKf:(μ K)≠⊤:=hK.measure_lt_top.ne
  have hTarget:μ K < ENNReal.ofReal ((1+γ)*μ.real K):=by
    rw [←ENNReal.ofReal_toReal hKf]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    change μ.real K < (1+γ)*μ.real K
    nlinarith [mul_pos hγ hKp]
  have hEv:∀ᶠ ρ:ℝ in 𝓝 0,μ (cthickening ρ K) < ENNReal.ofReal ((1+γ)*μ.real K):=
    (tendsto_measure_cthickening_of_isCompact hK).eventually (eventually_lt_nhds hTarget)
  obtain ⟨r,hr,hEv⟩:=Metric.eventually_nhds_iff.mp hEv
  have hρ:0 < r/2:=half_pos hr
  have hR:dist (r/2) 0 < r:=by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hρ];linarith
  have hM:=hEv hR
  have hMf:μ (cthickening (r/2) K)≠⊤:=(hM.trans_le le_top).ne
  have hT:μ (thickening (r/2) K) ≤ μ (cthickening (r/2) K):=measure_mono (thickening_subset_cthickening _ _)
  refine ⟨r/2,hρ,?_⟩
  have H:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hT.trans hM.le)
  rw [ENNReal.toReal_ofReal (show 0 ≤ (1+γ)*μ.real K by positivity)] at H
  exact H

/-- Compact-set version of the true circular-cylinder receiver, useful
for a closed full segment union and a closed last-half union. Actual
open thickening approximates the original volume; translation of
centers transfers the full segment relation exactly. -/
theorem actual_compact_segment_transport {I:Type*}[Fintype I]
    (μ:Measure X)(ν:Measure V)[μ.IsAddHaarMeasure][ν.IsAddHaarMeasure]
    (J:X≃ₗ[ℝ]V)(v:I→X)(hv:∀i,v i≠0)
    {H G:Set X}(hH:IsCompact H)(hG:IsCompact G)(hHp:0 < μ.real H)(hGp:0 < μ.real G)
    {A δ γ:ℝ}(hA:1 ≤ A)(hδ:0 < δ)(hγ:0 < γ)(hγ1:γ < 1)
    (hSeg:∀ z∈G,∃i c,centeredSegment c (v i)⊆H ∧
      ∃t:ℝ,|t|<A/2 ∧ z=c+t•v i):
    ∃ b:ℝ,0 < b∧∃ S:Finset (ActualTube V),S.Nonempty∧
      (∀P∈S,P.admissible δ∧∃i,P.displacement=b•J (v i))∧
      0 < ν.real (tubeUnion S 1) ∧
      (1-γ)*(μ.real G/μ.real H) ≤ ν.real (tubeUnion S A)/ν.real (tubeUnion S 1):=by
  obtain ⟨ρ,hρ,hρvol⟩:=compact_thickening_volume μ hH hHp (show 0 < γ/2 by positivity)
  let E:=thickening ρ H
  let F:=thickening ρ G
  have hEo:IsOpen E:=isOpen_thickening
  have hFo:IsOpen F:=isOpen_thickening
  have hEb:Bornology.IsBounded E:=hH.isBounded.thickening
  have hFb:Bornology.IsBounded F:=hG.isBounded.thickening
  have hEv:μ.real H ≤ μ.real E:=measureReal_mono (self_subset_thickening hρ H) (hEb.measure_lt_top.ne)
  have hFv:μ.real G ≤ μ.real F:=measureReal_mono (self_subset_thickening hρ G) (hFb.measure_lt_top.ne)
  have hEp:=hHp.trans_le hEv
  have hFp:=hGp.trans_le hFv
  have hSeg':∀ y∈F,∃i c,centeredSegment c (v i)⊆E ∧∃ t:ℝ,|t|<A/2∧y=c+t•v i:=by
    intro y hy
    obtain ⟨z,hz,hDist⟩:=mem_thickening_iff.mp hy
    obtain ⟨i,c,hc,t,ht,heq⟩:=hSeg z hz
    let w:=y-z
    refine ⟨i,c+w,?_ ,t,ht,?_⟩
    · intro x hx
      obtain ⟨s,hs,rfl⟩:=hx
      have hOld:c+s•v i∈H:=hc ⟨s,hs,rfl⟩
      exact mem_thickening_iff.mpr ⟨c+s•v i,hOld,by
        rw [dist_eq_norm,show c+w+s•v i-(c+s•v i)=w by abel]
        simpa only [dist_eq_norm,w] using hDist⟩
    · dsimp [w]
      rw [heq]
      abel
  obtain ⟨b,hb,S,hne,hAdm,hPos,hGain⟩:=actual_thickening_transport μ ν J v hv hEo hFo hEb hFb hEp hFp hA hδ
    (show 0 < γ/2 by positivity) (by linarith:γ/2 < 1) hSeg'
  refine ⟨b,hb,S,hne,hAdm,hPos,?_⟩
  have hRatio:μ.real G/((1+γ/2)*μ.real H) ≤ μ.real F/μ.real E:=by
    calc
      _ ≤ μ.real F/((1+γ/2)*μ.real H):=div_le_div_of_nonneg_right hFv (by positivity)
      _ ≤ _:=div_le_div_of_nonneg_left hFp.le hEp hρvol
  refine le_trans ?_ hGain
  calc
    _ ≤ (1-γ/2)*(μ.real G/((1+γ/2)*μ.real H)):=by
      have hh:(1-γ) ≤ (1-γ/2)/(1+γ/2):=by
        apply (le_div_iff₀ (by positivity:0 < 1+γ/2)).mpr
        nlinarith
      calc
        _ ≤ ((1-γ/2)/(1+γ/2))*(μ.real G/μ.real H):=mul_le_mul_of_nonneg_right hh (div_nonneg hGp.le hHp.le)
        _=_:=by field_simp [show 1+γ/2≠0 by positivity,hHp.ne'] <;> ring
    _ ≤ _:=mul_le_mul_of_nonneg_left hRatio (by linarith)
end
end Directional

end

/-! ## Directional.ActualPlanarLift -/

@[expose] public section
namespace Directional
open InnerProductSpace
open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000
abbrev LiftPlane:=EVec 2
abbrev LiftChart (k:ℕ):=LiftPlane×(Fin k→ℝ)

def planarStrip (p b v:LiftPlane)(a:ℝ):Set LiftPlane:=
  (fun q:ℝ×ℝ=>p+q.1•b+q.2•v) '' (Icc 0 1 ×ˢ Icc a 1)
def planarStripUnion {I:Type*}(p b v:I→LiftPlane)(a:ℝ):Set LiftPlane:=⋃i,planarStrip (p i) (b i) (v i) a
def kernelBox (k:ℕ)(R:ℝ):Set (Fin k→ℝ):=Icc (fun _=> -R) (fun _=>R)
def liftedStrip {k:ℕ}(p b v:LiftPlane)(w:Fin k→ℝ)(R a:ℝ):Set (LiftChart k):=
  (fun q:(ℝ×ℝ)×(Fin k→ℝ)=>(p+q.1.1•b+q.1.2•v,q.2+q.1.2•w)) ''
    ((Icc 0 1 ×ˢ Icc a 1)×ˢ kernelBox k R)
def liftedStripUnion {I:Type*}{k:ℕ}(p b v:I→LiftPlane)(w:I→Fin k→ℝ)(R a:ℝ):Set (LiftChart k):=
  ⋃ i,liftedStrip (p i) (b i) (v i) (w i) R a

lemma kernelBox_compact (k:ℕ)(R:ℝ):IsCompact (kernelBox k R):=isCompact_Icc
lemma kernelBox_volume {k:ℕ}{R:ℝ}(hR:0 ≤ R):volume.real (kernelBox k R)=(2*R)^k:=by
  rw [measureReal_def,kernelBox,Real.volume_Icc_pi,ENNReal.toReal_prod]
  simp [show R- -R=2*R by ring,ENNReal.toReal_ofReal (show 0 ≤ 2*R by positivity),ENNReal.toReal_ofReal hR]
lemma planarStrip_compact (p b v:LiftPlane)(a:ℝ):IsCompact (planarStrip p b v a):=
  ((isCompact_Icc.prod isCompact_Icc).image (by fun_prop :Continuous (fun q:ℝ×ℝ=>p+q.1•b+q.2•v)))
lemma planarStripUnion_compact {I:Type*}[Finite I](p b v:I→LiftPlane)(a:ℝ):
    IsCompact (planarStripUnion p b v a):=isCompact_iUnion (fun i=>planarStrip_compact _ _ _ _)
lemma liftedStrip_compact {k:ℕ}(p b v:LiftPlane)(w:Fin k→ℝ)(R a:ℝ):
    IsCompact (liftedStrip p b v w R a):=
  (((isCompact_Icc.prod isCompact_Icc).prod (kernelBox_compact k R)).image (by fun_prop))
lemma liftedStripUnion_compact {I:Type*}[Finite I]{k:ℕ}(p b v:I→LiftPlane)(w:I→Fin k→ℝ)(R a:ℝ):
    IsCompact (liftedStripUnion p b v w R a):=isCompact_iUnion (fun i=>liftedStrip_compact _ _ _ _ _ _)

def planarTwoMap (b v:LiftPlane):(ℝ×ℝ)→ₗ[ℝ]LiftPlane where
  toFun q:=q.1•b+q.2•v
  map_add' x y:=by simp [add_smul];abel
  map_smul' r x:=by simp [smul_add,smul_smul]

lemma planarTwoMap_injective (b v:LiftPlane)(h:LinearIndependent ℝ ![b,v]):
    Function.Injective (planarTwoMap b v):=by
  intro x y hxy
  have H:(x.1-y.1)•b+(x.2-y.2)•v=0:=by
    change x.1•b+x.2•v=y.1•b+y.2•v at hxy
    rw [sub_smul,sub_smul]
    rw [show x.1•b-y.1•b+(x.2•v-y.2•v)=(x.1•b+x.2•v)-(y.1•b+y.2•v) by abel,hxy,sub_self]
  obtain ⟨h1,h2⟩:=((LinearIndependent.pair_iff).mp h) _ _ H
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

lemma planarStrip_positive (p b v:LiftPlane)(h:LinearIndependent ℝ ![b,v]){a:ℝ}(ha:a < 1):
    0 < volume.real (planarStrip p b v a):=by
  let B:=planarTwoMap b v
  let U:(ℝ×ℝ)≃ₗ[ℝ]LiftPlane:=B.linearEquivOfInjective (planarTwoMap_injective b v h)
    (by simp [Module.finrank_prod,finrank_euclideanSpace_fin])
  let Q:Set (ℝ×ℝ):=Ioo 0 1 ×ˢ Ioo a 1
  have hQo:IsOpen Q:=isOpen_Ioo.prod isOpen_Ioo
  have hQn:Q.Nonempty:=(nonempty_Ioo.mpr zero_lt_one).prod (nonempty_Ioo.mpr ha)
  let F:Set LiftPlane:=(fun x:LiftPlane=>p+x) '' (U '' Q)
  have hFo:IsOpen F:=(isOpenMap_add_left p) _ (linear_image_open U hQo)
  have hFn:F.Nonempty:=((hQn.image (U : (ℝ×ℝ)→LiftPlane)).image _)
  have hSub:F⊆planarStrip p b v a:=by
    rintro y ⟨_,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨q,⟨⟨hq.1.1.le,hq.1.2.le⟩,⟨hq.2.1.le,hq.2.2.le⟩⟩,by
      change p+q.1•b+q.2•v=p+(q.1•b+q.2•v)
      abel⟩
  have hFin:volume (planarStrip p b v a)≠⊤:=(planarStrip_compact p b v a).measure_lt_top.ne
  exact ENNReal.toReal_pos (ne_of_gt ((hFo.measure_pos volume hFn).trans_le (measure_mono hSub))) hFin
lemma planarStripUnion_positive {I:Type*}[Fintype I][Nonempty I](p b v:I→LiftPlane)
    (h:∀i,LinearIndependent ℝ ![b i,v i]){a:ℝ}(ha:a < 1):
    0 < volume.real (planarStripUnion p b v a):=by
  let i:I:=Classical.choice inferInstance
  exact (planarStrip_positive (p i) (b i) (v i) (h i) ha).trans_le
    (measureReal_mono (subset_iUnion (fun i=>planarStrip (p i) (b i) (v i) a) i)
      (planarStripUnion_compact p b v a).measure_lt_top.ne)

lemma liftedStrip_lower {I:Type*}{k:ℕ}(p b v:I→LiftPlane)(w:I→Fin k→ℝ)
    {R C a:ℝ}(hC:0 ≤ C)(hA:0 ≤ a)(hW:∀i j,|w i j|≤ C):
    planarStripUnion p b v a×ˢ kernelBox k (R-C)⊆liftedStripUnion p b v w R a:=by
  rintro ⟨x,z⟩ ⟨hx,hz⟩
  obtain ⟨i,hi⟩:=mem_iUnion.mp hx
  obtain ⟨q,hq,rfl⟩:=hi
  let z0:=z-q.2•w i
  have hz0:z0∈kernelBox k R:=by
    constructor <;> intro j
    · have H:=hz.1 j
      change -(R-C) ≤ z j at H
      have ht:0 ≤ q.2:=hA.trans hq.2.1
      have hT:|q.2*w i j|≤ C:=by
        rw [abs_mul,abs_of_nonneg ht]
        calc _ ≤ 1 * |w i j|:=mul_le_mul_of_nonneg_right hq.2.2 (abs_nonneg _)
             _ ≤ _:=by simpa using hW i j
      change -R ≤ z j-q.2*w i j
      linarith [(abs_le.mp hT).1,(abs_le.mp hT).2]
    · have H:=hz.2 j
      change z j ≤ R-C at H
      have ht:0 ≤ q.2:=hA.trans hq.2.1
      have hT:|q.2*w i j|≤ C:=by
        rw [abs_mul,abs_of_nonneg ht]
        calc _ ≤ 1 * |w i j|:=mul_le_mul_of_nonneg_right hq.2.2 (abs_nonneg _)
             _ ≤ _:=by simpa using hW i j
      change z j-q.2*w i j ≤ R
      linarith [(abs_le.mp hT).1,(abs_le.mp hT).2]
  exact mem_iUnion.mpr ⟨i,⟨(q,z0),⟨hq,hz0⟩,by dsimp [z0];simp⟩⟩

lemma liftedStrip_upper {I:Type*}{k:ℕ}(p b v:I→LiftPlane)(w:I→Fin k→ℝ)
    {R C a:ℝ}(hA:0 ≤ a)(hW:∀i j,|w i j|≤ C):
    liftedStripUnion p b v w R a⊆planarStripUnion p b v a×ˢ kernelBox k (R+C):=by
  intro x hx
  obtain ⟨i,hi⟩:=mem_iUnion.mp hx
  obtain ⟨⟨q,z⟩,⟨hq,hz⟩,rfl⟩:=hi
  refine ⟨mem_iUnion.mpr ⟨i,⟨q,hq,rfl⟩⟩,?_⟩
  constructor <;> intro j
  · have H:=hz.1 j
    change -R ≤ z j at H
    have hT:|q.2*w i j|≤ C:=by
      rw [abs_mul,abs_of_nonneg (hA.trans hq.2.1)]
      calc _ ≤ 1 * |w i j|:=mul_le_mul_of_nonneg_right hq.2.2 (abs_nonneg _)
           _ ≤ _:=by simpa using hW i j
    change -(R+C) ≤ z j+q.2*w i j
    linarith [(abs_le.mp hT).1]
  · have H:=hz.2 j
    change z j ≤ R at H
    have hT:|q.2*w i j|≤ C:=by
      rw [abs_mul,abs_of_nonneg (hA.trans hq.2.1)]
      calc _ ≤ 1 * |w i j|:=mul_le_mul_of_nonneg_right hq.2.2 (abs_nonneg _)
           _ ≤ _:=by simpa using hW i j
    change z j+q.2*w i j ≤ R+C
    linarith [(abs_le.mp hT).2]

lemma actual_lift_segment_relation {I:Type*}{k:ℕ}(p b v:I→LiftPlane)(w:I→Fin k→ℝ)(R:ℝ)
    (x:LiftChart k)(hx:x∈liftedStripUnion p b v w R 0):
    ∃i c,centeredSegment c ((1/2:ℝ)•(v i,w i))⊆liftedStripUnion p b v w R (1/2)∧
      ∃t:ℝ,|t|<4/2 ∧ x=c+t•((1/2:ℝ)•(v i,w i)):=by
  obtain ⟨i,hi⟩:=mem_iUnion.mp hx
  obtain ⟨⟨q,z⟩,⟨hq,hz⟩,rfl⟩:=hi
  let c:LiftChart k:=(p i+q.1•b i+(3/4:ℝ)•v i,z+(3/4:ℝ)•w i)
  refine ⟨i,c,?_ ,2*(q.2-3/4),?_ ,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    have hT:(3/4:ℝ)+s/2∈Icc (1/2:ℝ) 1:=⟨by linarith [hs.1],by linarith [hs.2]⟩
    refine mem_iUnion.mpr ⟨i,⟨((q.1,3/4+s/2),z),⟨⟨hq.1,hT⟩,hz⟩,?_⟩⟩
    apply Prod.ext <;> dsimp [c] <;> simp only [Prod.smul_mk,smul_smul] <;>
      rw [add_smul] <;> ring_nf <;> abel
  · exact abs_lt.mpr ⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩
  · apply Prod.ext <;> dsimp [c] <;> simp only [Prod.smul_mk,smul_smul] <;> module

lemma exists_large_box_ratio (k:ℕ){C θ:ℝ}(hC:0 ≤ C)(hθ:0 < θ):
    ∃ R:ℝ,C < R ∧ 1-θ ≤ ((R-C)/(R+C))^k:=by
  have hInv:Tendsto (fun R:ℝ=>(R+C)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop C tendsto_id)
  have hLim:Tendsto (fun R:ℝ=>1-2*C*(R+C)⁻¹) atTop (𝓝 1):=by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hInv)
  have H:=hLim.pow k
  have hEv:∀ᶠ R:ℝ in atTop,1-θ< (1-2*C*(R+C)⁻¹)^k:=H.eventually (by simpa using eventually_gt_nhds (show 1-θ < 1 by linarith))
  obtain ⟨R,hR,h⟩:=((eventually_gt_atTop C).and hEv).exists
  refine ⟨R,hR,?_⟩
  have he:(R-C)/(R+C)=1-2*C*(R+C)⁻¹:=by field_simp [show R+C≠0 by linarith] <;> ring
  rw [he];exact h.le

/-- Actual planar input lifted through a genuine linear chart of the
ambient Euclidean space. The compensating box depends on the true
kernel velocities, not merely the projected directions. -/
theorem actual_planar_lift_chart {D k:ℕ}{I:Type*}[Fintype I][Nonempty I]
    (J:LiftChart k≃ₗ[ℝ]EVec D)(p b v:I→LiftPlane)(w:I→Fin k→ℝ)
    (hTrans:∀i,LinearIndependent ℝ ![b i,v i])
    (S:Set (EVec D))(hAxis:∀i,axisAllowed S (J (v i,w i)))
    {δ γ:ℝ}(hδ:0 < δ)(hγ:0 < γ)(hγ1:γ < 1):
    ∃ T:Finset (ActualTube (EVec D)),T.Nonempty∧
      (∀P∈T,P.admissible δ∧axisAllowed S P.displacement) ∧ 0 < volume.real (tubeUnion T 1)∧
      (1-γ)*(volume.real (planarStripUnion p b v 0)/volume.real (planarStripUnion p b v (1/2)))≤
      volume.real (tubeUnion T 4)/volume.real (tubeUnion T 1):=by
  classical
  let C:=∑ i,∑ j,|w i j|
  have hC:0 ≤ C:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>abs_nonneg _))
  have hW:∀i j,|w i j|≤ C:=fun i j=>
    (Finset.single_le_sum (fun l _=>abs_nonneg (w i l)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun r _=>Finset.sum_nonneg (fun l _=>abs_nonneg (w r l))) (Finset.mem_univ i))
  obtain ⟨R,hR,hRratio⟩:=exists_large_box_ratio k hC (show 0 < γ/2 by positivity)
  let K:=planarStripUnion p b v 0
  let E:=planarStripUnion p b v (1/2)
  let G:=liftedStripUnion p b v w R 0
  let H:=liftedStripUnion p b v w R (1/2)
  have hG:=liftedStripUnion_compact p b v w R 0
  have hH:=liftedStripUnion_compact p b v w R (1/2)
  let μ:Measure (LiftChart k):=volume
  letI:μ.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  have hKp:0 < volume.real K:=planarStripUnion_positive p b v hTrans (by norm_num:0 < (1:ℝ))
  have hEp:0 < volume.real E:=planarStripUnion_positive p b v hTrans (by norm_num:(1/2:ℝ) < 1)
  have hGlo:volume.real K*(2*(R-C))^k ≤ μ.real G:=by
    have H0:=measureReal_mono (liftedStrip_lower p b v w hC (by norm_num:0 ≤ (0:ℝ)) hW)
      (hG.measure_lt_top (μ:=μ)).ne
    change μ.real (K×ˢkernelBox k (R-C)) ≤ μ.real G at H0
    rw [show μ=(volume:Measure LiftPlane).prod (volume:Measure (Fin k→ℝ)) from rfl,measureReal_prod_prod,
      kernelBox_volume (sub_nonneg.mpr hR.le)] at H0
    exact H0
  have hHlo:volume.real E*(2*(R-C))^k ≤ μ.real H:=by
    have H0:=measureReal_mono (liftedStrip_lower p b v w hC (by norm_num:0 ≤ (1/2:ℝ)) hW)
      (hH.measure_lt_top (μ:=μ)).ne
    change μ.real (E×ˢkernelBox k (R-C)) ≤ μ.real H at H0
    rw [show μ=(volume:Measure LiftPlane).prod (volume:Measure (Fin k→ℝ)) from rfl,measureReal_prod_prod,
      kernelBox_volume (sub_nonneg.mpr hR.le)] at H0
    exact H0
  have hHhi:μ.real H ≤ volume.real E*(2*(R+C))^k:=by
    have H0:=measureReal_mono (liftedStrip_upper p b v w (by norm_num:0 ≤ (1/2:ℝ)) hW)
      (((planarStripUnion_compact p b v (1/2)).prod (kernelBox_compact k (R+C))).measure_lt_top (μ:=μ)).ne
    change μ.real H ≤ μ.real (E×ˢkernelBox k (R+C)) at H0
    rw [show μ=(volume:Measure LiftPlane).prod (volume:Measure (Fin k→ℝ)) from rfl,measureReal_prod_prod,
      kernelBox_volume (by linarith)] at H0
    exact H0
  have hGp:0 < μ.real G:=(mul_pos hKp (pow_pos (by linarith) _)).trans_le hGlo
  have hHp:0 < μ.real H:=(mul_pos hEp (pow_pos (by linarith) _)).trans_le hHlo
  have hRatio:(1-γ/2)*(volume.real K/volume.real E) ≤ μ.real G/μ.real H:=by
    calc
      _ ≤ ((R-C)/(R+C))^k*(volume.real K/volume.real E):=mul_le_mul_of_nonneg_right hRratio (by positivity)
      _=(volume.real K*(2*(R-C))^k)/(volume.real E*(2*(R+C))^k):=by
        rw [div_pow,mul_pow,mul_pow]
        field_simp [show R+C≠0 by linarith,hEp.ne'] <;> ring
      _ ≤ μ.real G/(volume.real E*(2*(R+C))^k):=div_le_div_of_nonneg_right hGlo (mul_nonneg hEp.le (pow_nonneg (by linarith) _))
      _ ≤ _:=div_le_div_of_nonneg_left hGp.le hHp hHhi
  let u:I→LiftChart k:=fun i=>(1/2:ℝ)•(v i,w i)
  have hu:∀i,u i≠0:=by
    intro i hz
    have hv:v i≠0:=by
      intro h0
      have HH:((1:ℝ)•(0:LiftPlane)+(1:ℝ)•v i)=0:=by simp [h0]
      have H0:((0:ℝ)•b i+(1:ℝ)•v i)=0:=by simp [h0]
      exact one_ne_zero (((LinearIndependent.pair_iff).mp (hTrans i) 0 1 H0).2)
    have H:=congrArg Prod.fst hz
    change (1/2:ℝ)•v i=0 at H
    exact hv ((smul_eq_zero.mp H).resolve_left (by norm_num))
  obtain ⟨c,hc,T,hTn,hTa,hTp,hTgain⟩:=actual_compact_segment_transport μ volume J u hu hH hG hHp hGp
    (by norm_num:1 ≤ (4:ℝ)) hδ (show 0 < γ/2 by positivity) (by linarith:γ/2 < 1)
    (fun z hz=>actual_lift_segment_relation p b v w R z hz)
  refine ⟨T,hTn,?_ ,hTp,?_⟩
  · intro P hP
    obtain ⟨hAdm,i,hPax⟩:=hTa P hP
    obtain ⟨ω,hω,a,ha,hJ⟩:=hAxis i
    refine ⟨hAdm,ω,hω,c*(1/2)*a,mul_ne_zero (mul_ne_zero hc.ne' (by norm_num)) ha,?_⟩
    rw [hPax,show u i=(1/2:ℝ)•(v i,w i) from rfl,map_smul,hJ,smul_smul,smul_smul,mul_assoc]
  · have H:=mul_le_mul_of_nonneg_left hRatio (show 0 ≤ 1-γ/2 by linarith)
    have hR0:1-γ ≤ (1-γ/2)*(1-γ/2):=by nlinarith
    calc
      _ ≤ ((1-γ/2)*(1-γ/2))*(volume.real K/volume.real E):=
        mul_le_mul_of_nonneg_right hR0 (by positivity)
      _=(1-γ/2)*((1-γ/2)*(volume.real K/volume.real E)):=by ring
      _ ≤ _:=H.trans hTgain

/-- Rank-two planar map split into its fixed right-inverse and kernel
coordinates. This is a genuine linear equivalence. -/
theorem actual_rank_two_chart {D:ℕ}(hD:2 ≤ D)(L:EVec D→ₗ[ℝ]LiftPlane)
    (hL:Function.Surjective L):
    ∃ J:LiftChart (D-2)≃ₗ[ℝ]EVec D,∀q,L (J q)=q.1:=by
  obtain ⟨R,hR⟩:=L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  have hRight:∀ x,L (R x)=x:=LinearMap.congr_fun hR
  have hKer:Module.finrank ℝ (LinearMap.ker L)=D-2:=by
    have H:=L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hL,finrank_top,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin] at H
    omega
  let U:(Fin (D-2)→ℝ)≃ₗ[ℝ](LinearMap.ker L):=
    LinearEquiv.ofFinrankEq _ _ (by simp [hKer])
  let B:LiftChart (D-2)→ₗ[ℝ]EVec D:=
    { toFun:=fun q=>R q.1+(U q.2:EVec D)
      map_add':=fun x y=>by simp [map_add];abel
      map_smul':=fun a x=>by simp [smul_add] }
  have hB:∀q,L (B q)=q.1:=by
    intro q
    change L (R q.1+(U q.2:EVec D))=q.1
    rw [map_add,hRight,show L (U q.2:EVec D)=0 from (U q.2).property,add_zero]
  have hInj:Function.Injective B:=by
    intro q z h
    have h1:q.1=z.1:=by rw [←hB q,h, hB]
    have h2:(U q.2:EVec D)=(U z.2:EVec D):=by
      change R q.1+(U q.2:EVec D)=R z.1+(U z.2:EVec D) at h
      rw [h1] at h
      exact add_left_cancel h
    exact Prod.ext h1 (U.injective (Subtype.ext h2))
  have hSurj:Function.Surjective B:=by
    intro y
    have hY:y-R (L y)∈LinearMap.ker L:=by
      rw [LinearMap.mem_ker,map_sub,hRight,sub_self]
    refine ⟨(L y,U.symm ⟨y-R (L y),hY⟩),?_⟩
    change R (L y)+(U (U.symm ⟨y-R (L y),hY⟩):EVec D)=y
    rw [U.apply_symm_apply];simp <;> abel
  exact ⟨LinearEquiv.ofBijective B ⟨hInj,hSurj⟩,hB⟩

/-- Literal Appendix Proposition lift: finite actual planar segments,
actual rank-two projection and realized physical displacements. -/
theorem actual_planar_lift {D:ℕ}(hD:2 ≤ D){I:Type*}[Fintype I][Nonempty I]
    (L:EVec D→ₗ[ℝ]LiftPlane)(hL:Function.Surjective L)
    (p b v:I→LiftPlane)(hTrans:∀i,LinearIndependent ℝ ![b i,v i])
    (u:I→EVec D)(hu:∀i,L (u i)=v i)
    (S:Set (EVec D))(hAxis:∀i,axisAllowed S (u i))
    {δ γ:ℝ}(hδ:0 < δ)(hγ:0 < γ)(hγ1:γ < 1):
    ∃ T:Finset (ActualTube (EVec D)),T.Nonempty∧
      (∀P∈T,P.admissible δ∧axisAllowed S P.displacement) ∧ 0 < volume.real (tubeUnion T 1)∧
      (1-γ)*(volume.real (planarStripUnion p b v 0)/volume.real (planarStripUnion p b v (1/2)))≤
      volume.real (tubeUnion T 4)/volume.real (tubeUnion T 1):=by
  obtain ⟨J,hJ⟩:=actual_rank_two_chart hD L hL
  let w:I→Fin (D-2)→ℝ:=fun i=>(J.symm (u i)).2
  have hU:∀i,J (v i,w i)=u i:=by
    intro i
    have he:(J.symm (u i)).1=v i:=by rw [←hJ,J.apply_symm_apply,hu]
    have H:(v i,w i)=J.symm (u i):=Prod.ext he.symm rfl
    rw [H,J.apply_symm_apply]
  exact actual_planar_lift_chart J p b v w hTrans S (fun i=>by rw [hU];exact hAxis i) hδ hγ hγ1
end
end Directional

end

/-! ## Directional.ActualPlanarContinuity -/

@[expose] public section
namespace Directional
open InnerProductSpace
open Set Filter MeasureTheory Metric
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 2500000

def planeDet (b v:LiftPlane):ℝ:=b 0*v 1-b 1*v 0
def stripS (p b v x:LiftPlane):ℝ:=((x 0-p 0)*v 1-(x 1-p 1)*v 0)/planeDet b v
def stripT (p b v x:LiftPlane):ℝ:=(b 0*(x 1-p 1)-b 1*(x 0-p 0))/planeDet b v

lemma planeDet_ne_zero {b v:LiftPlane}(h:LinearIndependent ℝ ![b,v]):planeDet b v≠0:=by
  intro hd
  have hb:b≠0:=by
    intro h0
    exact one_ne_zero (((LinearIndependent.pair_iff).mp h 1 0 (by simp [h0])).1)
  by_cases h0:b 0=0
  · have h1:b 1≠0:=by
      intro hn
      apply hb
      ext i;fin_cases i <;> assumption
    have hv0:v 0=0:=by
      have H:=hd
      simp [planeDet,h0] at H
      exact H.resolve_left h1
    have he:(-v 1)•b+b 1•v=0:=by
      ext i
      fin_cases i <;> simp [h0,hv0] <;> ring
    exact h1 (((LinearIndependent.pair_iff).mp h (-v 1) (b 1) he).2)
  · have he:(-v 0)•b+b 0•v=0:=by
      ext i
      fin_cases i <;> simp [planeDet] at hd ⊢ <;> nlinarith
    exact h0 (((LinearIndependent.pair_iff).mp h (-v 0) (b 0) he).2)

lemma stripCoords_reconstruct {p b v x:LiftPlane}(h:planeDet b v≠0):
    x=p+stripS p b v x•b+stripT p b v x•v:=by
  ext i
  fin_cases i <;> simp [stripS,stripT] <;> field_simp [h] <;> unfold planeDet <;> ring
lemma stripCoords_on_param {p b v:LiftPlane}(h:planeDet b v≠0)(s t:ℝ):
    stripS p b v (p+s•b+t•v)=s∧stripT p b v (p+s•b+t•v)=t:=by
  constructor <;> simp [stripS,stripT] <;> field_simp [h] <;> unfold planeDet <;> ring
lemma planarStrip_mem_iff {p b v x:LiftPlane}(h:planeDet b v≠0)(a:ℝ):
    x∈planarStrip p b v a↔stripS p b v x∈Icc 0 1 ∧ stripT p b v x∈Icc a 1:=by
  constructor
  · rintro ⟨⟨s,t⟩,hq,rfl⟩
    change stripS p b v (p+s•b+t•v)∈Icc (0:ℝ) 1 ∧ stripT p b v (p+s•b+t•v)∈Icc a 1
    rw [(stripCoords_on_param h s t).1,(stripCoords_on_param h s t).2]
    exact hq
  · rintro ⟨hs,ht⟩
    exact ⟨⟨stripS p b v x,stripT p b v x⟩,⟨hs,ht⟩,(stripCoords_reconstruct h).symm⟩

lemma stripS_continuousAt {p b v x:LiftPlane}(h:planeDet b v≠0):
    ContinuousAt (fun v'=>stripS p b v' x) v:=by
  unfold stripS planeDet
  exact ContinuousAt.div (by fun_prop) (by fun_prop) h
lemma stripT_continuousAt {p b v x:LiftPlane}(h:planeDet b v≠0):
    ContinuousAt (fun v'=>stripT p b v' x) v:=by
  unfold stripT planeDet
  exact ContinuousAt.div continuousAt_const (by fun_prop) h

lemma planar_line_null (p b:LiftPlane):volume (↑(AffineSubspace.mk' p (ℝ∙b)):Set LiftPlane)=0:=by
  apply Measure.addHaar_affineSubspace
  intro hTop
  have hEq:=congrArg AffineSubspace.direction hTop
  rw [AffineSubspace.direction_mk',AffineSubspace.direction_top] at hEq
  classical
  have H:Module.finrank ℝ (ℝ∙b) ≤ 1:=by
    simpa using (finrank_span_le_card (R:=ℝ) ({b}:Set LiftPlane))
  rw [hEq,finrank_top,finrank_euclideanSpace_fin] at H
  omega
lemma stripS_level_null {p b v:LiftPlane}(hd:planeDet b v≠0)(c:ℝ):
    volume {x|stripS p b v x=c}=0:=by
  apply measure_mono_null _ (planar_line_null (p+c•b) v)
  intro x hx
  rw [Set.mem_setOf_eq] at hx
  rw [SetLike.mem_coe,AffineSubspace.mem_mk']
  change x-(p+c•b)∈ℝ∙v
  have H:=stripCoords_reconstruct (p:=p) (b:=b) (v:=v) (x:=x) hd
  rw [hx] at H
  have he:x-(p+c•b)=stripT p b v x•v:=calc
    _=(p+c•b+stripT p b v x•v)-(p+c•b):=congrArg (fun z:LiftPlane=>z-(p+c•b)) H
    _=_:=by abel
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
lemma stripT_level_null {p b v:LiftPlane}(hd:planeDet b v≠0)(c:ℝ):
    volume {x|stripT p b v x=c}=0:=by
  apply measure_mono_null _ (planar_line_null (p+c•v) b)
  intro x hx
  rw [Set.mem_setOf_eq] at hx
  rw [SetLike.mem_coe,AffineSubspace.mem_mk']
  change x-(p+c•v)∈ℝ∙b
  have H:=stripCoords_reconstruct (p:=p) (b:=b) (v:=v) (x:=x) hd
  rw [hx] at H
  have he:x-(p+c•v)=stripS p b v x•b:=calc
    _=(p+stripS p b v x•b+c•v)-(p+c•v):=congrArg (fun z:LiftPlane=>z-(p+c•v)) H
    _=_:=by abel
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)

lemma eventually_interval_mem {X:Type*}{l:Filter X}{f:X→ℝ}{c a b:ℝ}
    (h:Tendsto f l (𝓝 c))(ha:c≠a)(hb:c≠b):
    ∀ᶠ x in l,f x∈Icc a b↔c∈Icc a b:=by
  by_cases H:c∈Icc a b
  · have h'l:a < c:=lt_of_le_of_ne H.1 ha.symm
    have h'u:c < b:=lt_of_le_of_ne H.2 hb
    filter_upwards [h.eventually (eventually_gt_nhds h'l),h.eventually (eventually_lt_nhds h'u)] with x hx hy
    exact ⟨fun _=>H,fun _=>⟨hx.le,hy.le⟩⟩
  · by_cases hh:c < a
    · filter_upwards [h.eventually (eventually_lt_nhds hh)] with x hx
      exact ⟨fun h=>False.elim ((not_le_of_gt hx) h.1),fun h=>False.elim (H h)⟩
    · have hc:b < c:=by
        by_contra hnot
        exact H ⟨le_of_not_gt hh,le_of_not_gt hnot⟩
      filter_upwards [h.eventually (eventually_gt_nhds hc)] with x hx
      exact ⟨fun h=>False.elim ((not_le_of_gt hx) h.2),fun h=>False.elim (H h)⟩

/-- Each finite strip membership is eventually constant away from the
actual four boundary lines. For any rank-two transverse input, the
nonzero determinant is preserved on a neighborhood. -/
theorem planarStrip_eventual_mem {I:Type*}[Fintype I](p b v:I→LiftPlane)(a:ℝ)
    (h:∀ i,LinearIndependent ℝ ![b i,v i]):
    ∀ᵐ x∂(volume:Measure LiftPlane),∀ᶠ v' in 𝓝 v,
      x∈planarStripUnion p b v' a↔x∈planarStripUnion p b v a:=by
  classical
  have hd:∀i,planeDet (b i) (v i)≠0:=fun i=>planeDet_ne_zero (h i)
  have hAE:∀ᵐ x∂(volume:Measure LiftPlane),∀i,
      stripS (p i) (b i) (v i) x≠0∧stripS (p i) (b i) (v i) x≠1∧
      stripT (p i) (b i) (v i) x≠a∧stripT (p i) (b i) (v i) x≠1:=by
    rw [ae_all_iff]
    intro i
    have hS0:∀ᵐ x∂(volume:Measure LiftPlane),stripS (p i) (b i) (v i) x≠0:=
      ae_iff.mpr (by simpa using stripS_level_null (p:=p i) (hd i) 0)
    have hS1:∀ᵐ x∂(volume:Measure LiftPlane),stripS (p i) (b i) (v i) x≠1:=
      ae_iff.mpr (by simpa using stripS_level_null (p:=p i) (hd i) 1)
    have hT0:∀ᵐ x∂(volume:Measure LiftPlane),stripT (p i) (b i) (v i) x≠a:=
      ae_iff.mpr (by simpa using stripT_level_null (p:=p i) (hd i) a)
    have hT1:∀ᵐ x∂(volume:Measure LiftPlane),stripT (p i) (b i) (v i) x≠1:=
      ae_iff.mpr (by simpa using stripT_level_null (p:=p i) (hd i) 1)
    filter_upwards [hS0,hS1,hT0,hT1] with x h0 h1 h2 h3
    exact ⟨h0,h1,h2,h3⟩
  filter_upwards [hAE] with x hx
  have hEach:∀i,∀ᶠv' in 𝓝 v,x∈planarStrip (p i) (b i) (v' i) a↔x∈planarStrip (p i) (b i) (v i) a:=by
    intro i
    have hD:Continuous (fun v':I→LiftPlane=>planeDet (b i) (v' i)):=by unfold planeDet;fun_prop
    have hDd:∀ᶠv' in 𝓝 v,planeDet (b i) (v' i)≠0:=
      hD.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (hd i))
    have hv:ContinuousAt (fun v':I→LiftPlane=>v' i) v:=(continuous_apply i).continuousAt
    have hs:ContinuousAt (fun v':I→LiftPlane=>stripS (p i) (b i) (v' i) x) v:=
      ContinuousAt.comp' (f:=fun w:I→LiftPlane=>w i) (stripS_continuousAt (p:=p i) (x:=x) (hd i)) hv
    have ht:ContinuousAt (fun v':I→LiftPlane=>stripT (p i) (b i) (v' i) x) v:=
      ContinuousAt.comp' (f:=fun w:I→LiftPlane=>w i) (stripT_continuousAt (p:=p i) (x:=x) (hd i)) hv
    have hS:=eventually_interval_mem hs.tendsto (hx i).1 (hx i).2.1
    have hT:=eventually_interval_mem ht.tendsto (hx i).2.2.1 (hx i).2.2.2
    filter_upwards [hDd,hS,hT] with v' hD hS hT
    rw [planarStrip_mem_iff hD,planarStrip_mem_iff (hd i),hS,hT]
  have hAll:∀ᶠv' in 𝓝 v,∀ i,x∈planarStrip (p i) (b i) (v' i) a↔x∈planarStrip (p i) (b i) (v i) a:=
    eventually_all.mpr hEach
  filter_upwards [hAll] with v' h'
  simp only [planarStripUnion,mem_iUnion]
  exact exists_congr (fun i=>h' i)

theorem actual_planar_area_continuous {I:Type*}[Fintype I](p b v:I→LiftPlane){a:ℝ}
    (ha:0 ≤ a)(h:∀i,LinearIndependent ℝ ![b i,v i]):
    ContinuousAt (fun v'=>volume.real (planarStripUnion p b v' a)) v:=by
  classical
  let R:ℝ:=1+∑i, (‖p i‖+‖b i‖+‖v i‖+1)
  let C:=closedBall (0:LiftPlane) R
  have hRc:0 < R:=by dsimp [R];positivity
  have hV:∀ᶠ v' in 𝓝 v,∀i,‖v' i‖≤‖v i‖+1:=by
    apply eventually_all.mpr;intro i
    have hv:ContinuousAt (fun v':I→LiftPlane=>v' i) v:=(continuous_apply i).continuousAt
    exact hv.norm.tendsto.eventually (eventually_le_nhds (by linarith:‖v i‖<‖v i‖+1))
  have hC:∀ᶠv' in 𝓝 v,planarStripUnion p b v' a⊆C:=by
    filter_upwards [hV] with v' hv
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    obtain ⟨⟨s,t⟩,hq,rfl⟩:=hi
    rw [mem_closedBall,dist_zero_right]
    calc
      ‖p i+s•b i+t•v' i‖≤‖p i+s•b i‖+‖t•v' i‖:=norm_add_le _ _
      _ ≤ (‖p i‖+‖s•b i‖)+‖t•v' i‖:=add_le_add_left (norm_add_le _ _) _
      _≤‖p i‖+‖b i‖+‖v i‖+1:=by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hq.1.1,abs_of_nonneg (ha.trans hq.2.1)]
        nlinarith [mul_le_mul_of_nonneg_right hq.1.2 (norm_nonneg (b i)),mul_le_mul_of_nonneg_right hq.2.2 (norm_nonneg (v' i)),hv i]
      _ ≤ R:=by
        have H:‖p i‖+‖b i‖+‖v i‖+1 ≤ ∑j:I,(‖p j‖+‖b j‖+‖v j‖+1):=
          Finset.single_le_sum (f:=fun j:I=>‖p j‖+‖b j‖+‖v j‖+1) (fun j _=>by positivity) (Finset.mem_univ i)
        dsimp [R];linarith
  let f:(I→LiftPlane)→LiftPlane→ℝ:=fun v'=>(planarStripUnion p b v' a).indicator (fun _=>1)
  let bound:LiftPlane→ℝ:=C.indicator (fun _=>1)
  have hF:∀ᶠv' in 𝓝 v,AEStronglyMeasurable (f v') volume:=
    Filter.Eventually.of_forall (fun v'=>(measurable_const.indicator (planarStripUnion_compact p b v' a).measurableSet).aestronglyMeasurable)
  have hBound:Integrable bound volume:=by
    rw [show bound=C.indicator (fun _=>1) from rfl,integrable_indicator_iff isClosed_closedBall.measurableSet]
    exact integrableOn_const (by exact (isCompact_closedBall (0:LiftPlane) R).measure_lt_top.ne)
  have hDom:∀ᶠv' in 𝓝 v,∀ᵐ x∂volume,‖f v' x‖≤ bound x:=by
    filter_upwards [hC] with v' hv
    exact Filter.Eventually.of_forall (fun x=>by
      by_cases hx:x∈planarStripUnion p b v' a
      · simp [f,bound,hx,hv hx]
      · simp [f,bound,hx,Set.indicator_nonneg])
  have hLim:∀ᵐx∂volume,Tendsto (fun v'=>f v' x) (𝓝 v) (𝓝 (f v x)):=by
    filter_upwards [planarStrip_eventual_mem p b v a h] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with v' hh
    change f v x=f v' x
    by_cases h0:x∈planarStripUnion p b v a <;>
      simp [f,h0,hh]
  have H:=tendsto_integral_filter_of_dominated_convergence bound hF hDom hBound hLim
  have hEq:∀ v',∫x,f v' x=volume.real (planarStripUnion p b v' a):=by
    intro v'
    rw [show f v'=(planarStripUnion p b v' a).indicator (fun _=>1) from rfl,
      integral_indicator (planarStripUnion_compact p b v' a).measurableSet,integral_const]
    simp
  change Tendsto _ _ _
  simpa only [hEq] using H
lemma planeDet_linearIndependent {b v:LiftPlane}(h:planeDet b v≠0):
    LinearIndependent ℝ ![b,v]:=by
  apply LinearIndependent.pair_iff.mpr
  intro s t h0
  have H0:=congrArg (fun w:LiftPlane=>w 0) h0
  have H1:=congrArg (fun w:LiftPlane=>w 1) h0
  change s*b 0+t*v 0=0 at H0
  change s*b 1+t*v 1=0 at H1
  have hs:s*planeDet b v=0:=by unfold planeDet;nlinarith [congrArg (fun x:ℝ=>x*v 1) H0,congrArg (fun x:ℝ=>x*v 0) H1]
  have ht:t*planeDet b v=0:=by unfold planeDet;nlinarith [congrArg (fun x:ℝ=>x*b 0) H1,congrArg (fun x:ℝ=>x*b 1) H0]
  exact ⟨(mul_eq_zero.mp hs).resolve_right h,(mul_eq_zero.mp ht).resolve_right h⟩

def realizedProjected {D:ℕ}(L:EVec D→ₗ[ℝ]LiftPlane)(S:Set (EVec D)):Set LiftPlane:=
  {v|v≠0∧∃u,axisAllowed S u∧L u=v}

/-- Literal finite approximate-displacement corollary: continuity is at
the fixed list of transverse strips, followed by true realized axes and
the planar lifting proposition. -/
theorem actual_planar_lift_approx {D:ℕ}(hD:2 ≤ D){I:Type*}[Fintype I][Nonempty I]
    (L:EVec D→ₗ[ℝ]LiftPlane)(hL:Function.Surjective L)
    (p b v:I→LiftPlane)(hTrans:∀i,LinearIndependent ℝ ![b i,v i])
    (S:Set (EVec D))(hCl:∀i,v i∈closure (realizedProjected L S))
    {δ γ:ℝ}(hδ:0 < δ)(hγ:0 < γ)(hγ1:γ < 1):
    ∃ T:Finset (ActualTube (EVec D)),T.Nonempty∧
      (∀P∈T,P.admissible δ∧axisAllowed S P.displacement) ∧ 0 < volume.real (tubeUnion T 1)∧
      (1-γ)*(volume.real (planarStripUnion p b v 0)/volume.real (planarStripUnion p b v (1/2)))≤
      volume.real (tubeUnion T 4)/volume.real (tubeUnion T 1):=by
  classical
  let gain:(I→LiftPlane)→ℝ:=fun v'=>
    volume.real (planarStripUnion p b v' 0)/volume.real (planarStripUnion p b v' (1/2))
  have hK:0 < volume.real (planarStripUnion p b v 0):=planarStripUnion_positive p b v hTrans (by norm_num)
  have hE:0 < volume.real (planarStripUnion p b v (1/2)):=planarStripUnion_positive p b v hTrans (by norm_num)
  have hGain:0 < gain v:=div_pos hK hE
  have hCont:ContinuousAt gain v:=(actual_planar_area_continuous p b v (by norm_num:0 ≤ (0:ℝ)) hTrans).div
    (actual_planar_area_continuous p b v (by norm_num:0 ≤ (1/2:ℝ)) hTrans) hE.ne'
  have hEv:∀ᶠ v' in 𝓝 v,(1-γ/2)*gain v < gain v':=
    hCont.tendsto.eventually (eventually_gt_nhds (by nlinarith))
  have hDets:∀ᶠ v' in 𝓝 v,∀i,planeDet (b i) (v' i)≠0:=by
    apply eventually_all.mpr
    intro i
    have hC:Continuous (fun v':I→LiftPlane=>planeDet (b i) (v' i)):=by unfold planeDet;fun_prop
    exact hC.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (planeDet_ne_zero (hTrans i)))
  obtain ⟨ε,hε,hN⟩:=Metric.eventually_nhds_iff.mp (hEv.and hDets)
  have hNear:∀i,∃z∈realizedProjected L S,dist (v i) z < ε:=fun i=>Metric.mem_closure_iff.mp (hCl i) ε hε
  choose w hw hdist using hNear
  have hW:dist w v < ε:=(dist_pi_lt_iff hε).mpr (fun i=>by rw [dist_comm];exact hdist i)
  have hWn:=hN hW
  have hTransW:∀i,LinearIndependent ℝ ![b i,w i]:=fun i=>planeDet_linearIndependent (hWn.2 i)
  have hLift:∀i,∃u,axisAllowed S u∧L u=w i:=fun i=>(hw i).2
  choose u hu hLu using hLift
  obtain ⟨T,hTn,hTa,hTp,hTg⟩:=actual_planar_lift hD L hL p b w hTransW u hLu S hu hδ (show 0 < γ/2 by positivity) (by linarith)
  refine ⟨T,hTn,hTa,hTp,?_⟩
  change (1-γ)*gain v ≤ _
  calc
    _ ≤ (1-γ/2)*((1-γ/2)*gain v):=by nlinarith [mul_nonneg (sq_nonneg γ) hGain.le]
    _ ≤ (1-γ/2)*gain w:=mul_le_mul_of_nonneg_left hWn.1.le (by linarith)
    _ ≤ _:=hTg
end
end Directional

end

/-! ## Directional.ActualLiteralAuxiliaries -/

@[expose] public section
namespace Directional
open InnerProductSpace
open Set MeasureTheory
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- Literal Lemma odd, with the true finite-dimensional equivariant
topological theorem supplied rather than a Borsuk--Ulam assumption. -/
theorem actual_simultaneous_selection {d k:ℕ}(hk:k<d)
    (h:Fin k→Form (EVec d)) (H:Set (Finset (EVec d)))
    (hH:∀ T∈H,T.Nonempty ∧ Submodule.span ℝ (↑T:Set (EVec d))=⊤)
    (hh:∀ i T,T∈H→∀ u∈T,h i u≠0) {η:ℝ}(hη:0<η)
    (hNo:∀ i T0 T1,T0∈H→T1∈H→∀ g:Form (EVec d),
       (∀ u∈T0,|g u/h i u-0|≤η)→(∀ u∈T1,|g u/h i u-1|≤η)→False):
    ∃ g:Form (EVec d),g≠0∧∀ i T,T∈H→∀ a:ℝ,a≠0→avoidBand (h i) g η a T:=
  simultaneous_selection_of_oddZero h H hH hh hη hNo (Borsuk.actual_oddSphereZero hk)
theorem actual_rank_reduction {d k:ℕ}(hk:k<d)
    (h:Fin k→Form (EVec d)) {η:ℝ}(hη:0<η)
    (S:Set (EVec d))(hSpan:Submodule.span ℝ S=⊤)(hSn:S.Nonempty)
    (hhn:∀ i u,u∈S→h i u≠0)(hfin:∀ i,treeWeight (h i) η S≠⊤):
    ∃ g:Form (EVec d),g≠0∧∀ i (r:ℝ),0<r→
      ∃ F:Fin (selectionCells η+selectionCells η)→Set (EVec d),
        ratioAnnulus (h i) g r S⊆⋃ j,F j ∧∀ j,F j⊆S∧rankSmall h η S (F j):=
  rank_reduction_of_oddZero h hη S hSpan hSn hhn hfin (Borsuk.actual_oddSphereZero hk)

/-- Literal upper-bound lemma: no analytic localization hypothesis,
uniformly for finite subfamilies and actual countable direction sets. -/
theorem actual_complexity_upper (D b:ℕ){p:ℝ}(hp:1<p):
    ∃ C>0,∀ S:Set (EVec D),Complexity D b S→
      UniformStrongLine volume S p C ∧
      (S.Countable→StrongEnergy (lineMax S) volume p C):=by
  let K:=dimensionLocalizationC D p
  let C:=complexityStrongC p K b
  have hK:2≤ K:=dimensionLocalizationC_ge_two D p
  have hC:1≤ C:=complexityStrongC_ge_one hp (by linarith) b
  refine ⟨C,by linarith,?_⟩
  intro S hs
  have hStrong:∀U:Set (EVec D),U.Countable→U⊆S→StrongEnergy (lineMax U) volume p C:=
    fun U hu hUs=>actual_complexity_strong_of_localization hp hK
      (dimensionLocalization_actual D hp) le_rfl hu (complexity_hereditary hs hUs)
  exact ⟨fun W hW=>hStrong (↑W:Set (EVec D)) W.finite_toSet.countable hW,fun hc=>hStrong S hc Subset.rfl⟩

theorem actual_fixed_observation_sections {D q K:ℕ}{S:Set (EVec D)}
    (h:FixedObservationCover S q K):UniformSectionCover S (1/2) q K:=by
  intro ν e X₀ hν he hO hX U hU hC
  exact gapCover_literal (h _ _ _ (actual_section_coordinate S ν e X₀ U hU) (sectionObservation_bounded e X₀ U hC))

/-- The source counterexample also satisfies the literal arbitrary-sign
complete-gap convention on every compact section. This is the
precise failure of the boundedness equivalence formerly conjectured. -/
theorem actual_fixed_section_counterexample {D:ℕ}(hD:3≤ D):
    ∃ S:Set (EVec D),S.Countable∧(∀ u∈S,‖u‖=1)∧
      (∃ K:ℕ,UniformSectionCover S (1/2) 2 K)∧
      HasKakeyaType volume S∧¬SomeUniformWeak S:=by
  obtain ⟨S,a,K,hc,hS,hacc,hO,hGeom,hKak,hWeak⟩:=actual_theorem_A hD
  refine ⟨S,hc,hS,⟨K,actual_fixed_observation_sections hO⟩,hKak,?_⟩
  rintro ⟨p,C,hp,hC,hW|hW⟩
  · exact (hWeak p C hp hC).1 hW
  · exact (hWeak p C hp hC).2 hW

def SectionTest {D:ℕ}(S:Set (EVec D)):Prop:=
  ∃ lam q K,0<lam∧lam<1∧UniformSectionCover S lam q K
theorem actual_forward_implications {D:ℕ}(hD:2≤ D){η:ℝ}(hη:0<η)(hη1:η<1/2)
    (S:Set (EVec D))(hS:∀u∈S,‖u‖=1):
    (AllUniformStrong S→SectionTest S)∧
    (AllUniformStrong S↔¬HasKakeyaType volume S)∧
    (¬SectionTest S→HasKakeyaType volume S):=by
  have hB:=actual_theorem_B hD S hS hη hη1
  refine ⟨fun hStrong=>?_ ,hB.2.1.symm.trans hB.2.2,?_⟩
  · have hR:=hB.2.1.mpr hStrong
    have hF:fixedWeight η S≠⊤:=fun htop=>hR (top_unique (htop ▸ fixedWeight_le_adaptive η S))
    exact (actual_section_cover_iff_fixed hη hη1 S).mpr hF
  · exact actual_section_failure_hasKakeya hD hη hη1 S
theorem actual_forward_equivalence_two {η:ℝ}(hη:0<η)(hη1:η<1/2)
    (S:Set (EVec 2))(hS:∀u∈S,‖u‖=1):
    (SectionTest S↔AllUniformStrong S)∧(SectionTest S↔¬HasKakeyaType volume S):=by
  have hB:=actual_theorem_B (D:=2) le_rfl S hS hη hη1
  exact ⟨(actual_section_characterization_two hη hη1 S).trans hB.2.1,
    (actual_section_characterization_two hη hη1 S).trans hB.2.2⟩

/-- The finite-rank class and all three equivalent boundedness/Kakeya
conditions are invariant under the actual topological closure of
a unit-sphere direction family. -/
theorem actual_closure_boundedness {D:ℕ}(hD:2≤ D){η:ℝ}(hη:0<η)(hη1:η<1/2)
    (S:Set (EVec D))(hS:∀u∈S,‖u‖=1):
    (HasFiniteRank η S↔HasFiniteRank η (closure S))∧
    (AllUniformStrong S↔AllUniformStrong (closure S))∧
    (SomeUniformWeak S↔SomeUniformWeak (closure S))∧
    (HasKakeyaType volume S↔HasKakeyaType volume (closure S)):=by
  have hSc:∀u∈closure S,‖u‖=1:=closure_minimal (show S ⊆ {u | ‖u‖=1} from hS) (isClosed_eq continuous_norm continuous_const)
  let θ:ℝ:=(η+1/2)/2
  have hθ:0<θ:=by dsimp [θ];linarith
  have hθ1:θ<1/2:=by dsimp [θ];linarith
  have hηθ:η<θ:=by dsimp [θ];linarith
  have hRank:HasFiniteRank η S↔HasFiniteRank η (closure S):=by
    constructor
    · intro hs
      have ht:HasFiniteRank θ S:=(actual_finiteRank_tolerance_iff hD S hS hη hη1 hθ hθ1).mp hs
      intro hh
      exact ht (top_unique (hh ▸ (actual_rank_closure hηθ S).2))
    · intro hs hh
      exact hs (top_unique (hh ▸ (actual_rank_closure hηθ S).1))
  have B:=actual_theorem_B hD S hS hη hη1
  have Bc:=actual_theorem_B hD (closure S) hSc hη hη1
  refine ⟨hRank,B.2.1.symm.trans (hRank.trans Bc.2.1),B.1.symm.trans (hRank.trans Bc.1),?_⟩
  exact not_iff_not.mp (B.2.2.symm.trans (hRank.trans Bc.2.2))
end
end Directional

end

/-! ## Directional.ActualSchwartzLpDensity -/

@[expose] public section
namespace Directional
open InnerProductSpace
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000

/-- The genuine dense subspace of Schwartz data in the Lebesgue Lp Banach
space. Compactly supported continuous approximants are smoothed uniformly,
then cut off by a bump equal to one on the original support. -/
theorem actual_schwartz_dense_Lp (d:ℕ) (p:ℝ≥0∞) [Fact (1≤ p)] (hp:p≠⊤):
    DenseRange (fun f:SchwartzMap (EVec d) ℂ=>f.toLp p volume):=by
  classical
  intro f
  rw [EMetric.mem_closure_iff]
  intro ε hε
  let e:ℝ≥0∞:=min ε 1
  have he0:0<e:=lt_min hε zero_lt_one
  have hef:e≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hε2:0<e/3:=ENNReal.div_pos he0.ne' (by norm_num)
  obtain ⟨g,hgC,hfg,hg,hgLp⟩:=(Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le hp hε2.ne'
  obtain ⟨R,hR,hRsub⟩:=hgC.isBounded.subset_closedBall_lt 1 (0:EVec d)
  let B:ContDiffBump (0:EVec d):=⟨R,R+1,by linarith,by linarith⟩
  let K:=closedBall (0:EVec d) (R+1)
  have hK:volume K≠⊤:=(isCompact_closedBall _ _).measure_lt_top.ne
  let W:ℝ≥0∞:=(volume K)^(1/p.toReal)
  have hW:W≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by positivity) hK
  let δ:ℝ:=e.toReal/(3*(W.toReal+1))
  have hδ:0<δ:=by dsimp [δ];exact div_pos (ENNReal.toReal_pos he0.ne' hef) (by positivity)
  have hδW:ENNReal.ofReal δ*W≤ e/3:=by
    rw [←ENNReal.ofReal_toReal hW,←ENNReal.ofReal_mul hδ.le,←ENNReal.ofReal_toReal hef]
    rw [show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,←ENNReal.ofReal_div_of_pos (by norm_num:0<(3:ℝ))]
    apply ENNReal.ofReal_le_ofReal
    dsimp [δ]
    have H:0<3*(W.toReal+1):=by positivity
    calc
      _=e.toReal*W.toReal/(3*(W.toReal+1)):=by ring
      _ ≤ _:= (div_le_div_iff₀ H (by norm_num)).mpr (by nlinarith [ENNReal.toReal_nonneg (a:=e)])
  obtain ⟨h,hhSmooth,hUniform⟩:=(hgC.uniformContinuous_of_continuous hg).exists_contDiff_dist_le hδ
  let k:EVec d→ℂ:=fun x=>B x • h x
  have hkSmooth:ContDiff ℝ ∞ k:=B.contDiff.smul hhSmooth
  have hkComp:HasCompactSupport k:=by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:EVec d) (R+1))
    intro x hx
    by_cases h0:x∈closedBall (0:EVec d) (R+1)
    · exact h0
    · exfalso
      have hd:R+1≤ dist x 0:=le_of_lt (lt_of_not_ge h0)
      exact hx (show k x=0 by simp [k,B.zero_of_le_dist hd])
  let φ:=smoothCompactSchwartz k hkSmooth hkComp
  have hBg:∀x,B x • g x=g x:=by
    intro x
    by_cases hx:g x=0
    · simp [hx]
    · have hx':x∈tsupport g:=subset_tsupport _ hx
      have hB:B x=1:=B.one_of_mem_closedBall (hRsub hx')
      simp [hB]
  have hPoint:∀x,‖g x-k x‖≤ K.indicator (fun _=>δ) x:=by
    intro x
    by_cases hx:x∈K
    · rw [Set.indicator_of_mem hx]
      have he:g x-k x=B x •(g x-h x):=by rw [smul_sub,hBg]
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg B.nonneg]
      calc
        _≤1*‖g x-h x‖:=mul_le_mul_of_nonneg_right B.le_one (norm_nonneg _)
        _≤δ:=by rw [one_mul,←dist_eq_norm,dist_comm];exact (hUniform x).le
    · rw [Set.indicator_of_notMem hx]
      have hg0:g x=0:=by
        by_cases H:g x=0
        · exact H
        · exfalso
          exact hx (closedBall_subset_closedBall (by linarith:R≤ R+1) (hRsub (subset_tsupport _ H)))
      have hk0:k x=0:=by
        have hd:R+1≤ dist x 0:=le_of_lt (lt_of_not_ge hx)
        simp [k,B.zero_of_le_dist hd]
      simp [hg0,hk0]
  have hp0:p≠0:=ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out:1≤ p))
  have hgk:eLpNorm (g-k) p volume≤ ENNReal.ofReal δ*W:=by
    refine (eLpNorm_mono_real (hgLp.aestronglyMeasurable.sub φ.continuous.aestronglyMeasurable) hPoint).trans_eq ?_
    rw [eLpNorm_indicator_const (μ:=(volume:Measure (EVec d))) (s:=K) isClosed_closedBall.measurableSet.nullMeasurableSet hp0 hp]
    simp [W,←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg hδ.le,K]
  have hF:edist f (φ.toLp p volume)≤ e/3+e/3:=by
    have H:=edist_triangle f (hgLp.toLp g) (φ.toLp p volume)
    have hfEq:(Lp.memLp f).toLp f=f:=Lp.toLp_coeFn f (Lp.memLp f)
    have H1:edist f (hgLp.toLp g)=eLpNorm ((f:EVec d→ℂ)-g) p volume:=by
      conv_lhs=>rw [←hfEq]
      exact Lp.edist_toLp_toLp _ _ (Lp.memLp f) hgLp
    have H2:edist (hgLp.toLp g) (φ.toLp p volume)=eLpNorm (g-k) p volume:=
      by rw [φ.toLp_of_ne_zero hp0]; exact Lp.edist_toLp_toLp _ _ hgLp (φ.memLp p hp0 volume)
    rw [H1,H2] at H
    exact H.trans (add_le_add hfg (hgk.trans hδW))
  refine ⟨φ.toLp p volume,⟨φ,rfl⟩,hF.trans_lt ?_⟩
  suffices e/3+e/3<e from this.trans_le (min_le_left _ _)
  rw [div_eq_mul_inv,←mul_add]
  calc
    _<e*1:=(ENNReal.mul_lt_mul_iff_right he0.ne' hef).mpr (by
      rw [show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,
        ←ENNReal.ofReal_inv_of_pos (by norm_num:0<(3:ℝ)),
        ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num))
    _=_:=mul_one _
end
end Directional

end

/-! ## Directional.ActualRatioVector -/

@[expose] public section
namespace Directional
open InnerProductSpace
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
variable {n:ℕ}

lemma fourier_add_actual {f g:DSpace n→ℂ}(hf:Integrable f)(hg:Integrable g):
    𝓕 (f+g)=𝓕 f+𝓕 g:=
  VectorFourier.fourierIntegral_add Real.continuous_fourierChar continuous_inner hf hg
lemma fourier_smul_actual (f:DSpace n→ℂ)(c:ℂ):𝓕 (c•f)=c•𝓕 f:=
  VectorFourier.fourierIntegral_const_smul _ _ _ f c
lemma ifourier_add_actual {f g:DSpace n→ℂ}(hf:Integrable f)(hg:Integrable g):
    𝓕⁻ (f+g)=𝓕⁻ f+𝓕⁻ g:=by
  funext x
  simp only [Real.fourierInv_eq_fourier_neg,fourier_add_actual hf hg,Pi.add_apply]
lemma ifourier_smul_actual (f:DSpace n→ℂ)(c:ℂ):
    𝓕⁻ (c•f)=c•𝓕⁻ f:=by
  funext x
  simp only [Real.fourierInv_eq_fourier_neg,fourier_smul_actual,Pi.smul_apply]
lemma ratioAct_add_schwartz (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ)
    (f g:SchwartzMap (DSpace n) ℂ):
    ratioAct Γ l (f+g)=ratioAct Γ l f+ratioAct Γ l g:=by
  unfold ratioAct
  change 𝓕⁻ (fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ * 𝓕 ((f:DSpace n→ℂ)+(g:DSpace n→ℂ)) ξ)=_
  rw [fourier_add_actual f.integrable g.integrable]
  have he:(fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ * (𝓕 (f:DSpace n→ℂ)+𝓕 (g:DSpace n→ℂ)) ξ)=
      (fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ * 𝓕 (f:DSpace n→ℂ) ξ)+
      (fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ * 𝓕 (g:DSpace n→ℂ) ξ):=by
    funext ξ; simp only [Pi.add_apply,mul_add]
  rw [he,ifourier_add_actual (ratioAct_freq_integrable Γ l f.integrable (schwartz_fourier_integrable f))
    (ratioAct_freq_integrable Γ l g.integrable (schwartz_fourier_integrable g))]
lemma ratioAct_smul_schwartz (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ)
    (f:SchwartzMap (DSpace n) ℂ)(c:ℂ):
    ratioAct Γ l (c•f)=c•ratioAct Γ l f:=by
  unfold ratioAct
  change 𝓕⁻ (fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ * 𝓕 (c•(f:DSpace n→ℂ)) ξ)=_
  rw [fourier_smul_actual]
  have he:(fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ*(c•𝓕 (f:DSpace n→ℂ)) ξ)=
      c•(fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 (f:DSpace n→ℂ) ξ):=by
    funext ξ; simp only [Pi.smul_apply,smul_eq_mul];ring
  rw [he,ifourier_smul_actual]

/-- The actual whole J-vector of multiplier values, with its square
function norm exactly the Euclidean Hilbert norm at every point. -/
def ratioVector (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ)(x:DSpace n):EuclideanSpace ℂ J:=
  WithLp.toLp 2 (fun l : J=>ratioAct Γ l.val f x)
lemma ratioVector_continuous (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ):Continuous (ratioVector Γ J f):=by
  exact (PiLp.continuous_toLp 2 (fun _:J=>ℂ)).comp
    (continuous_pi fun l=>ratioAct_continuous Γ l.val f.integrable (schwartz_fourier_integrable f))
lemma ratioVector_add (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f g:SchwartzMap (DSpace n) ℂ):
    ratioVector Γ J (f+g)=ratioVector Γ J f+ratioVector Γ J g:=by
  funext x
  ext l
  change ratioAct Γ l.val (f+g) x = ratioAct Γ l.val f x + ratioAct Γ l.val g x
  exact congrFun (ratioAct_add_schwartz Γ l.val f g) x
lemma ratioVector_smul (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ)(c:ℂ):
    ratioVector Γ J (c•f)=c•ratioVector Γ J f:=by
  funext x
  ext l
  change ratioAct Γ l.val (c•f) x = c • ratioAct Γ l.val f x
  exact congrFun (ratioAct_smul_schwartz Γ l.val f c) x
lemma ratioVector_power (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ)(x:DSpace n)(p:ℝ):
    ‖ratioVector Γ J f x‖ₑ^p=(∑l:J,ENNReal.ofReal (‖ratioAct Γ l f x‖^2))^(p/2):=by
  have he:‖ratioVector Γ J f x‖ₑ^2=∑l:J,ENNReal.ofReal (‖ratioAct Γ l f x‖^2):=by
    rw [←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _) 2,PiLp.norm_sq_eq_of_L2]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
    congr 1
  rw [←he,←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  congr 1
  push_cast
  ring

lemma ratioVector_energy (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ){p:ℝ}(hp:1<p):
    (∫⁻x,‖ratioVector Γ J f x‖ₑ^p)≤ actualRatioC Γ p*(∫⁻x,‖f x‖ₑ^p):=by
  obtain ⟨M,hM,hBound⟩:=f.decay 0 0
  have hB:∀x,‖f x‖≤ M:=by intro x;simpa using hBound x
  simp_rw [ratioVector_power]
  have H:=actual_ratio_square Γ J f.continuous f.integrable (schwartz_fourier_integrable f) hB hp
  have hE:(fun x:DSpace n=>ENNReal.ofReal (‖f x‖^p))=(fun x=>‖f x‖ₑ^p):=by
    funext x
    rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith:0≤ p),ofReal_norm]
  rwa [hE] at H
lemma ratioSchwartz_energy_finite (f:SchwartzMap (DSpace n) ℂ){p:ℝ}(hp:1<p):
    (∫⁻x,‖f x‖ₑ^p)≠⊤:=by
  have hp0:0<p:=by linarith
  have h: eLpNorm (f:DSpace n→ℂ) (ENNReal.ofReal p) volume≠⊤:=(f.eLpNorm_lt_top _ volume).ne
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top f.continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le] at h
  intro H
  rw [H,ENNReal.top_rpow_of_pos (by positivity)] at h
  exact h rfl
lemma ratioVector_memLp (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ){p:ℝ}(hp:1<p):
    MemLp (ratioVector Γ J f) (ENNReal.ofReal p) volume:=by
  have hp0:0<p:=by linarith
  rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hp0), eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top (ratioVector_continuous Γ J f).aestronglyMeasurable,ENNReal.toReal_ofReal hp0.le]
  exact (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (actualRatioC_finite Γ hp) (ratioSchwartz_energy_finite f hp))
      (ratioVector_energy Γ J f hp))).lt_top

def ratioVectorC (Γ:Finset (CoordinatePair (n+1)))(p:ℝ):ℝ:=((actualRatioC Γ p)^(1/p)).toReal
lemma ratioVectorC_nonneg (Γ:Finset (CoordinatePair (n+1)))(p:ℝ):0≤ ratioVectorC Γ p:=ENNReal.toReal_nonneg
lemma ratioVector_norm_bound (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ){p:ℝ}(hp:1<p):
    ‖(ratioVector_memLp Γ J f hp).toLp (ratioVector Γ J f)‖≤ ratioVectorC Γ p*‖f.toLp (ENNReal.ofReal p) volume‖:=by
  have hp0:0<p:=by linarith
  rw [Lp.norm_toLp,SchwartzMap.norm_toLp]
  have h:(eLpNorm (ratioVector Γ J f) (ENNReal.ofReal p) volume)≤
    (actualRatioC Γ p)^(1/p)*eLpNorm (f:DSpace n→ℂ) (ENNReal.ofReal p) volume:=by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top (ratioVector_continuous Γ J f).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top f.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le,←ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact ENNReal.rpow_le_rpow (ratioVector_energy Γ J f hp) (by positivity)
  have hFin:((actualRatioC Γ p)^(1/p)*eLpNorm (f:DSpace n→ℂ) (ENNReal.ofReal p) volume)≠⊤:=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (actualRatioC_finite Γ hp)) (f.eLpNorm_lt_top _ volume).ne
  simpa only [ENNReal.toReal_mul,ratioVectorC] using ENNReal.toReal_mono hFin h

def ratioVectorSchwartzLinear (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ)) {p:ℝ}(hp:1<p)
    [Fact (1≤ ENNReal.ofReal p)]:
    SchwartzMap (DSpace n) ℂ →ₗ[ℂ] Lp (EuclideanSpace ℂ J) (ENNReal.ofReal p) (volume:Measure (DSpace n)) where
  toFun f:=(ratioVector_memLp Γ J f hp).toLp (ratioVector Γ J f)
  map_add' f g:=by
    rw [←MemLp.toLp_add]
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr (Filter.Eventually.of_forall (congrFun (ratioVector_add Γ J f g)))
  map_smul' c f:=by
    rw [←MemLp.toLp_const_smul]
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr (Filter.Eventually.of_forall (congrFun (ratioVector_smul Γ J f c)))
end
end Directional

end

/-! ## Directional.ActualRatioLpExtension -/

@[expose] public section
namespace Directional
open InnerProductSpace
open MeasureTheory Set Filter R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2200000
variable {n:ℕ}

/-- Actual all-data square multiplier. The codomain is the Lebesgue
Lp space of finite Euclidean (ℓ²) vectors. The operator is the unique
bounded extension of the true Fourier multiplier vector on Schwartz
functions, not a new abstract multiplier postulated by an assumption. -/
theorem actual_ratio_square_Lp (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    {p:ℝ}(hp:1<p) [Fact (1≤ ENNReal.ofReal p)]:
    ∃ T:Lp ℂ (ENNReal.ofReal p) (volume:Measure (DSpace n)) →L[ℂ]
          Lp (EuclideanSpace ℂ J) (ENNReal.ofReal p) (volume:Measure (DSpace n)),
      (∀ f:SchwartzMap (DSpace n) ℂ,T (f.toLp (ENNReal.ofReal p) volume)=
        (ratioVector_memLp Γ J f hp).toLp (ratioVector Γ J f)) ∧
      (∀ f,‖T f‖≤ ratioVectorC Γ p*‖f‖) :=by
  let e:=ENNReal.ofReal p
  let X:=Lp ℂ e (volume:Measure (DSpace n))
  let Y:=Lp (EuclideanSpace ℂ J) e (volume:Measure (DSpace n))
  let A:SchwartzMap (DSpace n) ℂ→ₗ[ℂ]X:=(SchwartzMap.toLpCLM ℂ ℂ e volume).toLinearMap
  have hA:Function.Injective A:=SchwartzMap.injective_toLp (p:=e) (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out:1≤ e))) volume
  let P:=LinearMap.range A
  let U:SchwartzMap (DSpace n) ℂ≃ₗ[ℂ]P:=LinearEquiv.ofInjective A hA
  let T₀:P→ₗ[ℂ]Y:=(ratioVectorSchwartzLinear Γ J hp).comp U.symm.toLinearMap
  have hNorm:∀u:P,‖T₀ u‖≤ ratioVectorC Γ p*‖u‖:=by
    intro u
    have H:=ratioVector_norm_bound Γ J (U.symm u) hp
    have hU:((U.symm u).toLp e volume:X)=u.val:=by
      have H0:=congrArg Subtype.val (U.apply_symm_apply u)
      exact H0
    rw [hU] at H
    exact H
  let T₁:P→L[ℂ]Y:=T₀.mkContinuous (ratioVectorC Γ p) hNorm
  let i:P→L[ℂ]X:=P.subtypeL
  have hi:DenseRange i:=by
    have H:DenseRange A:=actual_schwartz_dense_Lp (n+1) e ENNReal.ofReal_ne_top
    have he:Set.range i=Set.range A:=by
      ext f
      constructor
      · rintro ⟨u,rfl⟩
        exact u.property
      · rintro ⟨g,rfl⟩
        exact ⟨⟨A g,⟨g,rfl⟩⟩,rfl⟩
    change Dense (Set.range i)
    rwa [he]
  have hInd:IsUniformInducing i:=isUniformInducing_val (P:Set X)
  let T:X→L[ℂ]Y:=T₁.extend i
  have hT:∀u:P,T (i u)=T₁ u:=fun u=>ContinuousLinearMap.extend_eq T₁ (e:=i) hi hInd u
  refine ⟨T,?_ ,?_⟩
  · intro f
    have he:i (U f)=f.toLp e volume:=rfl
    rw [←he,hT]
    change ratioVectorSchwartzLinear Γ J hp (U.symm (U f))=_
    rw [U.symm_apply_apply]
    rfl
  · intro f
    refine hi.induction_on (p:=fun x:X=>‖T x‖≤ ratioVectorC Γ p*‖x‖) f ?_ ?_
    · exact isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)
    · intro u
      rw [hT]
      exact hNorm u

/-- A single finite constant depending only on dimension and p works
for every subset of coordinate pairs and every finite set of
multiplier indices, on the entire actual Lp space. -/
theorem actual_ratio_square_allLp_uniform (n:ℕ){p:ℝ}(hp:1<p)
    [Fact (1≤ ENNReal.ofReal p)]:
    ∃ C:ℝ,0<C ∧ ∀(Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ)),
      ∃ T:Lp ℂ (ENNReal.ofReal p) (volume:Measure (DSpace n)) →L[ℂ]
          Lp (EuclideanSpace ℂ J) (ENNReal.ofReal p) (volume:Measure (DSpace n)),
        (∀ f:SchwartzMap (DSpace n) ℂ,T (f.toLp (ENNReal.ofReal p) volume)=
          (ratioVector_memLp Γ J f hp).toLp (ratioVector Γ J f)) ∧
        ∀ f,‖T f‖≤ C*‖f‖:=by
  classical
  let C:ℝ:=1+∑ Γ:Finset (CoordinatePair (n+1)),ratioVectorC Γ p
  have hC:0<C:=by
    dsimp [C]
    have H:0≤∑ Γ:Finset (CoordinatePair (n+1)),ratioVectorC Γ p:=
      Finset.sum_nonneg fun _ _=>ratioVectorC_nonneg _ _
    linarith
  refine ⟨C,hC,?_⟩
  intro Γ J
  obtain ⟨T,hT,hNorm⟩:=actual_ratio_square_Lp Γ J hp
  refine ⟨T,hT,fun f=>(hNorm f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  have H:ratioVectorC Γ p≤∑ Γ':Finset (CoordinatePair (n+1)),ratioVectorC Γ' p:=
    Finset.single_le_sum (f:=fun Γ':Finset (CoordinatePair (n+1))=>ratioVectorC Γ' p) (fun _ _=>ratioVectorC_nonneg _ _) (Finset.mem_univ Γ)
  dsimp [C];linarith
end
end Directional

end

/-! ## Directional.ActualRatioSquareRealization -/

@[expose] public section
namespace Directional
open InnerProductSpace
open MeasureTheory Set Filter R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
variable {n:ℕ} {p:ℝ} [Fact (1≤ ENNReal.ofReal p)]
abbrev RatioLpInput (n:ℕ)(p:ℝ):=Lp ℂ (ENNReal.ofReal p) (volume:Measure (DSpace n))

def actualRatioVectorOp (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(hp:1<p):
    RatioLpInput n p →L[ℂ] Lp (EuclideanSpace ℂ J) (ENNReal.ofReal p) (volume:Measure (DSpace n)):=
  Classical.choose (actual_ratio_square_Lp Γ J hp)
lemma actualRatioVectorOp_schwartz (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(hp:1<p)
    (f:SchwartzMap (DSpace n) ℂ):
    actualRatioVectorOp Γ J hp (f.toLp (ENNReal.ofReal p) volume)=
      (ratioVector_memLp Γ J f hp).toLp (ratioVector Γ J f):=
  (Classical.choose_spec (actual_ratio_square_Lp Γ J hp)).1 f
lemma actualRatioVectorOp_norm (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(hp:1<p)
    (f:RatioLpInput n p):‖actualRatioVectorOp Γ J hp f‖≤ ratioVectorC Γ p*‖f‖:=
  (Classical.choose_spec (actual_ratio_square_Lp Γ J hp)).2 f

def actualRatioCoordinateOp (Γ:Finset (CoordinatePair (n+1)))(j:Γ→ℤ)(hp:1<p):
    RatioLpInput n p →L[ℂ] RatioLpInput n p :=
  (ContinuousLinearMap.compLpL (ENNReal.ofReal p) (volume:Measure (DSpace n))
    (EuclideanSpace.proj (𝕜:=ℂ) (⟨j,Finset.mem_singleton_self j⟩:({j}:Finset (Γ→ℤ))))).comp
      (actualRatioVectorOp Γ {j} hp)

lemma ratioVector_coordinate_on_schwartz (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (hp:1<p)(j:J)(f:SchwartzMap (DSpace n) ℂ):
    (EuclideanSpace.proj (𝕜:=ℂ) j).compLpL (ENNReal.ofReal p) volume
      (actualRatioVectorOp Γ J hp (f.toLp (ENNReal.ofReal p) volume))
      =ᵐ[(volume:Measure (DSpace n))] ratioAct Γ j.val f:=by
  rw [actualRatioVectorOp_schwartz]
  filter_upwards [(EuclideanSpace.proj (𝕜:=ℂ) j).coeFn_compLpL
      ((ratioVector_memLp Γ J f hp).toLp (ratioVector Γ J f)),
    (ratioVector_memLp Γ J f hp).coeFn_toLp] with x h1 h2
  rw [h1,h2]
  change (ratioVector Γ J f x) j = _
  rfl

/-- The finite family really consists of the same scalar Fourier
multipliers for each enlarged or reduced index set: agreement follows
from their exact dense-domain values, and continuity of real Banach
space operators. -/
theorem actual_ratio_coordinate_compat (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (hp:1<p)(j:J)(f:RatioLpInput n p):
    (EuclideanSpace.proj (𝕜:=ℂ) j).compLpL (ENNReal.ofReal p) volume
      (actualRatioVectorOp Γ J hp f)=actualRatioCoordinateOp Γ j.val hp f:=by
  let A:RatioLpInput n p→L[ℂ]RatioLpInput n p:=
    ((EuclideanSpace.proj (𝕜:=ℂ) j).compLpL (ENNReal.ofReal p) volume).comp (actualRatioVectorOp Γ J hp)
  let B:=actualRatioCoordinateOp Γ j.val hp
  have hDense: DenseRange (fun g:SchwartzMap (DSpace n) ℂ=>g.toLp (ENNReal.ofReal p) volume):=
    actual_schwartz_dense_Lp (n+1) (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  change A f=B f
  refine hDense.induction_on (p:=fun u:RatioLpInput n p=>A u=B u) f
    (isClosed_eq A.continuous B.continuous) ?_
  intro g
  apply Lp.ext
  exact (ratioVector_coordinate_on_schwartz Γ J hp j g).trans
    (ratioVector_coordinate_on_schwartz Γ {j.val} hp ⟨j.val,Finset.mem_singleton_self _⟩ g).symm

lemma actual_ratio_square_norm_formula (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (hp:1<p)(f:RatioLpInput n p):
    ‖actualRatioVectorOp Γ J hp f‖=
      ((∫⁻ x,(∑j:J,‖actualRatioCoordinateOp Γ j.val hp f x‖ₑ^2)^(p/2))^(1/p)).toReal:=by
  have hp0:0<p:=by linarith
  let v:=actualRatioVectorOp Γ J hp f
  rw [Lp.norm_def,eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0)
    ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable v),ENNReal.toReal_ofReal hp0.le]
  congr 2
  apply lintegral_congr_ae
  have hAE:∀ᵐ x∂(volume:Measure (DSpace n)),∀j:J,(v x) j=actualRatioCoordinateOp Γ j.val hp f x:=by
    rw [ae_all_iff]
    intro j
    have H:=(EuclideanSpace.proj (𝕜:=ℂ) j).coeFn_compLpL v
    rw [show v=actualRatioVectorOp Γ J hp f from rfl,actual_ratio_coordinate_compat Γ J hp j f] at H
    exact H.symm
  filter_upwards [hAE] with x hx
  have H:‖v x‖ₑ^2=∑j:J,‖actualRatioCoordinateOp Γ j.val hp f x‖ₑ^2:=by
    simp_rw [←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [PiLp.norm_sq_eq_of_L2,ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro j hj;rw [hx j]
  change ‖v x‖ₑ^p=_
  rw [←H,←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  congr 1
  push_cast
  ring

/-- Literal finite-square inequality, with genuine scalar Lp Fourier
multipliers, their common index-independent definition, and a
dimension/exponent-only constant. -/
theorem actual_literal_ratio_square_allLp (n:ℕ){p:ℝ}(hp:1<p)
    [Fact (1≤ ENNReal.ofReal p)]:
    ∃ C:ℝ,0<C ∧∀(Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(f:RatioLpInput n p),
      ((∫⁻ x,(∑j:J,‖actualRatioCoordinateOp Γ j.val hp f x‖ₑ^2)^(p/2))^(1/p)).toReal≤ C*‖f‖:=by
  classical
  let C:ℝ:=1+∑ Γ:Finset (CoordinatePair (n+1)),ratioVectorC Γ p
  have hC:0<C:=by
    dsimp [C]
    have H:0≤∑ Γ:Finset (CoordinatePair (n+1)),ratioVectorC Γ p:=
      Finset.sum_nonneg fun _ _=>ratioVectorC_nonneg _ _
    linarith
  refine ⟨C,hC,?_⟩
  intro Γ J f
  rw [←actual_ratio_square_norm_formula Γ J hp f]
  apply (actualRatioVectorOp_norm Γ J hp f).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have H:ratioVectorC Γ p≤∑ Γ':Finset (CoordinatePair (n+1)),ratioVectorC Γ' p:=
    Finset.single_le_sum (f:=fun Γ':Finset (CoordinatePair (n+1))=>ratioVectorC Γ' p)
      (fun _ _=>ratioVectorC_nonneg _ _) (Finset.mem_univ Γ)
  dsimp [C];linarith
end
end Directional

end

/-! ## Directional.ActualRatioSquareSource -/

@[expose] public section
namespace Directional
open InnerProductSpace
open MeasureTheory R324
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2200000

/-- The literal source inequality for every real p>1, with even the
Banach-space instance discharged by that numerical hypothesis. -/
theorem actual_ratio_square_source (n:ℕ){p:ℝ}(hp:1<p):
    letI : Fact (1≤ ENNReal.ofReal p):=⟨by rw [←ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
    ∃ C:ℝ,0<C ∧∀(Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(f:RatioLpInput n p),
      ((∫⁻ x,(∑j:J,‖actualRatioCoordinateOp Γ j.val hp f x‖ₑ^2)^(p/2))^(1/p)).toReal≤ C*‖f‖:=by
  letI : Fact (1≤ ENNReal.ofReal p):=⟨by rw [←ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  exact actual_literal_ratio_square_allLp n hp
end
end Directional

end

/-! ## Directional.ActualFullPaper -/

@[expose] public section

end
