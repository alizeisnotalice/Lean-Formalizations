module
public import Mathlib

@[expose] public section
namespace R532
open Set Filter
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual slope of a terminal chord of a normalized physical branching
function. No auxiliary assumed convex profile. -/
def wwTailSlope (f:ℝ → ℝ)(a:ℝ):ℝ:=(f 1-f a)/(1-a)

def wwTailGood (f:ℝ → ℝ)(η a:ℝ):Prop:=
  ∀x∈Icc a 1, f 1-wwTailSlope f a*(1-x)-η*(1-a) ≤ f x

theorem wwTailSlope_bounds {f:ℝ → ℝ}(hLip:LipschitzOnWith 1 f (Icc 0 1))
    (hMono:MonotoneOn f (Icc 0 1)){a:ℝ}(ha:a∈Ico 0 1):
    0 ≤ wwTailSlope f a∧wwTailSlope f a ≤ 1:=by
  have ha':a∈Icc (0:ℝ) 1:=⟨ha.1,ha.2.le⟩
  have h1:(1:ℝ)∈Icc 0 1:=by simp
  have hL:=hLip.dist_le_mul 1 h1 a ha'
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,abs_of_pos (sub_pos.mpr ha.2)] at hL
  have hDiff:0 ≤ f 1-f a:=sub_nonneg.mpr (hMono ha' h1 ha.2.le)
  refine ⟨div_nonneg hDiff (sub_nonneg.mpr ha.2.le),?_⟩
  exact (div_le_iff₀ (sub_pos.mpr ha.2)).2 (by rw [one_mul]; rwa [abs_of_nonneg hDiff] at hL)

theorem wwTailSlope_identity (f:ℝ → ℝ){a:ℝ}(ha:a < 1):
    wwTailSlope f a*(1-a)=f 1-f a:=
  div_mul_cancel₀ _ (sub_pos.mpr ha).ne'

/-- A genuinely bad point in a terminal chord increases its slope by
at least eta, while retaining an eta fraction of the previous length.
This provides a finite termination argument without assuming an
external multiscale convex decomposition. -/
theorem wwTail_bad_step {f:ℝ → ℝ}(hLip:LipschitzOnWith 1 f (Icc 0 1))
    (hMono:MonotoneOn f (Icc 0 1)){η a:ℝ}(hη:0 < η)(ha:a∈Ico 0 1)
    (hBad:¬wwTailGood f η a):
    ∃x∈Ico a 1,η*(1-a) < 1-x∧wwTailSlope f a+η < wwTailSlope f x:=by
  unfold wwTailGood at hBad
  push_neg at hBad
  obtain ⟨x,hx,hBad⟩:=hBad
  have hS:=wwTailSlope_bounds hLip hMono ha
  have hx1:x < 1:=by
    by_contra! H
    have he:x=1:=le_antisymm hx.2 H
    subst x
    have H':0 < η*(1-a):=mul_pos hη (sub_pos.mpr ha.2)
    linarith
  have hBox:x∈Ico (0:ℝ) 1:=⟨ha.1.trans hx.1,hx1⟩
  have hLS:=wwTailSlope_bounds hLip hMono hBox
  have hEq:=wwTailSlope_identity f hx1
  have h1:η*(1-a) < f 1-f x:=by
    have hNon:0 ≤ wwTailSlope f a*(1-x):=mul_nonneg hS.1 (sub_nonneg.mpr hx1.le)
    linarith
  have h2:f 1-f x ≤ 1-x:=by rw [←hEq];exact (mul_le_mul_of_nonneg_right hLS.2 (sub_nonneg.mpr hx1.le)).trans_eq (one_mul _)
  refine ⟨x,⟨hx.1,hx1⟩,h1.trans_le h2,?_⟩
  apply (lt_div_iff₀ (sub_pos.mpr hx1)).2
  have h:=mul_le_mul_of_nonneg_left (show 1-x ≤ 1-a by linarith [hx.1]) hη.le
  change f 1-wwTailSlope f a*(1-x)-η*(1-a) > f x at hBad
  nlinarith only [h,hBad]

theorem wwTail_search_aux {f:ℝ → ℝ}(hLip:LipschitzOnWith 1 f (Icc 0 1))
    (hMono:MonotoneOn f (Icc 0 1)){η:ℝ}(hη:0 < η)(hη1:η ≤ 1)(n:ℕ):
    ∃a∈Ico (0:ℝ) 1,η^n ≤ 1-a∧wwTailSlope f 0 ≤ wwTailSlope f a∧
      (wwTailGood f η a∨(n:ℝ)*η ≤ wwTailSlope f a):=by
  induction n with
  |zero=>
    refine ⟨0,by simp,by norm_num,le_rfl,Or.inr ?_⟩
    simpa using (wwTailSlope_bounds hLip hMono (a:=0) (by simp)).1
  |succ n ih=>
    obtain ⟨a,ha,hLen,hS,hAlt⟩:=ih
    have hSm:η^(n+1) ≤ η^n:=by rw [pow_succ];exact mul_le_of_le_one_right (pow_nonneg hη.le _) hη1
    by_cases hGood:wwTailGood f η a
    · exact ⟨a,ha,hSm.trans hLen,hS,Or.inl hGood⟩
    · obtain ⟨x,hx,hXL,hXS⟩:=wwTail_bad_step hLip hMono hη ha hGood
      refine ⟨x,⟨ha.1.trans hx.1,hx.2⟩,?_,?_,Or.inr ?_⟩
      · rw [pow_succ,mul_comm]
        exact (mul_le_mul_of_nonneg_left hLen hη.le).trans hXL.le
      · exact hS.trans (by linarith)
      · have H:=hAlt.resolve_left hGood
        push_cast
        linarith

/-- Actual finite terminal scale selection: choose n > 1/eta; no point
can fail after n strict slope increases in [0,1]. -/
theorem ww_actual_tail_chord {f:ℝ → ℝ}(hLip:LipschitzOnWith 1 f (Icc 0 1))
    (hMono:MonotoneOn f (Icc 0 1)){η:ℝ}(hη:0 < η)(hη1:η ≤ 1):
    ∃a∈Ico (0:ℝ) 1,η^(⌈1/η⌉₊+1) ≤ 1-a∧wwTailSlope f 0 ≤ wwTailSlope f a∧wwTailGood f η a:=by
  let n:=⌈1/η⌉₊+1
  obtain ⟨a,ha,hL,hS,hAlt⟩:=wwTail_search_aux hLip hMono hη hη1 n
  have hn:1 < (n:ℝ)*η:=by
    have H:(1/η:ℝ) ≤ (⌈1/η⌉₊:ℕ):=Nat.le_ceil _
    have h:1 ≤ (⌈1/η⌉₊:ℕ)*(η:ℝ):=(div_le_iff₀ hη).1 H
    dsimp[n];push_cast;linarith
  have hSa:wwTailSlope f a ≤ 1:=(wwTailSlope_bounds hLip hMono ha).2
  exact ⟨a,ha,hL,hS,hAlt.resolve_right (by linarith)⟩

end
end R532
