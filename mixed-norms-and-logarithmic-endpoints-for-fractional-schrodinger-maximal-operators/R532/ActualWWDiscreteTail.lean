module
public import R532.ActualWWTailGamma

@[expose] public section
namespace R532
open Set Finset Filter
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

/-- Root-to-leaf physical logarithmic branch count, with every actual
individual normalized step between zero and one. -/
def WWDyadicSteps (N:ℕ)(f:ℕ → ℝ):Prop:=
  ∀j < N,0 ≤ f (j+1)-f j∧f (j+1)-f j ≤ 1

theorem wwDyadicSteps_dist {N:ℕ}{f:ℕ → ℝ}(h:WWDyadicSteps N f):
    ∀a b:ℕ,a ≤ b → b ≤ N → 0 ≤ f b-f a∧f b-f a ≤ (b:ℝ)-a:=by
  intro a b
  induction b with
  |zero=> 
    intro hab hb
    have ha:a=0:=by omega
    subst a
    simp
  |succ b ih=> 
    intro hab hb
    by_cases he:a=b+1
    · subst a;simp
    · have h0:a ≤ b:=by omega
      have H:=ih h0 (by omega)
      have H':=h b (by omega)
      push_cast
      constructor <;> linarith only [H.1,H.2,H'.1,H'.2]

def wwDyadicTailSlope (N:ℕ)(f:ℕ → ℝ)(a:ℕ):ℝ:=
  (f N-f a)/((N:ℝ)-a)

def wwDyadicTailGood (N:ℕ)(f:ℕ → ℝ)(η:ℝ)(a:ℕ):Prop:=
  ∀x:ℕ,a ≤ x → x ≤ N → f N-wwDyadicTailSlope N f a*((N:ℝ)-x)-η*((N:ℝ)-a) ≤ f x

theorem wwDyadicTailSlope_bounds {N:ℕ}{f:ℕ → ℝ}(h:WWDyadicSteps N f){a:ℕ}(ha:a < N):
    0 ≤ wwDyadicTailSlope N f a∧wwDyadicTailSlope N f a ≤ 1:=by
  obtain ⟨h1,h2⟩:=wwDyadicSteps_dist h a N ha.le le_rfl
  have hA:0 < (N:ℝ)-a:=sub_pos.mpr (by exact_mod_cast ha)
  exact ⟨div_nonneg h1 hA.le,(div_le_iff₀ hA).2 (by simpa using h2)⟩

theorem wwDyadicTailSlope_identity {N:ℕ}(f:ℕ → ℝ){a:ℕ}(ha:a < N):
    wwDyadicTailSlope N f a*((N:ℝ)-a)=f N-f a:=
  div_mul_cancel₀ _ (sub_pos.mpr (by exact_mod_cast ha)).ne'

theorem wwDyadicTail_bad_step {N:ℕ}{f:ℕ → ℝ}(h:WWDyadicSteps N f){η:ℝ}(hη:0 < η)
    {a:ℕ}(ha:a < N)(hBad:¬wwDyadicTailGood N f η a):
    ∃x:ℕ,a ≤ x∧x < N∧η*((N:ℝ)-a) < (N:ℝ)-x∧wwDyadicTailSlope N f a+η < wwDyadicTailSlope N f x:=by
  unfold wwDyadicTailGood at hBad
  push_neg at hBad
  obtain ⟨x,hax,hxN,hBad⟩:=hBad
  have hA:0 < (N:ℝ)-a:=sub_pos.mpr (by exact_mod_cast ha)
  have hS:=wwDyadicTailSlope_bounds h ha
  have hx:x < N:=by
    by_contra! H
    have he:x=N:=le_antisymm hxN H
    subst x
    linarith [mul_pos hη hA]
  have hX:0 < (N:ℝ)-x:=sub_pos.mpr (by exact_mod_cast hx)
  have h1:η*((N:ℝ)-a) < f N-f x:=by
    have hN:0 ≤ wwDyadicTailSlope N f a*((N:ℝ)-x):=mul_nonneg hS.1 hX.le
    linarith
  have h2:f N-f x ≤ (N:ℝ)-x:=(wwDyadicSteps_dist h x N hx.le le_rfl).2
  refine ⟨x,hax,hx,h1.trans_le h2,?_⟩
  apply (lt_div_iff₀ hX).2
  have H:=mul_le_mul_of_nonneg_left (show (N:ℝ)-x ≤ (N:ℝ)-a by exact sub_le_sub_left (by exact_mod_cast hax) _) hη.le
  nlinarith only [H,hBad]

theorem wwDyadicTail_search {N:ℕ}{f:ℕ → ℝ}(h:WWDyadicSteps N f)(hN:0 < N){η:ℝ}(hη:0 < η)(hη1:η ≤ 1)(n:ℕ):
    ∃a < N,η^n*(N:ℝ) ≤ (N:ℝ)-a∧wwDyadicTailSlope N f 0 ≤ wwDyadicTailSlope N f a∧
      (wwDyadicTailGood N f η a∨(n:ℝ)*η ≤ wwDyadicTailSlope N f a):=by
  induction n with
  |zero=> 
    exact ⟨0,hN,by simp,le_rfl,Or.inr (by simpa using (wwDyadicTailSlope_bounds h hN).1)⟩
  |succ n ih=> 
    obtain ⟨a,ha,hLen,hS,hAlt⟩:=ih
    by_cases hGood:wwDyadicTailGood N f η a
    · have hSm:η^(n+1) ≤ η^n:=by rw [pow_succ];exact mul_le_of_le_one_right (pow_nonneg hη.le _) hη1
      exact ⟨a,ha,(mul_le_mul_of_nonneg_right hSm (Nat.cast_nonneg _)).trans hLen,hS,Or.inl hGood⟩
    · obtain ⟨x,hax,hx,hXL,hXS⟩:=wwDyadicTail_bad_step h hη ha hGood
      refine ⟨x,hx,?_,?_,Or.inr ?_⟩
      · have H:η^(n+1)*(N:ℝ)=η*(η^n*(N:ℝ)):=by rw [pow_succ];ring
        rw [H]
        exact (mul_le_mul_of_nonneg_left hLen hη.le).trans hXL.le
      · exact hS.trans (by linarith)
      · have H:=hAlt.resolve_left hGood
        push_cast
        linarith

theorem ww_actual_dyadic_tail_chord {N:ℕ}{f:ℕ → ℝ}(h:WWDyadicSteps N f)(hN:0 < N){η:ℝ}(hη:0 < η)(hη1:η ≤ 1):
    ∃a < N,η^(⌈1/η⌉₊+1)*(N:ℝ) ≤ (N:ℝ)-a∧wwDyadicTailSlope N f 0 ≤ wwDyadicTailSlope N f a∧wwDyadicTailGood N f η a:=by
  let n:=⌈1/η⌉₊+1
  obtain ⟨a,ha,hL,hS,hAlt⟩:=wwDyadicTail_search h hN hη hη1 n
  have hn:1 < (n:ℝ)*η:=by
    have H:(1/η:ℝ) ≤ (⌈1/η⌉₊:ℕ):=Nat.le_ceil _
    have H':1 ≤ (⌈1/η⌉₊:ℕ)*(η:ℝ):=(div_le_iff₀ hη).1 H
    dsimp[n];push_cast;linarith
  have hSa:= (wwDyadicTailSlope_bounds h ha).2
  exact ⟨a,ha,hL,hS,hAlt.resolve_right (by linarith)⟩

end
end R532
