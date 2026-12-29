module
public import R532.ActualRWReferenceUniform

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section

/-- Exact pending OS23 input, with the loss exponent independent of the
fixed incidence tolerance. It is not asserted as an axiom or theorem. -/
def RWADInput (s ε:ℝ):Prop:=
  ∃γ:ℝ,0 < γ∧∀C₀:ℕ,0 < C₀→∃c:ℝ,0 < c∧∃N₀:ℕ,RWADLocalGain s γ ε C₀ c N₀

theorem rwMulti_choose_semipower {ε:ℝ}(hε:0 < ε):
    ∃e:ℕ,32 ≤ e∧9/(e:ℝ)+3*(1/(e:ℝ))^2/2 ≤ ε:=by
  obtain ⟨e,he⟩:=exists_nat_gt (max 32 (20/ε))
  have heR:32 < (e:ℝ):=(le_max_left _ _).trans_lt he
  have he0:0 < (e:ℝ):=by linarith
  have hE:20/ε < (e:ℝ):=(le_max_right _ _).trans_lt he
  have h1:0 < 1/(e:ℝ):=by positivity
  have h2:1/(e:ℝ) ≤ 1:=by exact (div_le_iff₀ he0).2 (by linarith)
  have h3:20/(e:ℝ) ≤ ε:=(div_le_iff₀ he0).2 (by linarith [(div_lt_iff₀ hε).1 hE])
  refine ⟨e,by exact_mod_cast heR.le,?_⟩
  rw [show 9/(e:ℝ)=9*(1/(e:ℝ)) by ring]
  rw [show 20/(e:ℝ)=20*(1/(e:ℝ)) by ring] at h3
  nlinarith only [h1,h2,h3,mul_nonneg h1.le (sub_nonneg.mpr h2)]

theorem rwMulti_choose_branch_error {γ s t ε:ℝ}(hγ:0 < γ)(hst:s < t)(ht:t < 2-s)(hε:0 < ε):
    ∃a:ℝ,0 < a∧a ≤ γ/4∧
      2*((4/(t-s)+8/(2-s-t)+3)*a^2)+a^2/2 ≤ ε:=by
  let D:=4/(t-s)+8/(2-s-t)+3
  have hD:0 < D:=by dsimp[D];positivity
  let a:=min (γ/4) (min 1 (ε/(2*D+1)))
  have ha:0 < a:=lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have ha1:a ≤ 1:=(min_le_right _ _).trans (min_le_left _ _)
  have haE:a ≤ ε/(2*D+1):=(min_le_right _ _).trans (min_le_right _ _)
  have h:= (le_div_iff₀ (by positivity : 0 < 2*D+1)).1 haE
  have h2:a^2 ≤ a:=by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  have h3:=mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*D+1)
  refine ⟨a,ha,min_le_left _ _,?_⟩
  change 2*(D*a^2)+a^2/2 ≤ ε
  nlinarith only [h,h3,sq_nonneg a]

theorem rwMulti_choose_global_loss {γ τ ε:ℝ}(hγ:0 < γ)(hτ:0 < τ)(hε:0 < ε)(l:ℕ):
    ∃ell:ℝ,0 < ell∧ell ≤ 1∧ell*((12^(l+1):ℕ):ℝ) ≤ γ*τ/4∧
      ell*((1+7*l:ℕ):ℝ) ≤ γ*τ/4∧ell*(7*l) ≤ ε:=by
  let L:ℝ:=max ((12^(l+1):ℕ):ℝ) ((1+7*l:ℕ):ℝ)
  have hL:0 < L:=lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let ell:=min (γ*τ/(4*L)) (min 1 (ε/(7*l+1)))
  have hell:0 < ell:=lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have h1:ell ≤ 1:=(min_le_right _ _).trans (min_le_left _ _)
  have h2:ell ≤ γ*τ/(4*L):=min_le_left _ _
  have h3:ell ≤ ε/(7*l+1):=(min_le_right _ _).trans (min_le_right _ _)
  have H:ell*L ≤ γ*τ/4:=by linarith [(le_div_iff₀ (by positivity : 0 < 4*L)).1 h2]
  have H1:ell*((12^(l+1):ℕ):ℝ) ≤ ell*L:=mul_le_mul_of_nonneg_left (le_max_left _ _) hell.le
  have H2:ell*((1+7*l:ℕ):ℝ) ≤ ell*L:=mul_le_mul_of_nonneg_left (le_max_right _ _) hell.le
  have H3:ell*(7*l+1) ≤ ε:=(le_div_iff₀ (by positivity : 0 < 7*(l:ℝ)+1)).1 h3
  exact ⟨ell,hell,h1,H1.trans H,H2.trans H,by linarith⟩

theorem rwMulti_choose_uniform_width {ρ:ℝ}(hρ:0 < ρ):
    ∃T:ℕ,0 < T∧((2*(2*T+1):ℕ):ℝ) ≤ (delta T)^(-ρ):=by
  obtain ⟨N,H⟩:=dyadic_poly_eventual hρ 6 (by norm_num) 1
  let T:=max N 1
  have hT:0 < T:=by dsimp[T];omega
  refine ⟨T,hT,?_⟩
  calc
    _ ≤ 6*((T:ℝ)+3)^1:=by push_cast;ring_nf;linarith
    _ ≤ _:=H T (le_max_left _ _)

end
end R532.OS29
