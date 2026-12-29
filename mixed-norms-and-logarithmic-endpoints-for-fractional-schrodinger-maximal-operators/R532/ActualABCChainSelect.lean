module
public import R532.ActualABCChain
@[expose] public section
namespace R532
open Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 1800000
variable {G:Type*}[AddCommGroup G]
variable {A B:Finset G}{τ ν:ℝ}{J:ℕ}

theorem abc_chain_F_nonempty (P:ABCChain A B τ ν J)(hν:0<ν)(j:ℕ)(hj:j<J):(P.F j).Nonempty:=by
  have hp:0<((P.S j).card:ℝ):=by exact_mod_cast (P.nonempty j hj.le).card_pos
  exact Finset.card_pos.mp (by exact_mod_cast ((show 0<ν*((P.S j).card:ℝ)^2 by positivity).trans_le (P.dense j hj)))

theorem abc_chain_step_lower (P:ABCChain A B τ ν J)(j:ℕ)(hj:j<J):
    ν*((P.S j).card:ℝ)≤(P.S (j+1)).card:=by
  rw[P.next j hj]
  exact abc_diff_image_lower (P.S j) (P.nonempty j hj.le) (P.F j) (P.graph j hj) (P.dense j hj)

theorem abc_chain_lower (P:ABCChain A B τ ν J)(hν:0≤ν)(j:ℕ)(hj:j≤J):
    ν^j*(B.card:ℝ)≤(P.S j).card:=by
  induction j with
  |zero=>simp[P.zero]
  |succ j ih=>
    rw[pow_succ]
    calc
      _=ν*(ν^j*(B.card:ℝ)):=by ring
      _≤ν*((P.S j).card:ℝ):=mul_le_mul_of_nonneg_left (ih (by omega)) hν
      _≤_:=abc_chain_step_lower P j (by omega)

theorem abc_chain_upper (P:ABCChain A B τ ν J)(hA:A.Nonempty)(hτ:0<τ)
    (j:ℕ)(hj:j<J):
    ((P.S (j+1)).card:ℝ)≤(A.card:ℝ)/abcTau τ j:=by
  exact (by exact_mod_cast Finset.card_le_card (P.sym j hj):((P.S (j+1)).card:ℝ)≤(abcSym A (abcTau τ j)).card).trans (abcSym_card A hA (abcTau_pos hτ j))

/-- If the final symmetry set cannot have the hypothesized repeated
growth, an actual positive-index graph has small relative image. -/
theorem abc_chain_small_growth (P:ABCChain A B τ ν (J+1))(hA:A.Nonempty)
    (hB:B.Nonempty)(hτ:0<τ)(hν:0<ν){L:ℝ}(hL:0<L)(hJ:0<J)
    (hSize:(A.card:ℝ)/abcTau τ J≤L^J*ν*B.card):
    ∃j,0<j∧j≤J∧((P.S (j+1)).card:ℝ)≤L*((P.S j).card:ℝ):=by
  by_contra hn
  push_neg at hn
  have hG:∀j≤J,0<j→ L^j*((P.S 1).card:ℝ)<(P.S (j+1)).card:=by
    intro j hj hpos
    induction j with
    |zero=>omega
    |succ j ih=>
      by_cases hj0:j=0
      · subst j
        simpa using hn 1 (by omega) hj
      · rw[pow_succ]
        calc
          _=L*(L^j*((P.S 1).card:ℝ)):=by ring
          _<L*((P.S (j+1)).card:ℝ):=mul_lt_mul_of_pos_left (ih (by omega) (by omega)) hL
          _<_:=hn (j+1) (by omega) hj
  have hLast:=hG J le_rfl hJ
  have hFirst:=abc_chain_step_lower P 0 (by omega)
  rw[P.zero] at hFirst
  have hUpper:=abc_chain_upper P hA hτ J (by omega)
  have hLo:L^J*ν*B.card≤L^J*((P.S 1).card:ℝ):=by
    rw[mul_assoc]
    exact mul_le_mul_of_nonneg_left hFirst (by positivity)
  exact (not_lt_of_ge (hUpper.trans (hSize.trans hLo))) hLast

/-- Every chain graph back-propagates the coverage of one translate
through the actual uniform fibers, using no independence assumption. -/
theorem abc_chain_back (P:ABCChain A B τ ν J)(hν:0<ν)(j:ℕ)(hj:j≤J)
    (U:Finset G){q:ℝ}(hq:0≤q)(x:G)
    (hCover:q*((P.S j).card:ℝ)≤((P.S j∩(U+{x})).card:ℝ)):
    ∃y:G,(ν/2)^j*q*(B.card:ℝ)≤((B∩(U+{y})).card:ℝ):=by
  induction j generalizing q x with
  |zero=>exact ⟨x,by simpa[P.zero] using hCover⟩
  |succ j ih=>
    rw[P.next j (by omega)] at hCover
    have hUni:=P.uniform j (by omega)
    rw[P.next j (by omega)] at hUni
    obtain ⟨y,hy⟩:=abc_uniform_back (P.S j) U (P.nonempty j (by omega)) (P.F j)
      (P.graph j (by omega)) (abc_chain_F_nonempty P hν j (by omega))
      hν.le hq (P.dense j (by omega)) hUni x hCover
    have hy':(ν*q/2)*((P.S j).card:ℝ)≤((P.S j∩(U+{y})).card:ℝ):=by linarith only[hy]
    obtain ⟨z,hz⟩:=ih (by omega) (by positivity:0≤ν*q/2) y hy'
    refine ⟨z,?_⟩
    convert hz using 1
    rw[pow_succ]
    ring
end
end R532
