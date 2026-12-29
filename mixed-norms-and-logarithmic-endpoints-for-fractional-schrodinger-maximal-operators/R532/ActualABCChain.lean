module
public import R532.ActualABCPopularCover
@[expose] public section
namespace R532
open Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 1800000
variable {G:Type*}[AddCommGroup G]

def abcTau (τ:ℝ):ℕ→ℝ
  | 0 =>τ
  | n+1 =>(abcTau τ n)^2/2

theorem abcTau_pos {τ:ℝ}(hτ:0<τ)(j:ℕ):0<abcTau τ j:=by
  induction j with
  |zero=>exact hτ
  |succ j ih=>rw[abcTau];positivity

theorem abcTau_le_one {τ:ℝ}(hτ:0<τ)(hτ1:τ≤1)(j:ℕ):abcTau τ j≤1:=by
  induction j with
  |zero=>exact hτ1
  |succ j ih=>
    rw[abcTau]
    nlinarith only[pow_le_pow_left₀ (abcTau_pos hτ j).le ih 2]

theorem abcTau_antitone {τ:ℝ}(hτ:0<τ)(hτ1:τ≤1):Antitone (abcTau τ):=by
  apply antitone_nat_of_succ_le
  intro j
  rw[abcTau]
  have hj:=abcTau_pos hτ j
  have h1:=abcTau_le_one hτ hτ1 j
  nlinarith only[mul_nonneg hj.le (sub_nonneg.mpr h1),hj]

/-- Finite actual chain of original uniform difference graphs. B₀ is the
original B; Bⱼ, j>0, consists of actual popular symmetries of A. -/
structure ABCChain (A B:Finset G)(τ ν:ℝ)(J:ℕ) where
  S:ℕ→Finset G
  F:ℕ→Finset (G×G)
  zero:S 0=B
  nonempty:∀j≤J,(S j).Nonempty
  sym:∀j<J,S (j+1)⊆abcSym A (abcTau τ j)
  graph:∀j<J,F j⊆S j×ˢS j
  next:∀j<J,S (j+1)=abcDiffImage (F j)
  dense:∀j<J,ν*((S j).card:ℝ)^2≤(F j).card
  uniform:∀j<J,∀z∈S (j+1),((F j).card:ℝ)/(2*(S (j+1)).card)≤(abcDiffFiber (F j) z).card

theorem abc_chain_exists (A B:Finset G)(hA:A.Nonempty)(hB:B.Nonempty)
    {τ ν:ℝ}(hτ:0<τ)(hτ1:τ≤1)(hν:0<ν)
    (J:ℕ)
    (E:Finset (G×G))(hE:E⊆B×ˢB)(hEd:τ*(B.card:ℝ)^2≤E.card)
    (hEs:∀p∈E,p.1-p.2∈abcSym A τ)
    (hlog:∀j≤J,∀X:Finset G,
      (j=0∧X=B)∨(0<j∧(X.card:ℝ)≤(A.card:ℝ)/abcTau τ (j-1))→
      ν≤abcTau τ j/(Nat.log 2 X.card+1:ℕ)):
    Nonempty (ABCChain A B τ ν J):=by
  induction J with
  |zero=>
    exact ⟨⟨fun _ => B, fun _ => E, rfl, fun _ _ => hB,
      fun j hj => False.elim (Nat.not_lt_zero j hj), fun j hj => False.elim (Nat.not_lt_zero j hj),
      fun j hj => False.elim (Nat.not_lt_zero j hj), fun j hj => False.elim (Nat.not_lt_zero j hj),
      fun j hj => False.elim (Nat.not_lt_zero j hj)⟩⟩
  |succ J ih=>
    obtain ⟨P⟩:=ih (fun j hj X hX=>hlog j (by omega) X hX)
    let C:=P.S J
    have hCn:C.Nonempty:=P.nonempty J le_rfl
    have hCp:0<(C.card:ℝ):=by exact_mod_cast hCn.card_pos
    have hνC:ν≤abcTau τ J/(Nat.log 2 C.card+1:ℕ):=by
      apply hlog J (by omega) C
      by_cases hj:J=0
      · exact Or.inl ⟨hj,by exact (congrArg P.S hj).trans P.zero⟩
      · right
        refine ⟨Nat.pos_of_ne_zero hj,?_⟩
        have hJ:J-1<J:=by omega
        have hS:=P.sym (J-1) hJ
        rw[show J-1+1=J by omega] at hS
        exact (by exact_mod_cast Finset.card_le_card hS: (C.card:ℝ)≤(abcSym A (abcTau τ (J-1))).card).trans (abcSym_card A hA (abcTau_pos hτ _))
    have hEx:∃F⊆C×ˢC,F.Nonempty ∧ ν*(C.card:ℝ)^2≤F.card ∧
        abcDiffImage F⊆abcSym A (abcTau τ J) ∧
        ∀z∈abcDiffImage F,(F.card:ℝ)/(2*(abcDiffImage F).card)≤(abcDiffFiber F z).card:=by
      by_cases hj:J=0
      · have hc:C=B:=by exact (congrArg P.S hj).trans P.zero
        have hp:0<(B.card:ℝ):=by exact_mod_cast hB.card_pos
        have he:E.Nonempty:=Finset.card_pos.mp (by exact_mod_cast ((show 0<τ*(B.card:ℝ)^2 by positivity).trans_le hEd))
        obtain ⟨F,hFE,hFd,hFn,hFu⟩:=abc_diff_dyadic_uniform B E hE he
        refine ⟨F,by rw[hc];exact hFE.trans hE,hFn,?_,?_,hFu⟩
        · rw[hc]
          rw[hc,hj,abcTau] at hνC
          calc
            _≤τ/(Nat.log 2 B.card+1:ℕ)*(B.card:ℝ)^2:=mul_le_mul_of_nonneg_right hνC (sq_nonneg _)
            _=τ*(B.card:ℝ)^2/(Nat.log 2 B.card+1:ℕ):=by ring
            _≤(E.card:ℝ)/(Nat.log 2 B.card+1:ℕ):=div_le_div_of_nonneg_right hEd (by positivity)
            _≤_:=hFd
        · intro z hz
          obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
          rw[hj,abcTau]
          exact hEs p (hFE hp)
      · have hS:=P.sym (J-1) (by omega)
        rw[show J-1+1=J by omega] at hS
        obtain ⟨F,hF,hFn,hFd,hFs,hFu⟩:=abc_uniform_step A C hA hCn (abcTau_pos hτ (J-1)) (abcTau_le_one hτ hτ1 _) hS
        have he:abcTau τ J=(abcTau τ (J-1))^2/2:=by conv_lhs=>rw[show J=J-1+1 by omega];rw[abcTau]
        refine ⟨F,hF,hFn,?_,?_,hFu⟩
        · rw[he] at hνC
          exact (mul_le_mul_of_nonneg_right hνC (sq_nonneg _)).trans hFd
        · rwa[he]
    obtain ⟨F,hF,hFn,hFd,hFs,hFu⟩:=hEx
    let S':ℕ→Finset G:=fun j=>if j=J+1 then abcDiffImage F else P.S j
    let F':ℕ→Finset (G×G):=fun j=>if j=J then F else P.F j
    have hS':∀j≤J,S' j=P.S j:=by intro j hj;simp[S',show j≠J+1 by omega]
    have hF':∀j<J,F' j=P.F j:=by intro j hj;simp[F',show j≠J by omega]
    refine ⟨⟨S',F',(hS' 0 (Nat.zero_le _)).trans P.zero,?_,?_,?_,?_,?_,?_⟩⟩
    · intro j hj
      by_cases he:j=J+1
      · rw[he];simpa[S'] using abc_diff_image_nonempty F hFn
      · rw[hS' j (by omega)];exact P.nonempty j (by omega)
    all_goals
      intro j hj
      by_cases he:j=J
      · subst j
        simp only [S',F',if_pos rfl,show J≠J+1 by omega,if_false] at * <;> first | exact hFs | exact hF | rfl | exact hFd | exact hFu
      · have hlt:j<J:=by omega
        simp only[hS' j (by omega),hF' j hlt,hS' (j+1) (by omega)]
        first | exact P.sym j hlt | exact P.graph j hlt | exact P.next j hlt | exact P.dense j hlt | exact P.uniform j hlt
end
end R532
