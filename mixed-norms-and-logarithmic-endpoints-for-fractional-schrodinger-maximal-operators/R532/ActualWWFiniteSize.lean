module
public import R532.ActualWWLossLedger
public import R532.ActualWWNearParallelMultiplicity

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Exact finite count bounds needed for all logarithmic dyadic
pigeonholing losses. Original U is allowed to contain unused
labels; the bound is only asserted for the actual used family. -/
theorem ww_actual_finite_size {C₀:ℝ}(hC₀:0 ≤ C₀):
    ∃b₀:ℕ,∀n M:ℕ,∀s A C:ℝ,0 ≤ C → C ≤ C₀ → 
      ∀D:NiceConfig n s A C M,
      D.P.card ≤ 2^(2*n) ∧ M ≤ 2^(n+b₀) ∧ D.used.card ≤ 2^(3*n+b₀):=by
  obtain ⟨b,hb⟩:=exists_nat_gt (6*C₀+3)
  have hB:(6*C₀+3:ℝ) ≤ (2:ℝ)^b:= (hb.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=b)).le))
  refine ⟨b,?_⟩
  intro n M s A C hC hC' D
  have hP:D.P⊆R532.wwGridBlock (2^n) 0:=by
    intro p hp
    have HB:=D.P_box p hp
    simp only [R532.wwGridBlock,Finset.mem_product,Finset.mem_Ico,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_add,mul_one]
    simpa [inBox,gridBase,and_assoc] using HB
  have hPcard:D.P.card ≤ 2^(2*n):=by
    have H:=Finset.card_le_card hP
    rw[R532.wwGridBlock_card,←pow_mul,mul_comm n] at H
    exact H
  obtain ⟨p,hp⟩:=D.P_pos
  let S:=(D.rows p).image Prod.fst
  have hS:(S.card:ℝ) ≤ 2/(delta n)+1:=by
    have H := integer_interval_count (delta n) (delta_pos n) 0 1 (by norm_num) S
    simp only [mul_one] at H
    apply H
    intro a ha
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp ha
    simpa[gridX] using (D.row_inc p hp T hT).2
  have hM:((M:ℝ)) ≤ (2*C+1)*S.card:=by
    have HH:=tube_card_from_slopes (delta_pos n) hC p (D.rows p) (fun T hT=>(D.row_inc p hp T hT).1)
    rw[D.row_card p hp] at HH;exact HH
  have hD:=delta_pos n
  have hD1:=delta_le_one n
  have hInv:1/delta n=(2:ℝ)^n:=by
    apply (div_eq_iff hD.ne').2
    rw[mul_comm,delta_mul_pow]
  have hReal:(M:ℝ) ≤ (2:ℝ)^(n+b):=by
    calc
      _ ≤ (2*C+1)*(2/delta n+1):=hM.trans (mul_le_mul_of_nonneg_left hS (by positivity))
      _ ≤ (6*C₀+3)*(1/delta n):=by
        apply (le_of_mul_le_mul_right ?_ hD)
        field_simp[hD.ne']
        nlinarith [mul_le_mul_of_nonneg_left hD1 (show 0 ≤ 2*C+1 by positivity)]
      _ ≤ (2:ℝ)^b*(2:ℝ)^n:=by rw[hInv];exact mul_le_mul_of_nonneg_right hB (by positivity)
      _=_:=by rw[←pow_add,add_comm]
  have hMc:M ≤ 2^(n+b):=by exact_mod_cast hReal
  have hU:D.used.card ≤ D.P.card*M:=by
    unfold NiceConfig.used
    exact Finset.card_biUnion_le.trans (by rw[Finset.sum_const_nat (D.row_card)])
  refine ⟨hPcard,hMc,?_⟩
  exact (hU.trans (Nat.mul_le_mul hPcard hMc)).trans_eq (by rw[←pow_add];congr 1;omega)

theorem ww_actual_finite_logs {C₀:ℝ}(hC₀:0 ≤ C₀):
    ∃b₀:ℕ,∀n M:ℕ,∀s A C:ℝ,0 ≤ C → C ≤ C₀ → 
      ∀D:NiceConfig n s A C M,
      Nat.log 2 D.P.card ≤ 2*n ∧ Nat.log 2 M ≤ n+b₀ ∧ Nat.log 2 D.used.card ≤ 3*n+b₀:=by
  obtain ⟨b,H⟩:=ww_actual_finite_size hC₀
  refine ⟨b,?_⟩
  intro n M s A C hC hC' D
  obtain ⟨hP,hM,hU⟩:=H n M s A C hC hC' D
  exact ⟨(Nat.log_mono_right hP).trans_eq (Nat.log_pow (by norm_num) _),
    (Nat.log_mono_right hM).trans_eq (Nat.log_pow (by norm_num) _),
    (Nat.log_mono_right hU).trans_eq (Nat.log_pow (by norm_num) _)⟩

end
end R532.OS29
