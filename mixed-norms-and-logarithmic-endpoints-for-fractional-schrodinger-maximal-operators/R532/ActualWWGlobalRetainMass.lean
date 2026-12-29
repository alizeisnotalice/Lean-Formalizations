module
public import R532.ActualWWGlobalCSharpGain
public import R532.ActualWWGlobalCaseBRows

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

theorem wwGlobal_retain_full_rows {α β:Type*}[DecidableEq α][DecidableEq β]
    (P₀ P:Finset α)(hSub:P⊆P₀)(hP₀:P₀.Nonempty)(V:α→Finset β){M J:ℝ}
    (hM:0<M)(hJ:1 ≤ J)
    (hCard:∀p ∈ P,((V p).card:ℝ) ≤ M)
    (hMass:M*P₀.card ≤ J*∑p∈P,((V p).card:ℝ)):
    ∃P'⊆P,P'.Nonempty∧((P₀.card:ℝ)) ≤ 2*J*P'.card∧∀p ∈ P',M ≤ 2*J*((V p).card:ℝ):=by
  let P':=P.filter (fun p=>M ≤ 2*J*((V p).card:ℝ))
  let Q:=P.filter (fun p=>¬M ≤ 2*J*((V p).card:ℝ))
  have hJL:0<J:=by linarith
  have hSum:(∑p∈P',((V p).card:ℝ))+(∑p∈Q,((V p).card:ℝ))=∑p∈P,((V p).card:ℝ):=by
    rw [←Finset.sum_union]
    · congr 1;ext p;simp only [P',Q,Finset.mem_filter,Finset.mem_union];tauto
    · rw [Finset.disjoint_left];intro p hp hq;exact (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hp).2
  have hS':∑p∈P',((V p).card:ℝ) ≤ M*P'.card:=by
    calc
      _ ≤ ∑p∈P',M:=Finset.sum_le_sum (fun p hp=>hCard p (Finset.mem_filter.mp hp).1)
      _=_:=by simp [nsmul_eq_mul,mul_comm]
  have hQ':∑p∈Q,((V p).card:ℝ) ≤ (M/(2*J))*P₀.card:=by
    calc
      _ ≤ ∑p∈Q,M/(2*J):=Finset.sum_le_sum (fun p hp=>(le_div_iff₀ (by positivity)).mpr (by linarith only [(Finset.mem_filter.mp hp).2]))
      _=(M/(2*J))*Q.card:=by simp [nsmul_eq_mul,mul_comm]
      _ ≤ _:=mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.card_le_card ((Finset.filter_subset _ _).trans hSub) : Q.card ≤ P₀.card)) (by positivity)
  have H:=mul_le_mul_of_nonneg_left (add_le_add hS' hQ') hJL.le
  rw [hSum] at H
  have he:J*(M*P'.card+M/(2*J)*P₀.card)=M*(J*P'.card)+(M*P₀.card)/2:=by field_simp [hJL.ne'] <;> ring
  rw [he] at H
  have hPP:(P₀.card:ℝ) ≤ 2*J*P'.card:=by
    apply (mul_le_mul_iff_of_pos_left hM).mp
    nlinarith only [H,hMass]
  have hP':P'.Nonempty:=by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero,mul_zero] at hPP
    have h0:0<(P₀.card:ℝ):=by exact_mod_cast hP₀.card_pos
    linarith
  exact ⟨P',Finset.filter_subset _ _,hP',hPP,fun p hp=>(Finset.mem_filter.mp hp).2⟩

theorem wwGlobal_original_mass_transfer {d t Γ M N N' L c g A e U:ℝ}
    (hM:0 ≤ M)(hN:0 ≤ N)(hN':0 ≤ N')(hL:0<L)(hc:0 ≤ c)(hg:0 ≤ g)(hA:0<A)
    (hd:0<d)(hΓ:0<Γ)(hNmass:N ≤ L*N')
    (hRec:c*(g/A)*d^e*wwGlobalQuantity d t Γ M N' ≤ U):
    c*(g/(A*L))*d^e*wwGlobalQuantity d t Γ M N ≤ U:=by
  have H:wwGlobalQuantity d t Γ M N ≤ L*wwGlobalQuantity d t Γ M N':=by
    unfold wwGlobalQuantity
    exact (mul_le_mul_of_nonneg_left hNmass (Real.sqrt_nonneg _)).trans_eq (by ring)
  calc
    _ ≤ c*(g/(A*L))*d^e*(L*wwGlobalQuantity d t Γ M N'):=mul_le_mul_of_nonneg_left H (by positivity)
    _ = c*(g/A)*d^e*wwGlobalQuantity d t Γ M N':=by field_simp [hA.ne',hL.ne'] <;> ring
    _ ≤ _:=hRec

/-- Full original line mass and retained row mass are both charged
once, so a B/C receiver cannot silently replace the original number
of lines by the number left after mass selection. -/
theorem wwGlobal_global_transport_budget {L K G:ℝ}(hL:1 ≤ L)(hK:1 ≤ K)(hG:0 ≤ G):
    0 < (1440*K*L^2*(G+1)) ∧ L^3*(1440*K)^2*G ≤ (1440*K*L^2*(G+1))^2:=by
  have hL0:0<L:=by linarith
  have hK0:0<K:=by linarith
  have h1:L^3 ≤ L^4:=by
    have H:=mul_le_mul_of_nonneg_left hL (show 0 ≤ L^3 by positivity)
    nlinarith only [H]
  have h2:G ≤ (G+1)^2:=by nlinarith [sq_nonneg G]
  constructor
  · positivity
  · calc
      _ ≤ L^4*(1440*K)^2*(G+1)^2:=mul_le_mul (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) h2 hG (by positivity)
      _=_:=by ring

end
end R532.OS29
