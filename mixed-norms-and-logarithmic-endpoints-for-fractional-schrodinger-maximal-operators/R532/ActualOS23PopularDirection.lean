module
public import R532.ActualOS23AncestorDirection

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open R532.OS23
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1900000

/-- A stable ancestor block supplies a large slope family each of whose
slopes actually occurs in a dense set of local rows. -/
theorem os23_popular_directions {α β:Type*}
    (P:Finset α)(hP:P.Nonempty)(I:Finset β)(hI:I.Nonempty)(R:α→Finset β)
    {N K L:ℝ}(hN:0<N)(hK:0<K)(hL:0<L)
    (hSub:∀p∈P,R p⊆I)(hRows:∀p∈P,N/K≤(R p).card)
    (hStable:(I.card:ℝ)≤L*N):
    ∃ E⊆I,E.Nonempty ∧ (I.card:ℝ)≤2*K*L*E.card ∧
      ∀z∈E,((P.card:ℝ)/(2*K*L))≤(fiber P R z).card:=by
  let w:=fun z=>((fiber P R z).card:ℝ)
  have hPc:0<(P.card:ℝ):=by exact_mod_cast hP.card_pos
  have hIc:0<(I.card:ℝ):=by exact_mod_cast hI.card_pos
  have hl:0<N/K*(P.card:ℝ)/I.card:=by positivity
  have hSum:∑z∈I,w z=∑p∈P,((R p).card:ℝ):=fiber_card_sum P I R hSub
  have hLow:N/K*P.card≤∑z∈I,w z:=by
    rw [hSum]
    simpa [nsmul_eq_mul,mul_comm] using (Finset.sum_le_sum (s:=P) (f:=fun _=>N/K)
      (g:=fun p=>((R p).card:ℝ)) hRows)
  have hAvg:(N/K*P.card/I.card)*I.card≤∑z∈I,w z:=by
    rw [div_mul_cancel₀ _ hIc.ne']
    exact hLow
  obtain ⟨E,hE,hEp,hEm,hEr⟩:=rich_points I hI w hl hPc
    (fun z hz=>⟨by dsimp [w]; positivity,by dsimp [w,fiber];exact_mod_cast Finset.card_filter_le _ _⟩) hAvg
  have hEm':N/(2*K)≤E.card:=by
    have he:N/K*P.card/I.card*I.card/(2*P.card)=N/(2*K):=by rw [div_mul_cancel₀ _ hIc.ne'];field_simp <;> ring
    rwa [he] at hEm
  have hEc:(I.card:ℝ)≤2*K*L*E.card:=by
    have hh:N≤E.card*(2*K):=(div_le_iff₀ (by positivity)).mp hEm'
    calc
      _ ≤ L*N:=hStable
      _ ≤ L*(E.card*(2*K)):=by gcongr
      _ = _:=by ring
  refine ⟨E,hE,hEp,hEc,?_⟩
  intro z hz
  have hBound:N/K*P.card/I.card/2≥P.card/(2*K*L):=by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    apply (le_div_iff₀ hIc).2
    have hh:(P.card:ℝ)/(2*K*L)*2*I.card≤(P.card:ℝ)/(2*K*L)*2*(L*N):=by gcongr
    exact hh.trans_eq (by field_simp <;> ring)
  exact hBound.trans (hEr z hz)

end
end R532.OS29
