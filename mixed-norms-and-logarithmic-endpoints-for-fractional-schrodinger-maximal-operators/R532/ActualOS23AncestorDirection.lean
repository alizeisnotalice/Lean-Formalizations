module
public import R532.ActualOS23ProjectionSigned

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open R532.OS23
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2500000

def os23SlopeReal (k:ℕ)(z:ℤ):ℝ:=delta k*z

theorem os23_slopeReal_inj (k:ℕ):Function.Injective (os23SlopeReal k):=by
  intro a b h
  unfold os23SlopeReal at h
  exact_mod_cast (mul_left_cancel₀ (delta_pos k).ne' h)

theorem os23_ancestor_direction_nc {n k:ℕ}{s A:ℝ}(hk : k ≤ n) (hs : 0 ≤ s) (hA : 0 ≤ A)
    (R:Finset TubeLabel)(H:ℕ)(hH:0<H)(hNC:slopeNC (delta n) s A R)
    (hUniform:∀z∈R.image (os23Ancestor n k),(R.filter fun T=>os23Ancestor n k T=z).card=H):
    lineNC (delta k) s (2^s*A) ((R.image (os23Ancestor n k)).image (os23SlopeReal k)):=by
  let I:=R.image (os23Ancestor n k)
  let E:=I.image (os23SlopeReal k)
  let f:=os23Ancestor n k
  have hRc:R.card=H*I.card:=by
    rw [Finset.card_eq_sum_card_image f R]
    calc
      _ = ∑_z∈I,H:=Finset.sum_congr rfl hUniform
      _ = _:=by simp [mul_comm]
  intro u r hr
  have hrp:0<r:=(delta_pos k).trans_le hr
  let F:=I.filter fun z=>|os23SlopeReal k z-u|≤r
  let S:=R.filter fun T=>f T∈F
  have he:S.image f=F:=by
    ext z
    constructor
    · intro hz
      obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hT).2
    · intro hz
      obtain ⟨T,hT,he⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hz).1
      exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hT,by change os23Ancestor n k T∈F; rwa [he]⟩,he⟩
  have hFib:∀z∈F,S.filter (fun T=>f T=z)=R.filter (fun T=>f T=z):=by
    intro z hz
    ext T; simp only [S,Finset.mem_filter]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ hz⟩,h.2⟩⟩
  have hSc:S.card=H*F.card:=by
    rw [Finset.card_eq_sum_card_image f S,he]
    calc
      _ = ∑_z∈F,H:=Finset.sum_congr rfl fun z hz=>by rw [hFib z hz,hUniform z (Finset.mem_filter.mp hz).1]
      _ = _:=by simp [mul_comm]
  have hsub:S⊆R.filter (fun T=>|gridX (delta n) T-u|≤2*r):=by
    intro T hT
    obtain ⟨hTR,hTF⟩:=Finset.mem_filter.mp hT
    have hD:=offsets_general k (n-k) T
    rw [show k+(n-k)=n by omega] at hD
    have hh:|gridX (delta n) T-os23SlopeReal k (f T)|≤delta k:=by
      change |gridX (delta n) T-gridX (delta k) (coarseLabel (n-k) T)|≤delta k
      rw [abs_of_nonneg hD.1]
      exact hD.2.1.le
    have hF:|os23SlopeReal k (f T)-u|≤r:=(Finset.mem_filter.mp hTF).2
    refine Finset.mem_filter.mpr ⟨hTR,?_⟩
    rw [show gridX (delta n) T-u= (gridX (delta n) T-os23SlopeReal k (f T))+(os23SlopeReal k (f T)-u) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hδ:delta n≤delta k:=by rw [show n=k+(n-k) by omega];exact delta_add_le_left _ _
  have hB:((S.card:ℝ))≤A*(2*r)^s*R.card:=
    (by exact_mod_cast Finset.card_le_card hsub : (S.card:ℝ)≤(R.filter (fun T=>|gridX (delta n) T-u|≤2*r)).card).trans (hNC u (2*r) (by linarith))
  have hC:(H:ℝ)*F.card≤A*(2*r)^s*((H:ℝ)*I.card):=by rw [hSc,hRc,Nat.cast_mul,Nat.cast_mul] at hB;exact hB
  have hH':0<(H:ℝ):=by exact_mod_cast hH
  have hD:(F.card:ℝ)≤(2^s*A)*r^s*I.card:=by
    apply (mul_le_mul_iff_of_pos_left hH').mp
    rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hrp.le] at hC
    exact hC.trans_eq (by ring)
  have hEF:E.filter (fun z=>|z-u|≤r)=F.image (os23SlopeReal k):=by
    ext z
    simp only [E,F,Finset.mem_filter,Finset.mem_image]
    exact ⟨fun ⟨⟨a,ha,he⟩,h⟩=>⟨a,⟨ha,he.symm ▸ h⟩,he⟩,
      fun ⟨a,⟨ha,h⟩,he⟩=>⟨⟨a,ha,he⟩,he ▸ h⟩⟩
  change ((E.filter _).card:ℝ)≤_
  rw [hEF,Finset.card_image_of_injective _ (os23_slopeReal_inj k)]
  change (F.card:ℝ)≤(2^s*A)*r^s*E.card
  rw [show E.card=I.card from Finset.card_image_of_injective _ (os23_slopeReal_inj k)]
  exact hD

end
end R532.OS29
