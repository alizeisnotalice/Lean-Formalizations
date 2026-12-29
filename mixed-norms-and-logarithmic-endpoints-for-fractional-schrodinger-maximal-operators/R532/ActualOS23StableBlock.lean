module
public import R532.ActualOS23ProjectionTubeCount

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open R532.OS23
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2300000

/-- Exact local ratio at a stable slope-ancestor block, using the positive
projection theorem through its signed receiver. Each good direction counts
disjoint genuine tube labels. -/
theorem os23_stable_block {n M:ℕ}{s t A C σ e W N K L A₀:ℝ}
    (h:os23SignedProjectionAt n s t σ e W)
    (hM:0<M)(hC:0≤C)(hN:0<N)(hK:0<K)(hL:0<L)(hA₀:0≤A₀)
    (D:NiceConfig n s A C M)(hReg:regularCover n t ((delta n)^(-e)) D.P)
    (I:Finset ℤ)(hI:I.Nonempty)(hIbox:∀z∈I,|os23SlopeReal n z|≤1)
    (hINC:lineNC (delta n) s A₀ (I.image (os23SlopeReal n)))
    (hSub:∀p∈D.P,(D.rows p).image Prod.fst⊆I)
    (hRows:∀p∈D.P,N/K≤((D.rows p).image Prod.fst).card)
    (hStable:(I.card:ℝ)≤L*N)
    (hAabsorb:4*K*L*A₀≤(delta n)^(-e))
    (hMass:(delta n)^(-t+e)≤(D.P.card:ℝ)/(4*K*L))(hW:2*C≤W):
    (D.P.card:ℝ)/(16*K^2*L^2*(2*C+1)*(delta n)^(-σ))≤(D.U.card:ℝ)/M:=by
  let R:=fun p=>(D.rows p).image Prod.fst
  obtain ⟨E,hE,hEp,hEcard,hPop⟩:=os23_popular_directions D.P D.P_pos I hI R hN hK hL hSub hRows hStable
  let f:=fun z:ℤ=> -os23SlopeReal n z
  have hf:Function.Injective f:=neg_injective.comp (os23_slopeReal_inj n)
  let X:=E.image f
  have hXc:X.card=E.card:=Finset.card_image_of_injective _ hf
  have hXbox:∀θ∈X,|θ|≤1:=by
    intro θ hθ
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hθ
    simpa [f] using hIbox z (hE hz)
  have hXgrid:∀θ∈X,∃k:ℤ,θ=delta n*k:=by
    intro θ hθ
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hθ
    exact ⟨-z,by simp [f,os23SlopeReal]⟩
  have hXm:((I.image (os23SlopeReal n)).card:ℝ)≤2*K*L*((E.image (os23SlopeReal n)).card:ℝ):=by
    simpa only [Finset.card_image_of_injective _ (os23_slopeReal_inj n)] using hEcard
  have hXnc:lineNC (delta n) s ((delta n)^(-e)/2) X:=by
    have hh:=os23_lineNC_neg (os23_lineNC_subset (delta_pos n) hA₀ (Finset.image_subset_image hE) hXm hINC)
    rw [Finset.image_image] at hh
    apply lineNC_enlarge (delta_pos n) _ hh
    linarith [hAabsorb]
  have hBox:∀p∈D.P.image Prod.swap,inBox n p:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨h1,h2,h3,h4⟩:=D.P_box q hq
    exact ⟨h3,h4,h1,h2⟩
  obtain ⟨Y,hY,hYm,hYg⟩:=os23_projection_many h (D.P.image Prod.swap) (D.P_pos.image _) hBox
     (os23_swap_regular hReg) X (hEp.image _) hXbox hXgrid hXnc
  let S:=E.filter fun z=>f z∈Y
  have hSY:S.image f=Y:=by
    ext θ
    constructor
    · intro hθ
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hθ
      exact (Finset.mem_filter.mp hz).2
    · intro hθ
      obtain ⟨z,hz,he⟩:=Finset.mem_image.mp (hY hθ)
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,by rwa [he]⟩,he⟩
  have hSc:S.card=Y.card:=by rw [←hSY,Finset.card_image_of_injective _ hf]
  have hSm:(I.card:ℝ)≤4*K*L*S.card:=by
    rw [←hXc] at hEcard
    have hh:(X.card:ℝ)≤2*Y.card:=by linarith
    calc
      _ ≤ 2*K*L*X.card:=hEcard
      _ ≤ 2*K*L*(2*Y.card):=by gcongr
      _ = _:=by rw [hSc];ring
  let c:ℝ:=(D.P.card:ℝ)/(2*K*L)
  have hCount:∀z∈S,c/2≤((D.U.filter fun T=>T.1=z).card:ℝ)*(delta n)^(-σ):=by
    intro z hz
    have hEz: z∈E:=(Finset.mem_filter.mp hz).1
    have hzY:f z∈Y:=(Finset.mem_filter.mp hz).2
    apply os23_good_direction_tube_count D hW z c (hPop z hEz)
    refine (hYg (f z) hzY).le.trans ?_
    change _ ≤ (D.P.card:ℝ)/(2*K*L)/2
    exact hMass.trans_eq (by ring)
  have hSum:∑z∈S,((D.U.filter fun T=>T.1=z).card:ℝ)≤D.U.card:=by
    have hSsub:S⊆D.U.image Prod.fst:=by
      intro z hz
      have hPopz:=hPop z (Finset.mem_filter.mp hz).1
      have hPC:0<(D.P.card:ℝ):=by exact_mod_cast D.P_pos.card_pos
      have hPos:0<((fiber D.P R z).card:ℝ):=(by positivity : 0<(D.P.card:ℝ)/(2*K*L)).trans_le hPopz
      obtain ⟨p,hp⟩:=Finset.card_pos.mp (by exact_mod_cast hPos : 0<(fiber D.P R z).card)
      have hp':p∈D.P ∧ z∈R p:=by simpa [fiber] using hp
      obtain ⟨T,hT,hTz⟩:=Finset.mem_image.mp hp'.2
      exact Finset.mem_image.mpr ⟨T,D.row_sub p hp'.1 hT,hTz⟩
    calc
      _ ≤ ∑z∈D.U.image Prod.fst,((D.U.filter fun T=>T.1=z).card:ℝ):=Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _=>by positivity)
      _ = _:=by exact_mod_cast (Finset.card_eq_sum_card_image Prod.fst D.U).symm
  have hU:(S.card:ℝ)*(c/2)≤D.U.card*(delta n)^(-σ):=by
    calc
      _ = ∑_z∈S,c/2:=by simp
      _ ≤ ∑z∈S,((D.U.filter fun T=>T.1=z).card:ℝ)*(delta n)^(-σ):=Finset.sum_le_sum hCount
      _ = (∑z∈S,((D.U.filter fun T=>T.1=z).card:ℝ))*(delta n)^(-σ):=by rw [Finset.sum_mul]
      _ ≤ _:=mul_le_mul_of_nonneg_right hSum (Real.rpow_nonneg (delta_pos n).le _)
  obtain ⟨p,hp⟩:=D.P_pos
  have hMR:(M:ℝ)≤(2*C+1)*I.card:=by
    rw [←D.row_card p hp]
    exact (tube_card_from_slopes (delta_pos n) hC p (D.rows p) (fun T hT=>(D.row_inc p hp T hT).1)).trans
       (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card (hSub p hp)) (by positivity))
  have hMI:(M:ℝ)≤(2*C+1)*(4*K*L*S.card):=hMR.trans (mul_le_mul_of_nonneg_left hSm (by positivity))
  have hB:0<(16*K^2*L^2*(2*C+1)*(delta n)^(-σ)):=mul_pos (by positivity) (Real.rpow_pos_of_pos (delta_pos n) _)
  have hMP:0<(M:ℝ):=by exact_mod_cast hM
  apply (div_le_div_iff₀ hB hMP).2
  have hCpos:0≤c/2:=by dsimp [c];positivity
  calc
    _ ≤ (D.P.card:ℝ)*((2*C+1)*(4*K*L*S.card)):=mul_le_mul_of_nonneg_left hMI (by positivity)
    _ = (16*K^2*L^2*(2*C+1))*((S.card:ℝ)*(c/2)):=by dsimp [c];field_simp <;> ring
    _ ≤ (16*K^2*L^2*(2*C+1))*(D.U.card*(delta n)^(-σ)):=mul_le_mul_of_nonneg_left hU (by positivity)
    _ = _:=by ring

end
end R532.OS29
