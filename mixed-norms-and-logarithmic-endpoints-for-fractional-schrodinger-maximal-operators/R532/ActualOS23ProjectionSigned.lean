module
public import R532.ActualOS23ProjectionReflection

@[expose] public section
namespace R532.OS23
open Set Finset Filter
open R532.OS29
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2500000

/-- Positive-angle projection property in the exact OS23 convention.
The signed receiver below consumes this statement, not a projection conclusion
on the signed input. -/
def os23PositiveProjectionAt (n:ℕ)(s t σ e W:ℝ):Prop:=
  ∀P:Finset GridPoint,P.Nonempty → (∀p∈P,inBox n p) → regularCover n t ((delta n)^(-e)) P →
  ∀E:Finset ℝ,E.Nonempty → (∀θ∈E,0≤θ∧θ<1) → (∀θ∈E,∃k:ℤ,θ=delta n*k) →
    lineNC (delta n) s ((delta n)^(-e)) E →
    ∃θ∈E,((projectionHigh n θ W ((delta n)^(-σ)) P).card:ℝ)<(delta n)^(-t+e)

def os23SignedProjectionAt (n:ℕ)(s t σ e W:ℝ):Prop:=
  ∀P:Finset GridPoint,P.Nonempty → (∀p∈P,inBox n p) → regularCover n t ((delta n)^(-e)) P →
  ∀E:Finset ℝ,E.Nonempty → (∀θ∈E,|θ|≤1) → (∀θ∈E,∃k:ℤ,θ=delta n*k) →
    lineNC (delta n) s ((delta n)^(-e)) E →
    ∃θ∈E,((projectionHigh n θ W ((delta n)^(-σ)) P).card:ℝ)<(delta n)^(-t+e)

theorem os23_lineNC_subset {d s A B:ℝ}{E F:Finset ℝ}(hd:0<d)(hA:0≤A)
    (hF:F⊆E)(hMass:(E.card:ℝ)≤B*F.card)(hNC:lineNC d s A E):
    lineNC d s (A*B) F:=by
  intro u r hr
  have hrp:0<r:=hd.trans_le hr
  calc
    _ ≤ ((E.filter fun x=>|x-u|≤r).card:ℝ):=by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hF)
    _ ≤ A*r^s*E.card:=hNC u r hr
    _ ≤ A*r^s*(B*F.card):=by gcongr
    _ = _:=by ring

theorem os23_lineNC_neg {d s A:ℝ}{E:Finset ℝ}(hNC:lineNC d s A E):
    lineNC d s A (E.image Neg.neg):=by
  intro u r hr
  have he:(E.image Neg.neg).filter (fun x=>|x-u|≤r)=(E.filter fun x=>|x-(-u)|≤r).image Neg.neg:=by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,hzu⟩:=Finset.mem_filter.mp hz
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,?_⟩,rfl⟩
      rw [show x-(-u)=-((-x)-u) by ring,abs_neg]
      exact hzu
    · intro hz
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨hx,hxu⟩:=Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hx,?_⟩
      rwa [show -x-u=-(x-(-u)) by ring,abs_neg]
  rw [he,Finset.card_image_of_injective _ neg_injective,Finset.card_image_of_injective _ neg_injective]
  exact hNC (-u) r hr

theorem os23_signed_angle_half {n:ℕ}{s e:ℝ}(hEnd:(delta n)^(-e)*(delta n)^s≤1/4)
    (E:Finset ℝ)(hE:E.Nonempty)(hBox:∀θ∈E,|θ|≤1)(hNC:lineNC (delta n) s ((delta n)^(-e)) E):
    ∃ F⊆E,F.Nonempty ∧ (E.card:ℝ)≤4*F.card ∧
      ((∀θ∈F,0≤θ∧θ<1) ∨ (∀θ∈F,-1<θ∧θ<0)):=by
  let P:=E.filter fun θ=>0≤θ∧θ<1
  let Q:=E.filter fun θ=>-1<θ∧θ<0
  let X:=E.filter fun θ=>θ=1
  let Y:=E.filter fun θ=>θ=(-1)
  have hX:(X.card:ℝ)≤(E.card:ℝ)/4:=by
    have hh:=hNC 1 (delta n) le_rfl
    calc
      _ ≤ ((E.filter fun θ=>|θ-1|≤delta n).card:ℝ):=by
        apply Nat.cast_le.mpr;apply Finset.card_le_card
        intro θ hθ
        obtain ⟨hθ,hhθ⟩:=Finset.mem_filter.mp hθ
        exact Finset.mem_filter.mpr ⟨hθ,by rw [hhθ,sub_self,abs_zero];exact (delta_pos n).le⟩
      _ ≤ (delta n)^(-e)*(delta n)^s*E.card:=hh
      _ ≤ _:=by nlinarith [mul_le_mul_of_nonneg_right hEnd (show 0≤(E.card:ℝ) by positivity)]
  have hY:(Y.card:ℝ)≤(E.card:ℝ)/4:=by
    have hh:=hNC (-1) (delta n) le_rfl
    calc
      _ ≤ ((E.filter fun θ=>|θ-(-1)|≤delta n).card:ℝ):=by
        apply Nat.cast_le.mpr;apply Finset.card_le_card
        intro θ hθ
        obtain ⟨hθ,hhθ⟩:=Finset.mem_filter.mp hθ
        exact Finset.mem_filter.mpr ⟨hθ,by rw [hhθ,sub_self,abs_zero];exact (delta_pos n).le⟩
      _ ≤ (delta n)^(-e)*(delta n)^s*E.card:=hh
      _ ≤ _:=by nlinarith [mul_le_mul_of_nonneg_right hEnd (show 0≤(E.card:ℝ) by positivity)]
  have hUnion:E⊆P∪Q∪X∪Y:=by
    intro θ hθ
    have hh:=abs_le.mp (hBox θ hθ)
    simp only [P,Q,X,Y,Finset.mem_union,Finset.mem_filter,hθ,true_and]
    rcases le_or_gt 0 θ with h|h <;> rcases lt_or_eq_of_le hh.2 with hu|hu <;> rcases lt_or_eq_of_le hh.1 with hl|hl <;> tauto
  have hEcard:(E.card:ℝ)≤(P.card:ℝ)+(Q.card:ℝ)+(X.card:ℝ)+Y.card:=by
    exact_mod_cast (Finset.card_le_card hUnion).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have hPos:0<(E.card:ℝ):=by exact_mod_cast hE.card_pos
  by_cases h:P.card≤Q.card
  · have h' : (P.card:ℝ)≤Q.card:=by exact_mod_cast h
    have hC:(E.card:ℝ)≤4*Q.card:=by linarith
    have hp:Q.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (show 0<(Q.card:ℝ) by linarith))
    exact ⟨Q,Finset.filter_subset _ _,hp,hC,Or.inr fun θ hθ=>(Finset.mem_filter.mp hθ).2⟩
  · have h' : (Q.card:ℝ)≤P.card:=by exact_mod_cast (le_of_not_ge h)
    have hC:(E.card:ℝ)≤4*P.card:=by linarith
    have hp:P.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (show 0<(P.card:ℝ) by linarith))
    exact ⟨P,Finset.filter_subset _ _,hp,hC,Or.inl fun θ hθ=>(Finset.mem_filter.mp hθ).2⟩

theorem os23_signed_projection_at {n:ℕ}{s t σ e e' W:ℝ}
    (he:e'≤e)(hEnd:(delta n)^(-e')*(delta n)^s≤1/4)
    (hAbsorb:4*(delta n)^(-e')≤(delta n)^(-e))
    (h:os23PositiveProjectionAt n s t σ e W):
    os23SignedProjectionAt n s t σ e' W:=by
  intro P hP hBox hReg E hE hEbox hGrid hNC
  have hReg':regularCover n t ((delta n)^(-e)) P:=regular_cover_enlarge
    (Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith)) hReg
  have hLoss:(delta n)^(-t+e)≤(delta n)^(-t+e'):=Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith)
  obtain ⟨F,hF,hFp,hFM,hSides⟩:=os23_signed_angle_half hEnd E hE hEbox hNC
  have hNC':lineNC (delta n) s ((delta n)^(-e)) F:=by
    apply lineNC_enlarge (delta_pos n) _ (os23_lineNC_subset (delta_pos n) (Real.rpow_nonneg (delta_pos n).le _) hF hFM hNC)
    simpa [mul_comm] using hAbsorb
  rcases hSides with hPos|hNeg
  · obtain ⟨θ,hθ,hHigh⟩:=h P hP hBox hReg' F hFp hPos (fun θ hθ=>hGrid θ (hF hθ)) hNC'
    exact ⟨θ,hF hθ,hHigh.trans_le hLoss⟩
  · let R:=P.image (os23Reflect n)
    let G:=F.image Neg.neg
    have hGgrid:∀θ∈G,∃k:ℤ,θ=delta n*k:=by
      intro θ hθ
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hθ
      obtain ⟨k,hk⟩:=hGrid x (hF hx)
      exact ⟨-k,by simp only [hk,Int.cast_neg];ring⟩
    have hGbox:∀θ∈G,0≤θ∧θ<1:=by
      intro θ hθ
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hθ
      exact ⟨by simpa using (hNeg x hx).2.le,by change -x<1;linarith [(hNeg x hx).1]⟩
    have hRbox:∀p∈R,inBox n p:=by
      intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact os23_reflect_box (hBox q hq)
    obtain ⟨θ,hθ,hHigh⟩:=h R (hP.image _) hRbox (os23_reflect_regular hReg') G (hFp.image _) hGbox hGgrid (os23_lineNC_neg hNC')
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hθ
    change ((projectionHigh n (-x) W ((delta n)^(-σ)) (P.image (os23Reflect n))).card:ℝ)<_ at hHigh
    rw [os23_reflect_high,Finset.card_image_of_injective _ (os23_reflect_inj n)] at hHigh
    exact ⟨x,hF hx,hHigh.trans_le hLoss⟩

end
end R532.OS23
