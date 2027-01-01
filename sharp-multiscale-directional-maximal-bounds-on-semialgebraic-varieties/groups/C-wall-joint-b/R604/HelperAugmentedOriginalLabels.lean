module
public import R604.HelperAugmentedCompactClass
@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

/-- Original Proposition 10.1 on literal labels, including coincident parameter labels,
all independent positive radii and arbitrary fixed joint smooth compact factors.
Bounds are uniform in the supplied finite derivative and support bounds. -/
theorem original_augmented_maximal_bound (a n s q k:ℕ):
    ∃L P:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧
    ∀(Ψ:AmbientPacket s)(R M:ℝ),1≤R→0≤M→(∀y,Ψ y≠0→∀i,|y i|≤R)→jointPsiDerivativeClass Ψ L M→
      ∀{D:ℕ}{S:Set (Ambient a)}{V:Ambient a→Fin (s+q)→Ambient (n+1)},
      GroupCarrier D k S V→∀{α:Type*}(E:Finset α)(y:α→Ambient a),(∀z∈E,y z∈S)→
      ∀N:ℕ,E.card≤N→∀f:AmbientL2 (n+1),
      (∫⁻x,(augmentedPsiMaxRat Ψ E (fun z i=>V (y z) (Fin.castAdd q i)) (fun z i=>V (y z) (Fin.natAdd s i)) f x)^2∂volume)≤
      C*(ENNReal.ofReal (M*R^L+1))^P*((p.eval D:ℕ):ℝ≥0∞)*groupScaleSquared k N*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨L,P,p,C,hC,H⟩:=actual_augmented_compact_class a n s q k
  refine ⟨L,P,p,C,hC,?_⟩
  intro Ψ R M hR hM hBox hD D S V hV α E y hy N hN f
  let J:=E.image y
  have hJ:∀z∈J,z∈S:=by intro z hz;obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz;exact hy v hv
  have hEq:∀x,augmentedPsiMaxRat Ψ E (fun z i=>V (y z) (Fin.castAdd q i)) (fun z i=>V (y z) (Fin.natAdd s i)) f x=
      augmentedPsiMaxRat Ψ J (fun z i=>V z (Fin.castAdd q i)) (fun z i=>V z (Fin.natAdd s i)) f x:=by
    intro x
    exact augmentedPsiMaxRat_image (n:=n+1) (s:=s) (q:=q) Ψ E y
      (fun z i=>V (y z) (Fin.castAdd q i)) (fun z i=>V (y z) (Fin.natAdd s i))
      (fun z i=>V z (Fin.castAdd q i)) (fun z i=>V z (Fin.natAdd s i)) (fun _ _=>rfl) (fun _ _=>rfl) f x
  simp_rw [hEq]
  apply (H Ψ R M hR hM hBox hD hV J hJ f).trans
  exact mul_le_mul' (mul_le_mul' le_rfl (groupScaleSquared_mono_labels _ _ _ (Finset.card_image_le.trans hN))) le_rfl

/-- Fixed finite polynomial number of allowed joint smooth choices, with a single
uniform derivative/support bound, controlled via the square sum. -/
theorem original_augmented_maximal_square_sum (a n s q k:ℕ):
    ∃L P:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧
    ∀{β:Type*}(B:Finset β)(Ψ:β→AmbientPacket s)(R M:ℝ),1≤R→0≤M→
      (∀b∈B,∀y,Ψ b y≠0→∀i,|y i|≤R)→(∀b∈B,jointPsiDerivativeClass (Ψ b) L M)→
      ∀{D:ℕ}{S:Set (Ambient a)}{V:Ambient a→Fin (s+q)→Ambient (n+1)},
      GroupCarrier D k S V→∀{α:Type*}(E:Finset α)(y:α→Ambient a),(∀z∈E,y z∈S)→
      ∀N:ℕ,E.card≤N→∀(pCount:ℕ[X]),B.card≤pCount.eval D→∀f:AmbientL2 (n+1),
      (∫⁻x,∑b∈B,(augmentedPsiMaxRat (Ψ b) E (fun z i=>V (y z) (Fin.castAdd q i))
        (fun z i=>V (y z) (Fin.natAdd s i)) f x)^2∂volume)≤
      C*(ENNReal.ofReal (M*R^L+1))^P*(((pCount*p).eval D:ℕ):ℝ≥0∞)*groupScaleSquared k N*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨L,P,p,C,hC,H⟩:=original_augmented_maximal_bound a n s q k
  refine ⟨L,P,p,C,hC,?_⟩
  intro β B Ψ R M hR hM hBox hD D S V hV α E y hy N hN pCount hB f
  rw [lintegral_finsetSum' _ (fun b _=>(augmentedPsiMaxRat_measurable (Ψ b) E _ _ f).aemeasurable.pow_const 2)]
  apply (Finset.sum_le_sum (fun b hb=>H (Ψ b) R M hR hM (hBox b hb) (hD b hb) hV E y hy N hN f)).trans
  simp only [Finset.sum_const,nsmul_eq_mul,Polynomial.eval_mul,Nat.cast_mul]
  have hB':(B.card:ℝ≥0∞)≤((pCount.eval D:ℕ):ℝ≥0∞):=by exact_mod_cast hB
  apply (mul_le_mul' hB' le_rfl).trans_eq
  ring

end
end R604
