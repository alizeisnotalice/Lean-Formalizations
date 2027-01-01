module
public import R604.HelperAugmentedOriginalLabels
@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical ContDiff SchwartzMap Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- Proposition 10.1, as an actual continuum-radius maximal operator.
The packet is the literal original compact smooth Ψ; the sign list and
smooth list may each be empty.  Uniform dependence on derivative and support
bounds is explicit; all representatives correspond to the genuine Fourier
multiplier, and agree with the full independent real-radius sup a.e. -/
theorem original_proposition10_1_augmented_maximal (a n s q k:ℕ):
    ∃L P:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧
    ∀(Ψ:Ambient s→ℂ)(hC:HasCompactSupport Ψ)(hS:ContDiff ℝ ∞ Ψ)(R M:ℝ),
      1≤R→0≤M→(∀y,Ψ y≠0→∀i,|y i|≤R)→(∀j≤L,∀y,‖iteratedFDeriv ℝ j Ψ y‖≤M)→
      ∀{D:ℕ}{S:Set (Ambient a)}{V:Ambient a→Fin (s+q)→Ambient (n+1)},
      GroupCarrier D k S V→∀{α:Type*}(E:Finset α)(y:α→Ambient a),(∀z∈E,y z∈S)→
      ∀N:ℕ,E.card≤N→∀f:AmbientL2 (n+1),
      let ψ:=hC.toSchwartzMap hS
      let v:=fun (z:α) (i:Fin s)=>V (y z) (Fin.castAdd q i)
      let u:=fun (z:α) (i:Fin q)=>V (y z) (Fin.natAdd s i)
      ∃F:α→(Fin s→ℝ)→Ambient (n+1)→ℂ,
        (∀z r,(actualBoundedMultiplier (actualAugmentedPsiSymbol ψ (v z) (u z) r) f:Ambient (n+1)→ℂ)=ᵐ[volume]F z r)∧
        (∀ᵐx:Ambient (n+1)∂volume,(∀z∈E,Continuous (fun r=>F z r x))∧
          (⨆z∈E,⨆r:Fin s→ℝ,⨆(_:∀i,0<r i),ENNReal.ofReal ‖F z r x‖)=augmentedPsiMaxRat ψ E v u f x)∧
        (∫⁻x,(⨆z∈E,⨆r:Fin s→ℝ,⨆(_:∀i,0<r i),ENNReal.ofReal ‖F z r x‖)^2∂volume)≤
          C*(ENNReal.ofReal (M*R^L+1))^P*((p.eval D:ℕ):ℝ≥0∞)*groupScaleSquared k N*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨L,P,p,C,hC,H⟩:=original_augmented_maximal_bound a n s q k
  refine ⟨L,P,p,C,hC,?_⟩
  intro Ψ hCompact hSmooth R M hR hM hBox hD D S V hV α E y hy N hN f
  let ψ:=hCompact.toSchwartzMap hSmooth
  let v:=fun (z:α) (i:Fin s)=>V (y z) (Fin.castAdd q i)
  let u:=fun (z:α) (i:Fin q)=>V (y z) (Fin.natAdd s i)
  obtain ⟨F,hF,hAll⟩:=actual_augmentedPsi_all_real_radii ψ E v u f
  refine ⟨F,hF,hAll,?_⟩
  rw [lintegral_congr_ae (hAll.mono (fun x hx=>congrArg (fun a:ℝ≥0∞=>a^2) hx.2))]
  exact H ψ R M hR hM hBox hD hV E y hy N hN f

end
end R604
