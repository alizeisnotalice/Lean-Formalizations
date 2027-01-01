module

public import Gap.Endpoint.WeakExteriorTermwise
public import Gap.Geometry.CommonSquareCutoffFisher

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Intrinsic energy of a pointwise physical derivative. -/
def weakStressEnergyDensity (A : Amb n → End n) (d : Amb n → Amb n) (x : Amb n) : ℝ :=
  ⟪A x (d x),d x⟫_ℝ

private theorem weakStressEnergyDensity_smul (A : Amb n → End n)
    (a : Amb n → ℝ) (d : Amb n → Amb n) (x : Amb n) :
    weakStressEnergyDensity A (fun x => a x • d x) x=(a x)^2*weakStressEnergyDensity A d x := by
  unfold weakStressEnergyDensity
  rw [map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

/-- Upper bound on the energy of the antisymmetric vector factor. -/
theorem skew_intrinsic_vector_cost (pair : SmoothPair ρ A)
    {f g : Amb n → ℝ} {df dg : Amb n → Amb n}
    (hfg : MemLp (fun x => f x • dg x) 2 (weighted ρ))
    (hgf : MemLp (fun x => g x • df x) 2 (weighted ρ)) :
    let α x := f x • dg x-g x • df x
    (∫ x,weakStressEnergyDensity A α x ∂weighted ρ) ≤
      2*(∫ x,(f x)^2*weakStressEnergyDensity A dg x+(g x)^2*weakStressEnergyDensity A df x ∂weighted ρ) := by
  let τ := weighted ρ
  let X x := f x • dg x
  let Y x := g x • df x
  change (∫ x,weakStressEnergyDensity A (X-Y) x ∂τ) ≤ 2*_
  have hX : Integrable (fun x => (f x)^2*weakStressEnergyDensity A dg x) τ :=
    (weak_stress_energy_integrable pair hfg).congr
      (Eventually.of_forall (weakStressEnergyDensity_smul A f dg))
  have hY : Integrable (fun x => (g x)^2*weakStressEnergyDensity A df x) τ :=
    (weak_stress_energy_integrable pair hgf).congr
      (Eventually.of_forall (weakStressEnergyDensity_smul A g df))
  rw [← integral_const_mul]
  refine integral_mono_ae (weak_stress_energy_integrable pair (hfg.sub hgf))
    ((hX.add hY).const_mul 2) ?_
  filter_upwards [pair.2.2.1.2.2.2.1] with x hx
  have h := stress_energy_two_term hx.2.2.1 (dg x) (df x) (f x) (-g x)
  rw [neg_smul,← sub_eq_add_neg,neg_sq] at h
  exact h.trans_eq (by unfold weakStressEnergyDensity; ring)

/-- Upper bound on the full four-term intrinsic derivative of the
antisymmetric charge. It retains each of the actual weights needed
for the fixed-source log-time overlap estimate. -/
theorem skew_intrinsic_charge_cost (pair : SmoothPair ρ A)
    {f g XU XV : Amb n → ℝ} {df dg dXU dXV : Amb n → Amb n}
    (hf : MemLp (fun x => f x • dXV x) 2 (weighted ρ))
    (hXV : MemLp (fun x => XV x • df x) 2 (weighted ρ))
    (hg : MemLp (fun x => g x • dXU x) 2 (weighted ρ))
    (hXU : MemLp (fun x => XU x • dg x) 2 (weighted ρ)) :
    let d x := (XV x • df x+f x • dXV x)-(XU x • dg x+g x • dXU x)
    (∫ x,weakStressEnergyDensity A d x ∂weighted ρ) ≤
      4*(∫ x,(XV x)^2*weakStressEnergyDensity A df x+(f x)^2*weakStressEnergyDensity A dXV x+
        ((XU x)^2*weakStressEnergyDensity A dg x+(g x)^2*weakStressEnergyDensity A dXU x) ∂weighted ρ) := by
  let τ := weighted ρ
  let P x := XV x • df x
  let Q x := f x • dXV x
  let R x := XU x • dg x
  let S x := g x • dXU x
  let d x := (P x+Q x)-(R x+S x)
  have hP : Integrable (fun x => (XV x)^2*weakStressEnergyDensity A df x) τ :=
    (weak_stress_energy_integrable pair hXV).congr
      (Eventually.of_forall (weakStressEnergyDensity_smul A XV df))
  have hQ : Integrable (fun x => (f x)^2*weakStressEnergyDensity A dXV x) τ :=
    (weak_stress_energy_integrable pair hf).congr
      (Eventually.of_forall (weakStressEnergyDensity_smul A f dXV))
  have hR : Integrable (fun x => (XU x)^2*weakStressEnergyDensity A dg x) τ :=
    (weak_stress_energy_integrable pair hXU).congr
      (Eventually.of_forall (weakStressEnergyDensity_smul A XU dg))
  have hS : Integrable (fun x => (g x)^2*weakStressEnergyDensity A dXU x) τ :=
    (weak_stress_energy_integrable pair hg).congr
      (Eventually.of_forall (weakStressEnergyDensity_smul A g dXU))
  change (∫ x,weakStressEnergyDensity A d x ∂τ) ≤ 4*_
  rw [← integral_const_mul]
  refine integral_mono_ae (weak_stress_energy_integrable pair ((hXV.add hf).sub (hXU.add hg)))
    (((hP.add hQ).add (hR.add hS)).const_mul 4) ?_
  filter_upwards [pair.2.2.1.2.2.2.1] with x hx
  have h₁ := stress_energy_two_term hx.2.2.1 (P x+Q x) (R x+S x) 1 (-1)
  have h₂ := stress_energy_two_term hx.2.2.1 (P x) (Q x) 1 1
  have h₃ := stress_energy_two_term hx.2.2.1 (R x) (S x) 1 1
  simp only [one_smul,neg_one_smul,← sub_eq_add_neg,one_pow,neg_sq,mul_one] at h₁ h₂ h₃
  have hh : weakStressEnergyDensity A d x ≤
      4*(weakStressEnergyDensity A P x+weakStressEnergyDensity A Q x+
        (weakStressEnergyDensity A R x+weakStressEnergyDensity A S x)) := by
    unfold weakStressEnergyDensity d
    linarith only [h₁,h₂,h₃]
  calc
    _ ≤ _ := hh
    _ = _ := by
      simp only [P,Q,R,S,weakStressEnergyDensity_smul]

end YauGap.Endpoint
