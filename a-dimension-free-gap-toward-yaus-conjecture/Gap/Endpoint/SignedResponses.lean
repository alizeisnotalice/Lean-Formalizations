module

public import Gap.Selection.SmoothEndpointSelection
public import Gap.Moving.ActualSaturation

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Moving Selection InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ} {A : Amb n → End n} {f : Amb n → ℝ} {τ : Measure (Amb n)}

private theorem massSq_unit_smul {c : ℝ} (hc : c^2 = 1) (f : Amb n → ℝ) :
    massSq τ (c • f) = massSq τ f := by
  simp only [massSq,Pi.smul_apply,smul_eq_mul,mul_pow,hc,one_mul]

private theorem energy_unit_smul {c : ℝ} (hc : c^2 = 1) (f : Amb n → ℝ) :
    energy τ A (c • f) = energy τ A f := by
  have h (x : Amb n) : gradient (c • f) x = c • gradient f x := by
    simp only [gradient,fderiv_const_smul_field,Pi.smul_apply,map_smul]
  have he (x : Amb n) : ⟪A x (gradient (c • f) x),gradient (c • f) x⟫_ℝ =
      ⟪A x (gradient f x),gradient f x⟫_ℝ := by
    rw [h,map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_two,hc,one_mul]
  simp only [energy,he]

private theorem mean_smul (c : ℝ) (f : Amb n → ℝ) :
    (∫ x, (c • f) x ∂τ) = c * ∫ x, f x ∂τ := integral_const_mul c f

private theorem defect_unit_smul {c : ℝ} (hc : c^2 = 1) (f : Amb n → ℝ) :
    defectFormValue τ A (c • f) = defectFormValue τ A f := by
  rw [defectFormValue,defectFormValue,energy_unit_smul hc]
  have hv : variance τ (c • f) = variance τ f := by
    unfold variance
    rw [mean_smul]
    apply integral_congr_ae
    filter_upwards with x
    change ((c • f) x - c * ∫ y, f y ∂τ)^2 = (f x - ∫ y, f y ∂τ)^2
    rw [Pi.smul_apply,smul_eq_mul,← mul_sub,mul_pow,hc,one_mul]
  rw [hv]

private theorem Xop_const_smul (s c : ℝ) (ρ : Amb n → ℝ) (hf : ContDiff ℝ ∞ f)
    (x : Amb n) : Xop s ρ (c • f) x = c * Xop s ρ f x := by
  rw [Xop,Xop, congrFun (lapS_smul c hf) x,Pi.smul_apply,smul_eq_mul]
  ring

/-- A sign chosen for each entire input preserves all selected response
relations and the one global mean on that input's probability law. -/
def signedCommonResponses {I : ℕ → Input} {B : ℝ} (r : CommonTestResponses I B)
    (σ : ℕ → ℝ) (hσ : ∀ i, (σ i)^2 = 1) : CommonTestResponses I B where
  s := r.s
  y i := σ i • r.y i
  a i := σ i • r.a i
  b i := σ i • r.b i
  c₂ i := σ i • r.c₂ i
  scale_pos := r.scale_pos
  smooth i := ⟨(r.smooth i).1.const_smul (σ i),(r.smooth i).2.1.const_smul (σ i),
    (r.smooth i).2.2.1.const_smul (σ i),(r.smooth i).2.2.2.const_smul (σ i)⟩
  centered i := by
    simp only [mean_smul,(r.centered i).1,(r.centered i).2.1,
      (r.centered i).2.2.1,(r.centered i).2.2.2,mul_zero,and_self]
  chain i x hx := by
    simp only [Xop_const_smul _ _ _ (r.smooth i).1, Xop_const_smul _ _ _ (r.smooth i).2.1,
      Xop_const_smul _ _ _ (r.smooth i).2.2.1,(r.chain i x hx).1,(r.chain i x hx).2.1,
      (r.chain i x hx).2.2,Pi.smul_apply,smul_eq_mul,and_self]
  unit_mass i := by exact (massSq_unit_smul (hσ i) _).trans (r.unit_mass i)
  difference := by
    convert r.difference using 1
    funext i
    rw [← smul_sub,massSq_unit_smul (hσ i),energy_unit_smul (hσ i)]
  defects := by
    convert r.defects using 1
    funext i
    simp only [defect_unit_smul (hσ i)]
  mass_bound i := by
    simpa only [massSq_unit_smul (hσ i)] using r.mass_bound i

/-- The same estimates after a strictly increasing selection of inputs. -/
def restrictCommonResponses {I : ℕ → Input} {B : ℝ} (r : CommonTestResponses I B)
    {u : ℕ → ℕ} (hu : StrictMono u) : CommonTestResponses (I ∘ u) B where
  s i := r.s (u i)
  y i := r.y (u i)
  a i := r.a (u i)
  b i := r.b (u i)
  c₂ i := r.c₂ (u i)
  scale_pos i := r.scale_pos (u i)
  smooth i := r.smooth (u i)
  centered i := r.centered (u i)
  chain i := r.chain (u i)
  unit_mass i := r.unit_mass (u i)
  difference := r.difference.comp hu.tendsto_atTop
  defects := r.defects.comp hu.tendsto_atTop
  mass_bound i := r.mass_bound (u i)

end YauGap.Endpoint
