module
public import Gap.Core.Components.Graph
public import Gap.Moving.SmoothGraph

/-! # Smooth scalar jets form a linear space and are dense in their closure -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Moving
abbrev JetLp (n : ℕ) := Lp (ValueJet n) 2 (round n)

def smoothJets (n : ℕ) : Submodule ℝ (JetLp n) where
  carrier := {J | ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧ (⇑J) =ᵐ[round n] valueJet f}
  zero_mem' := by
    refine ⟨fun _ => 0,contDiff_const,?_⟩
    filter_upwards [Lp.coeFn_zero (ValueJet n) 2 (round n)] with x hx
    rw [hx]
    have h : gradS (fun _ : Amb n => (0:ℝ)) x = 0 := by simp [gradS, gradient]
    unfold valueJet
    rw [h]
    rfl
  add_mem' := by
    rintro J K ⟨f,hf,hJ⟩ ⟨g,hg,hK⟩
    refine ⟨f+g,hf.add hg,?_⟩
    filter_upwards [Lp.coeFn_add J K,hJ,hK] with x hx h₁ h₂
    rw [hx,Pi.add_apply,h₁,h₂]
    unfold valueJet
    rw [Moving.gradS_add hf hg]
    rfl
  smul_mem' := by
    rintro c J ⟨f,hf,hJ⟩
    refine ⟨c • f,contDiff_const.smul hf,?_⟩
    filter_upwards [Lp.coeFn_smul c J,hJ] with x hx h₁
    rw [hx,Pi.smul_apply,h₁]
    unfold valueJet
    rw [Moving.gradS_smul c hf]
    rfl

theorem smooth_approx {J : JetLp n} (hJ : J ∈ graph n) :
    ∃ F : ℕ → Amb n → ℝ, (∀ k, ContDiff ℝ ∞ (F k)) ∧
    Tendsto (fun k => ∫ x, ‖valueJet (F k) x - J x‖^2 ∂round n) atTop (𝓝 0) := by
  have h : J ∈ closure (smoothJets n : Set (JetLp n)) := by
    refine closure_mono ?_ hJ
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨f,hf⟩,rfl⟩
    exact ⟨f,hf,MemLp.coeFn_toLp _⟩
  obtain ⟨A,hA,hLim⟩ := mem_closure_iff_seq_limit.mp h
  have he (k : ℕ) : ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧ (⇑(A k)) =ᵐ[round n] valueJet f := hA k
  choose F hF hRep using he
  refine ⟨F,hF,?_⟩
  have ht : Tendsto (fun k => ‖A k-J‖^2) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hLim).pow 2
  apply ht.congr
  intro k
  apply lp_norm_sq_eq_of_ae
  filter_upwards [Lp.coeFn_sub (A k) J,hRep k] with x hx ha
  rw [hx,Pi.sub_apply,ha]

end YauGap.Components
