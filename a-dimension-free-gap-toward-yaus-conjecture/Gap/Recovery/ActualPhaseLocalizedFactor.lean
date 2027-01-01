module
public import Gap.Recovery.ActualPhaseDividedEnergy
public import Gap.Endpoint.PhaseAnnulusSupport
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 2500000

def phaseUpperCutoff (ℓ v : ℝ) : ℝ := 1-risingCutoff ℓ (2*ℓ) v

theorem phaseUpperCutoff_smooth (ℓ : ℝ) : ContDiff ℝ ∞ (phaseUpperCutoff ℓ) :=
  contDiff_const.sub (risingCutoff_smooth _ _)

theorem phaseUpperCutoff_bound (ℓ x : ℝ) : phaseUpperCutoff ℓ x∈Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (risingCutoff_le_one _ _ _),sub_le_self _ (risingCutoff_nonneg _ _ _)⟩

theorem phaseUpperCutoff_deriv_bound {ℓ : ℝ} (hℓ : 0<ℓ) :
    ∃ D≥0,(∀ x,|deriv (phaseUpperCutoff ℓ) x|≤D)∧
      (∀ x,2*ℓ<x→deriv (phaseUpperCutoff ℓ) x=0) := by
  have hT : ℓ<2*ℓ := by linarith only [hℓ]
  obtain ⟨D,hD,hB⟩ := risingCutoff_deriv_bound hT
  refine ⟨D,hD,?_,?_⟩
  · intro x
    change |deriv (fun y=>1-risingCutoff ℓ (2*ℓ) y) x|≤D
    rw [(((risingCutoff_smooth ..).differentiable (by simp) x).hasDerivAt.const_sub (1:ℝ)).deriv,abs_neg]
    exact hB _
  · intro x hx
    have he:phaseUpperCutoff ℓ=ᶠ[𝓝 x] fun _=>(0:ℝ):=
      (show ∀ᶠ y in 𝓝 x,y∈Ioi (2*ℓ) from Ioi_mem_nhds hx).mono fun y hy=>by
        simp [phaseUpperCutoff,risingCutoff_one hT hy.le]
    rw [he.deriv_eq,deriv_const]

variable {n : ℕ}

/-- The localized H regularization has the actual factorized source error.
The jet is a finite sum of the slope jet and the two cutoff derivatives. -/
def phaseLocalizedXi (φ : ℝ→ℝ) (ℓ : ℝ) (w F f m : Amb n→ℝ) (x : Amb n) : ℝ :=
  phaseDividedDifference (risingCutoff (1/3) (2/3)) (w x) (F x) * phaseUpperCutoff ℓ (m x)*φ (f x)

def phaseLocalizedXiD (φ : ℝ→ℝ) (ℓ : ℝ) (w F f m : Amb n→ℝ)
    (dw dF dm : Amb n→Amb n) (x : Amb n) : Amb n :=
  (φ (f x)*phaseUpperCutoff ℓ (m x)) •
    phaseDividedGradient (risingCutoff (1/3) (2/3)) (w x) (F x) (dw x) (dF x)+
  (φ (f x)*phaseDividedDifference (risingCutoff (1/3) (2/3)) (w x) (F x)*
    deriv (phaseUpperCutoff ℓ) (m x)) • dm x+
  (phaseDividedDifference (risingCutoff (1/3) (2/3)) (w x) (F x)*phaseUpperCutoff ℓ (m x)*
    deriv φ (f x)) • gradS f x

theorem volumeHOne_phase_localized_Xi {φ : ℝ→ℝ}(hφ : ContDiff ℝ ∞ φ)
    {ℓ : ℝ}(hℓ : 0<ℓ) {w F f m : Amb n→ℝ} {dw dF dm : Amb n→Amb n}
    (hw : VolumeHOne w dw)(hF : VolumeHOne F dF)(hm : VolumeHOne m dm)
    (hf:ContDiff ℝ ∞ f)(hwm:Measurable w)(hFm:Measurable F)(hdwm:Measurable dw)(hdFm:Measurable dF) :
    VolumeHOne (phaseLocalizedXi φ ℓ w F f m) (phaseLocalizedXiD φ ℓ w F f m dw dF dm) := by
  obtain ⟨D,E,hD,hE,hDb,hEb,_⟩ := phase_ramp_divided_bounds
  let χ:=risingCutoff (1/3) (2/3)
  let u:=fun x=>phaseDividedDifference χ (w x) (F x)
  let du:=fun x=>phaseDividedGradient χ (w x) (F x) (dw x) (dF x)
  let v:=fun x=>phaseUpperCutoff ℓ (m x)
  let dv:=fun x=>deriv (phaseUpperCutoff ℓ) (m x) • dm x
  have hu:VolumeHOne u du:=volumeHOne_phase_divided_difference (risingCutoff_smooth _ _) hD hE hDb hEb hw hF hwm hFm hdwm hdFm
  have hv:VolumeHOne v dv:=recovery_descending_jet (by linarith only [hℓ]) hm
  have huB:∀ᵐx∂round n,|u x|≤D:=Eventually.of_forall fun x=>
    phase_divided_difference_bound (risingCutoff_smooth _ _) hD hDb _ _
  have hvB:∀ᵐx∂round n,|v x|≤1:=Eventually.of_forall fun x=>by
    rw [abs_of_nonneg (phaseUpperCutoff_bound ℓ (m x)).1]
    exact (phaseUpperCutoff_bound ℓ (m x)).2
  have hP:=volumeHOne_mul_bounded hu hv hD (show (0:ℝ)≤1 by norm_num) huB hvB
  have hQ:=volumeHOne_mul_smooth hP (hφ.comp hf)
  apply volumeHOne_congr_ae hQ (Eventually.of_forall fun x=>rfl)
  apply Eventually.of_forall
  intro x
  change φ (f x) • (v x • du x+u x • dv x)+(u x*v x) • gradS (φ∘f) x=_
  rw [round_gradient_chain (hf.differentiable (by simp)) (hφ.differentiable (by simp))]
  simp only [smul_add,smul_smul,dv,v,u,du,phaseLocalizedXiD]
  rw [←mul_assoc (φ (f x))]

/-- Exact original Hδ,L−g, provided the two cutoffs are one on the
original activated source (no assumption on the regularized support). -/
theorem phase_localized_Xi_factor {φ ψ:ℝ→ℝ} {ℓ w F f m:ℝ}
    (hSupport:risingCutoff (1/3) (2/3) w≠0→ψ f*phaseUpperCutoff ℓ m=1) :
    risingCutoff (1/3) (2/3) F*ψ f*phaseUpperCutoff ℓ m*φ f-
      risingCutoff (1/3) (2/3) w*φ f =
      (F-w)*(phaseDividedDifference (risingCutoff (1/3) (2/3)) w F*phaseUpperCutoff ℓ m*(ψ f*φ f)) := by
  have hEq:risingCutoff (1/3) (2/3) w*ψ f*phaseUpperCutoff ℓ m=risingCutoff (1/3) (2/3) w:=by
    by_cases hw:risingCutoff (1/3) (2/3) w=0
    · rw [hw,zero_mul,zero_mul]
    · rw [mul_assoc,hSupport hw,mul_one]
  have hD:=phase_divided_difference_eq (risingCutoff_smooth (1/3) (2/3)) w F
  calc
    _ = (risingCutoff (1/3) (2/3) F-risingCutoff (1/3) (2/3) w)*ψ f*phaseUpperCutoff ℓ m*φ f := by
      rw [sub_mul,sub_mul,sub_mul,hEq]
    _ = _ := by rw [hD];ring
end YauGap.Recovery
