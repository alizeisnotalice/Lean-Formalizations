module

public import Gap.Geometry.CommonActualTimeAbsorption
public import Gap.Geometry.CommonCutoffEnergyIdentity
public import Gap.Angular.CommonPrimitiveBorel
public import Gap.Moving.TimeComponentValues

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace TensorProduct YauGap.Moving YauGap.Comparison
  YauGap.Endpoint YauGap.Heat
open scoped ContDiff Topology TensorProduct InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}


def commonMovingTimeEnergyValue (Q : CommonPhysicalSources hn p pair s ι)
    (h : ℝ → ℝ) (t : ℝ) (x : Amb n) (e : Amb n ⊗[ℝ] Amb n) : ℝ × ℝ :=
  let V := scalePrimitive Q.scale t x/s
  let M := lineComplement e (sphereBivector n x (scalePrimitiveGradient Q.scale t x))
  let I := commonPositiveTimeScore Q t x e
  (h V*(I+‖M‖^2/Q.scale t x),h V*I+(deriv h V/s)*‖M‖^2)

def commonPackedTimeEnergy {n : ℕ} (h : ℝ → ℝ) (s v V J : ℝ)
    (x dV dv : Amb n) (e N : Amb n ⊗[ℝ] Amb n) : ℝ × ℝ :=
  let z := V/s
  let E := lineComplement e (sphereBivector n x dv)-N
  let M := lineComplement e (sphereBivector n x dV)
  let I := J+(200/49:ℝ)*‖E‖^2/v
  (h z*(I+‖M‖^2/v),h z*I+(deriv h z/s)*‖M‖^2)

set_option maxHeartbeats 2000000 in
private theorem commonPackedTimeEnergy_measurable {n : ℕ} {X : Type*} [MeasurableSpace X]
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (s : ℝ)
    {v V J : X → ℝ} {x dV dv : X → Amb n} {e N : X → Amb n ⊗[ℝ] Amb n}
    (hv : Measurable v) (hV : Measurable V) (hJ : Measurable J)
    (hx : Measurable x) (hPV : Measurable dV) (hPv : Measurable dv)
    (he : Measurable e) (hN : Measurable N) :
    Measurable (fun z => commonPackedTimeEnergy h s (v z) (V z) (J z) (x z) (dV z) (dv z) (e z) (N z)) := by
  let B := fun z : Amb n × Amb n => sphereBivector n z.1 z.2
  have hBiv : Continuous B := sphereBivector_continuous continuous_fst continuous_snd
  have hB : Measurable B := hBiv.measurable
  let X₁ := fun z : X => (x z,dv z)
  let X₂ := fun z : X => (x z,dV z)
  have hX₁ : Measurable X₁ := hx.prodMk hPv
  have hX₂ : Measurable X₂ := hx.prodMk hPV
  have hB₁ : Measurable (B ∘ X₁) := hB.comp hX₁
  have hB₂ : Measurable (B ∘ X₂) := hB.comp hX₂
  let E := fun z => lineComplement (e z) ((B ∘ X₁) z)-N z
  let M := fun z => lineComplement (e z) ((B ∘ X₂) z)
  have hE : Measurable E := (measurable_lineComplement he hB₁).sub hN
  have hM : Measurable M := measurable_lineComplement he hB₂
  let I := fun z => J z+(200/49:ℝ)*‖E z‖^2/v z
  have hI : Measurable I := hJ.add ((measurable_const.mul (hE.norm.pow_const 2)).div hv)
  let u := fun z => V z/s
  have hu : Measurable u := hV.div_const _
  have hS : Measurable (h ∘ u) := hh.continuous.measurable.comp hu
  have hD : Measurable (deriv h ∘ u) := (measurable_deriv h).comp hu
  have h₁ : Measurable (fun z => h (u z)*(I z+‖M z‖^2/v z)) :=
    hS.mul (hI.add ((hM.norm.pow_const 2).div hv))
  have h₂ : Measurable (fun z => h (u z)*I z+(deriv h (u z)/s)*‖M z‖^2) :=
    (hS.mul hI).add ((hD.div_const s).mul (hM.norm.pow_const 2))
  exact h₁.prodMk h₂


set_option maxHeartbeats 1250000 in
theorem common_time_energy_measurable (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    (T : ℝ) (hTU : 2*T ≤ Q.U) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ∃ F : MovingLinePoint n → ℝ × ℝ, Measurable F ∧
      ∀ t ∈ Ioc 0 T, ∀ x : Amb n, ∀ e,
        F (t,x,e) = commonMovingTimeEnergyValue Q h t x e := by
  let τ := weighted ρ
  let W := Q.weight
  let v := Q.scale
  let V (q : ℝ × Amb n) := (s*(scalePrimitive v q.1 q.2/s),
    s • (if q.1 ≤ Q.U then s⁻¹ • scalePrimitiveGradient v q.1 q.2 else 0))
  let D (q : ℝ × Amb n) := if q.1 ∈ Ioc 0 Q.U then gradS (v q.1) q.2 else 0
  have hV : Measurable V := ((common_primitive_borel Q hs).1.const_mul s).prodMk
    ((common_primitive_borel Q hs).2.const_smul s)
  have hD : Measurable D := common_scale_gradient_borel Q hs
  have hv : Measurable (Function.uncurry v) := Q.scale_joint_measurable hs.le
  have hW := (commonWeight_integrable Q hs.le).aemeasurable
  obtain ⟨hTake,N,hN,hN₀⟩ := averagedWeakScore_measurable hn pair hW
  let X := fun z : MovingLinePoint n => (z.1,z.2.1)
  have hX : Measurable X := measurable_fst.prodMk measurable_snd.fst
  let J₁ := fun z : MovingLinePoint n => ∫ l in Ioc z.1 (cutoffTime z.1),
    movingHeatTimeDensity z.1 l*weakMovingHeatedAngle n τ A W l z.2.1 z.2.2
  have hJ₁ : Measurable J₁ := hTake
  let g := Function.uncurry v ∘ X
  let F := fun z : MovingLinePoint n => commonPackedTimeEnergy h s (g z) (V (X z)).1 (J₁ z)
    z.2.1 (V (X z)).2 (D (X z)) z.2.2 (N z)
  have hVF : Measurable g := hv.comp hX
  have hXF : Measurable (fun z : MovingLinePoint n => z.2.1) := measurable_snd.fst
  have hEF : Measurable (fun z : MovingLinePoint n => z.2.2) := measurable_snd.snd
  have hF : Measurable F :=
    commonPackedTimeEnergy_measurable (X := MovingLinePoint n) (n := n)
      (v := g) (V := fun z => (V (X z)).1)
      (J := J₁) (x := fun z => z.2.1) (dV := fun z => (V (X z)).2)
      (dv := fun z => D (X z)) (e := fun z => z.2.2) (N := N) hh s
      hVF (hV.fst.comp hX) hJ₁ hXF (hV.snd.comp hX) (hD.comp hX) hEF hN
  refine ⟨F,hF,?_⟩
  intro t ht x e
  have htU : t ≤ Q.U := by linarith only [ht.1,ht.2,hTU]
  have hVE : V (t,x) = (scalePrimitive v t x,scalePrimitiveGradient v t x) := by
    change (s*(scalePrimitive v t x/s),s • (if t ≤ Q.U then s⁻¹ • scalePrimitiveGradient v t x else 0)) = _
    rw [if_pos htU,smul_smul,mul_inv_cancel₀ hs.ne',one_smul,show s*(scalePrimitive v t x/s) = scalePrimitive v t x by
      field_simp [hs.ne']]
  change commonPackedTimeEnergy h s (v t x) (V (t,x)).1 (J₁ (t,x,e)) x (V (t,x)).2 (D (t,x)) e
    (N (t,x,e)) = _
  have hDE : D (t,x) = gradS (v t) x := if_pos (show t ∈ Ioc 0 Q.U from ⟨ht.1,htU⟩)
  rw [hVE,hDE,hN₀ t ht.1 x e]
  rfl

end YauGap.Geometry
