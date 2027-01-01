module
public import Gap.Core.Comparison.BorelWedge

/-! # The full-time and half-time angular bounds on the actual common source -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  (S : CommonPhysicalSources hn p h s ι)

variable {D c C η T r t : ℝ} {F : ℝ → Amb n → ℝ}

theorem common_heat (m : CommonMask S c C T D F)
    (hW : Charge W) (he : raw (ρ*W) = S.law) (ht : t ∈ Ioc 0 T) :
    ∀ l ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt n →
      heatApply (kernel n) l (ρ*(W*F t)) y ≤ restrictedCoeff D C*(s/t)*(t/l)^firstExponent*
        Real.exp (-((distBand c C s S.scale t y)^2/245760000)) := by
  have hV := slice_measurable (v := S.scale) (S.scale_joint_measurable m.hs.le) t
  have hm : MeasurableSet (centralBand c C s S.scale t) :=
    (measurableSet_le measurable_const hV).inter (measurableSet_le hV measurable_const)
  have htu := (mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0:ℝ) ≤ 2)).trans m.hTU
  have hpos := m.hc.trans_le m.hcc
  have hsmall := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48)
    (by positivity : 0 ≤ C*Real.exp 1920000*(2^52 : ℝ))).trans m.small
  intro l hl y hy
  have hq := m.mask _ ht
  rw [← mul_assoc ρ]
  apply (heat_mask hm ((rho_charge p h).mul hW) hq hn hl.1 hy).trans
  rw [he]
  apply (mul_le_mul_of_nonneg_left (S.restricted_band_heat m.hs m.hc m.hcc ht.1 htu hsmall hl hy)
    hq.hd).trans_eq
  unfold restrictedCoeff distBand firstExponent
  simp only [mul_assoc]

def profile (v : ℝ → Amb n → ℝ) (s c C r D t : ℝ) (x : Amb n) :=
  errorProfile (restrictedCoeff D C) s r * Real.exp (-(rate*(distBand c C s v t x)^2))

theorem common_cap (m : CommonMask S c C T D F) (hr : r ∈ Ioc 0 1)
    (hW : Charge W) (he : raw (ρ*W) = S.law) (ht : t ∈ Ioc 0 T)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ∃ Q d, OrbitCap (ρ*(W*F t)) (r*t) Q d x ∧
      1536*(r*t)*Q*d = profile S.scale s c C r D t x := by
  have hH : 0 ≤ restrictedCoeff D C := by
    have := m.hc.trans_le m.hcc
    unfold restrictedCoeff
    exact mul_nonneg (m.mask _ ht).hd (by positivity)
  obtain ⟨Q,hQ,hq⟩ := at_fraction m.hs hH ht.1 hr (distBand c C s S.scale t)
    (common_heat S m hW he ht) hx
  exact ⟨Q,_,hQ,hq⟩

end YauGap.Comparison
