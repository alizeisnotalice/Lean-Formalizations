module
public import Gap.Core.Rough.Mass
public import Gap.Core.Rough.Sections
public import Gap.Core.Schur.Real

/-! # Actual iterated heat integrals agree with the volume operator -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Rough
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Components
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Moving YauGap.Endpoint YauGap.Recovery
variable {B T r t D : ℝ} {V : MovingHeatLevel n}
  {hn : 0 < n} {F G : Path n} {N : ℝ → ℝ} {J K : JetLp n}
open YauGap.Transport

def potential (T r : ℝ) (F : Path n) := Schur.transform (law T n) (kernelSum n r) F

theorem potential_mem (hn : 0 < n) (H : Window V T r) (hm : Measurable F)
    (hi : MemLp F 2 (law T n)) : MemLp (potential T r F) 2 (round n) :=
  (volume_schur hn H).maps ENNReal.one_ne_top ENNReal.one_ne_top hm.stronglyMeasurable hi

theorem potential_eq (hn : 0 < n) (H : Window V T r) (hm : Measurable F)
    (hi : MemLp F 2 (law T n)) :
    ∀ᵐ x ∂round n,
      Integrable (fun a => integrateHeat (r*Real.exp a) (round n) (slice F a) x) (ticks T) ∧
      potential T r F x =
        ∫ a, integrateHeat (r*Real.exp a) (round n) (slice F a) x ∂ticks T := by
  have hB := volume_schur hn H
  have hF := Schur.square_finite hi
  have hs := hm.stronglyMeasurable
  filter_upwards [round_support n,
    hB.abs_integrable ENNReal.one_ne_top ENNReal.one_ne_top hs hF,
    hB.product_integral ENNReal.one_ne_top ENNReal.one_ne_top hs hF] with x hx hf hq
  have hΛ : Measurable (fun q => kernelSum n r x q * ‖F q‖ₑ) :=
    (hB.meas.comp (measurable_const.prodMk measurable_id)).mul hs.eNorm
  unfold Schur.action at hf
  rw [lintegral_prod _ hΛ.aemeasurable] at hf
  have he : (fun a => integrateHeat (r*Real.exp a) (round n) (slice F a) x)
      =ᵐ[ticks T] (fun a => ∫ y, (kernelSum n r x (a,y)).toReal • F (a,y) ∂round n) := by
    filter_upwards [ae_lt_top hΛ.lintegral_prod_right' hf.ne] with a ha
    exact Transport.heat_eq hn (round_support n) _ hx
      (v := slice F a) (hs.comp_measurable (measurable_const.prodMk measurable_id)) ha
  exact ⟨hq.1.congr he.symm,hq.2.trans (integral_congr_ae he.symm)⟩

theorem potential_distance (hn : 0 < n) (H : Window V T r) (hm : Measurable F)
    (hi : MemLp F 2 (law T n)) (hg : Measurable G) (hj : MemLp G 2 (law T n)) :
    (∫ x, (potential T r F x - potential T r G x)^2 ∂round n) ≤
      ∫ q, (F q-G q)^2 ∂law T n := by
  have hv := hm.stronglyMeasurable
  have hw := hg.stronglyMeasurable
  have hB := volume_schur hn H
  have he := hB.sub ENNReal.one_ne_top ENNReal.one_ne_top hv hi hw hj
  have hb := hB.contract (hv.sub hw) (hi.sub hj)
  simp only [Real.norm_eq_abs,sq_abs] at hb
  apply le_trans _ hb
  exact (integral_congr_ae (he.symm.mono fun x hx => congrArg (fun y : ℝ => y^2) hx)).le

end YauGap.Rough
