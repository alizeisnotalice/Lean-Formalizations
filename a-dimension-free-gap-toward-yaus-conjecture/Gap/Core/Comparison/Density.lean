module
public import Gap.Core.Comparison.Band

/-! # Bounded Borel representative of the quartic obstacle law on the sphere -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {hn : 0 < n} {h : SmoothPair ρ A} {ε b c C T : ℝ}
  (B : Band hn h s ε b M c C T)

def raw (f : Amb n → ℝ) := (round n).withDensity (fun x => ENNReal.ofReal (f x))

theorem raw_mul (hf : Charge f) (hw : Measurable w) :
    raw (f*w) = (raw f).withDensity (fun x => ENNReal.ofReal (w x)) := by
  rw [raw,raw,← withDensity_mul _ hf.meas.ennreal_ofReal hw.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [round_support n] with x hx
  exact ENNReal.ofReal_mul (hf.pos x hx)

theorem rho_charge (p : RoundDensityBounds ρ) (hp : SmoothPair ρ A) : Charge ρ := by
  refine ⟨hp.1.continuous.measurable,⟨p.upper,?_⟩,fun x hx => (hp.2.2.2 x hx).1.le⟩
  intro x hx
  rw [abs_of_pos (hp.2.2.2 _ hx).1]
  exact p.le_upper x hx

theorem Charge.mul (hf : Charge f) (hw : Charge w) : Charge (f*w) := by
  obtain ⟨M,hM⟩ := hf.bdd
  obtain ⟨N,hN⟩ := hw.bdd
  refine ⟨hf.meas.mul hw.meas,⟨M*N,?_⟩,
    fun x hx => mul_nonneg (hf.pos x hx) (hw.pos x hx)⟩
  intro x hx
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (hM _ hx) (hN _ hx) (abs_nonneg _) ((abs_nonneg _).trans (hM _ hx))

theorem Band.exists_density :
    ∃ W : Amb n → ℝ, Charge W ∧ (∀ᵐ x ∂weighted ρ, W x = obstacleWeight b (weightedH2Value B.p B.u) x)
      ∧ raw (ρ*W) = B.law := by
  have hle := obstacle_solution_below hn B.p h B.hs.le B.hε.le B.hu
  let F := obstacleWeight b (weightedH2Value B.p B.u)
  have hi : Integrable F (weighted ρ) := obstacleWeight_integrable B.p h B.u b M
    (hle.and B.hq |>.mono fun _ hx => hx.1.trans ((le_abs_self _).trans hx.2))
  let q := hi.aemeasurable.mk F
  let W (x : Amb n) := min (max (q x) 0) (M^4)
  have hm : Measurable W := ((hi.aemeasurable.measurable_mk).max measurable_const).min measurable_const
  have hp (x : Amb n) : 0 ≤ W x := le_min (le_max_right _ _) (by positivity)
  have hw : W =ᵐ[weighted ρ] F := by
    filter_upwards [hi.aemeasurable.ae_eq_mk,hle,B.hq] with x hx hle' hq
    have hb := B.hb
    have hup : F x ≤ M^4 := pow_le_pow_left₀ (le_max_right _ _)
      (max_le ((sub_le_self _ hb).trans (hle'.trans ((le_abs_self _).trans hq))) B.hM) _
    change min (max (q x) 0) (M^4) = F x
    rw [show q x = F x from hx.symm,max_eq_left (obstacleWeight_nonneg _ _ _),min_eq_left hup]
  refine ⟨W,⟨hm,⟨M^4,fun x _ => (abs_of_nonneg (hp x)).le.trans (min_le_right _ _)⟩,
    fun x _ => hp x⟩,hw,?_⟩
  rw [raw_mul (rho_charge B.p h) hm]
  exact withDensity_congr_ae (μ := weighted ρ) (hw.mono fun x hx => congrArg ENNReal.ofReal hx)

end YauGap.Comparison
