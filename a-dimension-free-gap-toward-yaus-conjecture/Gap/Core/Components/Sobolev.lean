module
public import Gap.Core.Components.Dense

/-! # Identification of the summed jet with the physical weak derivative -/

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

def value (J : JetLp n) (x : Amb n) := (J x).fst
def differential (J : JetLp n) (x : Amb n) := (J x).snd

theorem value_mem (J : JetLp n) : MemLp (value J) 2 (round n) :=
  (WithLp.fstL 2 ℝ ℝ (Amb n)).comp_memLp J

theorem differential_mem (J : JetLp n) : MemLp (differential J) 2 (round n) :=
  (WithLp.sndL 2 ℝ ℝ (Amb n)).comp_memLp J

theorem jet_energy (J : JetLp n) :
    (∫ x, (value J x)^2 + ‖differential J x‖^2 ∂round n) = ‖J‖^2 := by
  rw [lp_norm_sq_eq_of_ae J J (Filter.EventuallyEq.refl _ _)]
  apply integral_congr_ae
  filter_upwards with x
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rfl

theorem graph_sobolev {J : JetLp n} (hJ : J ∈ graph n) :
    VolumeHOne (value J) (differential J) := by
  obtain ⟨F,hF,hLim⟩ := smooth_approx hJ
  have hi (k : ℕ) : Integrable (fun x => ‖valueJet (F k) x - J x‖^2) (round n) :=
    ((memLp_roundSupport (round_support n) (valueJet_cont (hF k))).sub
      (Lp.memLp J)).integrable_norm_pow (by norm_num)
  refine ⟨value_mem J,differential_mem J,F,hF,?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun _ => integral_nonneg fun _ => sq_nonneg _)
    intro k
    apply integral_mono_ae (((memLp_roundSupport (round_support n) (hF k).continuous).sub
      (value_mem J)).integrable_sq) (hi k)
    filter_upwards with x
    have h := pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_fst_le ℝ (valueJet (F k) x-J x)) 2
    rw [Real.norm_eq_abs, sq_abs] at h
    exact h
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun _ => integral_nonneg fun _ => sq_nonneg _)
    intro k
    have h : MemLp (gradS (F k)) 2 (round n) :=
      memLp_roundSupport (round_support n) (contDiff_gradS (hF k)).continuous
    apply integral_mono_ae ((h.sub (differential_mem J)).integrable_norm_pow (by norm_num)) (hi k)
    filter_upwards with x
    exact pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_snd_le ℝ (valueJet (F k) x-J x)) 2

end YauGap.Components
