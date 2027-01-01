module

public import Gap.Endpoint.TimeClosedPair
public import Gap.Recovery.VolumeHOneClosed
public import Gap.Angular.WeakFirstJetLinear

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Mixed Geometry Moving Selection Recovery
open scoped ENNReal Topology ContDiff InnerProductSpace

variable {n : ℕ}

/-- The actual closed scalar round H¹ graph as a submodule of the
two unweighted physical Hilbert spaces. -/
def volumeHOneTimeGraph (n : ℕ) : Submodule ℝ (Lp ℝ 2 (round n) × Form n) where
  carrier := {p | VolumeHOne p.1 p.2}
  zero_mem' := by
    have h : VolumeHOne (fun _ : Amb n => 0) (fun _ => 0) := by
      refine ⟨memLp_const 0,memLp_const 0,fun _ _ => 0,fun _ => contDiff_const,?_ ,?_⟩
      · simp
      · have he : gradS (fun _ : Amb n => (0:ℝ))=0 := by ext x; simp [gradS,gradient]
        simp [he]
    exact volumeHOne_congr_ae h (Lp.coeFn_zero ℝ 2 (round n)).symm
      (Lp.coeFn_zero (Amb n) 2 (round n)).symm
  add_mem' := by
    intro u v hu hv
    exact volumeHOne_congr_ae (volumeHOne_add hu hv)
      (Lp.coeFn_add u.1 v.1).symm (Lp.coeFn_add u.2 v.2).symm
  smul_mem' := by
    intro c u hu
    exact volumeHOne_congr_ae (volumeHOne_smul c hu)
      (Lp.coeFn_smul c u.1).symm (Lp.coeFn_smul c u.2).symm

theorem isClosed_volumeHOneTimeGraph (n : ℕ) :
    IsClosed (volumeHOneTimeGraph n : Set (Lp ℝ 2 (round n) × Form n)) := by
  apply IsSeqClosed.isClosed
  intro F h hF hL
  have hFst : Tendsto (fun j => (F j).1) atTop (𝓝 h.1) :=
    continuous_fst.continuousAt.tendsto.comp hL
  have hSnd : Tendsto (fun j => (F j).2) atTop (𝓝 h.2) :=
    continuous_snd.continuousAt.tendsto.comp hL
  have hM := roundLp_sq_error_of_limit hFst (fun _ => EventuallyEq.rfl) EventuallyEq.rfl
  have hD := roundLp_sq_error_of_limit hSnd (fun _ => EventuallyEq.rfl) EventuallyEq.rfl
  exact volumeHOne_of_strong_weak_pairs hF (Lp.memLp h.1) (Lp.memLp h.2)
    (by simpa only [Real.norm_eq_abs,sq_abs] using hM) hD

/-- The full logarithmic scalar defect test and its weak derivative
belong to the physical H¹ graph after time integration. -/
theorem volumeHOne_overlap_time {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [SigmaFinite ν]
    {F : Amb n × T → ℝ} {D : Amb n × T → Amb n}
    (hF : MemLp F 2 ((round n).prod ν)) (hD : MemLp D 2 ((round n).prod ν))
    (q : T → Lp ℝ 2 (round n)) (d : T → Form n)
    (hq : ∀ᵐ t ∂ν, ⇑(q t) =ᵐ[round n] fun x => F (x,t))
    (hd : ∀ᵐ t ∂ν, ⇑(d t) =ᵐ[round n] fun x => D (x,t))
    (hSlices : ∀ᵐ t ∂ν, VolumeHOne (q t) (d t))
    (S : Set (Amb n × T)) (hS : MeasurableSet S) {L : ℝ} (hL : 0 ≤ L)
    (hO : ∀ᵐ x ∂round n, ν {t : T | (x,t) ∈ S} ≤ ENNReal.ofReal L)
    (hSuppF : ∀ᵐ z ∂(round n).prod ν, z ∉ S → F z=0)
    (hSuppD : ∀ᵐ z ∂(round n).prod ν, z ∉ S → D z=0) :
    VolumeHOne (fun x => ∫ t,F (x,t) ∂ν) (fun x => ∫ t,D (x,t) ∂ν) := by
  obtain ⟨hQ,hB,hG,-,-⟩ := overlap_time_closed_pair (round n) ν (volumeHOneTimeGraph n)
    (isClosed_volumeHOneTimeGraph n) hF hD q d hq hd hSlices S S hS hS hL hL hO hO hSuppF hSuppD
  exact volumeHOne_congr_ae hG hQ.coeFn_toLp hB.coeFn_toLp

end YauGap.Endpoint
