module
public import R532.ActualAnnularLocalizedBroadMoments

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {E:Set ℝ}

def fullForward (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))(u:ℝ):ℂ:=
  annularFiniteForward (volume.restrict (Ioc (-2:ℝ) 2)) (P.intervalTest G χ (fun _=> -2) (fun _=>2)) g u

def dyadicForward (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))(j k:ℕ)(u:ℝ):ℂ:=
  annularFiniteForward (volume.restrict (Ioc (-2:ℝ) 2)) (P.intervalTest G χ
    (fun _=>annularFreqLeft j k) (fun _=>annularFreqLeft j (k+1))) g u

theorem annularFreqLeft_bounds (j k:ℕ)(hk:k<2^j):
    -2≤annularFreqLeft j k∧annularFreqLeft j (k+1)≤2:=by
  have H:annularFreqLeft j 0= -2:=by simp[annularFreqLeft]
  have H':annularFreqLeft j (2^j)=2:=by
    unfold annularFreqLeft annularFreqWidth
    push_cast
    field_simp
    <;> ring
  exact ⟨H ▸ annularFreqLeft_mono j (Nat.zero_le _),H' ▸ annularFreqLeft_mono j (Nat.succ_le_of_lt hk)⟩

/-- Exact finite admissible menu: filters include both original scale
limits, and all endpoints lie in the working frequency band. -/
def broadAdmissibleMenu (K β:ℝ)(N:ℕ):Finset (ℕ×ℕ):=
  ((Finset.range N).biUnion (fun j=>(Finset.range (2^j)).image (fun k=>(j,k)))).filter
    (fun i=>K^(-100:ℝ)≤annularFreqWidth i.1∧annularFreqWidth i.1≤K^(-β))

theorem broadAdmissibleMenu_bounds (K β:ℝ)(N:ℕ)(i:ℕ×ℕ)(hi:i∈broadAdmissibleMenu K β N):
    -2≤annularFreqLeft i.1 i.2∧annularFreqLeft i.1 (i.2+1)≤2:=by
  obtain ⟨j,hj,h⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp hi).1
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp h
  exact annularFreqLeft_bounds j k (Finset.mem_range.mp hk)

theorem broadAdmissibleMenu_exists (K β:ℝ)(hK:1≤K):
    ∃N:ℕ,∀j k:ℕ,k<2^j→K^(-100:ℝ)≤annularFreqWidth j→
      annularFreqWidth j≤K^(-β)→(j,k)∈broadAdmissibleMenu K β N:=by
  obtain ⟨N,hN⟩:=annularBroadMenu_exists K β hK
  exact ⟨N,fun j k hk hl hu=>Finset.mem_filter.mpr ⟨hN j k hk hl,hl,hu⟩⟩

/-- On an actual graph point lying in its square, precise conversion
between the external broad set and the forward integrals. -/
theorem broadPointwise_iff (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))
    (Q:Set Plane)(u:ℝ)(hu:G.planeMap u∈Q)(K β ζ:ℝ):
    G.planeMap u∈annularSharpBroad P.phi (annularFrequencyRep g χ) Q K β ζ↔
    ∀j k:ℕ,k<2^j→K^(-100:ℝ)≤annularFreqWidth j→annularFreqWidth j≤K^(-β)→
      ‖P.dyadicForward G χ g j k u‖≤(annularFreqWidth j)^ζ*‖P.fullForward G χ g u‖:=by
  have hπ:0<2*Real.pi:=Real.two_pi_pos
  unfold annularSharpBroad
  simp only[mem_setOf_eq,hu,true_and]
  have H(j k:ℕ):
      ‖annularFreqIntegral (physicalPhaseDensity P.phi (annularFrequencyRep g χ) (G.planeMap u)) j k‖=
      ‖P.dyadicForward G χ g j k u‖/(2*Real.pi):=by
    rw[P.frequencyRep_dyadic G χ g,norm_div,norm_mul]
    simp [dyadicForward,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le]
  have H':
      ‖actualPhaseEvolution P.phi (annularFrequencyRep g χ) (fun _=>1) (G.planeMap u)‖=
      ‖P.fullForward G χ g u‖/(2*Real.pi):=by
    rw[P.frequencyRep_full G χ g,norm_div,norm_mul]
    simp [fullForward,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le]
  constructor <;> intro h j k hk hl hu'
  · have h0:=h j k hk hl hu'
    rw[H,H',←mul_div_assoc] at h0
    exact (div_le_div_iff_of_pos_right hπ).mp h0
  · rw[H,H',←mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hπ).mpr (h j k hk hl hu')
end
end R532.AnnularPhase
