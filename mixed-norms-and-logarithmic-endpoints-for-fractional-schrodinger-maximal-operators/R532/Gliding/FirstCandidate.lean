module
public import R532.Gliding.HalfCellMeasure
public import R532.Gliding.PaperWeight

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform Finset
open scoped Classical ENNReal Topology BigOperators FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 1500000

def glideFirstCandidate (α a A c γ κ B N:ℝ)(Z:ℤ→ℝ)
    (hR:0<glideBandHighScale A N)(hS:0<glideBandLowScale α a c N):GlideSchwartz:=
  glideBandpassInput (glideCenters B (glidePhysicalStep α N)) (glideJitterLocations (glidePhysicalStep α N) Z)
    (glidePhysicalStep α N) (glideBandHighScale A N) (glideBandLowScale α a c N) hR hS (α/2) 0 γ κ

theorem glideFirstCandidate_real (α a A c γ κ B N:ℝ)(Z:ℤ→ℝ)
    (hR:0<glideBandHighScale A N)(hS:0<glideBandLowScale α a c N):
    glideReal (glideFirstCandidate α a A c γ κ B N Z hR hS):=by
  intro x
  unfold glideFirstCandidate
  exact glideBandpassInput_real _ _ _ _ _ hR hS _ _ _ _ x

theorem glideFirstCandidate_observe {α a A c γ κ B N:ℝ}(hα:0<α)
    (hR:0<glideBandHighScale A N)(hS:0<glideBandLowScale α a c N)
    (hUV:glideLowBand α a c N*N≤A*N)
    (Z:ℤ→ℝ)(n:ℤ)(y t:ℝ):
    let h:=glidePhysicalStep α N
    let U:=glideLowBand α a c N*N
    let V:=A*N
    (∑i∈glideCenters B h,glideScaledAngular α t γ κ U V N (y-((i-n:ℤ):ℝ)-Z i))=
      (actualLogWeight 0 γ κ N:ℂ)*glideObserve α t (glideFirstCandidate α a A c γ κ B N Z hR hS) (h*((n:ℝ)+y)):=by
  let h:=glidePhysicalStep α N
  let U:=glideLowBand α a c N*N
  let V:=A*N
  let I:=glideCenters B h
  have hU:0<U:=by
    have H:0<U/(2*Real.pi):=hS
    exact (div_pos_iff.mp H).resolve_right (fun h=> (not_lt_of_ge (show 0≤2*Real.pi by positivity)) h.2) |>.1
  have hV:0<V:=by
    have H:0<V/(2*Real.pi):=hR
    exact (div_pos_iff.mp H).resolve_right (fun h=> (not_lt_of_ge (show 0≤2*Real.pi by positivity)) h.2) |>.1
  change ∑i∈I,glideScaledAngular α t γ κ U V N (y-((i-n:ℤ):ℝ)-Z i)=_
  unfold glideFirstCandidate
  rw [glideObserve_bandpass,← mul_assoc,← Complex.ofReal_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [glideScaledAngular_physical hα hU hV hUV,mul_comm (actualLogWeight 0 γ κ N) h]
  congr 2
  unfold glideJitterLocations
  push_cast;ring

end
end R532
