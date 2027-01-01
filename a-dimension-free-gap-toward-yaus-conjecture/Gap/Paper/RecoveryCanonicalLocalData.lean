module
public import Gap.Paper.RecoveryTimeMaskData

@[expose] public noncomputable section
namespace YauGap.Recovery
open Filter MeasureTheory Set Geometry Selection Endpoint Moving Heat
open scoped ENNReal ContDiff Topology Classical

namespace RecoveryGradientList
variable {n:ℕ}{ι:Type*}[MeasurableSpace ι][Countable ι][MeasurableSingletonClass ι]
  (L:RecoveryGradientList n ι)

/-- Physical closed-Hessian remainder on each square-integrable row.
The arbitrary extension at null bad times has no effect on the original
time bracket; no regularity is inserted at these times. -/
def physicalRemainderAt (hn:0<n)(A:Amb n→End n)(g:Amb n→ℝ)(q:ℝ):ℝ:=
  if hg:MemLp (fun x=>L.ρ x*g x) 2 (round n) then
    L.s⁻¹*(∫x,hsSq (roundH2Hess (closedRecoveryPrimitive hn (le_max_left 0 q) hg) x+
      normalChargeTensor L.ρ A g x-tensorRotationHeat hn q.toNNReal (normalChargeTensor L.ρ A g) x) ∂round n)
  else 0

theorem physicalRemainderAt_eq {hn:0<n}{g:ι→ℝ→Amb n→ℝ}
    (J:L.WeakRecoveryJets hn g)(A:Amb n→End n)(i:ι)(t q:ℝ):
    L.physicalRemainderAt hn A (g i t) q=weakRemainderCost J A i t q:=by
  rw [physicalRemainderAt,dif_pos (J.source i t),weakRemainderCost]
  congr 1
  apply integral_congr_ae
  filter_upwards [J.hess_repr i t q] with x hx
  unfold weakRemainderTensor
  rw [hx]

structure AEWeakLocalChargeData (hn:0<n)(g:ι→ℝ→Amb n→ℝ)
    (A:Amb n→End n)(β:ι→ℝ→Amb n→ℝ)(ε:ι→ℝ→Measure (Amb n))
    (c C J N:ℝ)(R:ℝ→ℝ):Prop where
  positive : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ENNReal.ofReal c • L.patch i t ≤
    (weighted L.ρ).withDensity (fun x => ENNReal.ofReal (max (g i t x) 0))+ε i t
  error : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal ((ε i t).real univ+∫ y,max (-g i t y) 0 ∂weighted L.ρ)) ≤ ENNReal.ofReal N
  original : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.detectorOriginal A β (i,t,0,()))) ≤ ENNReal.ofReal J
  corrected : ∀ h ∈ Ioc (0:ℝ) 1, ∀ r ∈ Icc h (min (2*h) 1),
    recoveryBracket L.indices L.weight L.T (fun i t =>
      ENNReal.ofReal (L.physicalRemainderAt hn A (g i t) (r*t))) ≤ ENNReal.ofReal (C*r^(49/100 : ℝ)+R h)

theorem recoveryTimeMask_local {hn:0<n}{g:ι→ℝ→Amb n→ℝ}
    {A:Amb n→End n}{β:ι→ℝ→Amb n→ℝ}{ε:ι→ℝ→Measure (Amb n)}{c C J₀ N:ℝ}{R:ℝ→ℝ}
    (data:L.AEWeakLocalChargeData hn g A β ε c C J₀ N R)
    (E:ι→Set ℝ)(hE:∀i∈L.indices,∀ᵐt∂logTime L.T,t∈E i)
    (J:L.WeakRecoveryJets hn (recoveryTimeMask E g)):
    L.WeakLocalChargeData J A (recoveryTimeMask E β) ε c C J₀ N R:=by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    filter_upwards [hE i hi,data.positive i hi] with t ht hP
    rw [recoveryTimeMask_eq E g i ht]
    exact hP
  · refine (recoveryBracket_mono_ae _ _ _ ?_).trans data.error
    intro i hi
    filter_upwards [hE i hi] with t ht
    rw [recoveryTimeMask_eq E g i ht]
  · refine (recoveryBracket_mono_ae _ _ _ ?_).trans data.original
    intro i hi
    filter_upwards [hE i hi] with t ht
    simp only [detectorOriginal,recoveryTimeMask_eq E β i ht,le_refl]
  · intro h hh r hr
    refine (recoveryBracket_mono_ae _ _ _ ?_).trans (data.corrected h hh r hr)
    intro i hi
    filter_upwards [hE i hi] with t ht
    rw [←L.physicalRemainderAt_eq J A i t (r*t),recoveryTimeMask_eq E g i ht]

theorem recoveryLocalData_ae {hn:0<n}{g:ι→ℝ→Amb n→ℝ}
    {A:Amb n→End n}{β:ι→ℝ→Amb n→ℝ}{ε:ι→ℝ→Measure (Amb n)}{c C J₀ N:ℝ}{R:ℝ→ℝ}
    (J:L.WeakRecoveryJets hn g)(data:L.WeakLocalChargeData J A β ε c C J₀ N R):
    L.AEWeakLocalChargeData hn g A β ε c C J₀ N R:=by
  refine ⟨data.positive,data.error,data.original,?_⟩
  intro h hh r hr
  refine (recoveryBracket_mono_ae _ _ _ ?_).trans (data.corrected h hh r hr)
  intro i hi
  filter_upwards [] with t
  rw [L.physicalRemainderAt_eq J A i t (r*t)]

end RecoveryGradientList
end YauGap.Recovery
