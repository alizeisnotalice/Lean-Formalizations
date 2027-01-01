module
public import Gap.Paper.RecoverySmoothChargeRepresentation

@[expose] public noncomputable section
namespace YauGap.Recovery
open Filter MeasureTheory Set Geometry Endpoint Selection Moving RecoveryGradientList
open scoped ENNReal ContDiff Topology

namespace RecoveryGradientList
variable {n:ℕ}{ι:Type*}[MeasurableSpace ι][Countable ι][MeasurableSingletonClass ι]
  {L:RecoveryGradientList n ι}{A:Amb n→End n}

theorem smoothCharge_remainder_eq {hn:0<n}{g:ι→ℝ→Amb n→ℝ}(hPair:SmoothPair L.ρ A)
    (J:L.WeakRecoveryJets hn g)(J':(L.smoothCharge hPair).WeakRecoveryJets hn g)
    (i:ι)(t q:ℝ):
    weakRemainderCost J' A i t q=weakRemainderCost J A i t q:=by
  unfold weakRemainderCost weakRemainderTensor
  congr 1
  apply integral_congr_ae
  filter_upwards [J.hess_repr i t q,J'.hess_repr i t q] with x hx hy
  rw [hx,hy]
  rfl

theorem smoothCharge_local {hn:0<n}{g:ι→ℝ→Amb n→ℝ}(hPair:SmoothPair L.ρ A)
    (J:L.WeakRecoveryJets hn g)(J':(L.smoothCharge hPair).WeakRecoveryJets hn g)
    {β:ι→ℝ→Amb n→ℝ}{ε:ι→ℝ→Measure (Amb n)}{c C J₀ N:ℝ}{R:ℝ→ℝ}
    (data:L.WeakLocalChargeData J A β ε c C J₀ N R):
    (L.smoothCharge hPair).WeakLocalChargeData J' A β ε c C J₀ N R:=by
  refine ⟨data.positive,data.error,?_,?_⟩
  · refine (recoveryBracket_mono_ae _ _ _ ?_).trans data.original
    intro i hi
    filter_upwards [] with t
    rw [L.smoothCharge_original_eq hPair β (i,t,0,())]
  · intro h hh r hr
    refine (recoveryBracket_mono_ae _ _ _ ?_).trans (data.corrected h hh r hr)
    intro i hi
    filter_upwards [] with t
    rw [smoothCharge_remainder_eq hPair J J' i t (r*t)]
end RecoveryGradientList

set_option maxHeartbeats 2600000 in
/-- Proposition 9.1 with the physical charge b specified only on the sphere,
not required to have an already chosen globally smooth extension. For physical finite lists with a smooth common stress,
round-square-integrable Borel charges, and genuine weak cutoffs. The displacement tolerance has no
effect on the constant in the limiting input. The other estimates
(M:30) and (M:33)–(M:36) are proved inside the argument. -/
theorem actual_integrable_row_charge_recovery_smooth_charge_free
    (n : ℕ → ℕ) (hn₂ : ∀ k, 2 ≤ n k) (ι : ℕ → Type*)
    [∀ k, MeasurableSpace (ι k)] [∀ k, Countable (ι k)] [∀ k, MeasurableSingletonClass (ι k)]
    (L : (k : ℕ) → RecoveryGradientList (n k) (ι k)) (hT : ∀ k, (L k).T ≤ 1)
    (A : (k : ℕ) → Amb (n k) → End (n k)) (hPair : ∀ k, SmoothPair (L k).ρ (A k))
    (g V ψ β : (k : ℕ) → ι k → ℝ → Amb (n k) → ℝ)
    (dψ dβ : (k : ℕ) → ι k → ℝ → Amb (n k) → Amb (n k))
    (ε : (k : ℕ) → ι k → ℝ → Measure (Amb (n k)))
    (hgm : ∀ k i, Measurable (Function.uncurry (g k i)))
    (hVm : ∀ k i, Measurable (Function.uncurry (V k i)))
    (hψm : ∀ k i, Measurable (Function.uncurry (ψ k i)))
    (hβm : ∀ k i, Measurable (Function.uncurry (β k i)))
    (hεm : ∀ k i, Measurable (fun t => (ε k i t).real univ))
    (hdψm : ∀ k i, Measurable (Function.uncurry (dψ k i)))
    (hdβm : ∀ k i, Measurable (Function.uncurry (dβ k i)))
    (h₂ : ∀ k i t, MemLp (fun x => (L k).ρ x*g k i t x) 2 (round (n k)))
    (hψ : ∀ k i t, VolumeHOne (ψ k i t) (dψ k i t))
    (hβ : ∀ k i t, VolumeHOne (β k i t) (dβ k i t))
    (hε : ∀ k i t, IsFiniteMeasure (ε k i t))
    {c C a D B M G c₁ : ℝ}
    (hc : 0 < c) (hC : c ≤ C) (ha : 0 < a) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hG : 0 ≤ G) (hc₁ : 0 < c₁)
    (hMass : ∀ k, (L k).mass ≤ ENNReal.ofReal M)
    (band : ∀ k, (L k).RowDisplacementBandData c C a D B)
    (hDisplacement : ∀ d > 0, ∀ r ∈ Ioc (0:ℝ) (1/2),
      limsup (fun k => (L k).displacement d r) atTop ≤ ENNReal.ofReal (G*r^(49/200 : ℝ)))
    (hForward : ∀ k, (L k).ForwardChargeData (g k) (V k) D B)
    (cut : ∀ k, (L k).WeakRecoveryCutoffData (g k) (ψ k) (β k) (dψ k) (dβ k) B)
    (J N : ℕ → ℝ) (R : ℝ → ℕ → ℝ) (hJ₀ : ∀ k, 0 ≤ J k) (hR₀ : ∀ h k, 0 ≤ R h k) (hN₀ : ∀ k, 0 ≤ N k)
    (hJL : Tendsto J atTop (𝓝 0)) (hRL : ∀ h ∈ Ioc (0:ℝ) 1, Tendsto (R h) atTop (𝓝 0))
    (hNL : Tendsto N atTop (𝓝 0)) :
    let hn : ∀ k, 0 < n k := fun k => lt_of_lt_of_le (by decide) (hn₂ k)
    let WJ := fun k => (L k).integrableRecoveryJets (hn k) (hPair k).1.continuous (hgm k) (h₂ k)
    (∀ k, (L k).WeakLocalChargeData (WJ k) (A k) (β k) (ε k)
      c₁ B (J k) (N k) (fun h => R h k)) →
    Tendsto (fun k => (L k).mass) atTop (𝓝 0)  := by
  intro hn WJ localData
  let L' k:=(L k).smoothCharge (hPair k)
  have hT':∀k,(L' k).T≤1:=hT
  have hp':∀k,SmoothPair (L' k).ρ (A k):=hPair
  have h₂':∀k i t,MemLp (fun x=>(L' k).ρ x*g k i t x) 2 (round (n k)):=h₂
  have hb':∀k i,ContDiff ℝ ∞ ((L' k).b i):=fun k i=>(L k).smoothCharge_b_smooth (hPair k) i
  have hMass':∀k,(L' k).mass≤ENNReal.ofReal M:=hMass
  have band':∀k,(L' k).RowDisplacementBandData c C a D B:=fun k=>(L k).smoothCharge_band (hPair k) (band k)
  have hDisplacement':∀d>0,∀r∈Ioc (0:ℝ) (1/2),limsup (fun k=>(L' k).displacement d r) atTop≤ENNReal.ofReal (G*r^(49/200:ℝ)):=hDisplacement
  have hForward':∀k,(L' k).ForwardChargeData (g k) (V k) D B:=fun k=>(L k).smoothCharge_forward (hPair k) (hForward k)
  have cut':∀k,(L' k).WeakRecoveryCutoffData (g k) (ψ k) (β k) (dψ k) (dβ k) B:=fun k=>(L k).smoothCharge_cutoff (hPair k) (cut k)
  let WJ' k:=(L' k).integrableRecoveryJets (hn k) (hp' k).1.continuous (hgm k) (h₂' k)
  have localData':∀k,(L' k).WeakLocalChargeData (WJ' k) (A k) (β k) (ε k) c₁ B (J k) (N k) (fun h=>R h k):=
    fun k=>smoothCharge_local (hPair k) (WJ k) (WJ' k) (localData k)
  exact actual_integrable_row_charge_recovery n hn₂ ι L' hT' A hp' g V ψ β dψ dβ ε hgm hVm hψm hβm hεm hdψm hdβm h₂'
    hψ hβ hb' hε hc hC ha hD hB hM hG hc₁ hMass' band' hDisplacement' hForward' cut' J N R hJ₀ hR₀ hN₀ hJL hRL hNL localData'
end YauGap.Recovery
