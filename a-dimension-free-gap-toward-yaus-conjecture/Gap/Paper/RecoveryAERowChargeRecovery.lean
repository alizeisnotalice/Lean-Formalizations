module
public import Gap.Paper.RecoveryCanonicalLocalData
public import Gap.Paper.RecoverySmoothChargeReceiver

@[expose] public noncomputable section
namespace YauGap.Recovery
open Filter MeasureTheory Set Geometry Endpoint Selection Moving RecoveryGradientList
open scoped ENNReal ContDiff Topology Classical

set_option maxHeartbeats 3200000 in
/-- Original physical charge recovery with only the actual ratio budget
and a finite per-input common weight bound. The physical weak regularity
of each cutoff is needed at almost every retained time only; all costs
are the original brackets. No globally smooth charge extension is assumed. -/
theorem actual_integrable_row_charge_recovery_ae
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
    (hVbound : ∀ k, ∃ M≥0,∀i∈(L k).indices,∀ᵐt∂logTime (L k).T,∀ᵐx∂weighted (L k).ρ,V k i t x∈Icc 0 M)
    (hψ : ∀ k i, i∈(L k).indices→∀ᵐt∂logTime (L k).T, VolumeHOne (ψ k i t) (dψ k i t))
    (hβ : ∀ k i, i∈(L k).indices→∀ᵐt∂logTime (L k).T, VolumeHOne (β k i t) (dβ k i t))
    (hε : ∀ k i t, IsFiniteMeasure (ε k i t))
    {c C a D B M G c₁ : ℝ}
    (hc : 0 < c) (hC : c ≤ C) (ha : 0 < a) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hG : 0 ≤ G) (hc₁ : 0 < c₁)
    (hMass : ∀ k, (L k).mass ≤ ENNReal.ofReal M)
    (band : ∀ k, (L k).RowDisplacementBandData c C a D B)
    (hDisplacement : ∀ d > 0, ∀ r ∈ Ioc (0:ℝ) (1/2),
      limsup (fun k => (L k).displacement d r) atTop ≤ ENNReal.ofReal (G*r^(49/200 : ℝ)))
    (hForward : ∀ k, (L k).ForwardChargeData (g k) (V k) D B)
    (cut : ∀ k, (L k).AEWeakRecoveryCutoffData (g k) (ψ k) (β k) (dψ k) (dβ k) B)
    (J N : ℕ → ℝ) (R : ℝ → ℕ → ℝ) (hJ₀ : ∀ k, 0 ≤ J k) (hR₀ : ∀ h k, 0 ≤ R h k) (hN₀ : ∀ k, 0 ≤ N k)
    (hJL : Tendsto J atTop (𝓝 0)) (hRL : ∀ h ∈ Ioc (0:ℝ) 1, Tendsto (R h) atTop (𝓝 0))
    (hNL : Tendsto N atTop (𝓝 0)) :
    let hn : ∀ k, 0 < n k := fun k => lt_of_lt_of_le (by decide) (hn₂ k)
    (∀ k, (L k).AEWeakLocalChargeData (hn k) (g k) (A k) (β k) (ε k)
      c₁ B (J k) (N k) (fun h => R h k)) →
    Tendsto (fun k => (L k).mass) atTop (𝓝 0) :=by
  intro hn localData
  have h₂(k:ℕ)(i:ι k)(hi:i∈(L k).indices):∀ᵐ t∂logTime (L k).T,
      MemLp (fun x=>(L k).ρ x*g k i t x) 2 (round (n k)):=by
    obtain ⟨p⟩:=exists_roundDensityBounds (hPair k).1.continuous (fun x hx=>(hPair k).2.2.2 x hx |>.1)
    obtain ⟨M,hM,hV⟩:=hVbound k
    filter_upwards [hV i hi,(hForward k).charge i hi] with t hv ht
    exact YauGap.Paper.recovery_charge_ratio_memLp (hn k) p (hPair k)
      (Measurable.of_uncurry_left (hgm k i)) hM hv ht.2.2.1 ht.2.2.2
  have hGood(k:ℕ):∀i∈(L k).indices,∀ᵐt∂logTime (L k).T,
      (L k).RecoveryGoodCutoffTime (g k) (ψ k) (β k) (dψ k) (dβ k) i t:=
    (L k).recoveryGoodCutoffTime_ae (cut k) (h₂ k) (hψ k) (hβ k)
  choose E hEM hEA hEP using fun k=>recovery_good_time_sets (L k) _ (hGood k)
  let G k:=recoveryTimeMask (E k) (g k)
  let Ψ k:=recoveryTimeMask (E k) (ψ k)
  let Β k:=recoveryTimeMask (E k) (β k)
  let dΨ k:=recoveryTimeMask (E k) (dψ k)
  let dΒ k:=recoveryTimeMask (E k) (dβ k)
  have hGm:∀k i,Measurable (Function.uncurry (G k i)):=
    fun k=>recoveryTimeMask_measurable (E k) (hEM k) (g k) (hgm k)
  have hΨm:∀k i,Measurable (Function.uncurry (Ψ k i)):=
    fun k=>recoveryTimeMask_measurable (E k) (hEM k) (ψ k) (hψm k)
  have hΒm:∀k i,Measurable (Function.uncurry (Β k i)):=
    fun k=>recoveryTimeMask_measurable (E k) (hEM k) (β k) (hβm k)
  have hdΨm:∀k i,Measurable (Function.uncurry (dΨ k i)):=
    fun k=>recoveryTimeMask_measurable (E k) (hEM k) (dψ k) (hdψm k)
  have hdΒm:∀k i,Measurable (Function.uncurry (dΒ k i)):=
    fun k=>recoveryTimeMask_measurable (E k) (hEM k) (dβ k) (hdβm k)
  have h₂':∀k i t,MemLp (fun x=>(L k).ρ x*G k i t x) 2 (round (n k)):=
    fun k=>recoveryTimeMask_memLp (L k) (E k) (fun i t ht=>(hEP k i t ht).1)
  have hΨ:∀k i t,VolumeHOne (Ψ k i t) (dΨ k i t):=
    fun k=>recoveryTimeMask_volume (E k) (fun i t ht=>(hEP k i t ht).2.1)
  have hΒ:∀k i t,VolumeHOne (Β k i t) (dΒ k i t):=
    fun k=>recoveryTimeMask_volume (E k) (fun i t ht=>(hEP k i t ht).2.2.1)
  have hForward':∀k,(L k).ForwardChargeData (G k) (V k) D B:=
    fun k=>(L k).recoveryTimeMask_forward (hForward k) (E k) (hEA k)
  have cut':∀k,(L k).WeakRecoveryCutoffData (G k) (Ψ k) (Β k) (dΨ k) (dΒ k) B:=
    fun k=>(L k).recoveryTimeMask_cutoffs (cut k) (E k) (hEA k) (hEP k)
  let WJ k:=(L k).integrableRecoveryJets (hn k) (hPair k).1.continuous (hGm k) (h₂' k)
  have localData':∀k,(L k).WeakLocalChargeData (WJ k) (A k) (Β k) (ε k) c₁ B (J k) (N k) (fun h=>R h k):=
    fun k=>(L k).recoveryTimeMask_local (localData k) (E k) (hEA k) (WJ k)
  exact actual_integrable_row_charge_recovery_smooth_charge_free n hn₂ ι L hT A hPair G V Ψ Β dΨ dΒ ε
    hGm hVm hΨm hΒm hεm hdΨm hdΒm h₂' hΨ hΒ hε hc hC ha hD hB hM hG hc₁ hMass band
    hDisplacement hForward' cut' J N R hJ₀ hR₀ hN₀ hJL hRL hNL localData'
end YauGap.Recovery
