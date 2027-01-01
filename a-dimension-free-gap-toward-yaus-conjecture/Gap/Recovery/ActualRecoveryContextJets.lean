module

public import Gap.Recovery.PhysicalRecoveryWindowJet
public import Gap.Recovery.ActualRecoveryList
public import Gap.Angular.CommonPrimitiveBorel
public import Gap.Recovery.WeakBivectorHeatCommutation
public import Gap.Selection.PotentialCappedLimit
public import Gap.Geometry.CommonScaleVolumeJet

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Endpoint Moving Selection
open scoped ENNReal ContDiff Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- Only the moving time coordinate is set to zero off the support of
the physical log-time law. The four original stationary coordinates,
including the signed amplitude, remain unchanged everywhere. -/
def recoveryContextGate (T : ℝ) (ctx : ℝ → Amb n → Fin 5 → ℝ)
    (t : ℝ) (x : Amb n) (k : Fin 5) : ℝ :=
  if k=4 ∧ t∉Ioc 0 T then 0 else ctx t x k

theorem recoveryContextGate_on_time {T t : ℝ} {ctx : ℝ → Amb n → Fin 5 → ℝ}
    (ht : t∈Ioc 0 T) (x : Amb n) : recoveryContextGate T ctx t x = ctx t x := by
  funext k
  simp [recoveryContextGate,ht]

theorem recoveryContextGate_measurable (T : ℝ) {ctx : ℝ → Amb n → Fin 5 → ℝ}
    (hc : Measurable (Function.uncurry ctx)) :
    Measurable (Function.uncurry (recoveryContextGate T ctx)) := by
  apply Measurable.of_eval
  intro k
  have hm : Measurable (fun z : ℝ × Amb n => ctx z.1 z.2 k) := (measurable_pi_apply k).comp hc
  by_cases hk : k=4
  · subst k
    change Measurable (fun z : ℝ × Amb n => if (4:Fin 5)=4 ∧ z.1∉Ioc 0 T then 0 else ctx z.1 z.2 4)
    simp only [true_and]
    exact Measurable.ite (measurableSet_Ioc.preimage measurable_fst).compl measurable_const hm
  · change Measurable (fun z : ℝ × Amb n => if k=4 ∧ z.1∉Ioc 0 T then 0 else ctx z.1 z.2 k)
    simp only [hk,false_and,if_false]
    exact hm

/-- The gate leaves the full actual activation mass exactly unchanged.
Only the zero log-time complement is involved; no spatial change. -/
theorem recoveryContextGate_mass (I : Finset ℕ) (T K : ℝ)
    (ctx : ℕ → ℝ → Amb n → Fin 5 → ℝ) :
    commonActivatedMass ρ I T K (fun i=>recoveryContextGate T (ctx i)) =
      commonActivatedMass ρ I T K ctx := by
  unfold commonActivatedMass
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply lintegral_congr_ae
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T),t∈Ioc 0 T)] with t ht
  exact lintegral_congr fun x => by rw [recoveryContextGate_on_time ht]

/-- The actual four retained stationary first jets and fifth common-scale
jet give a jointly Borel weak derivative of the entire time-gated physical
context. No derivative is assigned arbitrarily on the active interval. -/
theorem recovery_physical_context_jets (Q : CommonPhysicalSources hn p pair s ι) (hs : 0<s)
    {T : ℝ} (hTU : 2*T≤Q.U) (ctx : ℝ → Amb n → Fin 5 → ℝ)
    (hctx : Measurable (Function.uncurry ctx))
    (f : Fin 5 → Amb n → ℝ) (df : Fin 5 → Amb n → Amb n)
    (hd : ∀ k, k≠4 → Measurable (df k))
    (hJet : ∀ k,k≠4 → VolumeHOne (f k) (df k))
    (hSta : ∀ t x k,k≠4 → ctx t x k=f k x)
    (hMov : ∀ t x,ctx t x 4=Q.scale t x/s) :
    ∃ dc : ℝ → Amb n → Fin 5 → Amb n,
      (∀ k,Measurable (fun z : ℝ × Amb n => dc z.1 z.2 k)) ∧
      (∀ t k,VolumeHOne (fun x=>recoveryContextGate T ctx t x k) (fun x=>dc t x k)) ∧
      (∀ t x k,k≠4 → dc t x k=df k x) ∧
      (∀ t∈Ioc 0 T,∀ x,dc t x 4=s⁻¹ • gradS (Q.scale t) x) := by
  let dc (t : ℝ) (x : Amb n) (k : Fin 5) : Amb n :=
    if k=4 then if t∈Ioc 0 T then s⁻¹ • gradS (Q.scale t) x else 0 else df k x
  refine ⟨dc,?_,?_,?_,?_⟩
  · intro k
    by_cases hk : k=4
    · subst k
      have hm := common_scale_gradient_borel Q hs
      have hG : Measurable (fun z : ℝ×Amb n => s⁻¹ • (if z.1∈Ioc 0 Q.U then gradS (Q.scale z.1) z.2 else 0)) :=
        hm.const_smul s⁻¹
      have hM : Measurable (fun z : ℝ×Amb n => if z.1∈Ioc 0 T then
          s⁻¹ • (if z.1∈Ioc 0 Q.U then gradS (Q.scale z.1) z.2 else 0) else 0) :=
        Measurable.ite (measurableSet_Ioc.preimage measurable_fst) hG measurable_const
      convert hM using 1
      funext z
      by_cases ht : z.1∈Ioc 0 T
      · have ht' : z.1∈Ioc 0 Q.U := ⟨ht.1,by linarith only [ht.1,ht.2,hTU]⟩
        simp only [dc,if_pos rfl,if_pos ht,if_pos ht']
      · simp only [dc,if_pos rfl,if_neg ht]
    · have hD : Measurable (fun z : ℝ×Amb n => df k z.2) := (hd k hk).comp measurable_snd
      simpa only [dc,hk,if_false] using hD
  · intro t k
    by_cases hk : k=4
    · subst k
      by_cases ht : t∈Ioc 0 T
      · have htU : t∈Ioc 0 Q.U := ⟨ht.1,by linarith only [ht.1,ht.2,hTU]⟩
        have hJ := actual_common_normalized_scale_HOne Q hs htU
        apply volumeHOne_congr_ae hJ
        · exact ae_of_all _ fun x => by
            change Q.scale t x/s = recoveryContextGate T ctx t x 4
            rw [recoveryContextGate_on_time ht,hMov]
        · exact ae_of_all _ fun x => by
            simp only [dc,if_pos rfl,if_pos ht]
      · have hJ := volumeHOne_of_smooth (contDiff_const : ContDiff ℝ ∞ (fun _ : Amb n => (0:ℝ)))
        apply volumeHOne_congr_ae hJ
        · exact ae_of_all _ fun x => by
            simp only [recoveryContextGate,true_and,if_pos ht]
        · exact ae_of_all _ fun x => by
            simp only [dc,if_pos rfl,if_neg ht]
            simp [gradS,gradient]
    · apply volumeHOne_congr_ae (hJet k hk)
      · exact ae_of_all _ fun x => by simp [recoveryContextGate,hk,hSta t x k hk]
      · exact ae_of_all _ fun x => by simp [dc,hk]
  · intro t x k hk; simp [dc,hk]
  · intro t ht x; simp only [dc,if_pos rfl,if_pos ht]

end YauGap.Recovery
