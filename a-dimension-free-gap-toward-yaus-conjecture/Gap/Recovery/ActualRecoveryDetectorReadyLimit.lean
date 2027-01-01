module
public import Gap.Recovery.ActualRecoveryDetectorReady
public import Gap.Recovery.IntegrableRowChargeRecovery

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection RecoveryGradientList
open scoped ENNReal ContDiff Topology

set_option maxHeartbeats 1700000 in
/-- The exact detector-ready sequence is consumed by the native
row-specific Proposition 9.1, with only its separate original
short-displacement estimate remaining. -/
theorem recovery_detector_ready_mass_zero
    (n : ℕ→ℕ) (hn₂ : ∀ k,2≤n k)
    (L : (k : ℕ)→RecoveryGradientList (n k) ℕ) (hT : ∀ k,(L k).T≤1)
    (A : (k : ℕ)→Amb (n k)→End (n k)) (hPair : ∀ k,SmoothPair (L k).ρ (A k))
    (g V ψ β : (k : ℕ)→ℕ→ℝ→Amb (n k)→ℝ)
    (ε : (k : ℕ)→ℕ→ℝ→Measure (Amb (n k)))
    {D B M G : ℝ} (hD : 0≤D) (hB : 0≤B) (hM : 0≤M) (hG : 0≤G)
    (J N R : ℕ→ℝ) (hJ : ∀ k,0≤J k) (hN : ∀ k,0≤N k) (hR : ∀ k,0≤R k)
    (hJL : Tendsto J atTop (𝓝 0)) (hNL : Tendsto N atTop (𝓝 0)) (hRL : Tendsto R atTop (𝓝 0))
    (ready : ∀ k,RecoveryDetectorReady (L k) (zero_lt_two.trans_le (hn₂ k)) (A k) (g k) (V k) (ψ k) (β k) (ε k)
      D B (J k) (N k) (R k))
    (hMass : ∀ k,(L k).mass≤ENNReal.ofReal M)
    (hDisplacement : ∀ d>0,∀ r∈Ioc (0:ℝ) (1/2),
      limsup (fun k=>(L k).displacement d r) atTop≤ENNReal.ofReal (G*r^(49/200:ℝ))) :
    Tendsto (fun k=>(L k).mass) atTop (𝓝 0) := by
  have ha : 0<(Real.log 2)^2/491520000 := div_pos (sq_pos_of_pos (Real.log_pos (by norm_num))) (by norm_num)
  apply actual_integrable_row_charge_recovery n hn₂ (fun _=>ℕ) L hT A hPair g V ψ β
    (fun k=>(ready k).dψ) (fun k=>(ready k).dβ) ε
    (fun k=>(ready k).hgm) (fun k=>(ready k).hVm) (fun k=>(ready k).hψm) (fun k=>(ready k).hβm)
    (fun k=>(ready k).hεm) (fun k=>(ready k).hdψm) (fun k=>(ready k).hdβm) (fun k=>(ready k).h₂)
    (fun k=>(ready k).hψ) (fun k=>(ready k).hβ) (fun k=>(ready k).hb) (fun k=>(ready k).hε)
    (c:=1/2) (C:=3) (a:=(Real.log 2)^2/491520000) (c₁:=1/2)
    (by norm_num) (by norm_num) ha hD hB hM hG (by norm_num) hMass (fun k=>(ready k).band)
    hDisplacement (fun k=>(ready k).forward) (fun k=>(ready k).cut) J N (fun _=>R)
    hJ (fun _=>hR) hN hJL (fun _ _=>hRL) hNL
  intro k
  exact (ready k).localData _

end YauGap.Recovery
