module

public import Gap.Angular.ParetoAngularCutoff

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Comparison YauGap.Selection YauGap.Endpoint

def angularCutoffNearCoeff (C : ℝ) : ℝ :=
  192*((192*C*Real.exp 1935000+bandHeatConstant C)*(1/(5/4)+1/96))

def angularCutoffFarCoeff (C : ℝ) : ℝ := 24*C*Real.exp 1935000

set_option maxHeartbeats 950000 in
/-- Physical rotation-angle transfer, at each outer time, costs the
sum of the high omitted source and the long-time Pareto tail. -/
theorem actual_angular_cutoff_at_time {n : ℕ} {ρ W F : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M c C T)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (ht₁ : t ≤ 1) (hCut : 2*cutoffTime t ≤ ε^2/32)
    (hN : (10^9:ℝ)*((8:ℕ)+1) ≤ -Real.log t) (hLog : Real.log C ≤ 3*(-Real.log t))
    (m : MaskAt (B.central t) 1 F)
    (hW : Charge W) (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u))
    (hLaw : raw (ρ*W) = B.law)
    {K : ℝ} (hqK : ‖weightedH2Value B.p B.q‖^2 ≤ K)
    (hE : (∫ x,⟪A x (roundH2Gradient B.u x),roundH2Gradient B.u x⟫_ℝ ∂weighted ρ) ≤ 9*K)
    (hMass : ((raw (ρ*W)) univ).toReal ≤ M^2*K) :
    let χ := sharpHighMovingCutoff s t (B.scale t)
    let H x := (1-χ x)*W x
    let I f l := RoundNormal.angularI n hn ρ A l ((W*F) ∘ radial n) (f ∘ radial n)
    movingPareto (fun z => ENNReal.ofReal (I W (z*t))) ≤
      movingPareto (fun z => ENNReal.ofReal (I H (min (z*t) (cutoffTime t))))+
      ENNReal.ofReal ((angularCutoffNearCoeff C+angularCutoffFarCoeff C)*s*(M^2*K)*t^7) := by
  let χ := sharpHighMovingCutoff s t (B.scale t)
  let H x := (1-χ x)*W x
  let J x := χ x*W x
  let I f l := RoundNormal.angularI n hn ρ A l ((W*F) ∘ radial n) (f ∘ radial n)
  let L := cutoffTime t
  let D₀ := 192*C*Real.exp 1935000+bandHeatConstant C
  let D₁ := angularCutoffNearCoeff C
  let D₂ := angularCutoffFarCoeff C
  let P := M^2*K
  have hK := (sq_nonneg ‖weightedH2Value B.p B.q‖).trans hqK
  have hP : 0 ≤ P := mul_nonneg (sq_nonneg _) hK
  have hC := B.Cpos
  have hs := B.hs
  have ht₀ := ht.1
  have hD₀ : 0 ≤ D₀ := by unfold D₀ bandHeatConstant; positivity
  have hD₁ : 0 ≤ D₁ := by unfold D₁ angularCutoffNearCoeff; change 0 ≤ 192*(D₀*(1/(5/4)+1/96)); positivity
  have hD₂ : 0 ≤ D₂ := by unfold D₂ angularCutoffFarCoeff; positivity
  have hL : t ≤ L := cutoffTime_ge ht.1 ht₁
  have hHd := actual_cutoff_angle_source B ht hW hWL hqK hE
  have hWsplit : W = H+J := funext (fun x => by unfold H J; simp only [Pi.add_apply]; ring)
  have hBridge := pareto_angular_cutoff_le hn B.p pair ht.1 hL (hW.mul m.charge) hW hHd.2.1 hHd.1 hWsplit
  have hNear : (∫⁻ l in Ioc t L, ENNReal.ofReal (movingHeatTimeDensity t l*I J l)) ≤
      ENNReal.ofReal (D₁*s*P*t^7) := by
    have he := actual_high_angular_time_budget B ht ht₁ hCut 8 hN hLog hW hHd.1 hLaw m hHd.2.2.2.2.2.2
    refine (lintegral_mono_ae ((ae_restrict_mem (s := Ioc t L) measurableSet_Ioc).mono fun l hl => ?_)).trans (he.trans ?_)
    · have hl₀ : 0 < l := ht.1.trans hl.1
      have hA := (actual_angles_le_scalar hn B.p pair hl₀ (hW.mul m.charge) hHd.1).2.1
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hA)
        (by unfold movingHeatTimeDensity; positivity))
    · have hM : ((raw (ρ*J)) univ).toReal ≤ P := hHd.2.2.2.2.2.1
      have hF : 0 ≤ 192*(D₀*(s/t)*t^8)*(1/(5/4)+1/96) := by positivity
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (192*(D₀*(s/t)*t^8)*(1/(5/4)+1/96))*((raw (ρ*J)) univ).toReal := by unfold D₀; ring
        _ ≤ (192*(D₀*(s/t)*t^8)*(1/(5/4)+1/96))*P := mul_le_mul_of_nonneg_left hM hF
        _ = _ := by unfold D₁ angularCutoffNearCoeff D₀; field_simp [ht.1.ne'] <;> ring
  have hFar : (∫⁻ l in Ioi L, ENNReal.ofReal (movingHeatTimeDensity t l*I W l)) ≤
      ENNReal.ofReal (D₂*s*P*t^7) := by
    let R := D₂*(s/t)*P
    have hR : 0 ≤ R := by unfold R; positivity
    have hf : Measurable (fun l : ℝ => ENNReal.ofReal (movingHeatTimeDensity t l)) := by
      unfold movingHeatTimeDensity; fun_prop
    calc
      _ ≤ ∫⁻ l in Ioi L, ENNReal.ofReal R*ENNReal.ofReal (movingHeatTimeDensity t l) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (s := Ioi L) measurableSet_Ioi] with l hl
        have hl₀ := ht.1.trans_le (hL.trans hl.le)
        have hb := (actual_long_angular_tail B ht (hL.trans hl.le) hW hW hLaw m).1.2
        have hb' : I W l ≤ R := by
          have hhR : 0 ≤ D₂*(s/t) := by positivity
          have hhB : I W l ≤ D₂*(s/t)*((raw (ρ*W)) univ).toReal := by simpa only [one_mul,D₂,angularCutoffFarCoeff] using hb
          exact hhB.trans (mul_le_mul_of_nonneg_left hMass hhR)
        rw [← ENNReal.ofReal_mul hR,mul_comm R]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb' (by unfold movingHeatTimeDensity; positivity))
      _ = _ := by
        rw [lintegral_const_mul _ hf,moving_heat_density_tail ht.1 ht₁,← ENNReal.ofReal_mul hR]
        congr 1
        unfold R
        field_simp [ht.1.ne']
  have hBridgeR := hBridge.trans (add_le_add (add_le_add_right hNear _) hFar)
  change movingPareto (fun z => ENNReal.ofReal (I W (z*t))) ≤
    movingPareto (fun z => ENNReal.ofReal (I H (min (z*t) L)))+ENNReal.ofReal (D₁*s*P*t^7)+
      ENNReal.ofReal (D₂*s*P*t^7) at hBridgeR
  rw [add_assoc,← ENNReal.ofReal_add (by positivity) (by positivity)] at hBridgeR
  convert hBridgeR using 4 <;> ring

end YauGap.Geometry
