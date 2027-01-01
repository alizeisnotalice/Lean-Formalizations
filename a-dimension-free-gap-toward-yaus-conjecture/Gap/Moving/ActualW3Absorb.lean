module
public import Gap.Angular.W3FinalAbsorption
public import Gap.Moving.ActualAngleComparison
public import Gap.Moving.ActualBivectorTailBridge

@[expose] public noncomputable section
open scoped ENNReal

namespace YauGap.Moving
open YauGap.Geometry

/-- The exact signed absorption in real energy, with positive angle
comparisons kept in their native extended nonnegative form. -/
theorem actual_W3_absorb {E I J V D k R S C₀ C₁ C₂ : ℝ}
    (hE : 0 ≤ E) (hI : 0 ≤ I) (hk : 0 ≤ k) (hR : 0 ≤ R) (hS : 0 ≤ S) (hV₀ : 0 ≤ V)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {H : ℝ≥0∞}
    (hJ : J ≤ E) (hK : ENNReal.ofReal J ≤ H)
    (hT : H ≤ ENNReal.ofReal J+ENNReal.ofReal (S*k))
    (hF : H ≤ ENNReal.ofReal (1+(1/6400:ℝ))*ENNReal.ofReal I+ENNReal.ofReal (R*k))
    (hRev : ENNReal.ofReal I ≤ ENNReal.ofReal (2:ℝ)*H+ENNReal.ofReal (V*k))
    (h19 : (1/1600:ℝ)*E ≤ J+D+C₀*k)
    (h20 : I+D ≤ C₁*k+C₂*Real.sqrt k*Real.sqrt (k+E)) :
    let L := 3200*(C₀+R+C₁+C₂+1600*C₂^2)
    E ≤ L*k ∧ H ≤ ENNReal.ofReal ((L+S)*k) ∧
      ENNReal.ofReal I ≤ ENNReal.ofReal ((2*(L+S)+V)*k) := by
  let L := 3200*(C₀+R+C₁+C₂+1600*C₂^2)
  have hWi : J ≤ (1+(1/6400:ℝ))*I+R*k := by
    have hh := hK.trans hF
    rw [← ENNReal.ofReal_mul (show (0:ℝ) ≤ 1+1/6400 by norm_num),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg hR hk)] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  have hA : E ≤ L*k := w3_final_absorption hE hk hC₂ hR hJ hWi h19 h20
  have hB : H ≤ ENNReal.ofReal ((L+S)*k) := by
    calc
      _ ≤ ENNReal.ofReal E+ENNReal.ofReal (S*k) := hT.trans
        (add_le_add (ENNReal.ofReal_le_ofReal hJ) le_rfl)
      _ = ENNReal.ofReal (E+S*k) := (ENNReal.ofReal_add hE (mul_nonneg hS hk)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith only [hA])
  refine ⟨hA,hB,?_⟩
  have hL : 0 ≤ (L+S)*k := (hE.trans hA).trans (by linarith only [mul_nonneg hS hk])
  calc
    _ ≤ ENNReal.ofReal (2:ℝ)*ENNReal.ofReal ((L+S)*k)+ENNReal.ofReal (V*k) :=
      hRev.trans (add_le_add (mul_le_mul_right hB _) le_rfl)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hL) (mul_nonneg hV₀ hk)]
      congr 1
      ring

end YauGap.Moving
