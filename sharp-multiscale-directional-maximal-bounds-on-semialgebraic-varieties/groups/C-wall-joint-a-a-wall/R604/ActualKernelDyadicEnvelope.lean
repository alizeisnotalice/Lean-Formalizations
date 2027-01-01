module
public import R604.ActualFormalKernelFourier
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section

def kernelDyadicConstant {s:ℕ} (K:AmbientPacket s):ℝ:=
  (2:ℝ)^(s+1)*SchwartzMap.seminorm ℝ (s+1) 0 K+
    SchwartzMap.seminorm ℝ 0 0 K

theorem kernelDyadicConstant_nonneg {s:ℕ} (K:AmbientPacket s):0≤kernelDyadicConstant K:=by
  unfold kernelDyadicConstant
  positivity

def kernelDyadicCube (s j:ℕ):Set (Ambient s):=groupRadiusBox (fun _=>(2:ℝ)^j)

def kernelDyadicWeight {s:ℕ} (K:AmbientPacket s) (j:ℕ):ℝ≥0∞:=
  ENNReal.ofReal (kernelDyadicConstant K/((2:ℝ)^j)^(s+1))

theorem kernelDyadicCube_measurable (s j:ℕ):MeasurableSet (kernelDyadicCube s j):=groupRadiusBox_measurable _

/-- Actual Schwartz decay supplies a summable dyadic cube envelope
using only two explicitly named seminorms. -/
theorem actual_kernel_dyadic_envelope {s:ℕ} (K:AmbientPacket s) (t:Ambient s):
    ENNReal.ofReal ‖K t‖≤∑'j:ℕ,(kernelDyadicCube s j).indicator (fun _=>kernelDyadicWeight K j) t:=by
  have hex:∃j:ℕ,‖t‖≤(2:ℝ)^j:=by
    obtain ⟨j,hj⟩:=exists_nat_gt ‖t‖
    refine ⟨j,hj.le.trans ?_⟩
    exact_mod_cast (show j≤2^j from Nat.lt_two_pow_self.le)
  let j:=Nat.find hex
  have hj:‖t‖≤(2:ℝ)^j:=Nat.find_spec hex
  have hjCube:t∈kernelDyadicCube s j:=by
    intro i
    have H:|t i|≤(2:ℝ)^j:=(by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le t i).trans hj)
    exact abs_le.mp H
  have hB:‖K t‖≤kernelDyadicConstant K/((2:ℝ)^j)^(s+1):=by
    by_cases hz:j=0
    · rw [hz,pow_zero,one_pow,div_one]
      apply (SchwartzMap.norm_le_seminorm ℝ K t).trans
      unfold kernelDyadicConstant
      exact le_add_of_nonneg_left (by positivity)
    · have hprev:¬‖t‖≤(2:ℝ)^(j-1):=fun H=>by
        have H':j≤j-1:=Nat.find_min' hex H
        omega
      have hGrow:(2:ℝ)^j≤2*‖t‖:=by
        have H: (2:ℝ)^(j-1)<‖t‖:=lt_of_not_ge hprev
        conv_lhs => rw [show j=j-1+1 by omega,pow_succ,mul_comm]
        linarith
      apply (le_div_iff₀ (by positivity :0<((2:ℝ)^j)^(s+1))).mpr
      have hPow:=pow_le_pow_left₀ (by positivity :0≤(2:ℝ)^j) hGrow (s+1)
      calc
        ‖K t‖*((2:ℝ)^j)^(s+1)≤‖K t‖*(2*‖t‖)^(s+1):=mul_le_mul_of_nonneg_left hPow (norm_nonneg _)
        _=(2:ℝ)^(s+1)*(‖t‖^(s+1)*‖K t‖):=by rw [mul_pow];ring
        _≤(2:ℝ)^(s+1)*SchwartzMap.seminorm ℝ (s+1) 0 K:=
          mul_le_mul_of_nonneg_left (SchwartzMap.norm_pow_mul_le_seminorm ℝ K (s+1) t) (by positivity)
        _≤kernelDyadicConstant K:=by unfold kernelDyadicConstant;exact le_add_of_nonneg_right (by positivity)
  have hSingle:ENNReal.ofReal ‖K t‖≤(kernelDyadicCube s j).indicator (fun _=>kernelDyadicWeight K j) t:=by
    rw [indicator_of_mem hjCube]
    exact ENNReal.ofReal_le_ofReal hB
  exact hSingle.trans (le_tsum (fun j:ℕ=>(kernelDyadicCube s j).indicator (fun _=>kernelDyadicWeight K j) t) j)

theorem kernelDyadic_cube_mass {s:ℕ} (K:AmbientPacket s) (j:ℕ):
    kernelDyadicWeight K j*groupRadiusVolume (fun _:Fin s=>(2:ℝ)^j)=
      ENNReal.ofReal (kernelDyadicConstant K*(2:ℝ)^s)*((2:ℝ≥0∞)⁻¹)^j:=by
  have hPos:0<(2:ℝ)^j:=by positivity
  unfold kernelDyadicWeight groupRadiusVolume
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity [kernelDyadicConstant_nonneg K])]
  rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity [kernelDyadicConstant_nonneg K])]
  congr 1
  rw [mul_pow,pow_succ,inv_pow]
  field_simp

end
end R604
