module
public import R532.ActualDiagonalGoodEnergyScalar
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology ContDiff InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonalPhysical_good_bin_norm {α:ℝ}(hα:0<α)(hα1:α<1)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃C₁≥0,∃C₂≥0,∀N:ℝ,∀hN:0<N,∀(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
      (T:ℝ→ℝ)(hT:Measurable T)(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
      (K m k d:ℕ)(i b:ℤ),b∈diagonalDyadicIndices 1 d→
      1≤N^(1-α)*((2:ℝ)^m)⁻¹→1≤N*((2:ℝ)^m)⁻¹*((2:ℝ)^d)⁻¹→
      N^(1-α)*((2:ℝ)^m)⁻¹≤2→
      ∀(v:ℝ→ℂ)(hv:Measurable v)(hV:∀x,‖v x‖≤1),
      let Q:=diagonalDyadicCell K m i
      let q:=diagonalConditional (volume.restrict E) Q (diagonalTimeCell T d b)
      let l:=((2:ℝ)^m)⁻¹
      let a:=((2:ℝ)^(m+k))⁻¹
      let δ:=l*((2:ℝ)^d)⁻¹
      let h:=diagonalGoodTimeTest E K m k d i b T v
      let hh:=diagonalGoodTimeTest_supported E hE K m k d i b T hT v hv hV
      let A:=(diagonalPhysicalData hN α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB).physicalOperator

      ‖A.adjoint ((actualSupportedTest_memLp hh (diagonalDyadicCell_measurable K m i) (diagonalDyadicCell_finite K m i)).toLp h)‖/(N^(α/4)*Real.sqrt l) ≤
        C₁*(((2:ℝ)^k)⁻¹)^(1/4:ℝ)*Real.sqrt ((∫x in Q,‖h x‖^2)/l)+
        C₂*(((2:ℝ)^d)⁻¹)^(1/4:ℝ)*q :=by
  obtain ⟨C,hC,hEnergy⟩:=diagonalPhysical_good_energy hα hα1 χ hχ hs
  let J:=∫z,diagonalSoftTimeWeightBase z
  have hJ:0≤J:=integral_nonneg fun z=>diagonalSoftTimeWeight_nonneg (by norm_num) 0 z
  refine ⟨Real.sqrt (Real.sqrt 2*C*6),by positivity,Real.sqrt (Real.sqrt 2*C*32*J),by positivity,?_⟩
  intro N hN E hE hEV T hT B hB hχB K m k d i b hb hAl hNδ hScale v hv hV
  dsimp only
  let Q:=diagonalDyadicCell K m i
  let l:=((2:ℝ)^m)⁻¹
  let a:=((2:ℝ)^k)⁻¹
  let δ:=((2:ℝ)^d)⁻¹
  let q:=diagonalConditional (volume.restrict E) Q (diagonalTimeCell T d b)
  let h:=diagonalGoodTimeTest E K m k d i b T v
  let hh:=diagonalGoodTimeTest_supported E hE K m k d i b T hT v hv hV
  let A:=(diagonalPhysicalData hN α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB).physicalOperator
  let u:=A.adjoint ((actualSupportedTest_memLp hh (diagonalDyadicCell_measurable K m i) (diagonalDyadicCell_finite K m i)).toLp h)
  let I:=∫x in Q,‖h x‖^2
  have hI:0≤I:=integral_nonneg (fun _=>sq_nonneg _)
  have hInt:Integrable (fun x=>‖h x‖^2) (volume.restrict Q):=
    ((actualSupportedTest_memLp hh (diagonalDyadicCell_measurable K m i) (diagonalDyadicCell_finite K m i)).restrict Q).norm.integrable_sq
  have hIEq:(∫⁻x in Q,ENNReal.ofReal (‖h x‖)^2)=ENNReal.ofReal I:=by
    unfold I
    rw[ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun x=>sq_nonneg _)]
    apply lintegral_congr
    intro x
    exact (ENNReal.ofReal_pow (norm_nonneg _) 2).symm
  have H:=hEnergy N hN E hE hEV T hT B hB hχB K m k d i b hb hAl hNδ v hv hV
  dsimp only at H
  change ENNReal.ofReal ‖u‖^2≤ENNReal.ofReal (Real.sqrt N*C)*
    (ENNReal.ofReal (6*Real.sqrt (((2:ℝ)^(m+k))⁻¹))*(∫⁻x in Q,ENNReal.ofReal (‖h x‖)^2)+
      ENNReal.ofReal (32*q^2*l*Real.sqrt (l*δ)*J)) at H
  rw[hIEq,←ENNReal.ofReal_pow (norm_nonneg _),←ENNReal.ofReal_mul (by positivity:0≤6*Real.sqrt (((2:ℝ)^(m+k))⁻¹)),
    ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at H
  have he:((2:ℝ)^(m+k))⁻¹=l*a:=by unfold l a;rw[pow_add,mul_inv]
  rw[he] at H
  exact diagonalGood_energy_scalar hN (by positivity) (by positivity) (by positivity) hC hI hJ
    (diagonalConditional_nonneg _ _ _) (norm_nonneg _) hScale H

end
end R532
