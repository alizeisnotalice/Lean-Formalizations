module
public import R532.ActualDiagonalPartitionPacket
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform SchwartzMap ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem diagonalPacket_power_integrable (g:LinePacket){p:ℝ}(hp:0<p):Integrable (fun x=>‖g x‖^p):=by
  simpa [ENNReal.toReal_ofReal hp.le] using
    (g.memLp (ENNReal.ofReal p) (by simpa [ENNReal.ofReal_eq_zero] using hp) volume).integrable_norm_rpow
      (by simpa [ENNReal.ofReal_eq_zero] using hp) ENNReal.ofReal_ne_top

theorem diagonalPacket_lintegral (g:LinePacket){p:ℝ}(hp:0<p):
    (∫⁻x,‖g x‖ₑ^p)=ENNReal.ofReal (∫x,‖g x‖^p):=by
  rw[ofReal_integral_eq_lintegral_ofReal (diagonalPacket_power_integrable g hp)
    (ae_of_all _ fun _=>Real.rpow_nonneg (norm_nonneg _) _)]
  apply lintegral_congr
  intro x
  rw[←ofReal_norm,←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

theorem diagonalNormalize_mass_real (g:LinePacket)(p:ℝ):
    (∫x,‖diagonalNormalize g x‖^p)=(2*Real.pi)^(p-1)*(∫x,‖g x‖^p):=by
  have H:=fractionalNormalizedPacket_mass g 1 p (by norm_num)
  unfold physicalPMass at H
  have he:(fun x:ℝ=>‖((diagonalNormalize g).toLp 2:ℝ→ℂ) x‖^p)=ᵐ[volume] fun x=>‖diagonalNormalize g x‖^p:=by
    filter_upwards[SchwartzMap.coeFn_toLp (diagonalNormalize g) (by norm_num:(2:ℝ≥0∞)≠0) volume] with x hx
    rw[hx]
  change (∫x,‖((diagonalNormalize g).toLp 2:ℝ→ℂ) x‖^p)=_ at H
  rw[integral_congr_ae he,mul_one] at H
  exact H

theorem diagonalPartition_mass (p s:ℝ)(hp:2≤p):
    ∃C≥0,∀n:ℕ,∀g:LinePacket,
      (∑j∈Finset.range n,∫x,‖diagonalProjectedPacket s j g x‖^p)≤C*(∫x,‖g x‖^p):=by
  obtain ⟨C,hC,hLP⟩:=diagonalWeighted_family_LP diagonalPartition diagonalPartition_smooth diagonalPartition_support
    (b:=1) (by norm_num) s p hp
  have hp0:0<p:=by linarith
  refine ⟨C.toReal,ENNReal.toReal_nonneg,?_⟩
  intro n g
  let f:=diagonalNormalize g
  let F:=fun j=>diagonalNormalize (diagonalProjectedPacket s j g)
  have H:=hLP n (f.toLp 2)
  have he:(∫⁻x,‖(f.toLp 2:LineL2) x‖ₑ^p)=∫⁻x,‖f x‖ₑ^p:=by
    apply lintegral_congr_ae
    filter_upwards[SchwartzMap.coeFn_toLp f (by norm_num:(2:ℝ≥0∞)≠0) volume] with x hx
    rw[hx]
  rw[he,diagonalPacket_lintegral f hp0] at H
  have hEq:(∑i:Fin n,∫⁻x,‖diagonalSmoothProjection (diagonalDyadicInverseWeight diagonalPartition 1 s i.val) (f.toLp 2) x‖ₑ^p)=
      ∑i:Fin n,ENNReal.ofReal (∫x,‖F i.val x‖^p):=by
    apply Finset.sum_congr rfl
    intro i hi
    rw[←diagonalPacket_lintegral (F i.val) hp0]
    apply lintegral_congr
    intro x
    exact congrArg (fun z:ℂ=>‖z‖ₑ^p) (diagonalProjectedPacket_normal s i.val g x).symm
  rw[hEq] at H
  have hR:=ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) H
  rw[ENNReal.toReal_sum (fun i _=>ENNReal.ofReal_ne_top),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _)] at hR
  simp_rw[ENNReal.toReal_ofReal (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _),
    ] at hR
  dsimp only[F,f] at hR
  simp_rw[diagonalNormalize_mass_real] at hR
  rw[←Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun j:ℕ=>∫x,‖diagonalProjectedPacket s j g x‖^p)] at hR
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos Real.two_pi_pos (p-1))
  simpa [f,diagonalNormalize_mass_real,mul_assoc,mul_comm,mul_left_comm] using hR
end
end R532
