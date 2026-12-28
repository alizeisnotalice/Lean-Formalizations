module
public import R529.EllipsoidVolume

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter Matrix
open scoped BigOperators ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000
variable {n m:ℕ}{k:Fin m→ℕ}

def blConstant (E:∀i:Fin m,Plane n (k i))(p:Fin m→ℝ):ℝ≥0∞:=
  sInf {C:ℝ≥0∞|∀ f:((i:Fin m)→(complementPlane (E i)).val→ℝ≥0∞),
    (∀i,Measurable (f i))→
    (∫⁻x:Space n,∏i,(f i (projectComplement (E i) x))^(p i))≤
      C*∏i,(∫⁻y,f i y)^(p i)}

def ellipsoidProjectionTest (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k'): (complementPlane E).val→ℝ≥0∞:=
  (projectComplement E '' ellipsoid T).indicator 1

lemma ellipsoidProjectionTest_measurable (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k'):
    Measurable (ellipsoidProjectionTest T E):=
  measurable_const.indicator ((ellipsoid_compact T).image (projectComplement E).continuous).measurableSet

lemma ellipsoidProjectionTest_mass (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k'):
    (∫⁻y,ellipsoidProjectionTest T E y)=ENNReal.ofReal (T.toLinearMap.normDet*inverseStretch T E)*unitBallVolume (n-k'):=by
  rw [ellipsoidProjectionTest,lintegral_indicator_one ((ellipsoid_compact T).image (projectComplement E).continuous).measurableSet,
    projectComplement_ellipsoid_volume]

lemma matrixEquiv_normDet_pos (T:Space n≃ₗ[ℝ] Space n):0<T.toLinearMap.normDet:=by
  have hn:T.toLinearMap.normDet≠0:=by
    intro H
    exact (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp H) (LinearMap.ker_eq_bot.mpr T.injective)
  exact lt_of_le_of_ne (LinearMap.normDet_nonneg _) hn.symm

lemma ellipsoidProjectionTest_mass_pos (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k'):
    0<∫⁻y,ellipsoidProjectionTest T E y:=by
  rw [ellipsoidProjectionTest_mass]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (mul_pos (matrixEquiv_normDet_pos T) (inverseStretch_pos T E))).ne'
    (unitBallVolume_pos _).ne'

lemma ellipsoidProjectionTest_mass_finite (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k'):
    (∫⁻y,ellipsoidProjectionTest T E y)<∞:=by
  rw [ellipsoidProjectionTest_mass]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (unitBallVolume_finite _)

lemma ellipsoidProjectionTest_product_bound (T:Space n≃ₗ[ℝ] Space n)
    (E:∀i:Fin m,Plane n (k i))(p:Fin m→ℝ):
    volume (ellipsoid T)≤∫⁻x:Space n,∏i,(ellipsoidProjectionTest T (E i) (projectComplement (E i) x))^(p i):=by
  rw [←lintegral_indicator_one (ellipsoid_compact T).measurableSet]
  apply lintegral_mono
  intro x
  by_cases hx:x∈ellipsoid T
  · rw [indicator_of_mem hx,Pi.one_apply]
    have he(i:Fin m):ellipsoidProjectionTest T (E i) (projectComplement (E i) x)=1:=by
      rw [ellipsoidProjectionTest,indicator_of_mem (mem_image_of_mem _ hx)]
      rfl
    simp_rw [he,ENNReal.one_rpow,Finset.prod_const_one]
    exact le_rfl
  · rw [indicator_of_notMem hx];exact bot_le

theorem bl_inverse_ellipsoid (T:Space n≃ₗ[ℝ] Space n)(E:∀i:Fin m,Plane n (k i))(p:Fin m→ℝ)
    (hp:∀i,0≤p i):
    (blConstant E p)⁻¹≤
      (∏i,(ENNReal.ofReal (T.toLinearMap.normDet*inverseStretch T (E i))*unitBallVolume (n-k i))^(p i)) /
        (ENNReal.ofReal T.toLinearMap.normDet*unitBallVolume n):=by
  let M:=∏i:Fin m,(∫⁻y,ellipsoidProjectionTest T (E i) y)^(p i)
  have hM0:0<M:=bot_lt_iff_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr fun i _=>(ENNReal.rpow_pos (ellipsoidProjectionTest_mass_pos T (E i)) (ellipsoidProjectionTest_mass_finite T (E i)).ne).ne')
  have hMf:M<∞:=ENNReal.prod_lt_top fun i _=>ENNReal.rpow_lt_top_of_nonneg (hp i) (ellipsoidProjectionTest_mass_finite T (E i)).ne
  have hV0:0<volume (ellipsoid T):=by
    rw [ellipsoid_volume]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (matrixEquiv_normDet_pos T)).ne' (unitBallVolume_pos n).ne'
  have hVf:volume (ellipsoid T)<∞:=by rw [ellipsoid_volume];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (unitBallVolume_finite n)
  have H:volume (ellipsoid T)/M≤blConstant E p:=by
    apply le_sInf
    intro C hC
    change ∀ f:((i:Fin m)→(complementPlane (E i)).val→ℝ≥0∞),_ at hC
    apply (ENNReal.div_le_iff hM0.ne' hMf.ne).mpr
    exact (ellipsoidProjectionTest_product_bound T E p).trans
      (hC (fun i=>ellipsoidProjectionTest T (E i)) (fun i=>ellipsoidProjectionTest_measurable _ _))
  have hh:=ENNReal.inv_le_inv.mpr H
  rw [div_eq_mul_inv,ENNReal.mul_inv (Or.inl hV0.ne') (Or.inl hVf.ne),inv_inv,mul_comm,←div_eq_mul_inv] at hh
  have hMe:M=∏i,(ENNReal.ofReal (T.toLinearMap.normDet*inverseStretch T (E i))*unitBallVolume (n-k i))^(p i):=by
    dsimp only [M]
    apply Finset.prod_congr rfl
    intro i hi
    exact congrArg (fun z:ℝ≥0∞=>z^(p i)) (ellipsoidProjectionTest_mass T (E i))
  rw [hMe,ellipsoid_volume] at hh
  exact hh

end
end R529
