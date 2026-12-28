module
public import R529.ProjectedStretchBound
public import R529.BLNumerics

@[expose] public section
namespace R529
open Set Finset Matrix MeasureTheory
open scoped BigOperators ENNReal Topology
noncomputable section
set_option maxHeartbeats 500000

def unitVolumeBound (n:ℕ):ℝ≥0∞:=1+∑i:Fin (n+1),unitBallVolume i.val

lemma unitVolumeBound_finite (n:ℕ):unitVolumeBound n<∞:=
  ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.sum_lt_top.mpr fun _ _=>unitBallVolume_finite _⟩

lemma unitVolumeBound_le (n j:ℕ)(hj:j≤n):unitBallVolume j≤unitVolumeBound n:=by
  let i:Fin (n+1):=⟨j,by omega⟩
  have h:unitBallVolume i.val≤∑i:Fin (n+1),unitBallVolume i.val:=
    Finset.single_le_sum (f:=fun j:Fin (n+1)=>unitBallVolume j.val) (fun j _=>bot_le) (Finset.mem_univ i)
  exact h.trans (show (∑i:Fin (n+1),unitBallVolume i.val)≤1+∑i:Fin (n+1),unitBallVolume i.val from le_add_of_nonneg_left (show 0≤(1:ℝ≥0∞) from bot_le))

def higherStepConstant (n:ℕ)(q:ℝ):ℝ≥0∞:=
  ENNReal.ofReal (higherDetConstant n)^(q-1)*(n:ℝ≥0∞)^((n:ℝ)*(q-1))*
    unitVolumeBound n^q/unitBallVolume n

lemma higherStepConstant_finite (n:ℕ){q:ℝ}(hq:1<q):higherStepConstant n q<∞:=by
  unfold higherStepConstant
  rw [div_eq_mul_inv]
  apply ENNReal.mul_lt_top
  · apply ENNReal.mul_lt_top
    · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (sub_pos.mpr hq).le ENNReal.ofReal_ne_top)
        (ENNReal.rpow_lt_top_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hq).le) (ENNReal.natCast_ne_top n))
    · exact ENNReal.rpow_lt_top_of_nonneg (by linarith) (unitVolumeBound_finite n).ne
  · exact ENNReal.inv_lt_top.mpr (unitBallVolume_pos n)

theorem actual_step_BL_pointwise {n m:ℕ}(hn:0<n)(P:StepDensity n)(A:RadialMatrix n P.degree)(hA:IsUnit A)
    (hM:radialTarget A P.tripleMeasure)(x:Coord n)
    (k:Fin m→ℕ)(E:∀i:Fin m,Plane n (k i))(p:Fin m→ℝ)
    (hp:∀i,0<p i)(hq:1<∑i,p i)(hscale:∑i,p i*((n:ℝ)-(k i:ℝ))=n):
    ENNReal.ofReal (P.value x)^((∑i,p i)-1)*(blConstant E p)⁻¹≤
      higherStepConstant n (∑i,p i)*∏i,P.higherRawFactor A (k i) (x,E i)^(p i):=by
  let q:=∑i,p i
  by_cases hx:0<P.value x
  · obtain ⟨v,hV,hdet,hN⟩:=P.actual_maxdet hn A hA hM x hx
    let T:=matrixSpaceEquiv (columnMatrix v) hV
    let D:=ENNReal.ofReal T.toLinearMap.normDet
    let J:=fun i:Fin m=>ENNReal.ofReal (inverseStretch T (E i))
    let L:=fun i:Fin m=>P.higherRawFactor A (k i) (x,E i)
    let d:=ENNReal.ofReal (P.degree:ℝ)
    let N:ℝ≥0∞:=n
    let C:=ENNReal.ofReal (higherDetConstant n)
    have hdeg:0<(P.degree:ℝ):=by exact_mod_cast P.degree_pos
    have hnR:0<(n:ℝ):=by exact_mod_cast hn
    have hD0:D≠0:=(ENNReal.ofReal_pos.mpr (matrixEquiv_normDet_pos T)).ne'
    have hDf:D≠∞:=ENNReal.ofReal_ne_top
    have hfd:ENNReal.ofReal (P.value x)*D*d^n≤C:=by
      dsimp [D,d,C,T]
      rw [←ENNReal.ofReal_pow hdeg.le,←ENNReal.ofReal_mul (P.value_nonneg x),
        ←ENNReal.ofReal_mul (mul_nonneg (P.value_nonneg x) (LinearMap.normDet_nonneg _)),
        matrixSpaceEquiv_normDet]
      exact ENNReal.ofReal_le_ofReal hdet
    have hA0:0<N*d:=ENNReal.mul_pos (by dsimp [N];exact_mod_cast hn.ne') (ENNReal.ofReal_pos.mpr hdeg).ne'
    have hAf:N*d<∞:=ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) ENNReal.ofReal_lt_top
    have hJ(i:Fin m):J i≤(N*d)^(k i)*L i:=by
      have S:=P.higherRawFactor_stretch_lower hn A hA x hx T (fun w=>by simpa only [T,matrixSpaceEquiv_apply] using hN w) (E i)
      have he:ENNReal.ofReal ((n:ℝ)*(P.degree:ℝ))=N*d:=by rw [ENNReal.ofReal_mul hnR.le,ENNReal.ofReal_natCast]
      have hEq:ENNReal.ofReal (inverseStretch T (E i)*((n:ℝ)*(P.degree:ℝ))⁻¹^(k i))=
          J i*((N*d)⁻¹)^(k i):=by
        rw [ENNReal.ofReal_mul (inverseStretch_pos T (E i)).le,ENNReal.ofReal_pow (inv_nonneg.mpr (mul_nonneg hnR.le hdeg.le)),
          ENNReal.ofReal_inv_of_pos (mul_pos hnR hdeg),he]
      rw [hEq] at S
      have hP: (N*d)^(k i)*((N*d)⁻¹)^(k i)=1:=by rw [←mul_pow,ENNReal.mul_inv_cancel hA0.ne' hAf.ne,one_pow]
      calc
        J i=(N*d)^(k i)*(J i*((N*d)⁻¹)^(k i)):=by
          rw [←mul_assoc,mul_comm ((N*d)^(k i)) (J i),mul_assoc,hP,mul_one]
        _≤_:=mul_le_mul' le_rfl S
    have hB0:=bl_inverse_ellipsoid T E p (fun i=>(hp i).le)
    have hB1:(blConstant E p)⁻¹≤(∏i,(D*J i*unitBallVolume (n-k i))^(p i))/(D*unitBallVolume n):=by
      have he(i:Fin m):ENNReal.ofReal (T.toLinearMap.normDet*inverseStretch T (E i))=D*J i:=
        ENNReal.ofReal_mul (LinearMap.normDet_nonneg _)
      simp_rw [he] at hB0
      exact hB0
    have hBP:=ennreal_product_power_bound p (fun i=>(hp i).le) D (unitVolumeBound n) J
      (fun i=>unitBallVolume (n-k i)) (fun i=>unitVolumeBound_le n _ (Nat.sub_le _ _))
    have HB:(blConstant E p)⁻¹≤D^(q-1)*(∏i,J i^(p i))*unitVolumeBound n^q/unitBallVolume n:=by
      have H:=hB1.trans (ENNReal.div_le_div hBP le_rfl)
      exact H.trans_eq (remove_det_from_ratio hD0 hDf (le_of_lt hq) _ _ _)
    exact actual_bl_pointwise_numerical k p (fun i=>(hp i).le) hq
      (sum_dimension_balance k p (fun i=>plane_dim_le (E i)) hscale) _ D d N C _ _ _ J L hD0 hDf hfd HB hJ
  · have hz:P.value x=0:=le_antisymm (le_of_not_gt hx) (P.value_nonneg x)
    rw [hz,ENNReal.ofReal_zero,ENNReal.zero_rpow_of_pos (sub_pos.mpr hq),zero_mul]
    exact bot_le

end
end R529
