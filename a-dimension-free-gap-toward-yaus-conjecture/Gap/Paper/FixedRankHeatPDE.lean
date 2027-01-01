module
public import Gap.Paper.FixedRankLieGreen
public import Gap.Paper.FixedRankSemigroup

@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1800000
variable {n k:ℕ}

theorem coordinateRotation_fixedRankProbe_deriv2 (a b x:Amb n)
    {V:Amb n→FixedRank n k}(hV:ContDiff ℝ ∞ V)(L:FixedRank n k→L[ℝ]ℝ):
    deriv (deriv (fun t=>L (rotateFixedRank (coordinateRotation a b t) V x))) 0=
      L (fixedRankLieDerivative (planeKilling a b) (fixedRankLieDerivative (planeKilling a b) V) x):=by
  let K:=planeKilling a b
  have hEq:deriv (fun t=>L (rotateFixedRank (coordinateRotation a b t) V x))=
      fun t=>L (rotateFixedRank (coordinateRotation a b t) (fixedRankLieDerivative K V) x):=by
    funext t
    exact (L.hasFDerivAt.comp_hasDerivAt t (coordinateRotation_fixedRank_derivative a b x hV t)).deriv
  rw [hEq]
  have hD:=coordinateRotation_fixedRank_derivative_zero a b x (fixedRankLieDerivative_contDiff K hV)
  exact (L.hasFDerivAt.comp_hasDerivAt 0 hD).deriv

theorem fixedRankProbe_Casimir_at_identity {V:Amb n→FixedRank n k}(hV:ContDiff ℝ ∞ V)
    (x:Amb n)(L:FixedRank n k→L[ℝ]ℝ):
    let F:=fun g:TensorRotationGroup n=>L (rotateFixedRank g V x)
    rotationLaplacian (EuclideanSpace.basisFun (Fin (n+2)) ℝ) n F (1:TensorRotationGroup n)=
      L (fixedRankCasimir V x):=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K:=fun i j=>planeKilling (e i) (e j)
  let F:=fun g:TensorRotationGroup n=>L (rotateFixedRank g V x)
  let H:=fun i j=>fixedRankLieDerivative (K i j) (fixedRankLieDerivative (K i j) V) x
  have he(p:Fin (n+2)×Fin (n+2)):
      deriv (deriv (F ∘ rotationPath e p (1:TensorRotationGroup n))) 0=L (H p.1 p.2):=by
    unfold rotationPath
    simp only [mul_one,F]
    exact coordinateRotation_fixedRankProbe_deriv2 (e p.1) (e p.2) x hV L
  change rotationLaplacian e n F (1:TensorRotationGroup n)=_
  unfold rotationLaplacian
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  have hSum:(∑i,∑j,L (H i j))=L (∑i,∑j,H i j):=by simp only [map_sum]
  change (1/(2*(n:ℝ)))*(∑i,∑j,L (H i j))=L ((1/(2*(n:ℝ)))•∑i,∑j,H i j)
  rw [hSum,map_smul,smul_eq_mul]

theorem fixedRankHeat_probe_derivative_zero (hn:0<n){V:Amb n→FixedRank n k}
    (hV:ContDiff ℝ ∞ V)(x:Amb n)(L:FixedRank n k→L[ℝ]ℝ):
    HasDerivWithinAt (fun t:ℝ=>L (fixedRankRotationHeat hn (Real.toNNReal t) V x))
      (L (fixedRankCasimir V x)) (Ici 0) 0:=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let C:End n→FixedRank n k:=fun T=>fixedRankPullback T (V (T x))
  let f:End n→ℝ:=fun T=>L (C T)
  let F:TensorRotationGroup n→ℝ:=fun g=>L (rotateFixedRank g V x)
  let i:End n→Amb n×End n:=fun T=>(x,T)
  let W:Amb n×End n→FixedRank n k:=fun p=>fixedRankPullback p.2 (V (p.2 p.1))
  have hi:ContDiff ℝ ∞ i:=contDiff_const.prodMk contDiff_id
  have hC:ContDiff ℝ ∞ C:=show ContDiff ℝ ∞ (W ∘ i) from
    (fixedRankPullback_contDiff_param hV).comp hi
  have hf:ContDiff ℝ 2 f:=(L.contDiff.comp hC).of_le (by simp)
  have hd:=rotationHeat_derivative_smooth_probe_at_zero hn hf
  change HasDerivWithinAt (fun t=>∫g,f (g:End n)∂tensorHeatLaw n hn (Real.toNNReal t))
    (rotationLaplacian e n (fun g:TensorRotationGroup n=>f (g:End n)) 1) (Ici 0) 0 at hd
  have hF:(fun g:TensorRotationGroup n=>f (g:End n))=F:=rfl
  rw [hF,fixedRankProbe_Casimir_at_identity hV x L] at hd
  have hEq:(fun t:ℝ=>L (fixedRankRotationHeat hn (Real.toNNReal t) V x))=
      fun t=>∫g,F g∂tensorHeatLaw n hn (Real.toNNReal t):=by
    funext t
    let μ:=tensorHeatLaw n hn (Real.toNNReal t)
    let : IsFiniteMeasure μ:=⟨by rw [measure_univ];exact ENNReal.one_lt_top⟩
    let I:TensorRotationGroup n→Amb n×TensorRotationGroup n:=fun g=>(x,g)
    let G:Amb n×TensorRotationGroup n→FixedRank n k:=fun p=>rotateFixedRank p.2 V p.1
    have hG:Continuous (G ∘ I):=(rotateFixedRank_joint_continuous hV).comp
      (show Continuous I from continuous_const.prodMk continuous_id)
    have hj:Integrable (fun g:TensorRotationGroup n=>rotateFixedRank g V x) μ:=
      hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change L (∫g,rotateFixedRank g V x∂μ)=∫g,L (rotateFixedRank g V x)∂μ
    exact (L.integral_comp_comm hj).symm
  rw [hEq]
  exact hd

theorem fixedRankHeat_derivative_zero (hn:0<n){V:Amb n→FixedRank n k}
    (hV:ContDiff ℝ ∞ V)(x:Amb n):
    HasDerivWithinAt (fun t:ℝ=>fixedRankRotationHeat hn (Real.toNNReal t) V x)
      (fixedRankCasimir V x) (Ici 0) 0:=by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  apply hasFDerivWithinAt_euclidean.mpr
  intro a
  let L:FixedRank n k→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Fin k→Fin (n+2)=>ℝ) a
  exact (fixedRankHeat_probe_derivative_zero hn hV x L).hasFDerivWithinAt

theorem fixedRankHeat_derivative_right (hn:0<n){V:Amb n→FixedRank n k}
    (hV:ContDiff ℝ ∞ V)(x:Amb n){s:ℝ}(hs:0≤s):
    HasDerivWithinAt (fun t:ℝ=>fixedRankRotationHeat hn (Real.toNNReal t) V x)
      (fixedRankCasimir (fixedRankRotationHeat hn (Real.toNNReal s) V) x) (Ici s) s:=by
  let W:=fixedRankRotationHeat hn (Real.toNNReal s) V
  have hW:ContDiff ℝ ∞ W:=fixedRankRotationHeat_contDiff hn _ hV
  have hD:=fixedRankHeat_derivative_zero hn hW x
  have hInner:HasDerivAt (fun t:ℝ=>t-s) (1-0) s:=(hasDerivAt_id s).sub (hasDerivAt_const s s)
  have hMap:MapsTo (fun t=>t-s) (Ici s) (Ici 0):=fun t ht=>sub_nonneg.mpr ht
  have hC:=hD.scomp_of_eq s hInner.hasDerivWithinAt hMap (sub_self s).symm
  simp only [sub_zero,one_smul] at hC
  have he:EqOn ((fun t:ℝ=>fixedRankRotationHeat hn (Real.toNNReal t) W x) ∘ (fun t=>t-s))
      (fun t:ℝ=>fixedRankRotationHeat hn (Real.toNNReal t) V x) (Ici s):=by
    intro t ht
    have ht':0≤t-s:=sub_nonneg.mpr ht
    have hh:=fixedRankRotationHeat_semigroup hn (Real.toNNReal s) (Real.toNNReal (t-s)) hV x
    rw [←Real.toNNReal_add hs ht',show s+(t-s)=t by ring] at hh
    exact hh.symm
  exact hC.congr he.symm (he self_mem_Ici).symm

end YauGap.Geometry
