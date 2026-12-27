module

public import R136.BVJumpMeasureSupport
public import R136.BVLipschitzPolar
public import R136.SmoothAnnularCutoff

/-! ## R136.BVJumpGraphSlope -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

def realStepError {d:ℕ} (u:BVSpace d→ℝ) (a b:ℝ) (x e:BVSpace d) (y:BVSpace d):ℝ:=
  |u y-(if y∈highHalf x e then b else a)|

lemma realStepError_local {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (a b:ℝ) (x e:BVSpace d):LocallyIntegrable (realStepError u a b x e) volume:=by
  have H:(fun y:BVSpace d=>if y∈highHalf x e then b else a)=fun y=>a+(b-a)*setIndicator (highHalf x e) y:=by
    funext y;unfold setIndicator;by_cases hy:y∈highHalf x e <;> simp [hy]
  have hStep:LocallyIntegrable (fun y:BVSpace d=>if y∈highHalf x e then b else a) volume:=by
    rw [H]
    exact (locallyIntegrable_const a).add ((setIndicator_localIntegrable (measurableSet_highHalf x e)).smul (b-a))
  rw [locallyIntegrable_iff]
  intro K hK
  have hI:= (hu.sub hStep).integrableOn_isCompact hK
  exact hI.abs

lemma realStepError_integral_le {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (a b:ℝ) (x e:BVSpace d) {r γ:ℝ} (hr:0< r) (hγ:0≤γ)
    (hE:posBallAvg (stepError u a b x e) x r≤ ENNReal.ofReal γ):
    (∫ y in ball x r,realStepError u a b x e y)≤γ*(volume (ball x r)).toReal:=by
  have H:=mul_le_mul_of_nonneg_right hE (show 0≤ volume (ball x r) from zero_le)
  rw [posAvg_mul_vol _ x hr] at H
  have hI:=localIntegrable_ball (realStepError_local hu a b x e) x r
  have hEq:(∫⁻ y in ball x r,stepError u a b x e y)=ENNReal.ofReal (∫ y in ball x r,realStepError u a b x e y):=
    (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _)).symm
  rw [hEq,←ENNReal.ofReal_toReal measure_ball_lt_top.ne,←ENNReal.ofReal_mul hγ] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hγ ENNReal.toReal_nonneg)).mp H

/-- Uniformly accurate two-phase tangents with jump heights at least η
and normals close to a common direction cannot be stacked along that
direction. This is the actual geometric Lipschitz-graph mechanism. -/
theorem jump_graph_pair_one_sided {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (x y e0 e f:BVSpace d) (he:‖e‖=1) (hf:‖f‖=1)
    {κ η:ℝ} (hκ:0<κ) (hκ1:κ≤1) (hη:0<η)
    (hNear:‖e-e0‖≤κ/2)
    (a b c D:ℝ) (hJump:η≤ D-c) (hxy:x≠y)
    (hEx:posBallAvg (stepError u a b x e) x (2*dist x y)≤ ENNReal.ofReal (η/8*(κ/32)^d))
    (hEy:posBallAvg (stepError u c D y f) y (κ*dist x y/4)≤ ENNReal.ofReal (η/8*(κ/32)^d)):
    @inner ℝ _ _ (y-x) e0≤κ*dist x y:=by
  by_contra! H
  let R:=dist x y
  have hR:0< R:=dist_pos.mpr hxy
  let t:=κ*R/4
  have ht:0< t:=div_pos (mul_pos hκ hR) (by norm_num)
  have htR:t≤ R/4:=by unfold t;exact div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right hκ1 hR.le) (by norm_num)
  let γ:=η/8*(κ/32)^d
  have hγ:0<γ:=by unfold γ;positivity
  have hInner:@inner ℝ _ _ (y-x) e>κ*R/2:=by
    have hB:=abs_real_inner_le_norm (y-x) (e-e0)
    rw [inner_sub_right,norm_sub_rev,←dist_eq_norm] at hB
    change κ*R<@inner ℝ _ _ (y-x) e0 at H
    have hB':|@inner ℝ _ _ (y-x) e-@inner ℝ _ _ (y-x) e0|≤ R*(κ/2):=
      hB.trans (mul_le_mul_of_nonneg_left hNear hR.le)
    linarith [neg_abs_le (@inner ℝ _ _ (y-x) e-@inner ℝ _ _ (y-x) e0)]
  have hB:ball y t⊆ball x (2*R)∩highHalf x e:=by
    intro z hz
    have hD:=dist_triangle z y x
    rw [dist_comm y x] at hD
    have hz':dist z y< t:=hz
    refine ⟨by change dist z x<2*R;linarith,?_⟩
    have H':@inner ℝ _ _ (z-x) e=@inner ℝ _ _ (z-y) e+@inner ℝ _ _ (y-x) e:=by
      rw [show z-x=(z-y)+(y-x) by abel,inner_add_left]
    have hC:=abs_real_inner_le_norm (z-y) e
    rw [he,mul_one,←dist_eq_norm] at hC
    change 0<@inner ℝ _ _ (z-x) e
    rw [H']
    unfold t at hz'
    nlinarith [neg_abs_le (@inner ℝ _ _ (z-y) e),mul_pos hκ hR]
  have hAx:=realStepError_integral_le hu a b x e (mul_pos (by norm_num) hR) hγ.le hEx
  have hAy:=realStepError_integral_le hu c D y f ht hγ.le hEy
  let Q:=if η/2≤|c-b| then ball (y-(t/2)•f) (t/4) else ball (y+(t/2)•f) (t/4)
  have hQm:MeasurableSet Q:=by unfold Q;split_ifs <;> exact measurableSet_ball
  have hQY:Q⊆ball y t:=by
    unfold Q;split_ifs
    · exact (low_subball y f hf ht).trans inter_subset_left
    · exact (high_subball y f hf ht).trans inter_subset_left
  have hQX:Q⊆ball x (2*R):=hQY.trans (hB.trans inter_subset_left)
  have hPt(z:BVSpace d)(hz:z∈Q):η/2≤ realStepError u a b x e z+realStepError u c D y f z:=by
    have hzE:z∈highHalf x e:=(hB (hQY hz)).2
    unfold realStepError
    rw [if_pos hzE]
    by_cases hA:η/2≤|c-b|
    · have hzF:z∉highHalf y f:=(low_subball y f hf ht (by simpa [Q,hA] using hz)).2
      rw [if_neg hzF]
      refine hA.trans ?_
      calc
        |c-b|=|(c-u z)+(u z-b)|:=congrArg abs (by ring)
        _≤_:= (abs_add_le _ _).trans_eq (by rw [abs_sub_comm c];ring)
    · have hD:η/2≤|D-b|:=by
        have H':D-c≤|D-b|+|c-b|:=by
          linarith [le_abs_self (D-b),neg_abs_le (c-b)]
        linarith
      have hzF:z∈highHalf y f:=(high_subball y f hf ht (by simpa [Q,hA] using hz)).2
      rw [if_pos hzF]
      refine hD.trans ?_
      calc
        |D-b|=|(D-u z)+(u z-b)|:=congrArg abs (by ring)
        _≤_:= (abs_add_le _ _).trans_eq (by rw [abs_sub_comm D];ring)
  have hQI:volume Q<⊤:= (measure_mono hQY).trans_lt measure_ball_lt_top
  haveI:IsFiniteMeasure (volume.restrict Q):=⟨by rw [Measure.restrict_apply_univ];exact hQI⟩
  have hIX:=localIntegrable_ball (realStepError_local hu a b x e) x (2*R)
  have hIY:=localIntegrable_ball (realStepError_local hu c D y f) y t
  have hLX:=setIntegral_mono_set hIX (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall hQX)
  have hLY:=setIntegral_mono_set hIY (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall hQY)
  have hL:η/2*(volume Q).toReal≤γ*((volume (ball x (2*R))).toReal+(volume (ball y t)).toReal):=by
    have H:=integral_mono_ae (integrable_const (η/2)) ((hIX.mono_set hQX).add (hIY.mono_set hQY))
      ((ae_restrict_mem (μ:=volume) hQm).mono hPt)
    change (∫ _z in Q,η/2)≤∫ z in Q,(realStepError u a b x e+realStepError u c D y f) z at H
    have hQInt:(∫ z in Q,(realStepError u a b x e+realStepError u c D y f) z)=
      (∫ z in Q,realStepError u a b x e z)+∫ z in Q,realStepError u c D y f z:=
      integral_add (hIX.mono_set hQX) (hIY.mono_set hQY)
    rw [hQInt,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ] at H
    change _≤_ at hAx hAy
    change (volume Q).toReal*(η/2)≤_ at H
    change (∫ z in Q,realStepError u a b x e z)≤(∫ z in ball x (2*R),realStepError u a b x e z) at hLX
    change (∫ z in Q,realStepError u c D y f z)≤(∫ z in ball y t,realStepError u c D y f z) at hLY
    nlinarith only [H,hAx,hAy,hLX,hLY]
  let V:ℝ:=(unitVolume d).toReal
  have hV:0< V:=ENNReal.toReal_pos (unitVolume_pos d).ne' (unitVolume_ne_top d)
  have hVQ:(volume Q).toReal=(t/4)^d*V:=by
    unfold Q
    split_ifs <;> rw [volume_ball_scale _ (by positivity:t/4>0),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have hVX:(volume (ball x (2*R))).toReal=(2*R)^d*V:=by rw [volume_ball_scale x (by positivity),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have hVY:(volume (ball y t)).toReal=t^d*V:=by rw [volume_ball_scale y ht,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
  rw [hVQ,hVX,hVY] at hL
  have hVol:t^d*V≤(2*R)^d*V:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le (by linarith) _) hV.le
  have H':η/2*((t/4)^d*V)≤2*γ*((2*R)^d*V):=by nlinarith [mul_le_mul_of_nonneg_left hVol hγ.le]
  have hEq':2*γ*((2*R)^d*V)=η/4*((t/4)^d*V):=by
    have HE:(κ/32)*(2*R)=t/4:=by unfold t;ring
    unfold γ
    calc
      _=η/4*(((κ/32)^d*(2*R)^d)*V):=by ring
      _=_:=by rw [←mul_pow,HE]
  rw [hEq'] at H'
  have hPos:0<(t/4)^d*V:=mul_pos (pow_pos (by positivity) _) hV
  nlinarith

end
end R136

end

/-! ## R136.BVJumpGraphChart -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000

def planeProjection {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1)):
    BVSpace (n+1)→L[ℝ] BVSpace n:=
  (dropCoord i).comp B.repr.toContinuousLinearEquiv.toContinuousLinearMap

def planeHeight {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (x:BVSpace (n+1)):ℝ:=@inner ℝ _ _ x (B i)

lemma planeProjection_apply {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (x:BVSpace (n+1)) (j:Fin n):
    planeProjection B i x j=B.repr x (i.succAbove j):=rfl

lemma planeChart_height {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (t:ℝ) (z:BVSpace n):planeHeight B i (planeChart B i t z)=t:=
  lineChart_inner_same B i t _

lemma planeChart_projection {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (t:ℝ) (z:BVSpace n):planeProjection B i (planeChart B i t z)=z:=by
  ext j
  rw [planeProjection_apply,planeChart,planeChart_repr,coordSplit_symm_apply_other]
  rfl

lemma planeChart_reconstruct {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (x:BVSpace (n+1)):planeChart B i (planeHeight B i x) (planeProjection B i x)=x:=by
  apply B.repr.injective
  unfold planeChart
  rw [planeChart_repr]
  ext j
  refine Fin.succAboveCases i ?_ (fun k=>?_) j
  · rw [coordSplit_symm_apply_same,planeHeight,real_inner_comm,←B.repr_apply_apply]
  · rw [coordSplit_symm_apply_other]
    rfl

lemma planeProjection_dist_sq {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (x y:BVSpace (n+1)):
    dist x y^2=(planeHeight B i x-planeHeight B i y)^2+dist (planeProjection B i x) (planeProjection B i y)^2:=by
  have H:=planeChart_dist_sq B i (planeHeight B i x) (planeHeight B i y) (planeProjection B i x) (planeProjection B i y)
  rwa [planeChart_reconstruct,planeChart_reconstruct] at H

lemma planeProjection_lipschitz {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1)):
    LipschitzWith 1 (planeProjection B i):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul]
  nlinarith [planeProjection_dist_sq B i x y,sq_nonneg (planeHeight B i x-planeHeight B i y),
    dist_nonneg (x:=x) (y:=y),dist_nonneg (x:=planeProjection B i x) (y:=planeProjection B i y)]

def graphChart {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (f:BVSpace n→ℝ) (z:BVSpace n):BVSpace (n+1):=planeChart B i (f z) z

lemma graphChart_projection {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (f:BVSpace n→ℝ) (z:BVSpace n):planeProjection B i (graphChart B i f z)=z:=planeChart_projection B i (f z) z

lemma graphChart_lipschitz {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f):
    LipschitzWith (1+K) (graphChart B i f):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have H:=planeChart_dist_sq B i (f x) (f y) x y
  have Hf:=hf.dist_le_mul x y
  rw [Real.dist_eq] at Hf
  have H2:(f x-f y)^2≤((K:ℝ)*dist x y)^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) Hf 2
  change dist (graphChart B i f x) (graphChart B i f y)≤((1:ℝ≥0)+K).toReal*dist x y
  simp only [NNReal.coe_add,NNReal.coe_one]
  unfold graphChart
  have HK:0≤(K:ℝ):=K.coe_nonneg
  have HD:0≤ dist x y:=dist_nonneg
  have hBig:dist (planeChart B i (f x) x) (planeChart B i (f y) y)^2≤((1+(K:ℝ))*dist x y)^2:=by nlinarith [mul_nonneg HK (sq_nonneg (dist x y))]
  exact le_of_sq_le_sq hBig (by positivity)

lemma graphChart_range_closed {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} (hf:Continuous f):IsClosed (range (graphChart B i f)):=by
  have H:range (graphChart B i f)={x:BVSpace (n+1)|planeHeight B i x=f (planeProjection B i x)}:=by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      unfold graphChart
      rw [mem_setOf_eq,planeChart_projection,planeChart_height]
    · intro hx
      refine ⟨planeProjection B i x,?_⟩
      unfold graphChart
      rw [←(show planeHeight B i x=f (planeProjection B i x) from hx),planeChart_reconstruct]
  rw [H]
  exact isClosed_eq (by unfold planeHeight;fun_prop) (hf.comp (planeProjection B i).continuous)

/-- A small normal cone bound on an actual set produces a full globally
Lipschitz extension of its height function over the transverse plane. -/
theorem graphCover_of_cone {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (S:Set (BVSpace (n+1))) {κ:ℝ} (hκ:0<κ) (hκ1:κ≤1/2)
    (hCone:∀ x∈S,∀ y∈S,|@inner ℝ _ _ (x-y) (B i)|≤κ*dist x y):
    ∃ f:BVSpace n→ℝ,LipschitzWith ⟨2*κ,by positivity⟩ f ∧ S⊆range (graphChart B i f):=by
  let P:=planeProjection B i
  let h:=planeHeight B i
  have hCone'(x:BVSpace (n+1))(hx:x∈S)(y:BVSpace (n+1))(hy:y∈S):
      |h x-h y|≤κ*dist x y:=by
    unfold h planeHeight
    rw [←inner_sub_left]
    exact hCone x hx y hy
  have hInv(x:BVSpace (n+1))(hx:x∈S)(y:BVSpace (n+1))(hy:y∈S):
      dist x y≤2*dist (P x) (P y):=by
    have H:=planeProjection_dist_sq B i x y
    have hB:=hCone' x hx y hy
    have H':(h x-h y)^2≤(κ*dist x y)^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hB 2
    have Hκ:κ^2≤(1/2:ℝ)^2:=pow_le_pow_left₀ hκ.le hκ1 2
    have Hmul:=mul_le_mul_of_nonneg_right Hκ (sq_nonneg (dist x y))
    change dist x y^2=(h x-h y)^2+dist (P x) (P y)^2 at H
    have Hsq:dist x y^2≤(2*dist (P x) (P y))^2:=by nlinarith
    exact le_of_sq_le_sq Hsq (by positivity)
  have hInj:InjOn P S:=by
    intro x hx y hy hEq
    have H:=hInv x hx y hy
    rw [hEq,dist_self,mul_zero] at H
    exact dist_eq_zero.mp (le_antisymm H dist_nonneg)
  let f:=fun z:BVSpace n=>h (Function.invFunOn (P:BVSpace (n+1)→BVSpace n) S z)
  have hRec(z:BVSpace n)(hz:z∈P '' S):Function.invFunOn (P:BVSpace (n+1)→BVSpace n) S z∈S ∧ P (Function.invFunOn (P:BVSpace (n+1)→BVSpace n) S z)=z:=
    ⟨Function.invFunOn_mem hz,(surjOn_image (P:BVSpace (n+1)→BVSpace n) S).rightInvOn_invFunOn hz⟩
  have hLip:LipschitzOnWith ⟨2*κ,by positivity⟩ f (P '' S):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq]
    change |h (Function.invFunOn (P:BVSpace (n+1)→BVSpace n) S x)-h (Function.invFunOn (P:BVSpace (n+1)→BVSpace n) S y)|≤2*κ*dist x y
    refine (hCone' _ (hRec x hx).1 _ (hRec y hy).1).trans ?_
    have H:=hInv _ (hRec x hx).1 _ (hRec y hy).1
    rw [(hRec x hx).2,(hRec y hy).2] at H
    nlinarith [mul_le_mul_of_nonneg_left H hκ.le]
  obtain ⟨g,hg,hEq⟩:=hLip.extend_real
  refine ⟨g,hg,?_⟩
  intro x hx
  refine ⟨P x,?_⟩
  unfold graphChart
  have H:=hEq (Set.mem_image_of_mem P hx)
  change f (P x)=g (P x) at H
  rw [←H]
  have hE:Function.invFunOn (P:BVSpace (n+1)→BVSpace n) S (P x)=x:=hInj.leftInvOn_invFunOn hx
  unfold f
  rw [hE]
  exact planeChart_reconstruct B i x

end
end R136

end

/-! ## R136.BVJumpGraphs -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000

abbrev JumpGraphIndex:=ℕ×ℕ×ℕ×ℕ

/-- Every actual jump point is covered by countably many closed
globally defined graphs with arbitrary prescribed small slope, even
before deriving Hausdorff measure of the jump set. -/
theorem actualJumpSet_small_graph_cover {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) {κ:ℝ} (hκ:0<κ) (hκ1:κ≤1/2):
    ∃ B:JumpGraphIndex→OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1)),
    ∃ f:JumpGraphIndex→BVSpace n→ℝ,
      (∀ j,LipschitzWith ⟨2*κ,by positivity⟩ (f j)) ∧
      actualJumpSet u⊆⋃ j,range (graphChart (B j) 0 (f j)):=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  let unitSphere:=sphere (0:BVSpace (n+1)) 1
  letI:Nonempty unitSphere:=⟨⟨EuclideanSpace.single 0 1,by simp [unitSphere]⟩⟩
  let e0:=fun j:ℕ=>(TopologicalSpace.denseSeq unitSphere j).val
  have he0(j:ℕ):‖e0 j‖=1:=by simpa [e0,unitSphere] using (TopologicalSpace.denseSeq unitSphere j).property
  let E:=PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin (n+1)=>ℝ)
  let p:=E.symm ∘ TopologicalSpace.denseSeq (Fin (n+1)→ℝ)
  have hp:DenseRange p:=E.symm.surjective.denseRange.comp (TopologicalSpace.denseRange_denseSeq _) E.symm.continuous
  let η:=fun j:ℕ=>1/((j:ℝ)+1)
  have hη(j:ℕ):0<η j:=by unfold η;positivity
  let S:=fun j:JumpGraphIndex=>{x:BVSpace (n+1)|x∈ball (p j.2.2.2) (η j.2.1/8) ∧
    ∃ a b:ℝ,∃ e:BVSpace (n+1),‖e‖=1 ∧ η j.1≤ b-a ∧ ‖e-e0 j.2.2.1‖≤κ/2 ∧
      ∀ r:ℝ,0 < r → r < η j.2.1 →
        posBallAvg (stepError u a b x e) x r≤ ENNReal.ofReal (η j.1/8*(κ/32)^(n+1))}
  have hCover:actualJumpSet u⊆⋃ j,S j:=by
    intro x hx
    obtain ⟨a,b,e,he,hab,hE⟩:=hx
    obtain ⟨m,hm⟩:=exists_nat_one_div_lt (sub_pos.mpr hab)
    have hA:0< ENNReal.ofReal (η m/8*(κ/32)^(n+1)):=ENNReal.ofReal_pos.mpr (by positivity)
    have H:=hE.eventually (Iio_mem_nhds hA)
    obtain ⟨ε,hε,hB⟩:=Metric.mem_nhdsWithin_iff.mp H
    obtain ⟨k,hk⟩:=exists_nat_one_div_lt hε
    have heS:e∈unitSphere:=by simpa [unitSphere] using he
    have HE:=TopologicalSpace.denseRange_denseSeq unitSphere
    obtain ⟨z,⟨l,rfl⟩,hz⟩:=HE.inter_nhds_nonempty (Metric.ball_mem_nhds (⟨e,heS⟩:unitSphere) (by positivity:0<κ/2))
    have hl:‖e-e0 l‖≤κ/2:=by
      have H:dist (TopologicalSpace.denseSeq unitSphere l) (⟨e,heS⟩:unitSphere)<κ/2:=hz
      change dist (e0 l) e<κ/2 at H
      rw [dist_comm,dist_eq_norm] at H
      exact H.le
    obtain ⟨z,⟨q,rfl⟩,hq⟩:=hp.inter_nhds_nonempty
      (Metric.ball_mem_nhds x (by positivity:0<η k/8))
    refine mem_iUnion.mpr ⟨(m,k,l,q),?_⟩
    refine ⟨by simpa [p,mem_ball,dist_comm] using hq, a,b,e,he,hm.le,hl,?_⟩
    intro r hr hrk
    exact (hB ⟨by simpa [Real.dist_eq,abs_of_pos hr] using hrk.trans hk,hr⟩).le
  have hCone(j:JumpGraphIndex)(x:BVSpace (n+1))(hx:x∈S j)(y:BVSpace (n+1))(hy:y∈S j):
      |@inner ℝ _ _ (x-y) (e0 j.2.2.1)|≤κ*dist x y:=by
    by_cases hxy:x=y
    · subst y;simp
    obtain ⟨hxB,a,b,e,he,hb,heN,hEx⟩:=hx
    obtain ⟨hyB,c,D,f,hf,hD,hfN,hEy⟩:=hy
    have hR:0< dist x y:=dist_pos.mpr hxy
    have hD':dist x y<η j.2.1/4:=by
      have H:=dist_triangle x (p j.2.2.2) y
      rw [dist_comm (p j.2.2.2) y] at H
      linarith [show dist x (p j.2.2.2)<η j.2.1/8 from hxB,show dist y (p j.2.2.2)<η j.2.1/8 from hyB]
    have hSmall:κ*dist x y/4<η j.2.1:=by
      have H:=mul_le_mul_of_nonneg_right (show κ≤1 by linarith) hR.le
      nlinarith
    have H1:=jump_graph_pair_one_sided hu x y (e0 j.2.2.1) e f he hf hκ (by linarith) (hη j.1) heN a b c D hD hxy
      (hEx _ (by positivity) (by linarith)) (hEy _ (by positivity) hSmall)
    have H2:=jump_graph_pair_one_sided hu y x (e0 j.2.2.1) f e hf he hκ (by linarith) (hη j.1) hfN c D a b hb (Ne.symm hxy)
      (hEy _ (mul_pos (by norm_num) (dist_pos.mpr (Ne.symm hxy))) (by rw [dist_comm y x];linarith))
      (hEx _ (div_pos (mul_pos hκ (dist_pos.mpr (Ne.symm hxy))) (by norm_num)) (by rwa [dist_comm]))
    rw [dist_comm y x] at H2
    rw [show y-x= -(x-y) by abel,inner_neg_left] at H1
    exact abs_le.mpr ⟨by linarith, H2⟩
  have HB(j:JumpGraphIndex):∃ B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1)),B 0=e0 j.2.2.1:=
    basis_with_unit_direction _ (he0 _) 0
  choose B hB using HB
  have HF(j:JumpGraphIndex):∃ f:BVSpace n→ℝ,LipschitzWith ⟨2*κ,by positivity⟩ f ∧ S j⊆range (graphChart (B j) 0 f):=by
    apply graphCover_of_cone (B j) 0 (S j) hκ hκ1
    rw [hB]
    exact hCone j
  choose f hf hF using HF
  refine ⟨B,f,hf,?_⟩
  intro x hx
  obtain ⟨j,hj⟩:=mem_iUnion.mp (hCover hx)
  exact mem_iUnion.mpr ⟨j,hF j hj⟩

end
end R136

end

/-! ## R136.BVStepPolarFlux -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000

/-- Exact real transverse test integral; Euclidean volume normalization
comes from the Haar-preserving coordinate chart. -/
lemma plane_integral_eq {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (φ:BVSpace (n+1)→ℝ):
    (∫ z:Fin n→ℝ,φ (lineChart B i (0,z)))=
      ∫ z:BVSpace n,φ (planeChart B i 0 z):=by
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp
    ((MeasurableEquiv.toLp 2 ((Fin n) → ℝ)).symm).measurableEmbedding (fun z=>φ (lineChart B i (0,z)))).symm

lemma plane_integral_bounds {n:ℕ} [Nonempty (Fin n)] (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {φ:BVSpace (n+1)→ℝ} (hφ:Continuous φ) {a b:ℝ} (ha:0< a) (hb:a< b)
    (hRange:∀ y,0≤φ y ∧ φ y≤1) (hOne:∀y∈closedBall (0:BVSpace (n+1)) a,φ y=1)
    (hSupp:tsupport φ⊆ball 0 b):
    (unitVolume n).toReal*a^n≤∫ z:Fin n→ℝ,φ (lineChart B i (0,z)) ∧
      (∫ z:Fin n→ℝ,φ (lineChart B i (0,z)))≤(unitVolume n).toReal*b^n:=by
  rw [plane_integral_eq]
  let F:=fun z:BVSpace n=>φ (planeChart B i 0 z)
  have hFC:Continuous F:=hφ.comp (planeChart_isometry B i).continuous
  have hFsupp:HasCompactSupport F:=by
    apply HasCompactSupport.intro (K:=closedBall (0:BVSpace n) b) (isCompact_closedBall _ _)
    intro z hz
    change φ (planeChart B i 0 z)=0
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have H:=hSupp h
    rw [mem_ball,dist_zero_right,planeChart_norm] at H
    exact hz (by rw [mem_closedBall,dist_zero_right];exact H.le)
  have hFI:Integrable F volume:=hFC.integrable_of_hasCompactSupport hFsupp
  have hLower:∀ z:BVSpace n,(ball 0 a).indicator (fun _=>1:BVSpace n→ℝ) z≤ F z:=by
    intro z
    by_cases hz:z∈ball (0:BVSpace n) a
    · rw [indicator_of_mem hz]
      have H:planeChart B i 0 z∈closedBall (0:BVSpace (n+1)) a:=by
        rw [mem_closedBall,dist_zero_right,planeChart_norm]
        simpa only [dist_zero_right] using (show dist z 0< a from hz).le
      rw [show F z=1 from hOne _ H]
    · rw [indicator_of_notMem hz];exact (hRange _).1
  have hUpper:∀ z:BVSpace n,F z≤(ball 0 b).indicator (fun _=>1:BVSpace n→ℝ) z:=by
    intro z
    by_cases hz:z∈ball (0:BVSpace n) b
    · rw [indicator_of_mem hz];exact (hRange _).2
    · rw [indicator_of_notMem hz]
      suffices F z=0 from this.le
      change φ (planeChart B i 0 z)=0
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have H:=hSupp h
      rw [mem_ball,dist_zero_right,planeChart_norm] at H
      exact hz (by simpa using H)
  have hI(s:ℝ):Integrable ((ball (0:BVSpace n) s).indicator (fun _=>1:BVSpace n→ℝ)) volume:=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const (C:=(1:ℝ)) (hs:=measure_ball_lt_top.ne))
  have hL:=integral_mono (hI a) hFI hLower
  have hU:=integral_mono hFI (hI b) hUpper
  rw [integral_indicator measurableSet_ball,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one,
    volume_ball_scale 0 ha,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg ha.le _)] at hL
  have hb':0< b:=ha.trans hb
  rw [integral_indicator measurableSet_ball,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one,
    volume_ball_scale 0 hb',ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hb'.le _)] at hU
  exact ⟨by simpa only [mul_comm] using hL,by simpa only [mul_comm] using hU⟩

/-- At a reduced-orientation BV point with a real strong step tangent,
actual rescaled test actions converge to the halfspace flux. This is
an exact vector-distribution identity for every compact test. -/
theorem normalized_step_test_flux {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (x ν:BVSpace (n+1))
    (hν:‖ν‖=1) (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {a b:ℝ} (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x (B i)) x r) (𝓝[>] 0) (𝓝 0))
    {C ρ:ℝ} (hC:0< C) (hρ:0<ρ)
    (hUpper:∀ R:ℝ,0 < R → R < ρ → G.mass (ball x R)≤ ENNReal.ofReal C*(ENNReal.ofReal R)^n)
    (hMass:∀ t:ℝ,0< t→0< G.mass (closedBall x t))
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-ν‖ ∂G.mass)/G.mass (closedBall x t))
      (𝓝[>] 0) (𝓝 0))
    (r:ℕ→ℝ) (hr:∀ j,0< r j) (hR:Tendsto r atTop (𝓝 0)) {s:ℝ} (hs:0< s) (hSmall:∀j,2*r j*s<ρ)
    (φ:BVSpace (n+1)→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (hSupp:tsupport φ⊆ball 0 s)
    (v:BVSpace (n+1)):
    Tendsto (fun j=>@inner ℝ _ _ ν v*
      (∫ y in ball (0:BVSpace (n+1)) s,φ y ∂(rescalePolarGradient hu G x (hr j) zero_lt_one 0).mass))
      atTop (𝓝 ((b-a)*@inner ℝ _ _ (B i) v*(∫ z:Fin n→ℝ,φ (lineChart B i (0,z))))):=by
  let V:=fun j=>rescaleDatum u x (r j) 1 0 (hr j).ne'
  let P:=fun j=>rescalePolarGradient hu G x (hr j) zero_lt_one 0
  have hVL(j:ℕ):LocallyIntegrable (V j) volume:=rescaleDatum_locallyIntegrable hu x (hr j) 1 0
  have hL1:Tendsto (fun j=>∫ y in ball (0:BVSpace (n+1)) s,‖V j y-stepReal a b (B i) y‖) atTop (𝓝 0):=by
    simpa [V,rescaleDatum,stepReal] using stepDatum_L1_seq hu x (B i) a b hE r hr hR hs
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hUpper'(j:ℕ):(G.mass (closedBall x (r j*s))).toReal≤(C*2^n)*(r j*s)^n:=by
    have H:=measure_mono (μ:=G.mass) (show closedBall x (r j*s)⊆ball x (2*r j*s) from
      closedBall_subset_ball (by nlinarith [mul_pos (hr j) hs]))
    have hU:=hUpper _ (mul_pos (mul_pos (by norm_num) (hr j)) hs) (hSmall j)
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (H.trans hU)).trans_eq ?_
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le,ENNReal.toReal_pow,ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) (hr j).le) hs.le)]
    rw [mul_assoc (2:ℝ),mul_pow]
    ring
  have hErr:=normalizedBV_polar_error_seq hu G x ν hr hR hs hMass
    (show 0< C*2^n by positivity) hUpper' hRatio
  have hAct: Tendsto (fun j=> -(∫ y,V j y*fderiv ℝ φ y v)) atTop
    (𝓝 ((b-a)*@inner ℝ _ _ (B i) v*(∫ z:Fin n→ℝ,φ (lineChart B i (0,z))))):=by
    have H:=(test_local_L1_tendsto measurableSet_ball (localIntegrable_ball (stepReal_local a b (B i)) 0 s)
      (fun j=>localIntegrable_ball (hVL j) 0 s) hL1 φ hφ hK hSupp v).neg
    rwa [halfspaceFlux_vector B i a b hφ hK v] at H
  obtain ⟨L,hL⟩:=hK.exists_bound_of_continuous hφ.continuous
  have hB(j:ℕ):‖(@inner ℝ _ _ ν v*(∫ y in ball (0:BVSpace (n+1)) s,φ y ∂(P j).mass))-
      (-(∫ y,V j y*fderiv ℝ φ y v))‖ ≤ L*‖v‖*(∫ y in ball (0:BVSpace (n+1)) s,‖(P j).polar y-ν‖ ∂(P j).mass):=by
    rw [Real.norm_eq_abs,abs_sub_comm]
    exact polar_test_error (hVL j) (P j) measurableSet_ball ν v φ hφ hK hSupp hL
  have hB':Tendsto (fun j=>L*‖v‖*(∫ y in ball (0:BVSpace (n+1)) s,‖(P j).polar y-ν‖ ∂(P j).mass)) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=L*‖v‖)).mul hErr
  have hZ:=squeeze_zero_norm hB hB'
  have H:=hZ.add hAct
  simpa only [sub_add_cancel,zero_add] using H

end
end R136

end

/-! ## R136.BVStepPolarAlign -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000

/-- At a genuine nontrivial strong step, the actual polar vector
equals the geometric normal pointing toward the higher trace. -/
theorem actual_step_polar_alignment {n:ℕ} [Nonempty (Fin n)] {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (x ν:BVSpace (n+1))
    (hν:‖ν‖=1) (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {a b:ℝ} (hab:a< b)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x (B i)) x r) (𝓝[>] 0) (𝓝 0))
    {C ρ:ℝ} (hC:0< C) (hρ:0<ρ)
    (hUpper:∀ R:ℝ,0 < R → R < ρ → G.mass (ball x R)≤ ENNReal.ofReal C*(ENNReal.ofReal R)^n)
    (hMass:∀ t:ℝ,0< t→0< G.mass (closedBall x t))
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-ν‖ ∂G.mass)/G.mass (closedBall x t))
      (𝓝[>] 0) (𝓝 0)):ν=B i:=by
  let r:=fun j:ℕ=>ρ/(8*((j:ℝ)+1))
  have hr(j:ℕ):0< r j:=by unfold r;positivity
  have hR:Tendsto r atTop (𝓝 0):=by
    have HE:r=(fun j:ℕ=>(ρ/8)*(1/((j:ℝ)+1))):=by funext j;unfold r;field_simp [show (j:ℝ)+1≠0 by positivity]
    rw [HE]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ρ/8)
  have hSmall(j:ℕ):2*r j*2<ρ:=by
    unfold r
    have H:ρ/(8*((j:ℝ)+1))≤ρ/8:=div_le_div_of_nonneg_left hρ.le (by norm_num) (by nlinarith [Nat.cast_nonneg (α:=ℝ) j])
    linarith
  obtain ⟨φ,hφ,hK,hSupp,hRange,hOne⟩:=compact_smooth_cutoff (isCompact_closedBall (0:BVSpace (n+1)) 1)
    isOpen_ball (closedBall_subset_ball (by norm_num: (1:ℝ)<2))
  let L:=∫ z:Fin n→ℝ,φ (lineChart B i (0,z))
  have hL:0< L:=by
    have H:0<(unitVolume n).toReal*1^n:=mul_pos
      (ENNReal.toReal_pos (unitVolume_pos n).ne' (unitVolume_ne_top n)) (by positivity)
    exact H.trans_le (plane_integral_bounds B i hφ.continuous (by norm_num) (by norm_num) hRange hOne hSupp).1
  have he:‖B i‖=1:=B.orthonormal.norm_eq_one i
  have hI:@inner ℝ _ _ (B i) ν=@inner ℝ _ _ ν (B i):=real_inner_comm _ _
  let q:=fun j=>∫ y in ball (0:BVSpace (n+1)) 2,φ y ∂(rescalePolarGradient hu G x (hr j) zero_lt_one 0).mass
  have hA:=normalized_step_test_flux hu G x ν hν B i hE hC hρ hUpper hMass hRatio r hr hR
    (by norm_num:0<(2:ℝ)) hSmall φ hφ hK hSupp ν
  have hA':Tendsto q atTop (𝓝 ((b-a)*@inner ℝ _ _ ν (B i)*L)):=by
    simp only [real_inner_self_eq_norm_sq,hν,one_pow,one_mul,hI] at hA
    exact hA
  have hB:=normalized_step_test_flux hu G x ν hν B i hE hC hρ hUpper hMass hRatio r hr hR
    (by norm_num:0<(2:ℝ)) hSmall φ hφ hK hSupp (B i)
  have hB':Tendsto (fun j=>@inner ℝ _ _ ν (B i)*q j) atTop (𝓝 ((b-a)*L)):=by
    rw [real_inner_self_eq_norm_sq,he,one_pow,mul_one] at hB
    exact hB
  have hU:=tendsto_nhds_unique ((tendsto_const_nhds (x:=@inner ℝ _ _ ν (B i))).mul hA') hB'
  have hNN:0≤(b-a)*@inner ℝ _ _ ν (B i)*L:=ge_of_tendsto' hA' (fun j=>integral_nonneg fun y=>(hRange y).1)
  have hQ:0≤@inner ℝ _ _ ν (B i):=by
    have H:0≤(b-a)*L*@inner ℝ _ _ ν (B i):=by linarith only [hNN]
    exact nonneg_of_mul_nonneg_right H (mul_pos (sub_pos.mpr hab) hL)
  have hEq:@inner ℝ _ _ ν (B i)=1:=by
    have H:(b-a)*L*((@inner ℝ _ _ ν (B i))^2-1)=0:=by
      calc
        _ = @inner ℝ _ _ ν (B i)*((b-a)*@inner ℝ _ _ ν (B i)*L)-(b-a)*L:=by ring
        _ = 0:=by rw [hU,_root_.sub_self]
    have H':(@inner ℝ _ _ ν (B i))^2=1:=sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (mul_pos (sub_pos.mpr hab) hL).ne')
    nlinarith
  have H:=norm_sub_sq_real ν (B i)
  rw [hν,he,hEq] at H
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (ν-B i)]))

/-- Sequential density limit of actual rescaled variation at a step,
once its actual polar has been identified. -/
theorem actual_step_mass_density_seq {n:ℕ} [Nonempty (Fin n)] {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (x:BVSpace (n+1))
    (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {a b:ℝ} (hab:a< b)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x (B i)) x r) (𝓝[>] 0) (𝓝 0))
    {C ρ:ℝ} (hC:0< C) (hρ:0<ρ)
    (hUpper:∀ R:ℝ,0 < R → R < ρ → G.mass (ball x R)≤ ENNReal.ofReal C*(ENNReal.ofReal R)^n)
    (hMass:∀ t:ℝ,0< t→0< G.mass (closedBall x t))
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-B i‖ ∂G.mass)/G.mass (closedBall x t))
      (𝓝[>] 0) (𝓝 0))
    (r:ℕ→ℝ) (hr:∀ j,0< r j) (hR:Tendsto r atTop (𝓝 0)) (hSmall:∀j,4*r j<ρ):
    Tendsto (fun j=>(G.mass (ball x (r j))).toReal/(r j)^n) atTop (𝓝 ((b-a)*(unitVolume n).toReal)):=by
  let P:=fun j=>rescalePolarGradient hu G x (hr j) zero_lt_one 0
  let F:=fun j=>((P j).mass (ball 0 1)).toReal
  have hEq(j:ℕ):F j=(G.mass (ball x (r j))).toReal/(r j)^n:=by
    unfold F P;rw [normalizedBV_mass_real_ball hu G x (hr j),mul_one]
  suffices H:Tendsto F atTop (𝓝 ((b-a)*(unitVolume n).toReal)) by exact H.congr hEq
  have he:‖B i‖=1:=B.orthonormal.norm_eq_one i
  let W:ℝ:=(b-a)*(unitVolume n).toReal
  have hW:0< W:=mul_pos (sub_pos.mpr hab) (ENNReal.toReal_pos (unitVolume_pos n).ne' (unitVolume_ne_top n))
  have hTest(φ:BVSpace (n+1)→ℝ)(hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)(hK:HasCompactSupport φ)
      (hSupp:tsupport φ⊆ball 0 2):
      Tendsto (fun j=>∫ y in ball (0:BVSpace (n+1)) 2,φ y ∂(P j).mass)
        atTop (𝓝 ((b-a)*(∫ z:Fin n→ℝ,φ (lineChart B i (0,z))))) :=by
    have H:=normalized_step_test_flux hu G x (B i) he B i hE hC hρ hUpper hMass hRatio r hr hR
      (by norm_num:0<(2:ℝ)) (fun j=>by linarith [hSmall j]) φ hφ hK hSupp (B i)
    simpa only [real_inner_self_eq_norm_sq,he,one_pow,one_mul,mul_one] using H
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro z hz
    have hCont:ContinuousAt (fun t:ℝ=>W*t^n) 1:=continuous_const.mul (continuous_id.pow _) |>.continuousAt
    have H:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),z< W*t^n:=by
      exact (hCont.continuousWithinAt.tendsto.eventually (Ioi_mem_nhds (by simpa using hz)))
    obtain ⟨t,⟨ht1,ht2⟩,hT⟩:=(((show ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ioo 0 1 from Ioo_mem_nhdsLT (by norm_num))).and H).exists
    obtain ⟨φ,hφ,hK,hSupp,hRange,hOne⟩:=compact_smooth_cutoff (isCompact_closedBall (0:BVSpace (n+1)) t)
      isOpen_ball (closedBall_subset_ball ht2)
    have hPlane:=plane_integral_bounds B i hφ.continuous ht1 ht2 hRange hOne hSupp
    have hL:z<(b-a)*(∫ z':Fin n→ℝ,φ (lineChart B i (0,z'))):=
      hT.trans_le (by unfold W;rw [mul_assoc];exact mul_le_mul_of_nonneg_left hPlane.1 (sub_nonneg.mpr hab.le))
    have hTT:=hTest φ hφ hK (hSupp.trans (ball_subset_ball (by norm_num)))
    filter_upwards [hTT.eventually (Ioi_mem_nhds hL)] with j hj
    refine hj.trans_le ?_
    letI:IsFiniteMeasure (P j).mass:=⟨(P j).finite⟩
    have hI:Integrable φ ((P j).mass.restrict (ball 0 2)):=by
      apply (integrable_const (1:ℝ)).mono' hφ.continuous.aestronglyMeasurable
      exact Eventually.of_forall fun y=>by rw [Real.norm_of_nonneg (hRange y).1];exact (hRange y).2
    have hJ:Integrable ((ball (0:BVSpace (n+1)) 1).indicator (fun _=>1:BVSpace (n+1)→ℝ))
      ((P j).mass.restrict (ball 0 2)):=(integrable_const _).indicator measurableSet_ball
    have H:=integral_mono hI hJ (fun y=>by
      by_cases hy:y∈ball (0:BVSpace (n+1)) 1
      · rw [indicator_of_mem hy];exact (hRange y).2
      · rw [indicator_of_notMem hy];exact le_of_eq (image_eq_zero_of_notMem_tsupport (fun h=>hy (hSupp h))))
    rw [integral_indicator measurableSet_ball,Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.mpr (ball_subset_ball (by norm_num)),integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one] at H
    exact H
  · intro z hz
    have hCont:ContinuousAt (fun t:ℝ=>W*t^n) 1:=continuous_const.mul (continuous_id.pow _) |>.continuousAt
    have H:∀ᶠ t:ℝ in 𝓝[>] (1:ℝ),W*t^n< z:=hCont.continuousWithinAt.tendsto.eventually (Iio_mem_nhds (by simpa using hz))
    obtain ⟨t,⟨ht1,ht2⟩,hT⟩:=(((show ∀ᶠ t:ℝ in 𝓝[>] 1,t∈Ioo 1 2 from Ioo_mem_nhdsGT (by norm_num))).and H).exists
    obtain ⟨φ,hφ,hK,hSupp,hRange,hOne⟩:=compact_smooth_cutoff (isCompact_closedBall (0:BVSpace (n+1)) 1)
      isOpen_ball (closedBall_subset_ball ht1)
    have hPlane:=plane_integral_bounds B i hφ.continuous (by norm_num) ht1 hRange hOne hSupp
    have hL:(b-a)*(∫ z':Fin n→ℝ,φ (lineChart B i (0,z')))< z:=
      (show (b-a)*(∫ z':Fin n→ℝ,φ (lineChart B i (0,z')))≤ W*t^n by unfold W;rw [mul_assoc];exact mul_le_mul_of_nonneg_left hPlane.2 (sub_nonneg.mpr hab.le)).trans_lt hT
    have hTT:=hTest φ hφ hK (hSupp.trans (ball_subset_ball ht2.le))
    filter_upwards [hTT.eventually (Iio_mem_nhds hL)] with j hj
    apply lt_of_le_of_lt _ hj
    letI:IsFiniteMeasure (P j).mass:=⟨(P j).finite⟩
    have hI:Integrable φ ((P j).mass.restrict (ball 0 2)):=by
      apply (integrable_const (1:ℝ)).mono' hφ.continuous.aestronglyMeasurable
      exact Eventually.of_forall fun y=>by rw [Real.norm_of_nonneg (hRange y).1];exact (hRange y).2
    have hJ:Integrable ((ball (0:BVSpace (n+1)) 1).indicator (fun _=>1:BVSpace (n+1)→ℝ))
      ((P j).mass.restrict (ball 0 2)):=(integrable_const _).indicator measurableSet_ball
    have H:=integral_mono hJ hI (fun y=>by
      by_cases hy:y∈ball (0:BVSpace (n+1)) 1
      · rw [indicator_of_mem hy,hOne y (ball_subset_closedBall hy)]
      · rw [indicator_of_notMem hy];exact (hRange y).1)
    rw [integral_indicator measurableSet_ball,Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.mpr (ball_subset_ball (by norm_num)),integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one] at H
    exact H

end
end R136

end

/-! ## R136.BVStepDensityFull -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- All radii, not just a subsequence: actual jump-height times n-ball
volume is the perimeter density. -/
theorem actual_step_mass_density_full {n:ℕ} [Nonempty (Fin n)] {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (x:BVSpace (n+1))
    (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {a b:ℝ} (hab:a< b)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x (B i)) x r) (𝓝[>] 0) (𝓝 0))
    {C ρ:ℝ} (hC:0< C) (hρ:0<ρ)
    (hUpper:∀ R:ℝ,0 < R → R < ρ → G.mass (ball x R)≤ ENNReal.ofReal C*(ENNReal.ofReal R)^n)
    (hMass:∀ t:ℝ,0< t→0< G.mass (closedBall x t))
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-B i‖ ∂G.mass)/G.mass (closedBall x t))
      (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun r:ℝ=>(G.mass (ball x r)).toReal/r^n) (𝓝[>] 0) (𝓝 ((b-a)*(unitVolume n).toReal)):=by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro r hR
  have hSmall:∀ᶠ j in atTop,0< r j ∧ 4*r j<ρ:=by
    have H:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ioo 0 (ρ/4):=Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hR.eventually H] with j hj
    exact ⟨hj.1,by linarith [hj.2]⟩
  obtain ⟨j0,hj0⟩:=eventually_atTop.mp hSmall
  let R:=fun j=>r (j+j0)
  have hRT:Tendsto R atTop (𝓝 0):=(hR.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat j0)
  exact (tendsto_add_atTop_iff_nat j0).mp (actual_step_mass_density_seq hu G x B i hab hE hC hρ hUpper hMass hRatio
    R (fun j=>(hj0 _ (by omega)).1) hRT (fun j=>(hj0 _ (by omega)).2))

/-- At Hausdorff-typical genuine jump points, every actual two-valued
step model has the distributional polar normal, and exact density of
actual variation (not merely an upper comparison). -/
theorem actualBV_jump_polar_density_hausdorff_ae {n:ℕ} (hn:1≤ n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (G:PolarGradient univ u):
    ∀ᵐ x ∂μH[(n:ℝ)],∀ (a b:ℝ)(e:BVSpace (n+1)),‖e‖=1→a< b→
      Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0)→
      G.polar x=e ∧ Tendsto (fun r:ℝ=>(G.mass (ball x r)).toReal/r^n) (𝓝[>] 0) (𝓝 ((b-a)*(unitVolume n).toReal)):=by
  letI:Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let Q:=fun x:BVSpace (n+1)=>‖G.polar x‖=1 ∧
    (∀ t:ℝ,0< t→0< G.mass (closedBall x t)) ∧
    Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂G.mass)/
        G.mass (closedBall x t)) (𝓝[>] 0) (𝓝 0)
  have hQ:∀ᵐ x ∂G.mass,Q x:=by
    filter_upwards [polar_reduced_orientation_ae G,actual_polar_ratio_ae G] with x hx hr
    exact ⟨hx.1,hx.2.1,hr⟩
  let S:=actualJumpSet u∩{x|¬Q x}
  have hS:G.mass S=0:=measure_mono_null inter_subset_right (ae_iff.mp hQ)
  have HS:μH[(n:ℝ)] S=0:=actualJumpSet_hausdorff_null_of_mass_null hm hu G inter_subset_left hS
  have hAE:∀ᵐ x ∂μH[(n:ℝ)],x∉S:=by rw [ae_iff];simpa only [not_not,setOf_mem_eq] using HS
  filter_upwards [hAE,hausdorff_ae_finite_upper_density G.mass n] with x hx hxU a b e he hab hE
  have hJ:x∈actualJumpSet u:=⟨a,b,e,he,hab,hE⟩
  have hQ':Q x:=by by_contra h;exact hx ⟨hJ,h⟩
  obtain ⟨hν,hM,hRatio⟩:=hQ'
  obtain ⟨C,hC,ρ,hρ,hUpper⟩:=hxU
  obtain ⟨B,hB⟩:=basis_with_unit_direction e he 0
  rw [←hB] at hE ⊢
  have heq:=actual_step_polar_alignment hu G x (G.polar x) hν B 0 hab hE hC hρ hUpper hM hRatio
  refine ⟨heq,?_⟩
  rw [heq] at hRatio
  exact actual_step_mass_density_full hu G x B 0 hab hE hC hρ hUpper hM hRatio

end
end R136

end

/-! ## R136.BVGraphSurfaceMeasure -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma graphChart_image_projection {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (f:BVSpace n→ℝ) {A:Set (BVSpace (n+1))} (hA:A⊆range (graphChart B i f)):
    graphChart B i f '' (planeProjection B i '' A)=A:=by
  ext x
  constructor
  · rintro ⟨z,⟨y,hy,rfl⟩,rfl⟩
    obtain ⟨w,rfl⟩:=hA hy
    rwa [graphChart_projection]
  · intro hx
    obtain ⟨z,rfl⟩:=hA hx
    exact ⟨z,⟨graphChart B i f z,hx,graphChart_projection B i f z⟩,rfl⟩

lemma graphProjection_image_measurable {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f)
    {A:Set (BVSpace (n+1))} (hA:A⊆range (graphChart B i f)) (hAm:MeasurableSet A):
    MeasurableSet (planeProjection B i '' A):=by
  have H:planeProjection B i '' A=graphChart B i f ⁻¹' A:=by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨w,rfl⟩:=hA hx
      rwa [graphChart_projection]
    · intro hz;exact ⟨graphChart B i f z,hz,graphChart_projection B i f z⟩
  rw [H]
  exact hAm.preimage (graphChart_lipschitz B i hf).continuous.measurable

/-- Exact graph-measure comparison between normalized surface measure
and Euclidean transverse projection, with distortion only (1+K)^n. -/
theorem graph_surface_measure_compare {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f)
    {A:Set (BVSpace (n+1))} (hA:A⊆range (graphChart B i f)):
    volume (planeProjection B i '' A)≤ surfaceMeasure n A ∧
      surfaceMeasure n A≤(↑(1+K):ℝ≥0∞)^n*volume (planeProjection B i '' A):=by
  have H:μH[(n:ℝ)] (planeProjection B i '' A)≤(1:ℝ≥0∞)^(n:ℝ)*μH[(n:ℝ)] A:=
    (planeProjection_lipschitz B i).hausdorffMeasure_image_le (by positivity) A
  have H':μH[(n:ℝ)] A≤(↑(1+K):ℝ≥0∞)^(n:ℝ)*μH[(n:ℝ)] (planeProjection B i '' A):=by
    rw [←graphChart_image_projection B i f hA]
    have HI:planeProjection B i '' (graphChart B i f '' (planeProjection B i '' A))=planeProjection B i '' A:=by
      rw [graphChart_image_projection B i f hA]
    rw [HI]
    exact (graphChart_lipschitz B i hf).hausdorffMeasure_image_le (by positivity) _
  have hN:surfaceFactor n*μH[(n:ℝ)] (planeProjection B i '' A)=volume (planeProjection B i '' A):=by
    have H:=congrArg (fun μ:Measure (BVSpace n)=>μ (planeProjection B i '' A)) (normalized_hausdorff_volume n)
    simpa only [Measure.smul_apply,smul_eq_mul] using H
  unfold surfaceMeasure
  rw [Measure.smul_apply,smul_eq_mul,←hN]
  simp only [ENNReal.one_rpow,one_mul] at H
  simp only [ENNReal.rpow_natCast] at H'
  refine ⟨mul_le_mul_right H _,?_⟩
  exact (mul_le_mul_right H' _).trans_eq (by ac_rfl)

lemma graph_surface_bounded_finite {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f) {A:Set (BVSpace (n+1))}
    (hA:A⊆range (graphChart B i f)) {R:ℝ} (hR:A⊆closedBall 0 R):surfaceMeasure n A<⊤:=by
  have H:planeProjection B i '' A⊆closedBall 0 R:=by
    rintro z ⟨x,hx,rfl⟩
    have H:= (planeProjection_lipschitz B i).dist_le_mul x 0
    rw [_root_.map_zero,NNReal.coe_one,one_mul] at H
    exact H.trans (hR hx)
  exact (graph_surface_measure_compare B i hf hA).2.trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ((measure_mono H).trans_lt measure_closedBall_lt_top))

lemma graph_surface_density_transfer {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f)
    {A:Set (BVSpace (n+1))} (hA:A⊆range (graphChart B i f)) (hAm:MeasurableSet A)
    {S:Set (BVSpace n)} (hS:volume.restrict (planeProjection B i '' A) S=0):
    (surfaceMeasure n).restrict A (planeProjection B i ⁻¹' S)=0:=by
  rw [Measure.restrict_apply' hAm]
  have hSub:(planeProjection B i ⁻¹' S∩A)⊆range (graphChart B i f):=inter_subset_right.trans hA
  have H:= (graph_surface_measure_compare B i hf hSub).2
  have hEq:planeProjection B i '' (planeProjection B i ⁻¹' S∩A)=S∩(planeProjection B i '' A):=
    image_preimage_inter _ _ _
  have hM:=graphProjection_image_measurable B i hf hA hAm
  rw [Measure.restrict_apply' hM] at hS
  rw [hEq,hS,mul_zero] at H
  exact le_antisymm H (zero_le)

theorem graph_surface_density_bounds {n:ℕ} [Nonempty (Fin n)]
    (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f)
    {A:Set (BVSpace (n+1))} (hA:A⊆range (graphChart B i f)) (hAm:MeasurableSet A)
    (x:BVSpace (n+1)) (hx:x∈A) {r:ℝ} (hr:0< r):
    volume ((planeProjection B i '' A)∩closedBall (planeProjection B i x) (r/(1+(K:ℝ))))≤
      (surfaceMeasure n).restrict A (closedBall x r) ∧
      (surfaceMeasure n).restrict A (closedBall x r)≤
        (↑(1+K):ℝ≥0∞)^n*volume ((planeProjection B i '' A)∩closedBall (planeProjection B i x) r):=by
  rw [Measure.restrict_apply' hAm]
  let T:=closedBall x r∩A
  let P:=planeProjection B i
  have hT:T⊆range (graphChart B i f):=inter_subset_right.trans hA
  have hSmall:(P '' A)∩closedBall (P x) (r/(1+(K:ℝ)))⊆P '' T:=by
    rintro z ⟨⟨y,hy,rfl⟩,hz⟩
    refine ⟨y,⟨?_,hy⟩,rfl⟩
    obtain ⟨w,rfl⟩:=hA hx
    obtain ⟨q,rfl⟩:=hA hy
    rw [graphChart_projection,graphChart_projection] at hz
    have H:dist q w≤ r/(1+(K:ℝ)):=hz
    have HH:=(graphChart_lipschitz B i hf).dist_le_mul q w
    change dist (graphChart B i f q) (graphChart B i f w)≤ r
    exact HH.trans (by simp only [NNReal.coe_add,NNReal.coe_one]; exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by field_simp [show 1+(K:ℝ)≠0 by positivity]))
  have hBig:P '' T⊆(P '' A)∩closedBall (P x) r:=by
    rintro z ⟨y,hy,rfl⟩
    refine ⟨⟨y,hy.2,rfl⟩,?_⟩
    have H:=(planeProjection_lipschitz B i).dist_le_mul y x
    rw [NNReal.coe_one,one_mul] at H
    exact H.trans hy.1
  obtain ⟨h1,h2⟩:=graph_surface_measure_compare B i hf hT
  exact ⟨(measure_mono hSmall).trans h1,h2.trans (mul_le_mul_right (measure_mono hBig) _)⟩

end
end R136

end

/-! ## R136.BVJumpHeight -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma surfaceMeasure_null_iff {n:ℕ} (S:Set (BVSpace (n+1))):
    surfaceMeasure n S=0 ↔ μH[(n:ℝ)] S=0:=by
  unfold surfaceMeasure
  rw [Measure.smul_apply,smul_eq_mul,mul_eq_zero]
  exact or_iff_right (surfaceFactor_pos n).ne'

lemma surfaceMeasure_ac_hausdorff (n:ℕ):surfaceMeasure n≪(μH[(n:ℝ)]:Measure (BVSpace (n+1))):=
  fun S h=>(surfaceMeasure_null_iff S).mpr h

lemma hausdorff_ac_surfaceMeasure (n:ℕ):(μH[(n:ℝ)]:Measure (BVSpace (n+1)))≪surfaceMeasure n:=
  fun S h=>(surfaceMeasure_null_iff S).mp h

lemma volume_closedBall_scale_actual {n:ℕ} [Nonempty (Fin n)] (x:BVSpace n) {r:ℝ} (hr:0< r):
    volume (closedBall x r)=ENNReal.ofReal (r^n)*unitVolume n:=by
  have hEq:volume (closedBall x r)=volume (ball x r):=by
    have H:=measure_diff ball_subset_closedBall (measurableSet_ball (x:=x) (ε:=r)).nullMeasurableSet
      (measure_ball_lt_top (μ:=volume)).ne
    rw [closedBall_diff_ball,sphere_volume_null] at H
    exact le_antisymm (tsub_eq_zero_iff_le.mp H.symm) (measure_mono ball_subset_closedBall)
  rw [hEq,volume_ball_scale x hr]

/-- A finite positive-radius open-ball density limit is unchanged by
using closed balls. This keeps Besicovitch differentiations literal. -/
theorem open_density_to_closed {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]
    (x:BVSpace d) (n:ℕ) {L:ℝ} (hL:0≤ L)
    (hT:Tendsto (fun r:ℝ=>(μ (ball x r)).toReal/r^n) (𝓝[>] 0) (𝓝 L)):
    Tendsto (fun r:ℝ=>(μ (closedBall x r)).toReal/r^n) (𝓝[>] 0) (𝓝 L):=by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    filter_upwards [hT.eventually (Ioi_mem_nhds hb),self_mem_nhdsWithin] with r h hr
    exact h.trans_le (div_le_div_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ball_subset_closedBall)) (pow_nonneg hr.le _))
  · intro b hb
    have hCont:ContinuousAt (fun t:ℝ=>L*t^n) 1:=continuous_const.mul (continuous_id.pow _) |>.continuousAt
    have HE:∀ᶠ t:ℝ in 𝓝[>] (1:ℝ),L*t^n< b:=hCont.continuousWithinAt.tendsto.eventually (Iio_mem_nhds (by simpa using hb))
    obtain ⟨c,hc,hcb⟩:=((show ∀ᶠ c:ℝ in 𝓝[>] (1:ℝ),1< c from self_mem_nhdsWithin).and HE).exists
    have hc0:0< c:=zero_lt_one.trans hc
    have hS:Tendsto (fun r:ℝ=>c*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0):=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using (show ContinuousAt (fun r:ℝ=>c*r) 0 from continuousAt_const.mul continuousAt_id).continuousWithinAt.tendsto,
        (show ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r from self_mem_nhdsWithin).mono fun r hr=>mul_pos hc0 hr⟩
    have HT:Tendsto (fun r:ℝ=>(μ (ball x (c*r))).toReal/(c*r)^n*c^n) (𝓝[>] 0) (𝓝 (L*c^n)):=
      (hT.comp hS).mul_const _
    filter_upwards [HT.eventually (Iio_mem_nhds hcb),self_mem_nhdsWithin] with r h hr
    have hBR:closedBall x r⊆ball x (c*r):=closedBall_subset_ball (by nlinarith [mul_pos hr (sub_pos.mpr hc)])
    have H: (μ (closedBall x r)).toReal/r^n≤(μ (ball x (c*r))).toReal/r^n:=
      div_le_div_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hBR)) (pow_nonneg hr.le _)
    refine H.trans_lt ?_
    have HE:(μ (ball x (c*r))).toReal/(c*r)^n*c^n=(μ (ball x (c*r))).toReal/r^n:=by rw [mul_pow];field_simp [hc0.ne',(show 0< r from hr).ne'] <;> ring
    rwa [←HE]

/-- The height is a measurable scalar recovered directly from dyadic
variation densities. On the actual jump set it equals the difference
between the two genuine traces. -/
def BVJumpHeight {n:ℕ} (μ:Measure (BVSpace (n+1))) (x:BVSpace (n+1)):ℝ≥0∞:=
  liminf (fun k:ℕ=>μ (ball x (dyadicRadius k))/(ENNReal.ofReal ((dyadicRadius k)^n)*unitVolume n)) atTop

lemma BVJumpHeight_measurable {n:ℕ} (μ:Measure (BVSpace (n+1))):Measurable (BVJumpHeight μ):=by
  unfold BVJumpHeight
  exact Measurable.liminf (fun k:ℕ=>(actual_ball_mass_lsc μ (dyadicRadius k)).measurable.div measurable_const)

lemma BVJumpHeight_eq_of_density {n:ℕ} (μ:Measure (BVSpace (n+1))) [IsFiniteMeasure μ]
    (x:BVSpace (n+1)) {h:ℝ} (hh:0≤ h)
    (hT:Tendsto (fun r:ℝ=>(μ (ball x r)).toReal/r^n) (𝓝[>] 0) (𝓝 (h*(unitVolume n).toReal))):
    BVJumpHeight μ x=ENNReal.ofReal h:=by
  have hS:Tendsto dyadicRadius atTop (𝓝[>] (0:ℝ)):=
    tendsto_nhdsWithin_iff.mpr ⟨dyadicRadius_tends,Eventually.of_forall dyadicRadius_pos⟩
  let V:ℝ:=(unitVolume n).toReal
  have hV:0< V:=ENNReal.toReal_pos (unitVolume_pos n).ne' (unitVolume_ne_top n)
  have HT:Tendsto (fun k:ℕ=>(μ (ball x (dyadicRadius k))).toReal/(dyadicRadius k)^n/V) atTop (𝓝 h):=by
    have H: Tendsto (fun k:ℕ=>(μ (ball x (dyadicRadius k))).toReal/(dyadicRadius k)^n/V) atTop (𝓝 (h*V/V)):=(hT.comp hS).div_const V
    rwa [mul_div_cancel_right₀ _ hV.ne'] at H
  have H:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp HT
  have HE(k:ℕ):ENNReal.ofReal ((μ (ball x (dyadicRadius k))).toReal/(dyadicRadius k)^n/V)=
      μ (ball x (dyadicRadius k))/(ENNReal.ofReal ((dyadicRadius k)^n)*unitVolume n):=by
    rw [ENNReal.ofReal_div_of_pos hV,ENNReal.ofReal_div_of_pos (pow_pos (dyadicRadius_pos k) _),
      ENNReal.ofReal_toReal (measure_ne_top _ _),show ENNReal.ofReal V=unitVolume n from ENNReal.ofReal_toReal (unitVolume_ne_top n),
      ]
    simp only [div_eq_mul_inv]
    rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos (dyadicRadius_pos k) _)).ne') (Or.inl ENNReal.ofReal_ne_top),mul_assoc]
  exact (H.congr HE).liminf_eq

end
end R136

end

/-! ## R136.BVGraphRN -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma surface_on_continuity_complement_ac {n:ℕ} (hn:1≤ n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀ y,0≤ u y) (G:PolarGradient univ u)
    {A:Set (BVSpace (n+1))} (hAm:MeasurableSet A) (hA:A⊆(strongContinuityLocus u)ᶜ):
    (surfaceMeasure n).restrict A≪G.mass:=by
  intro S hS
  rw [Measure.restrict_apply' hAm,surfaceMeasure_null_iff]
  let T:Set (BVSpace (n+1)):=(S∩A)∩actualJumpSet u
  have hμ:G.mass T=0:=measure_mono_null (inter_subset_left.trans inter_subset_left) hS
  have hH:μH[(n:ℝ)] T=0:=actualJumpSet_hausdorff_null_of_mass_null hm hu G inter_subset_right hμ
  have H:(S∩A:Set (BVSpace (n+1))) ≤ᵐ[μH[(n:ℝ)]] T:=by
    filter_upwards [actualJumpSet_eq_continuity_complement_ae hn hm hu hN G] with x hx hxA
    exact ⟨hxA,hx.mpr (hA hxA.2)⟩
  exact le_antisymm ((measure_mono_ae H).trans_eq hH) (zero_le)

theorem jumpHeight_density_restricted_ae {n:ℕ} (hn:1≤ n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀ y,0≤ u y) (G:PolarGradient univ u)
    {A:Set (BVSpace (n+1))} (hAm:MeasurableSet A) (hA:A⊆(strongContinuityLocus u)ᶜ):
    ∀ᵐ x ∂(surfaceMeasure n).restrict A,
       BVJumpHeight G.mass x≠⊤ ∧ Tendsto (fun r:ℝ=>((G.mass.restrict A) (closedBall x r)).toReal/r^n)
         (𝓝[>] 0) (𝓝 ((BVJumpHeight G.mass x).toReal*(unitVolume n).toReal)):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let ν:=(surfaceMeasure n).restrict A
  have hνH:ν≪(μH[(n:ℝ)]:Measure (BVSpace (n+1))):=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans (surfaceMeasure_ac_hausdorff n)
  have hνμ:=surface_on_continuity_complement_ac hn hm hu hN G hAm hA
  have hDensity:=Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet G.mass hAm
  filter_upwards [hνH.ae_le (actualJumpSet_eq_continuity_complement_ae hn hm hu hN G),
    hνH.ae_le (actualBV_jump_polar_density_hausdorff_ae hn hm hu G),
    hνμ.ae_le hDensity,ae_restrict_mem (μ:=surfaceMeasure n) hAm] with x hx hD hRatio hxA
  have hxJ:x∈actualJumpSet u:=by
    have H:x∈(strongContinuityLocus u)ᶜ:=hA hxA
    exact hx.mpr H
  obtain ⟨a,b,e,he,hab,hE⟩:=hxJ
  have hT: Tendsto (fun r:ℝ=>(G.mass (ball x r)).toReal/r^n) (𝓝[>] 0) (𝓝 ((b-a)*(unitVolume n).toReal)):=
    (hD a b e he hab hE).2
  have hHeight:=BVJumpHeight_eq_of_density G.mass x (sub_nonneg.mpr hab.le) hT
  have hT':=open_density_to_closed G.mass x n (mul_nonneg (sub_nonneg.mpr hab.le) ENNReal.toReal_nonneg) hT
  have hRatio':Tendsto (fun r:ℝ=>(G.mass (A∩closedBall x r)/G.mass (closedBall x r)).toReal) (𝓝[>] 0) (𝓝 1):=by
    have H:(A.indicator (fun _=>1:BVSpace (n+1)→ℝ≥0∞) x)=1:=indicator_of_mem hxA _
    change Tendsto _ _ (𝓝 (A.indicator (fun _=>1:BVSpace (n+1)→ℝ≥0∞) x)) at hRatio
    rw [H] at hRatio
    simpa only [Function.comp_def,ENNReal.toReal_one] using (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hRatio
  have H:=hRatio'.mul hT'
  have HE(r:ℝ):((G.mass (A∩closedBall x r)/G.mass (closedBall x r)).toReal)*((G.mass (closedBall x r)).toReal/r^n)=
    ((G.mass.restrict A) (closedBall x r)).toReal/r^n:=by
    rw [Measure.restrict_apply measurableSet_closedBall,inter_comm (closedBall x r),ENNReal.toReal_div]
    by_cases h:G.mass (closedBall x r)=0
    · have hh:G.mass (A∩closedBall x r)=0:=measure_mono_null inter_subset_right h
      rw [h,hh,ENNReal.toReal_zero];simp
    · have H0: (G.mass (closedBall x r)).toReal≠0:=ENNReal.toReal_ne_zero.mpr ⟨h,measure_ne_top _ _⟩
      field_simp [H0]
  refine ⟨by rw [hHeight];exact ENNReal.ofReal_ne_top,?_⟩
  rw [hHeight,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  simpa only [one_mul] using H.congr HE

/-- For surface measure restricted to a measurable graph patch, its
normalized ball mass lies between the corresponding full transverse
density times L^(-n), and the full upper density L^n. -/
theorem graph_surface_asymptotic_bounds_ae {n:ℕ} [Nonempty (Fin n)]
    (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f)
    {A:Set (BVSpace (n+1))} (hA:A⊆range (graphChart B i f)) (hAm:MeasurableSet A)
    {R:ℝ} (hR:A⊆closedBall 0 R):
    ∀ᵐ x ∂(surfaceMeasure n).restrict A,
      ∃ g:ℝ→ℝ,Tendsto g (𝓝[>] 0) (𝓝 ((unitVolume n).toReal/(1+(K:ℝ))^n)) ∧
        ∀ r:ℝ,0 < r → g r≤((surfaceMeasure n).restrict A (closedBall x r)).toReal/r^n ∧
        ((surfaceMeasure n).restrict A (closedBall x r)).toReal/r^n≤(1+(K:ℝ))^n*(unitVolume n).toReal:=by
  let P:=planeProjection B i
  let Z:=P '' A
  let ν:=(surfaceMeasure n).restrict A
  let L:ℝ:=1+(K:ℝ)
  have hL:0< L:=by unfold L;positivity
  have hZm:MeasurableSet Z:=graphProjection_image_measurable B i hf hA hAm
  letI:IsFiniteMeasure ν:=⟨by rw [Measure.restrict_apply_univ];exact graph_surface_bounded_finite B i hf hA hR⟩
  have hZ:=Besicovitch.ae_tendsto_measure_inter_div (volume:Measure (BVSpace n)) Z
  have hBad:(volume.restrict Z) {x|¬Tendsto (fun r=>volume (Z∩closedBall x r)/volume (closedBall x r)) (𝓝[>] 0) (𝓝 1)}=0:=ae_iff.mp hZ
  have hAE:∀ᵐ x ∂ν,Tendsto (fun r=>volume (Z∩closedBall (P x) r)/volume (closedBall (P x) r)) (𝓝[>] 0) (𝓝 1):=
    ae_iff.mpr (graph_surface_density_transfer B i hf hA hAm hBad)
  filter_upwards [hAE,ae_restrict_mem (μ:=surfaceMeasure n) hAm] with x hx hxA
  let g:=fun r:ℝ=>(volume (Z∩closedBall (P x) (r/L))).toReal/r^n
  have hS:Tendsto (fun r:ℝ=>r/L) (𝓝[>] (0:ℝ)) (𝓝[>] 0):=tendsto_nhdsWithin_iff.mpr ⟨
    by simpa using (show ContinuousAt (fun r:ℝ=>r/L) 0 from continuousAt_id.div_const L).continuousWithinAt.tendsto,
    (show ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r from self_mem_nhdsWithin).mono fun r hr=>div_pos hr hL⟩
  have hT:Tendsto (fun r:ℝ=>(volume (Z∩closedBall (P x) (r/L))/volume (closedBall (P x) (r/L))).toReal)
      (𝓝[>] 0) (𝓝 1):=by
    simpa only [Function.comp_def,ENNReal.toReal_one] using (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp (hx.comp hS)
  have hTG:Tendsto g (𝓝[>] 0) (𝓝 ((unitVolume n).toReal/L^n)):=by
    have H:=hT.mul_const ((unitVolume n).toReal/L^n)
    rw [one_mul] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hR':0< r/L:=div_pos hr hL
    rw [ENNReal.toReal_div,volume_closedBall_scale_actual _ hR',ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR'.le _),div_pow]
    change _=(volume (Z∩closedBall (P x) (r/L))).toReal/r^n
    field_simp [hL.ne',(show 0< r from hr).ne',(ENNReal.toReal_pos (unitVolume_pos n).ne' (unitVolume_ne_top n)).ne'] <;> ring
  refine ⟨g,hTG,?_⟩
  intro r hr
  have ⟨hLow,hHi⟩:=graph_surface_density_bounds B i hf hA hAm x hxA hr
  have hFin:ν (closedBall x r)≠⊤:=measure_ne_top _ _
  have HLow:=ENNReal.toReal_mono hFin hLow
  refine ⟨div_le_div_of_nonneg_right HLow (pow_nonneg hr.le _),?_⟩
  have HHi:=hHi.trans (mul_le_mul_right (measure_mono inter_subset_right) _)
  have HHi':((↑(1+K):ℝ≥0∞)^n*volume (closedBall (P x) r))≠⊤:=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) measure_closedBall_lt_top.ne
  have HH:=ENNReal.toReal_mono HHi' HHi
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,NNReal.coe_add,NNReal.coe_one,volume_closedBall_scale_actual _ hr,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)] at HH
  refine (div_le_div_of_nonneg_right HH (pow_nonneg hr.le _)).trans_eq ?_
  field_simp [hr.ne'] <;> ring

end
end R136

end

/-! ## R136.BVGraphRNBounds -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- On a bounded small-slope jump patch, the actual variation density
relative to normalized Hausdorff measure differs from jump height
by at most the exact Lipschitz distortion factor (1+K)^n. -/
theorem graph_jump_rn_bounds {n:ℕ} (hn:1≤ n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀ y,0≤ u y) (G:PolarGradient univ u)
    (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f)
    {A:Set (BVSpace (n+1))} (hA:A⊆range (graphChart B i f)) (hAm:MeasurableSet A)
    (hJ:A⊆(strongContinuityLocus u)ᶜ)
    {R:ℝ} (hR:A⊆closedBall 0 R):
    ∀ᵐ x ∂(surfaceMeasure n).restrict A,
      BVJumpHeight G.mass x/(↑(1+K):ℝ≥0∞)^n≤(G.mass.restrict A).rnDeriv ((surfaceMeasure n).restrict A) x ∧
      (G.mass.restrict A).rnDeriv ((surfaceMeasure n).restrict A) x≤(↑(1+K):ℝ≥0∞)^n*BVJumpHeight G.mass x:=by
  letI:Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let μ:=G.mass.restrict A
  let ν:=(surfaceMeasure n).restrict A
  letI:IsFiniteMeasure ν:=⟨by rw [Measure.restrict_apply_univ];exact graph_surface_bounded_finite B i hf hA hR⟩
  have hAC:μ≪ν:=((actualBV_mass_ac_hausdorff hu G).trans (hausdorff_ac_surfaceMeasure n)).restrict A
  have hRN:=Besicovitch.ae_tendsto_rnDeriv μ ν
  have hRNFin:=Measure.rnDeriv_lt_top μ ν
  filter_upwards [hRN,hRNFin,jumpHeight_density_restricted_ae hn hm hu hN G hAm hJ,
    graph_surface_asymptotic_bounds_ae B i hf hA hAm hR] with x hx hq hHeight hGraph
  obtain ⟨hh,hT⟩:=hHeight
  obtain ⟨g,hg,hG⟩:=hGraph
  let q:=μ.rnDeriv ν x
  let h:=BVJumpHeight G.mass x
  let L:ℝ:=1+(K:ℝ)
  let W:ℝ:=(unitVolume n).toReal
  have hL:0< L:=by unfold L;positivity
  have hW:0< W:=ENNReal.toReal_pos (unitVolume_pos n).ne' (unitVolume_ne_top n)
  let p:=fun r:ℝ=>(μ (closedBall x r)/ν (closedBall x r)).toReal
  have hp:Tendsto p (𝓝[>] 0) (𝓝 q.toReal):=
    (ENNReal.continuousAt_toReal hq.ne).tendsto.comp hx
  have hProd(r:ℝ):p r*((ν (closedBall x r)).toReal/r^n)=(μ (closedBall x r)).toReal/r^n:=by
    unfold p
    rw [ENNReal.toReal_div]
    by_cases h0:ν (closedBall x r)=0
    · rw [h0,hAC h0,ENNReal.toReal_zero];simp
    · have hne:(ν (closedBall x r)).toReal≠0:=ENNReal.toReal_ne_zero.mpr ⟨h0,measure_ne_top _ _⟩
      field_simp [hne]
  have hLow:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),p r*g r≤(μ (closedBall x r)).toReal/r^n:=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [←hProd]
    exact mul_le_mul_of_nonneg_left (hG r hr).1 ENNReal.toReal_nonneg
  have hHigh:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),(μ (closedBall x r)).toReal/r^n≤ p r*(L^n*W):=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [←hProd]
    exact mul_le_mul_of_nonneg_left (hG r hr).2 ENNReal.toReal_nonneg
  have H1:q.toReal*(W/L^n)≤ h.toReal*W:=le_of_tendsto_of_tendsto (hp.mul hg) hT hLow
  have H2:h.toReal*W≤ q.toReal*(L^n*W):=le_of_tendsto_of_tendsto hT (hp.mul_const _) hHigh
  have hLower:h.toReal/L^n≤ q.toReal:=by
    apply (div_le_iff₀ (pow_pos hL n)).mpr
    apply le_of_mul_le_mul_right _ hW
    linarith [H2]
  have hUpper:q.toReal≤ L^n*h.toReal:=by
    have H: q.toReal*W≤(h.toReal*W)*L^n:=by
      have H':=mul_le_mul_of_nonneg_right H1 (pow_nonneg hL.le n)
      have HE:q.toReal*(W/L^n)*L^n=q.toReal*W:=by field_simp [hL.ne']
      rwa [HE] at H'
    apply le_of_mul_le_mul_right _ hW
    linarith
  have hLReal: ((↑(1+K):ℝ≥0∞)^n).toReal=L^n:=by rw [ENNReal.toReal_pow,ENNReal.coe_toReal,NNReal.coe_add,NNReal.coe_one]
  have hLFin:((↑(1+K):ℝ≥0∞)^n)≠⊤:=ENNReal.pow_ne_top ENNReal.coe_ne_top
  change h/(↑(1+K):ℝ≥0∞)^n≤ q ∧ q≤(↑(1+K):ℝ≥0∞)^n*h
  constructor
  · have H: h/(↑(1+K):ℝ≥0∞)^n≠⊤:=ENNReal.div_ne_top hh (by simp)
    apply (ENNReal.toReal_le_toReal H hq.ne).mp
    rwa [ENNReal.toReal_div,hLReal]
  · apply (ENNReal.toReal_le_toReal hq.ne (ENNReal.mul_ne_top hLFin hh)).mp
    rwa [ENNReal.toReal_mul,hLReal]

theorem graph_jump_measure_bounds {n:ℕ} (hn:1≤ n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀ y,0≤ u y) (G:PolarGradient univ u)
    (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f)
    {A:Set (BVSpace (n+1))} (hA:A⊆range (graphChart B i f)) (hAm:MeasurableSet A)
    (hJ:A⊆(strongContinuityLocus u)ᶜ) {R:ℝ} (hR:A⊆closedBall 0 R):
    ((↑(1+K):ℝ≥0∞)^n)⁻¹ • ((surfaceMeasure n).restrict A).withDensity (BVJumpHeight G.mass)≤ G.mass.restrict A ∧
    G.mass.restrict A≤(↑(1+K):ℝ≥0∞)^n • ((surfaceMeasure n).restrict A).withDensity (BVJumpHeight G.mass):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let μ:=G.mass.restrict A
  let ν:=(surfaceMeasure n).restrict A
  letI:IsFiniteMeasure ν:=⟨by rw [Measure.restrict_apply_univ];exact graph_surface_bounded_finite B i hf hA hR⟩
  letI:IsFiniteMeasure μ:=⟨(Measure.restrict_le_self _).trans_lt G.finite⟩
  have hAC:μ≪ν:=((actualBV_mass_ac_hausdorff hu G).trans (hausdorff_ac_surfaceMeasure n)).restrict A
  have H:=graph_jump_rn_bounds hn hm hu hN G B i hf hA hAm hJ hR
  letI : μ.HaveLebesgueDecomposition ν := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hEq:ν.withDensity (μ.rnDeriv ν)=μ:=Measure.withDensity_rnDeriv_eq μ ν hAC
  let C:ℝ≥0∞:=(↑(1+K))^n
  change C⁻¹ • ν.withDensity (BVJumpHeight G.mass)≤μ ∧ μ≤ C • ν.withDensity (BVJumpHeight G.mass)
  rw [←withDensity_smul C⁻¹ (BVJumpHeight_measurable G.mass),←withDensity_smul C (BVJumpHeight_measurable G.mass),←hEq]
  constructor
  · apply withDensity_mono
    filter_upwards [H] with x hx
    change C⁻¹*BVJumpHeight G.mass x≤_
    simpa [div_eq_mul_inv,mul_comm,C,μ,ν,ENNReal.coe_add] using hx.1
  · apply withDensity_mono
    filter_upwards [H] with x hx
    exact hx.2

end
end R136

end

/-! ## R136.BVJumpExactMeasure -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

def actualJumpCore {n:ℕ} (u:BVSpace (n+1)→ℝ):Set (BVSpace (n+1)):=(strongContinuityLocus u)ᶜ

/-- Countable bounded graph patches yield the actual jump measure
up to arbitrary small slope distortion, with no assumed rectifiability
or Hausdorff density theorem for BV jumps. -/
theorem actual_jump_measure_approx {n:ℕ} (hn:1≤ n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀ y,0≤ u y) (G:PolarGradient univ u)
    {κ:ℝ} (hκ:0<κ) (hκ1:κ≤1/2):
    let C:ℝ≥0∞:=(ENNReal.ofReal (1+2*κ))^n
    let J:=actualJumpCore u
    let ω:=((surfaceMeasure n).restrict J).withDensity (BVJumpHeight G.mass)
    C⁻¹ • ω≤ G.mass.restrict J ∧ G.mass.restrict J≤ C • ω:=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let C:ℝ≥0∞:=(ENNReal.ofReal (1+2*κ))^n
  let J:=actualJumpCore u
  let surf:=surfaceMeasure n
  let h:=BVJumpHeight G.mass
  let ω:=(surf.restrict J).withDensity h
  let μ:=G.mass.restrict J
  have hJ:MeasurableSet J:=(strongContinuityLocus_local_measurable hu).compl
  have hC:0< C:=ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by positivity)) _
  have hCt:C≠⊤:=ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  obtain ⟨B,f,hf,hCover⟩:=actualJumpSet_small_graph_cover hu hκ hκ1
  obtain ⟨idx,hidx⟩:=exists_surjective_nat (JumpGraphIndex×ℕ)
  let A:=fun k:ℕ=>J∩range (graphChart (B (idx k).1) 0 (f (idx k).1))∩closedBall (0:BVSpace (n+1)) ((idx k).2+1:ℝ)
  have hAm(k:ℕ):MeasurableSet (A k):=(hJ.inter (graphChart_range_closed _ _ (hf _).continuous).measurableSet).inter measurableSet_closedBall
  let D:=disjointed A
  have hDm(k:ℕ):MeasurableSet (D k):=MeasurableSet.disjointed hAm k
  have hDisj:Pairwise (fun i j=>Disjoint (D i) (D j)):=disjoint_disjointed _
  have hDJ(k:ℕ):D k⊆J:=(disjointed_subset _ _).trans (inter_subset_left.trans inter_subset_left)
  have hDgraph(k:ℕ):D k⊆range (graphChart (B (idx k).1) 0 (f (idx k).1)):=
    (disjointed_subset _ _).trans (inter_subset_left.trans inter_subset_right)
  have hDR(k:ℕ):D k⊆closedBall (0:BVSpace (n+1)) ((idx k).2+1:ℝ):=
    (disjointed_subset _ _).trans inter_subset_right
  have hJAE:J=ᵐ[μH[(n:ℝ)]](⋃ k,D k):=by
    filter_upwards [actualJumpSet_eq_continuity_complement_ae hn hm hu hN G] with x hx
    constructor
    · intro hX
      have H:x∈actualJumpSet u:=hx.mpr hX
      obtain ⟨j,hj⟩:=mem_iUnion.mp (hCover H)
      obtain ⟨m,hm'⟩:=exists_nat_gt (‖x‖)
      obtain ⟨k,hk⟩:=hidx (j,m)
      change x∈⋃ l,D l
      rw [show (⋃ l,D l)=(⋃ l,A l) from iUnion_disjointed]
      refine mem_iUnion.mpr ⟨k,?_⟩
      unfold A
      rw [hk]
      refine ⟨⟨hX,hj⟩,?_⟩
      rw [mem_closedBall,dist_zero_right]
      linarith
    · intro hx'
      obtain ⟨j,hj⟩:=mem_iUnion.mp hx'
      exact hDJ j hj
  have hJAEμ:= (actualBV_mass_ac_hausdorff hu G).ae_le hJAE
  have hωSurf:ω≪surf:=(withDensity_absolutelyContinuous (surf.restrict J) h).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hJAEω:=(hωSurf.trans (surfaceMeasure_ac_hausdorff n)).ae_le hJAE
  have hμD(k:ℕ):μ.restrict (D k)=G.mass.restrict (D k):=by
    unfold μ
    rw [Measure.restrict_restrict (hDm k),inter_eq_left.mpr (hDJ k)]
  have hωD(k:ℕ):ω.restrict (D k)=(surf.restrict (D k)).withDensity h:=by
    unfold ω
    rw [restrict_withDensity (hDm k),Measure.restrict_restrict (hDm k),inter_eq_left.mpr (hDJ k)]
  have hBound(k:ℕ):C⁻¹ • ω.restrict (D k)≤μ.restrict (D k)∧μ.restrict (D k)≤ C • ω.restrict (D k):=by
    have H:=graph_jump_measure_bounds hn hm hu hN G (B (idx k).1) 0 (hf (idx k).1) (hDgraph k) (hDm k) (hDJ k) (hDR k)
    rw [hμD,hωD]
    let K0:ℝ≥0:=⟨2*κ,by positivity⟩
    have hCe:((↑((1:ℝ≥0)+K0):ℝ≥0∞)^n)=C:=by
      unfold C
      congr 1
      rw [←ENNReal.ofReal_coe_nnreal,NNReal.coe_add,NNReal.coe_one];rfl
    change ((↑((1:ℝ≥0)+K0):ℝ≥0∞)^n)⁻¹ • (surf.restrict (D k)).withDensity h≤ G.mass.restrict (D k) ∧ G.mass.restrict (D k)≤((↑((1:ℝ≥0)+K0):ℝ≥0∞)^n) • (surf.restrict (D k)).withDensity h at H
    rwa [hCe] at H
  have hμAe:∀ᵐ x ∂μ,x∈⋃ k,D k:=by
    filter_upwards [ae_restrict_of_ae hJAEμ,ae_restrict_mem (μ:=G.mass) hJ] with x hx hJx
    exact hx.mp hJx
  have hωAe:∀ᵐ x ∂ω,x∈⋃ k,D k:=by
    have hωJ:∀ᵐ x ∂ω,x∈J:=((withDensity_absolutelyContinuous (surf.restrict J) h).ae_le (ae_restrict_mem (μ:=surf) hJ))
    filter_upwards [hJAEω,hωJ] with x hx hJx
    exact hx.mp hJx
  have hSum(ρ:Measure (BVSpace (n+1))) (hAe:∀ᵐ x ∂ρ,x∈⋃ k,D k) (T:Set (BVSpace (n+1))) (hTm:MeasurableSet T):
      ρ T=∑' k,ρ.restrict (D k) T:=by
    have hEq:ρ T=ρ (T∩⋃ k,D k):=by
      apply measure_congr
      filter_upwards [hAe] with x hx
      exact ⟨fun hT=>⟨hT,hx⟩,fun h=>h.1⟩
    rw [hEq,inter_iUnion,measure_iUnion]
    · simp_rw [Measure.restrict_apply hTm]
    · exact fun a b hab=>(hDisj hab).mono inter_subset_right inter_subset_right
    · exact fun k=>hTm.inter (hDm k)
  change C⁻¹ • ω≤μ ∧ μ≤ C • ω
  constructor <;> apply Measure.le_iff.mpr <;> intro T hTm
  · rw [Measure.smul_apply,smul_eq_mul,hSum μ hμAe T hTm,hSum ω hωAe T hTm,←ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (fun k=>by simpa only [Measure.smul_apply,smul_eq_mul] using (hBound k).1 T)
  · rw [Measure.smul_apply,smul_eq_mul,hSum μ hμAe T hTm,hSum ω hωAe T hTm,←ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (fun k=>by simpa only [Measure.smul_apply,smul_eq_mul] using (hBound k).2 T)

/-- The true normalized Hausdorff jump representation of the actual
variation measure, with no residual distortion. -/
theorem actual_jump_measure_exact {n:ℕ} (hn:1≤ n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀ y,0≤ u y) (G:PolarGradient univ u):
    G.mass.restrict (actualJumpCore u)=((surfaceMeasure n).restrict (actualJumpCore u)).withDensity (BVJumpHeight G.mass):=by
  let μ:=G.mass.restrict (actualJumpCore u)
  let ω:=((surfaceMeasure n).restrict (actualJumpCore u)).withDensity (BVJumpHeight G.mass)
  let κ:=fun k:ℕ=>1/((k:ℝ)+2)
  have hκ(k:ℕ):0<κ k:=by unfold κ;positivity
  have hκ1(k:ℕ):κ k≤1/2:=by unfold κ;exact one_div_le_one_div_of_le (by norm_num:0<(2:ℝ)) (by nlinarith [Nat.cast_nonneg (α:=ℝ) k])
  let C:=fun k=>(ENNReal.ofReal (1+2*κ k))^n
  have H(k:ℕ): (C k)⁻¹ • ω≤μ ∧ μ≤(C k) • ω:=actual_jump_measure_approx hn hm hu hN G (hκ k) (hκ1 k)
  have hC(k:ℕ):0< C k:=ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by positivity)) _
  have hCt(k:ℕ):C k≠⊤:=ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hωFin:ω univ≠⊤:=by
    by_contra h
    have H0: (C 0)⁻¹*ω univ≤μ univ:= (H 0).1 univ
    rw [h,ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (hCt 0))] at H0
    exact G.finite.ne (top_le_iff.mp (H0.trans (Measure.restrict_le_self univ)))
  have hTC:Tendsto C atTop (𝓝 1):=by
    have hK:Tendsto κ atTop (𝓝 0):=by
      simpa only [κ,Function.comp_def,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have H:Tendsto (fun k=>1+2*κ k) atTop (𝓝 (1:ℝ)):=by simpa only [mul_zero,add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add (hK.const_mul 2)
    simpa only [ENNReal.ofReal_one,one_pow,Function.comp_def,C] using
      (ENNReal.continuous_pow n).continuousAt.tendsto.comp (ENNReal.continuous_ofReal.continuousAt.tendsto.comp H)
  apply Measure.ext
  intro S hS
  have hWS:ω S≠⊤:=ne_top_of_le_ne_top hωFin (measure_mono (subset_univ _))
  have HI:Tendsto (fun k=>(C k)⁻¹*ω S) atTop (𝓝 (ω S)):=by
    have H:Tendsto (fun k=>(C k)⁻¹) atTop (𝓝 (1:ℝ≥0∞)⁻¹):=tendsto_inv_iff.mpr hTC
    simpa only [inv_one,one_mul,Function.comp_def] using ((ENNReal.continuous_mul_const hWS).continuousAt.tendsto.comp H)
  have HT:Tendsto (fun k=>C k*ω S) atTop (𝓝 (ω S)):=by
    simpa only [one_mul,Function.comp_def] using ((ENNReal.continuous_mul_const hWS).continuousAt.tendsto.comp hTC)
  refine le_antisymm (ge_of_tendsto' HT (fun k=>?_)) (le_of_tendsto' HI (fun k=>?_))
  · exact (H k).2 S
  · exact (H k).1 S

end
end R136

end

/-! ## R136.ActualMaxStepDensity -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- Genuine maximal trace at arbitrary aperture in density: low trace
is the actual maximal value, high trace is its maximum with the input
upper trace. -/
theorem actualMax_step_trace_density {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0<α)
    {g:BVSpace d→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀y,0≤ g y)
    (x e:BVSpace d) (he:‖e‖=1) {a b:ℝ} (hab:a≤ b)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0))
    {δ:ℝ} (hδ:0<δ):
    Tendsto (fun r:ℝ=>volume (stepTail (actualMaxReal α g) x e
        (actualMaxReal α g x) (max (actualMaxReal α g x) b) δ r)/volume (ball x r)) (𝓝[>] 0) (𝓝 0):=by
  let M:=posMax α (fun y=>ENNReal.ofReal (g y))
  let U:=actualMaxReal α g
  let p:=U x
  let P:=fun y=>if y∈highHalf x e then max p b else p
  have ha:=step_trace_nonneg hm hn x e he hab hE
  have hb:0≤ b:=ha.trans hab
  have hp:0≤ p:=ENNReal.toReal_nonneg
  have hFin:M x≠⊤:=step_model_finite_value hα.le ha hab hm hg hn x e hE
  have hMx:M x=ENNReal.ofReal p:=(ENNReal.ofReal_toReal hFin).symm
  have hPN(y:BVSpace d):0≤ P y:=by unfold P;split_ifs;exact hp.trans (le_max_left _ _);exact hp
  have hTrace(y:BVSpace d):upperTraceBound (M x) (ENNReal.ofReal b) x e y=ENNReal.ofReal (P y):=by
    unfold upperTraceBound P
    rw [hMx]
    by_cases hy:y∈highHalf x e
    · rw [if_pos hy,if_pos hy]
      by_cases hp':p≤ b
      · rw [max_eq_right hp',max_eq_right (ENNReal.ofReal_le_ofReal hp')]
      · rw [max_eq_left (le_of_not_ge hp'),max_eq_left (ENNReal.ofReal_le_ofReal (le_of_not_ge hp'))]
    · rw [if_neg hy,if_neg hy]
  let η:=ENNReal.ofReal (δ/2)
  have hη:0<η:=ENNReal.ofReal_pos.mpr (by positivity)
  let BadHi(r:ℝ):Set (BVSpace d):={y|y∈ball x r ∧ M y+η< ENNReal.ofReal (P y)}
  let BadLo(r:ℝ):Set (BVSpace d):={y|y∈ball x r ∧ ENNReal.ofReal (P y)+η< M y}
  dsimp [M] at hTrace
  have hHi:Tendsto (fun r=>volume (BadHi r)/volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [BadHi,M,hTrace] using step_lower_trace_density hα.le ha hab hm hg hn x e hE hη ENNReal.ofReal_ne_top
  have hd:0< d:=by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin d))
  have hLo:Tendsto (fun r=>volume (BadLo r)/volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [BadLo,M,hTrace] using step_upper_trace_density hd hα ha hab hm hg hn x e he hE hη ENNReal.ofReal_ne_top
  have HT:Tendsto (fun r=>volume (BadHi r)/volume (ball x r)+volume (BadLo r)/volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa using hHi.add hLo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds HT (Eventually.of_forall fun _=>zero_le)
  apply Eventually.of_forall
  intro r
  rw [←ENNReal.add_div]
  apply ENNReal.div_le_div_right
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [posMax_nonnegative_ae_finite hα.le hg hn] with y hyfin hy
  change y∈ball x r ∧ δ≤|U y-P y| at hy
  by_cases hB:M y+η< ENNReal.ofReal (P y)
  · exact Or.inl ⟨hy.1,hB⟩
  by_cases hB':ENNReal.ofReal (P y)+η< M y
  · exact Or.inr ⟨hy.1,hB'⟩
  have H:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hyfin,ENNReal.ofReal_ne_top⟩) (le_of_not_gt hB)
  have HH:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) (le_of_not_gt hB')
  rw [ENNReal.toReal_add hyfin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (hPN y),ENNReal.toReal_ofReal (by positivity)] at H
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (hPN y),ENNReal.toReal_ofReal (by positivity)] at HH
  change P y≤ U y+δ/2 at H
  change U y≤ P y+δ/2 at HH
  have hAbs:|U y-P y|≤δ/2:=abs_le.mpr ⟨by linarith,by linarith⟩
  exact ((not_le_of_gt (show δ/2<δ by linarith)) (hy.2.trans hAbs)).elim

end
end R136

end

/-! ## R136.BVStepDensityUpgrade -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma stepTail_rescale_ratio {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hm:Measurable u) (x e:BVSpace d) (a b δ:ℝ) {r:ℝ} (hr:0< r):
    volume {y:BVSpace d|y∈ball 0 1 ∧ δ≤|u (rescaleHomeo x r hr.ne' y)-stepReal a b e y|}/unitVolume d=
      volume (stepTail u x e a b δ r)/volume (ball x r):=by
  let T:=rescaleHomeo x r hr.ne'
  let S:=stepTail u x e a b δ r
  have hS:MeasurableSet S:=measurableSet_ball.inter
    (measurableSet_le measurable_const ((hm.sub (measurable_const.ite (measurableSet_highHalf x e) measurable_const)).abs))
  have hEq:T ⁻¹' S={y:BVSpace d|y∈ball 0 1 ∧ δ≤|u (T y)-stepReal a b e y|}:=by
    ext y
    have hB:T y∈ball x r↔y∈ball 0 1:=by
      have H:=rescaleHomeo_ball_preimage x (0:BVSpace d) hr 1
      rw [rescaleHomeo_apply,smul_zero,add_zero,mul_one] at H
      exact Set.ext_iff.mp H y
    have hE:T y∈highHalf x e↔y∈highHalf (0:BVSpace d) e:=by
      unfold T highHalf
      simp only [mem_setOf_eq,rescaleHomeo_apply,add_sub_cancel_left,_root_.sub_zero,real_inner_smul_left]
      exact mul_pos_iff_of_pos_left hr
    change T y∈ball x r ∧ δ≤|u (T y)-(if T y∈highHalf x e then b else a)|↔
      y∈ball 0 1 ∧ δ≤|u (T y)-stepReal a b e y|
    simp only [hB,hE,stepReal]
  have hVol:=congrArg (fun μ:Measure (BVSpace d)=>μ S) (rescaleHomeo_map_volume x hr)
  change Measure.map T volume S=(ENNReal.ofReal (r^d))⁻¹ • volume S at hVol
  rw [Measure.map_apply T.continuous.measurable hS,smul_eq_mul,hEq] at hVol
  rw [hVol,volume_ball_scale x hr]
  have hr0:ENNReal.ofReal (r^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl hr0) (Or.inl ENNReal.ofReal_ne_top)]
  ac_rfl

/-- Two step templates agreeing with one actual datum in density
coincide almost everywhere on the unit ball. This is exact, including
degenerate constant templates and all orientations. -/
theorem two_step_density_models_equal {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hm:Measurable u) (x e f:BVSpace d) (a b c D:ℝ)
    (hA:∀δ:ℝ,0<δ→Tendsto (fun r:ℝ=>volume (stepTail u x e a b δ r)/volume (ball x r)) (𝓝[>] 0) (𝓝 0))
    (hB:∀δ:ℝ,0<δ→Tendsto (fun r:ℝ=>volume (stepTail u x f c D δ r)/volume (ball x r)) (𝓝[>] 0) (𝓝 0)):
    stepReal a b e=ᵐ[volume.restrict (ball (0:BVSpace d) 1)]stepReal c D f:=by
  let E:=fun δ:ℝ=>{y:BVSpace d|y∈ball 0 1 ∧ δ≤|stepReal a b e y-stepReal c D f y|}
  have hZ(δ:ℝ)(hδ:0<δ):volume (E δ)=0:=by
    let η:=δ/2
    have hη:0<η:=by unfold η;positivity
    have HT:Tendsto (fun r:ℝ=>volume (stepTail u x e a b η r)/volume (ball x r)+
      volume (stepTail u x f c D η r)/volume (ball x r)) (𝓝[>] 0) (𝓝 0):=by simpa only [add_zero] using (hA η hη).add (hB η hη)
    have H:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),volume (E δ)/unitVolume d≤ volume (stepTail u x e a b η r)/volume (ball x r)+
      volume (stepTail u x f c D η r)/volume (ball x r):=by
      filter_upwards [self_mem_nhdsWithin] with r hr
      let T:=rescaleHomeo x r hr.ne'
      let A:={y:BVSpace d|y∈ball 0 1 ∧ η≤|u (T y)-stepReal a b e y|}
      let B:={y:BVSpace d|y∈ball 0 1 ∧ η≤|u (T y)-stepReal c D f y|}
      have hSub:E δ⊆A∪B:=by
        intro y hy
        by_cases h:η≤|u (T y)-stepReal a b e y|
        · exact Or.inl ⟨hy.1,h⟩
        · right
          refine ⟨hy.1,?_⟩
          have H:|stepReal a b e y-stepReal c D f y|≤|u (T y)-stepReal a b e y|+|u (T y)-stepReal c D f y|:=by
            calc
              _=|(stepReal a b e y-u (T y))+(u (T y)-stepReal c D f y)|:=congrArg abs (by ring)
              _≤_:= (abs_add_le _ _).trans_eq (by rw [abs_sub_comm (stepReal a b e y)])
          unfold η at *
          linarith [hy.2,lt_of_not_ge h]
      rw [←stepTail_rescale_ratio hm x e a b η hr,←stepTail_rescale_ratio hm x f c D η hr,←ENNReal.add_div]
      exact ENNReal.div_le_div_right ((measure_mono hSub).trans (measure_union_le _ _)) _
    have h0:volume (E δ)/unitVolume d=0:=le_antisymm (ge_of_tendsto HT H) (zero_le)
    exact (ENNReal.div_eq_zero_iff.mp h0).resolve_right (unitVolume_ne_top d)
  change ∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) 1),stepReal a b e y=stepReal c D f y
  rw [ae_iff]
  have hEq:{y:BVSpace d|¬stepReal a b e y=stepReal c D f y}∩ball 0 1⊆⋃ k:ℕ,E (1/((k:ℝ)+1)):=by
    intro y hy
    have hpos:0 < |stepReal a b e y-stepReal c D f y| := abs_pos.mpr (sub_ne_zero.mpr hy.1)
    obtain ⟨k,hk⟩:=exists_nat_one_div_lt hpos
    exact mem_iUnion.mpr ⟨k,hy.2,hk.le⟩
  rw [Measure.restrict_apply' measurableSet_ball]
  exact measure_mono_null hEq (measure_iUnion_null fun k=>hZ _ (by positivity))

/-- An actual strong step limit and a candidate step limit in density
force the latter to be a genuine strong L1 step limit at all radii. -/
theorem upgrade_step_density_to_strong {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (x e f:BVSpace d) (a b c D:ℝ)
    (hA:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0))
    (hB:∀δ:ℝ,0<δ→Tendsto (fun r:ℝ=>volume (stepTail u x f c D δ r)/volume (ball x r)) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun r:ℝ=>posBallAvg (stepError u c D x f) x r) (𝓝[>] 0) (𝓝 0):=by
  have hEq:=two_step_density_models_equal hm x e f a b c D
    (fun δ hδ=>stepTail_tends_zero hm x e a b hδ hA) hB
  apply hA.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [stepDatum_avg_rescale hu x e a b hr,stepDatum_avg_rescale hu x f c D hr]
  congr 2
  apply integral_congr_ae
  filter_upwards [hEq] with y hy
  change stepReal a b e y=stepReal c D f y at hy
  change ‖u (rescaleHomeo x r hr.ne' y)-stepReal a b e y‖=
    ‖u (rescaleHomeo x r hr.ne' y)-stepReal c D f y‖
  rw [hy]

end
end R136

end
/-! ## R136.ActualApproxUpperStep -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- The upper approximate trace of an actual strong step is its high
trace, including the constant case. -/
theorem actualApproxUpper_eq_step_upper {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hm:Measurable u) (x e:BVSpace d) (he:‖e‖=1) {a b:ℝ} (hab:a≤ b)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0)):
    actualApproxUpperRep u x=(b:EReal):=by
  classical
  have hAbove(t:ℝ)(ht:b< t):strongApproxValue (superlevelIndicator u t) x 0:=by
    let C:ℝ:=1/(t-b)
    have hC:0≤ C:=one_div_nonneg.mpr (sub_nonneg.mpr ht.le)
    have HT:Tendsto (fun r=>ENNReal.ofReal C*posBallAvg (stepError u a b x e) x r)
        (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa [Function.comp_def] using ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hE)
    unfold strongApproxValue
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds HT (fun _=>zero_le)
    intro r
    change posBallAvg (fun y=>ENNReal.ofReal |superlevelIndicator u t y-0|) x r≤ ENNReal.ofReal C*posBallAvg (stepError u a b x e) x r
    rw [←posAvg_mul_const (stepError_measurable hm a b x e).aemeasurable]
    unfold posBallAvg
    apply ENNReal.div_le_div_right
    apply lintegral_mono
    intro y
    change ENNReal.ofReal |superlevelIndicator u t y-0|≤ ENNReal.ofReal C*stepError u a b x e y
    unfold stepError
    rw [←ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    unfold superlevelIndicator
    by_cases hy:t< u y
    · simp only [hy,if_true,_root_.sub_zero,abs_one]
      have H:(if y∈highHalf x e then b else a)≤ b:=by split <;> first | exact le_rfl | exact hab
      unfold C
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (sub_pos.mpr ht),one_mul]
      exact (show t-b≤ u y-(if y∈highHalf x e then b else a) by linarith).trans (le_abs_self _)
    · simp [hy,mul_nonneg hC (abs_nonneg _)]
  have hBelow(t:ℝ)(ht:t< b):¬strongApproxValue (superlevelIndicator u t) x 0:=by
    intro hzero
    let δ:ℝ:=b-t
    have hδ:0<δ:=by unfold δ;linarith
    let A:=fun r=>stepTail u x e a b δ r
    let B:=fun r:ℝ=>{y:BVSpace d|y∈ball x r ∧ t< u y}
    let C:=ENNReal.ofReal ((1/4:ℝ)^d)
    have hC:0< C:=ENNReal.ofReal_pos.mpr (by positivity)
    have HT:Tendsto (fun r:ℝ=>volume (A r)/volume (ball x r)+volume (B r)/volume (ball x r))
        (𝓝[>] 0) (𝓝 0):=by
      simpa only [add_zero] using ((stepTail_tends_zero hm x e a b hδ hE).add (strong_superlevelZero_density hm hzero))
    have H:∀ᶠ r:ℝ in 𝓝[>] 0,C≤ volume (A r)/volume (ball x r)+volume (B r)/volume (ball x r):=by
      filter_upwards [self_mem_nhdsWithin] with r hr
      let Q:=ball (x+(r/2)•e) (r/4)
      have hQV:volume Q/volume (ball x r)=C:=subball_volume_ratio x _ hr
      have hSub:Q⊆A r∪B r:=by
        intro y hy
        have hY:=high_subball x e he hr hy
        by_cases h:t< u y
        · exact Or.inr ⟨hY.1,h⟩
        · refine Or.inl ⟨hY.1,?_⟩
          rw [if_pos hY.2]
          unfold δ
          exact (show b-t≤-(u y-b) by linarith).trans (neg_le_abs _)
      rw [←hQV,←ENNReal.add_div]
      exact ENNReal.div_le_div_right ((measure_mono hSub).trans (measure_union_le _ _)) _
    exact (not_le_of_gt hC) (ge_of_tendsto HT H)
  unfold actualApproxUpperRep
  apply le_antisymm
  · apply le_of_not_gt
    intro HH
    obtain ⟨t,hBt,hh⟩:=EReal.exists_between_coe_real HH
    have hT:b< t:=EReal.coe_lt_coe_iff.mp hBt
    exact (not_lt_of_ge (sInf_le (show (t:EReal)∈{z:EReal|∃ v:ℝ,z=(v:EReal) ∧ strongApproxValue (superlevelIndicator u v) x 0}
      from ⟨t,rfl,hAbove t hT⟩))) hh
  · apply le_sInf
    rintro _ ⟨t,rfl,hzero⟩
    rw [EReal.coe_le_coe_iff]
    exact le_of_not_gt (fun ht=>hBelow t ht hzero)

end
end R136

end

/-! ## R136.BVJumpSingular -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma volume_null_of_finite_surface {n:ℕ} {S:Set (BVSpace (n+1))}
    (hS:surfaceMeasure n S<⊤):volume S=0:=by
  have hH:μH[(n:ℝ)] S≠⊤:=by
    intro h
    unfold surfaceMeasure at hS
    rw [Measure.smul_apply,smul_eq_mul,h,ENNReal.mul_top (surfaceFactor_pos n).ne'] at hS
    exact lt_irrefl _ hS
  have H:μH[((n+1:ℕ):ℝ)] S=0:=
    (hausdorffMeasure_zero_or_top (by exact_mod_cast Nat.lt_succ_self n) S).resolve_right hH
  rw [←normalized_hausdorff_volume (n+1),Measure.smul_apply,smul_eq_mul,H,mul_zero]

theorem actualJumpSet_volume_null {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume):volume (actualJumpSet u)=0:=by
  obtain ⟨B,f,hf,hCover⟩:=actualJumpSet_small_graph_cover hu (κ:=1/4) (by norm_num) (by norm_num)
  let C:=fun j:JumpGraphIndex=>range (graphChart (B j) 0 (f j))
  have hNull(j:JumpGraphIndex)(m:ℕ):volume (C j∩closedBall 0 m)=0:=
    volume_null_of_finite_surface (graph_surface_bounded_finite (B j) 0 (hf j) inter_subset_left inter_subset_right)
  have hC(j:JumpGraphIndex):volume (C j)=0:=by
    apply measure_mono_null (t:=⋃m:ℕ,C j∩closedBall 0 m) ?_ (measure_iUnion_null (hNull j))
    intro x hx
    obtain ⟨m,hm⟩:=exists_nat_gt (‖x‖)
    refine mem_iUnion.mpr ⟨m,hx,?_⟩
    rw [mem_closedBall,dist_zero_right];exact hm.le 
  exact measure_mono_null hCover (measure_iUnion_null hC)

theorem actualJumpCore_volume_null {n:ℕ} (hn:1≤ n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀y,0≤ u y) (G:PolarGradient univ u):
    volume (actualJumpCore u)=0:=by
  have H:=actualJumpSet_eq_continuity_complement_ae hn hm hu hN G
  have hVolAC:(volume:Measure (BVSpace (n+1)))≪(μH[(n:ℝ)]:Measure (BVSpace (n+1))):=by
    intro S hS
    apply volume_null_of_finite_surface
    rw [(surfaceMeasure_null_iff S).mpr hS]
    exact ENNReal.zero_lt_top
  have hAe:actualJumpSet u =ᵐ[volume] actualJumpCore u:=by
    filter_upwards [hVolAC.ae_le H] with x hx
    exact hx
  rw [←measure_congr hAe]
  exact actualJumpSet_volume_null hu

/-- Once the canonical Cantor variation is zero, the actual singular
part is precisely restriction of the variation to its jump set. -/
theorem actualSingular_mass_of_noCantor {n:ℕ} (hn:1≤ n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀y,0≤ u y) (K:PolarGradient univ u)
    (hCant:letI:IsFiniteMeasure K.mass:=⟨K.finite⟩;actualCantorMass K.mass n=0):
    K.mass.singularPart volume=K.mass.restrict (actualJumpCore u):=by
  letI:IsFiniteMeasure K.mass:=⟨K.finite⟩
  let μ:=K.mass.singularPart volume
  letI:IsFiniteMeasure μ:=⟨((K.mass.singularPart_le volume) univ).trans_lt K.finite⟩
  let A:=HcorePieces μ n
  let J:=actualJumpCore u
  have hJ:MeasurableSet J:=(strongContinuityLocus_local_measurable hu).compl
  have hz(j:ℕ):μ (A j∩Jᶜ)=0:=by
    let S:=A j∩Jᶜ
    have hH:μH[(n:ℝ)] S<⊤:=(measure_mono inter_subset_left).trans_lt ((HcorePieces_spec μ n).1 j).2
    have hSub:S⊆strongContinuityLocus u:=by simpa only [S,J,actualJumpCore,compl_compl] using (inter_subset_right: A j∩strongContinuityLocus u⊆strongContinuityLocus u)
    have H:=actualBV_continuity_finite_hausdorff_null hu K hH hSub
    exact le_antisymm (((K.mass.singularPart_le volume) S).trans_eq H) (zero_le)
  have hCore:μ (Hcore μ n∩Jᶜ)=0:=by
    rw [Hcore,iUnion_inter]
    exact measure_iUnion_null hz
  change μ.restrict (Hcore μ n)ᶜ=0 at hCant
  have hComp:μ (Hcore μ n)ᶜ=0:=Measure.restrict_eq_zero.mp hCant
  have hJz:μ Jᶜ=0:=by
    apply measure_mono_null (t:=(Hcore μ n∩Jᶜ)∪(Hcore μ n)ᶜ) ?_ (measure_union_null hCore hComp)
    intro x hx
    by_cases hh:x∈Hcore μ n
    · exact Or.inl ⟨hh,hx⟩
    · exact Or.inr hh
  have hRestr:μ.restrict J=μ:=Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff];exact hJz)
  have hAC:actualACMass K.mass J=0:=actualACMass_ac K.mass (actualJumpCore_volume_null hn hm hu hN K)
  have he:=K.mass.rnDeriv_add_singularPart volume
  change actualACMass K.mass+μ=K.mass at he
  have Hd:=congrArg (fun ρ:Measure (BVSpace (n+1))=>ρ.restrict J) he
  change (actualACMass K.mass+μ).restrict J=K.mass.restrict J at Hd
  rw [Measure.restrict_add,Measure.restrict_eq_zero.mpr hAC,zero_add,hRestr] at Hd
  exact Hd

end
end R136

end

/-! ## R136.ActualMaxJumpAE -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- The actual upper approximate value and the two actual jump traces
identify the maximal jump completely at codimension-one almost every point. -/
theorem actualMax_jump_ae {n:ℕ} (hn:1≤ n) {α:ℝ} (hα:0<α)
    {g:BVSpace (n+1)→ℝ}(hm:Measurable g)(hg:Integrable g volume)(hN:∀ y,0≤ g y)
    (G:PolarGradient univ g)(hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    let U:=actualMaxReal α g
    ∀ᵐ x ∂surfaceMeasure n,
      ((actualJumpCore U).indicator (BVJumpHeight K.mass) x=
        (actualJumpCore g).indicator (fun y=>ENNReal.ofReal (max ((actualApproxUpperRep g y).toReal-U y) 0)) x) ∧
      (x∈actualJumpCore U→K.polar x=G.polar x):=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  letI:IsFiniteMeasure K.mass:=⟨K.finite⟩
  let U:=actualMaxReal α g
  have hUm:Measurable U:=actualMaxReal_measurable hα.le g
  have hUN:∀y,0≤ U y:=fun _=>ENNReal.toReal_nonneg
  have hS:=surfaceMeasure_ac_hausdorff n
  filter_upwards [hS.ae_le (actualBV_nonnegative_step_ae hn hm hg hN G),
    hS.ae_le (actualBV_nonnegative_local_step_ae hn hUm hUloc hUN K),
    hS.ae_le (actualJumpSet_eq_continuity_complement_ae hn hm hg.locallyIntegrable hN G),
    hS.ae_le (actualJumpSet_eq_continuity_complement_ae hn hUm hUloc hUN K),
    hS.ae_le (actualBV_jump_polar_density_hausdorff_ae hn hm hg.locallyIntegrable G),
    hS.ae_le (actualBV_jump_polar_density_hausdorff_ae hn hUm hUloc K)] with x hx hxU hJ hJU hD hDU
  obtain ⟨a,b,e,he,hab,hE⟩:=hx
  obtain ⟨c,D,f,hf,hcd,hF⟩:=hxU
  let p:=U x
  let q:=max p b
  have hpq:p≤ q:=le_max_left _ _
  have hStep:Tendsto (fun r:ℝ=>posBallAvg (stepError U p q x e) x r) (𝓝[>] 0) (𝓝 0):=
    upgrade_step_density_to_strong hUm hUloc x f e c D p q hF
      (fun δ hδ=>actualMax_step_trace_density hα hm hg hN x e he hab hE hδ)
  have hJg:(x∈actualJumpCore g)↔a< b:=by
    constructor
    · intro hx
      by_contra! h
      have hEq:a=b:=le_antisymm hab h
      rw [←hEq] at hE
      have heq:stepError g a a x e=(fun y=>ENNReal.ofReal |g y-a|):=by funext y;simp [stepError]
      rw [heq] at hE
      exact hx ⟨a,hE⟩
    · intro h
      exact hJ.mp ⟨a,b,e,he,h,hE⟩
  have hJu:(x∈actualJumpCore U)↔p< q:=by
    constructor
    · intro hx
      by_contra! h
      have hEq:p=q:=le_antisymm hpq h
      rw [←hEq] at hStep
      have heq:stepError U p p x e=(fun y=>ENNReal.ofReal |U y-p|):=by funext y;simp [stepError]
      rw [heq] at hStep
      exact hx ⟨p,hStep⟩
    · intro h
      exact hJU.mp ⟨p,q,e,he,h,hStep⟩
  have hUp:=actualApproxUpper_eq_step_upper hm x e he hab hE
  have hA:=step_trace_nonneg hm hN x e he hab hE
  have hb:0≤ b:=hA.trans hab
  have hFin:posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤:=
    step_model_finite_value hα.le hA hab hm hg hN x e hE
  have hpa:a≤ p:=by
    have H:ENNReal.ofReal a≤ posMax α (fun y=>ENNReal.ofReal (g y)) x:=
      (le_add_of_nonneg_right (zero_le)).trans (step_model_contact_lower hα.le hA hab hm hN x e he hE)
    have HH:ENNReal.ofReal a≤ ENNReal.ofReal p:=by
      change ENNReal.ofReal a≤ ENNReal.ofReal ((posMax α (fun y=>ENNReal.ofReal (g y)) x).toReal)
      rw [ENNReal.ofReal_toReal hFin]
      exact H
    exact (ENNReal.ofReal_le_ofReal_iff (hUN x)).mp HH
  by_cases h:b≤ p
  · have hQ:q=p:=max_eq_left h
    have hNot:x∉actualJumpCore U:=fun hx=>lt_irrefl p (by simpa only [hQ] using hJu.mp hx)
    refine ⟨?_,fun hx=>(hNot hx).elim⟩
    rw [Set.indicator_of_notMem hNot]
    by_cases hX:x∈actualJumpCore g
    · rw [Set.indicator_of_mem hX,hUp,EReal.toReal_coe,max_eq_right (sub_nonpos.mpr h),ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem hX]
  · have hbp:p< b:=lt_of_not_ge h
    have hQ:q=b:=max_eq_right hbp.le
    have hX:x∈actualJumpCore g:=hJg.mpr (hpa.trans_lt hbp)
    have hpq':p< q:=by rwa [hQ]
    have hY:x∈actualJumpCore U:=hJu.mpr hpq'
    have H:=hD a b e he (hJg.mp hX) hE
    have HH:=hDU p q e he hpq' hStep
    have hHeight:=BVJumpHeight_eq_of_density K.mass x (sub_nonneg.mpr hpq) HH.2
    refine ⟨?_,fun _=>HH.1.trans H.1.symm⟩
    rw [Set.indicator_of_mem hY,Set.indicator_of_mem hX,hHeight,hUp,EReal.toReal_coe,max_eq_left (sub_nonneg.mpr hbp.le),hQ]
end
end R136

end

/-! ## R136.ActualMaxJumpFormula -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- Exact positive weight on the genuine approximate jump set, using
the actual approximate upper limit rather than an abstract trace. -/
def maximalJumpWeight {n:ℕ} (α:ℝ) (g:BVSpace (n+1)→ℝ):BVSpace (n+1)→ℝ≥0∞:=
  fun x=>ENNReal.ofReal (max ((actualApproxUpperRep g x).toReal-actualMaxReal α g x) 0)

/-- Theorem 1.2's vector measure formula whenever the actual output
has its finite BV certificate: the separate endpoint paper supplies
the latter. The normalized H^(d-1) jump weight and the polar orientation
are both actual, and yield every component on every measurable set. -/
theorem actual_maximal_jump_formula_measurable {n:ℕ} (hn:1≤ n) {α:ℝ} (hα:0<α)
    {g:BVSpace (n+1)→ℝ}(hm:Measurable g)(hg:Integrable g volume)(hN:∀ y,0≤ g y)
    (G:PolarGradient univ g)(hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    let U:=actualMaxReal α g
    let ν:=((surfaceMeasure n).restrict (actualJumpSet g)).withDensity (maximalJumpWeight α g)
    K.mass.singularPart volume=ν ∧
      (∀ v:BVSpace (n+1),∀ S:Set (BVSpace (n+1)),
      (∫ x in S,@inner ℝ _ _ (K.polar x) v ∂(K.mass.singularPart volume))=
        ∫ x in S,@inner ℝ _ _ (G.polar x) v ∂ν):=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  letI:IsFiniteMeasure K.mass:=⟨K.finite⟩
  let U:=actualMaxReal α g
  let σ:=K.mass.singularPart volume
  let surf:=surfaceMeasure n
  let ν:=(surf.restrict (actualJumpSet g)).withDensity (maximalJumpWeight α g)
  have hUm:Measurable U:=actualMaxReal_measurable hα.le g
  have hUN:∀y,0≤ U y:=fun _=>ENNReal.toReal_nonneg
  have hJU:MeasurableSet (actualJumpCore U):=(strongContinuityLocus_local_measurable hUloc).compl
  have hJG:MeasurableSet (actualJumpCore g):=(strongContinuityLocus_local_measurable hg.locallyIntegrable).compl
  have hCant:=actual_maximal_no_Cantor hα hg hN G hUloc K
  have hCore:=actualSingular_mass_of_noCantor hn hUm hUloc hUN K hCant
  have hJump:=actual_jump_measure_exact hn hUm hUloc hUN K
  have hAE:=actualMax_jump_ae hn hα hm hg hN G hUloc K
  have hCoreEq:σ=(surf.restrict (actualJumpCore U)).withDensity (BVJumpHeight K.mass):=hCore.trans hJump
  have hAeJ:(actualJumpSet g) =ᵐ[surf] (actualJumpCore g):=
    (surfaceMeasure_ac_hausdorff n).ae_le (actualJumpSet_eq_continuity_complement_ae hn hm hg.locallyIntegrable hN G)
  have hνJ:ν=(surf.restrict (actualJumpCore g)).withDensity (maximalJumpWeight α g):=by
    unfold ν
    rw [Measure.restrict_congr_set hAeJ]
  have hMeasures:σ=ν:=by
    rw [hCoreEq,hνJ,←withDensity_indicator hJU,←withDensity_indicator hJG]
    apply withDensity_congr_ae
    filter_upwards [hAE] with x hx
    exact hx.1
  refine ⟨hMeasures,?_⟩
  have hσSurf:σ≪surf:=by
    rw [hCoreEq]
    exact (withDensity_absolutelyContinuous _ _).trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hσJ:∀ᵐ x ∂σ,x∈actualJumpCore U:=by
    change ∀ᵐ x ∂(K.mass.singularPart volume),x∈actualJumpCore U
    rw [hCore]
    exact ae_restrict_mem hJU
  have hEq:∀ᵐ x ∂σ,K.polar x=G.polar x:=by
    filter_upwards [hσSurf.ae_le hAE,hσJ] with x hx hy
    exact hx.2 hy
  intro v S
  change (∫ x in S,@inner ℝ _ _ (K.polar x) v ∂σ)=∫ x in S,@inner ℝ _ _ (G.polar x) v ∂ν
  rw [←hMeasures]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hEq] with x hx
  rw [hx]

lemma actualApproxUpperRep_ae_eq {d:ℕ} {u w:BVSpace d→ℝ}
    (h:u=ᵐ[(volume:Measure (BVSpace d))]w):actualApproxUpperRep u=actualApproxUpperRep w:=by
  funext x
  unfold actualApproxUpperRep
  congr 1
  ext z
  constructor
  · rintro ⟨t,rfl,ht⟩
    exact ⟨t,rfl,strongApproxValue_ae_congr (h.fun_comp (fun y:ℝ=>if t< y then 1 else 0)) ht⟩
  · rintro ⟨t,rfl,ht⟩
    exact ⟨t,rfl,strongApproxValue_ae_congr (h.symm.fun_comp (fun y:ℝ=>if t< y then 1 else 0)) ht⟩

lemma actualJumpSet_ae_eq {n:ℕ} {u w:BVSpace (n+1)→ℝ}
    (h:u=ᵐ[(volume:Measure (BVSpace (n+1)))]w):actualJumpSet u=actualJumpSet w:=by
  have he(a b:ℝ)(x e:BVSpace (n+1))(r:ℝ):
      posBallAvg (stepError u a b x e) x r=posBallAvg (stepError w a b x e) x r:=by
    unfold posBallAvg
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae h] with y hy
    simp [stepError,hy]
  ext x
  constructor <;> rintro ⟨a,b,e,he',hab,hE⟩ <;> refine ⟨a,b,e,he',hab,?_⟩
  · exact hE.congr (he a b x e)
  · exact hE.congr (fun r=>(he a b x e r).symm)

/-- Full nonnegative integrable input scope, with arbitrary a.e.
representatives. Only the genuinely separate global output BV
existence is a hypothesis here. -/
theorem actual_maximal_jump_formula {n:ℕ} (hn:1≤ n) {α:ℝ} (hα:0<α)
    {g:BVSpace (n+1)→ℝ}(hg:Integrable g volume)(hN:∀ y,0≤ g y)
    (G:PolarGradient univ g)(hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    let ν:=((surfaceMeasure n).restrict (actualJumpSet g)).withDensity (maximalJumpWeight α g)
    K.mass.singularPart volume=ν ∧
      (∀ v:BVSpace (n+1),∀ S:Set (BVSpace (n+1)),
      (∫ x in S,@inner ℝ _ _ (K.polar x) v ∂(K.mass.singularPart volume))=
        ∫ x in S,@inner ℝ _ _ (G.polar x) v ∂ν):=by
  let g':=fun y=>|hg.1.mk g y|
  have hm':Measurable g':=hg.1.stronglyMeasurable_mk.measurable.abs
  have he:g=ᵐ[(volume:Measure (BVSpace (n+1)))]g':=by
    filter_upwards [hg.1.ae_eq_mk] with y hy
    unfold g'
    rw [←hy,abs_of_nonneg (hN y)]
  have hi':Integrable g' volume:=hg.congr he
  have hM:=posMax_ae_congr_all (he.fun_comp ENNReal.ofReal) α
  have hU:actualMaxReal α g=actualMaxReal α g':=by
    funext x
    exact congrArg ENNReal.toReal (congrFun hM x)
  have hJ:=actualJumpSet_ae_eq he
  have hApprox:=actualApproxUpperRep_ae_eq he
  have hw:maximalJumpWeight α g=maximalJumpWeight α g':=by unfold maximalJumpWeight;rw [hApprox,hU]
  have H:=actual_maximal_jump_formula_measurable hn hα hm' hi' (fun _=>abs_nonneg _)
    (polarGradient_ae_congr G he) (hU ▸ hUloc)
    (polarGradient_ae_congr K (Eventually.of_forall fun x=>congrFun hU x))
  dsimp [polarGradient_ae_congr] at H
  rw [hJ,hw]
  exact H

end
end R136

end

