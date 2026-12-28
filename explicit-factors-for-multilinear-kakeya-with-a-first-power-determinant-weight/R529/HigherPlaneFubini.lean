module
public import R529.AffinePlaneArea
public import R529.HigherHolder

@[expose] public section
namespace R529
open MeasureTheory MeasureTheory.Measure Set Filter Finset
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {n k:ℕ}

lemma finite_ae_from_affine_integrals (E:Plane n k)(f:Coord n→ℝ≥0∞)(hf:Measurable f)
    (hA:∀y:Space n,(∫⁻x in affinePlaneSet E y,f x.ofLp ∂μHE[k])<∞):
    ∀ᵐx ∂(volume:Measure (Coord n)),f x<∞:=by
  let e:=E.val.measurableEquivProd (0:Space n)
  have hmp:MeasurePreserving e (volume:Measure (Space n))
      ((volume:Measure E.val).prod (volume:Measure E.valᗮ)):=by
    change MeasurePreserving e volume volume
    have H:=E.val.measurePreserving_measurableEquivProd (0:Space n)
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at H
    exact H
  have hF:∀v:E.valᗮ,∀ᵐu ∂(volume:Measure E.val),f (e.symm (u,v)).ofLp<∞:=by
    intro v
    have H:=hA v.val
    have hMe:Measurable (fun x:Space n=>f x.ofLp):=
      hf.comp (PiLp.continuous_ofLp 2 (fun _:Fin n=>ℝ)).measurable
    rw [affinePlane_lintegral E v.val _ hMe] at H
    have he(u:E.val):e.symm (u,v)=affinePlaneParam E v.val u:=by
      rw [Submodule.measurableEquivProd_symm_apply,affinePlaneParam]
      simp [add_comm]
    have hM:Measurable (fun u:E.val=>f (affinePlaneParam E v.val u).ofLp):=
      hMe.comp (affinePlaneParam_isometry E v.val).continuous.measurable
    simpa only [he] using ae_lt_top hM H.ne
  let g: E.val×E.valᗮ→ℝ≥0∞:=fun p=>f (e.symm p).ofLp
  have hg:Measurable g:=hf.comp ((PiLp.continuous_ofLp 2 (fun _:Fin n=>ℝ)).measurable.comp e.symm.measurable)
  have hS:MeasurableSet {p:E.val×E.valᗮ|g p<∞}:=measurableSet_lt hg measurable_const
  have h1:∀ᵐv ∂(volume:Measure E.valᗮ),∀ᵐu ∂(volume:Measure E.val),g (u,v)<∞:=
    Eventually.of_forall hF
  have h2:∀ᵐz ∂((volume:Measure E.val).prod (volume:Measure E.valᗮ)),g z<∞:=
    (ae_prod_iff_ae_ae hS).mpr ((ae_ae_comm hS).mpr h1)
  have h3:∀ᵐ x ∂(volume:Measure (Space n)),f x.ofLp<∞:=by
    have H:=hmp.quasiMeasurePreserving.ae h2
    simpa [g] using H
  exact (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving.ae h3

def higherSum (G:ℕ→∀k:ℕ,Coord n×Plane n k→ℝ≥0∞)(k:ℕ)(p:Coord n×Plane n k):ℝ≥0∞:=
  ∑'i,geometricWeight i^k*G i k p

lemma higherSum_measurable (G:ℕ→∀k:ℕ,Coord n×Plane n k→ℝ≥0∞)(hG:∀i k,Measurable (G i k))(k:ℕ):
    Measurable (higherSum G k):=Measurable.tsum fun i=>measurable_const.mul (hG i k)

lemma higherSum_integral {X:Type*}[MeasurableSpace X](μ:Measure X)
    (G:ℕ→∀k:ℕ,Coord n×Plane n k→ℝ≥0∞)(hG:∀i k,Measurable (G i k))
    (k:ℕ)(hk:0<k)(f:X→Coord n×Plane n k)(hf:Measurable f)
    (C:ℝ≥0∞)(hC:∀i,∫⁻x,G i k (f x) ∂μ≤C):
    (∫⁻x,higherSum G k (f x) ∂μ)≤2*C:=by
  unfold higherSum
  have hM(i:ℕ):Measurable (fun x:X=>geometricWeight i^k*G i k (f x)):=
    measurable_const.mul ((hG i k).comp hf)
  rw [lintegral_tsum (fun i=>(hM i).aemeasurable)]
  calc
    _=∑'i,geometricWeight i^k*(∫⁻x,G i k (f x) ∂μ):=by
      apply tsum_congr
      intro i
      exact lintegral_const_mul _ ((hG i k).comp hf)
    _≤∑'i,geometricWeight i^k*C:=ENNReal.tsum_le_tsum fun i=>mul_le_mul' le_rfl (hC i)
    _≤2*C:=by rw [ENNReal.tsum_mul_right];exact mul_le_mul' (geometricWeight_power_sum k hk) le_rfl

def higherCoordTotal (G:ℕ→∀k:ℕ,Coord n×Plane n k→ℝ≥0∞)(k:ℕ)(x:Coord n):ℝ≥0∞:=
  ∑σ:Fin k↪Fin n,higherSum G k (x,coordinatePlane σ)

lemma higherCoordTotal_measurable (G:ℕ→∀k:ℕ,Coord n×Plane n k→ℝ≥0∞)
    (hG:∀i k,Measurable (G i k))(k:ℕ):Measurable (higherCoordTotal G k):=
  Finset.measurable_fun_sum _ fun σ _=>(higherSum_measurable G hG k).comp (measurable_id.prodMk measurable_const)

lemma higherCoordTotal_dom (G:ℕ→∀k:ℕ,Coord n×Plane n k→ℝ≥0∞)
    (hdom:∀i k x (E:Plane n k),G i k (x,E)≤∑σ:Fin k↪Fin n,G i k (x,coordinatePlane σ))
    (k:ℕ)(x:Coord n)(E:Plane n k):
    higherSum G k (x,E)≤higherCoordTotal G k x:=by
  unfold higherSum higherCoordTotal
  calc
    _≤∑'i,geometricWeight i^k*∑σ:Fin k↪Fin n,G i k (x,coordinatePlane σ):=
      ENNReal.tsum_le_tsum fun i=>mul_le_mul' le_rfl (hdom i k x E)
    _=_:=by simp_rw [Finset.mul_sum];exact Summable.tsum_finsetSum (fun _ _=>ENNReal.summable)

def higherGoodSet (G:ℕ→∀k:ℕ,Coord n×Plane n k→ℝ≥0∞):Set (Coord n):=
  {x|∀k:ℕ,0<k→k≤n→higherCoordTotal G k x<∞}

lemma higherGoodSet_measurable (G:ℕ→∀k:ℕ,Coord n×Plane n k→ℝ≥0∞)
    (hG:∀i k,Measurable (G i k)):MeasurableSet (higherGoodSet G):=by
  have he:higherGoodSet G=⋂k:ℕ,{x|0<k→k≤n→higherCoordTotal G k x<∞}:=by
    ext x;simp [higherGoodSet]
  rw [he]
  apply MeasurableSet.iInter
  intro k
  by_cases hk:0<k
  · by_cases hkn:k≤n
    · simpa [hk,hkn] using measurableSet_lt (higherCoordTotal_measurable G hG k) measurable_const
    · simp [hkn]
  · simp [hk]

lemma higherGoodSet_full (G:ℕ→∀k:ℕ,Coord n×Plane n k→ℝ≥0∞)
    (hG:∀i k,Measurable (G i k))(C:ℝ≥0∞)(hC:C<∞)
    (hA:∀i k,0<k→k≤n→∀(E:Plane n k)(y:Space n),
      (∫⁻x in affinePlaneSet E y,G i k (x.ofLp,E) ∂μHE[k])≤C):
    ∀ᵐx ∂(volume:Measure (Coord n)),x∈higherGoodSet G:=by
  apply ae_all_iff.mpr
  intro k
  by_cases hk:0<k
  · by_cases hkn:k≤n
    · have H(σ:Fin k↪Fin n):∀ᵐx ∂(volume:Measure (Coord n)),
        higherSum G k (x,coordinatePlane σ)<∞:=by
        let E:=coordinatePlane σ
        let f:=fun x:Coord n=>higherSum G k (x,E)
        have hf:Measurable f:=(higherSum_measurable G hG k).comp (measurable_id.prodMk measurable_const)
        apply finite_ae_from_affine_integrals E f hf
        intro y
        have hm:Measurable (fun x:Space n=>(x.ofLp,E)):=
          (PiLp.continuous_ofLp 2 (fun _:Fin n=>ℝ)).measurable.prodMk measurable_const
        exact (higherSum_integral ((μHE[k]:Measure (Space n)).restrict (affinePlaneSet E y))
          G hG k hk _ hm C (fun i=>hA i k hk hkn E y)).trans_lt (ENNReal.mul_lt_top (by norm_num) hC)
      filter_upwards [ae_all_iff.mpr H] with x hx
      intro _ _
      exact ENNReal.sum_lt_top.mpr fun σ _=>hx σ
    · exact Eventually.of_forall fun _ _ h=>False.elim (hkn h)
  · exact Eventually.of_forall fun _ h _=>False.elim (hk h)

end
end R529
