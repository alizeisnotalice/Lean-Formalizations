module
public import R529.HigherPlaneFubini

@[expose] public section
namespace R529
open MeasureTheory MeasureTheory.Measure Set Filter Finset
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {n:ℕ}

def higherUniformBound (n:ℕ):ℝ≥0∞:=
  1+∑j:Fin (n+1),rawFiberConstant n j.val*(2:ℝ≥0∞)^n

lemma higherUniformBound_finite (n:ℕ):higherUniformBound n<∞:=by
  unfold higherUniformBound
  apply ENNReal.add_lt_top.mpr
  refine ⟨ENNReal.one_lt_top,ENNReal.sum_lt_top.mpr fun j _=>?_⟩
  exact ENNReal.mul_lt_top (rawFiberConstant_finite n j.val) (ENNReal.pow_lt_top (by norm_num))

lemma higherUniformBound_pos (n:ℕ):0<higherUniformBound n:=by unfold higherUniformBound; positivity

lemma higherUniformBound_dominates (k:ℕ)(hk:k≤n):
    rawFiberConstant n k*(2:ℝ≥0∞)^(n-k)≤higherUniformBound n:=by
  let j:Fin (n+1):=⟨k,by omega⟩
  have H:rawFiberConstant n k*(2:ℝ≥0∞)^n≤∑j:Fin (n+1),rawFiberConstant n j.val*(2:ℝ≥0∞)^n:=
    Finset.single_le_sum (f:=fun j:Fin (n+1)=>rawFiberConstant n j.val*(2:ℝ≥0∞)^n)
      (fun _ _=>bot_le) (Finset.mem_univ j)
  apply (mul_le_mul' le_rfl (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n k))).trans
  exact H.trans (le_add_of_nonneg_left (by norm_num))

lemma higherUniformBound_raw (k:ℕ)(hk:k≤n):rawFiberConstant n k≤higherUniformBound n:=by
  calc
    _≤rawFiberConstant n k*(2:ℝ≥0∞)^(n-k):=by nth_rw 1 [←mul_one (rawFiberConstant n k)];gcongr;exact one_le_pow₀ (by norm_num)
    _≤_:=higherUniformBound_dominates k hk

def higherNormalization (n:ℕ):ℝ≥0∞:=2*higherUniformBound n

lemma higherNormalization_pos (n:ℕ):0<higherNormalization n:=by unfold higherNormalization;positivity [higherUniformBound_pos n]
lemma higherNormalization_finite (n:ℕ):higherNormalization n<∞:=ENNReal.mul_lt_top (by norm_num) (higherUniformBound_finite n)

def higherGlued (G:ℕ→∀k:ℕ,Coord n×Plane n k→ℝ≥0∞)(k:ℕ)(p:Coord n×Plane n k):ℝ≥0∞:=
  (if 0<k ∧ k≤n then (Prod.fst ⁻¹' higherGoodSet G).indicator
    (fun p=>(higherNormalization n)⁻¹*higherSum G k p) p else 0)

lemma higherGlued_measurable (G:ℕ→∀k:ℕ,Coord n×Plane n k→ℝ≥0∞)(hG:∀i k,Measurable (G i k))(k:ℕ):
    Measurable (higherGlued G k):=by
  unfold higherGlued
  split_ifs
  · exact (measurable_const.mul (higherSum_measurable G hG k)).indicator
      (measurable_fst (higherGoodSet_measurable G hG))
  · exact measurable_const

lemma higherGlued_le (G:ℕ→∀k:ℕ,Coord n×Plane n k→ℝ≥0∞)(k:ℕ)(p:Coord n×Plane n k):
    higherGlued G k p≤(higherNormalization n)⁻¹*higherSum G k p:=by
  unfold higherGlued
  split_ifs
  · exact indicator_le_self' (fun _ _=>bot_le) _
  · exact bot_le

lemma higherGlued_eq (G:ℕ→∀k:ℕ,Coord n×Plane n k→ℝ≥0∞)(k:ℕ)(hk:0<k)(hkn:k≤n)
    (x:Coord n)(hx:x∈higherGoodSet G)(E:Plane n k):
    higherSum G k (x,E)=higherNormalization n*higherGlued G k (x,E):=by
  unfold higherGlued
  rw [if_pos ⟨hk,hkn⟩,indicator_of_mem (show (x,E)∈Prod.fst ⁻¹' higherGoodSet G from hx),
    ←mul_assoc,ENNReal.mul_inv_cancel (higherNormalization_pos n).ne' (higherNormalization_finite n).ne,one_mul]

lemma higherGlued_finite (G:ℕ→∀k:ℕ,Coord n×Plane n k→ℝ≥0∞)
    (hdom:∀i k x (E:Plane n k),G i k (x,E)≤∑σ:Fin k↪Fin n,G i k (x,coordinatePlane σ))
    (k:ℕ)(p:Coord n×Plane n k):higherGlued G k p<∞:=by
  unfold higherGlued
  split_ifs with h
  · by_cases hp:p.1∈higherGoodSet G
    · rw [indicator_of_mem (show p∈Prod.fst ⁻¹' higherGoodSet G from hp)]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (higherNormalization_pos n))
        ((higherCoordTotal_dom G hdom k p.1 p.2).trans_lt (hp k h.1 h.2))
    · rw [indicator_of_notMem (show p∉Prod.fst ⁻¹' higherGoodSet G from hp)]
      exact ENNReal.zero_lt_top
  · exact ENNReal.zero_lt_top

lemma higherGlued_integral {X:Type*}[MeasurableSpace X](μ:Measure X)
    (G:ℕ→∀k:ℕ,Coord n×Plane n k→ℝ≥0∞)(hG:∀i k,Measurable (G i k))
    (k:ℕ)(hk:0<k)(f:X→Coord n×Plane n k)(hf:Measurable f)
    (M:ℝ≥0∞)(hM:∀i,∫⁻x,G i k (f x) ∂μ≤higherUniformBound n*M):
    (∫⁻x,higherGlued G k (f x) ∂μ)≤M:=by
  calc
    _≤∫⁻x,(higherNormalization n)⁻¹*higherSum G k (f x) ∂μ:=lintegral_mono fun x=>higherGlued_le G k (f x)
    _=(higherNormalization n)⁻¹*(∫⁻x,higherSum G k (f x) ∂μ):=
      lintegral_const_mul _ ((higherSum_measurable G hG k).comp hf)
    _≤(higherNormalization n)⁻¹*(2*(higherUniformBound n*M)):=
      mul_le_mul' le_rfl (higherSum_integral μ G hG k hk f hf _ hM)
    _=M:=by
      change (higherNormalization n)⁻¹*(2*(higherUniformBound n*M))=M
      rw [←mul_assoc 2 (higherUniformBound n) M]
      change (higherNormalization n)⁻¹*(higherNormalization n*M)=M
      rw [←mul_assoc,ENNReal.inv_mul_cancel (higherNormalization_pos n).ne' (higherNormalization_finite n).ne,one_mul]

def higherFinalConstant (n:ℕ)(q:ℝ):ℝ≥0∞:=higherStepConstant n q*(higherNormalization n)^q

lemma higherFinalConstant_finite (n:ℕ){q:ℝ}(hq:1<q):higherFinalConstant n q<∞:=
  ENNReal.mul_lt_top (higherStepConstant_finite n hq)
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) (higherNormalization_finite n).ne)

/-- All degrees in the original higher factorization, together with the
common exceptional set and actual first inverse BL constant. -/
theorem actual_higher_factorization_nonneg (hn:0<n)(r:Residual n)(hr:∫x,r.value x=1):
    ∃G:∀k:ℕ,Coord n×Plane n k→ℝ≥0∞,
      (∀k,Measurable (G k)) ∧ (∀k p,G k p<∞) ∧
      (∀k,0<k→∀(E:Plane n k)(y:Space n),(∫⁻x in affinePlaneSet E y,G k (x.ofLp,E) ∂μHE[k])≤1) ∧
      (∀k m,0<k→∀(hm:m+k=n)(Q:Fin m→Poly n),
        (∫⁻x in polynomialRegular Q,G k (x.ofLp,tangentPlane (polynomialFiberMap Q) hm x) ∂μHE[k])≤
          ((∏i:Fin m,((Q i).totalDegree+1):ℕ):ℝ≥0∞)) ∧
      (∀ᵐx ∂(volume:Measure (Coord n)),∀m:ℕ,∀k:Fin m→ℕ,∀E:∀i:Fin m,Plane n (k i),∀p:Fin m→ℝ,
        (∀i,0<k i)→(∀i,0<p i)→1<∑i,p i→∑i,p i*((n:ℝ)-(k i:ℝ))=n→
        ENNReal.ofReal (r.value x)^((∑i,p i)-1)*(blConstant E p)⁻¹≤
          higherFinalConstant n (∑i,p i)*∏i,G (k i) (x,E i)^(p i)):=by
  let P:=densitySteps hn r
  choose A hA hM using fun i:ℕ=>(P i).actual_step_matrix
  let L:=fun i:ℕ=>fun k:ℕ=>(P i).higherRawFactor (A i) k
  have hL(i k:ℕ):Measurable (L i k):=(P i).higherRawFactor_measurable (A i) (hA i) k
  have hdom(i k:ℕ)(x:Coord n)(E:Plane n k):L i k (x,E)≤∑σ:Fin k↪Fin n,L i k (x,coordinatePlane σ):=
    (P i).higherRawFactor_coordinate_dom (A i) (hA i) k (x,E)
  have hplane(i k:ℕ)(hk:0<k)(hkn:k≤n)(E:Plane n k)(y:Space n):
    (∫⁻x in affinePlaneSet E y,L i k (x.ofLp,E) ∂μHE[k])≤higherUniformBound n:=
    (actual_step_affine_area (P i) (A i) (hA i) E y).trans (higherUniformBound_dominates k hkn)
  let G:=higherGlued L
  refine ⟨G,higherGlued_measurable L hL,higherGlued_finite L hdom,?_,?_,?_⟩
  · intro k hk E y
    have hm:Measurable (fun x:Space n=>(x.ofLp,E)):=(PiLp.continuous_ofLp 2 (fun _:Fin n=>ℝ)).measurable.prodMk measurable_const
    exact higherGlued_integral ((μHE[k]:Measure (Space n)).restrict (affinePlaneSet E y))
      L hL k hk _ hm 1 (fun i=>by simpa using hplane i k hk (plane_dim_le E) E y)
  · intro k m hk hm Q
    have hkn:k≤n:=by omega
    let f:=fun x:Space n=>(x.ofLp,tangentPlane (polynomialFiberMap Q) hm x)
    have hf:Measurable f:=(PiLp.continuous_ofLp 2 (fun _:Fin n=>ℝ)).measurable.prodMk
      (tangentPlane_measurable (polynomialFiberMap Q) ((polynomialFiberMap_smooth Q).of_le (by simp)) hm)
    exact higherGlued_integral ((μHE[k]:Measure (Space n)).restrict (polynomialRegular Q)) L hL k hk f hf
      ((∏i:Fin m,((Q i).totalDegree+1):ℕ):ℝ≥0∞)
      (fun i=>(actual_step_algebraic_area hm Q (P i) (A i) (hA i)).trans
        (mul_le_mul' (higherUniformBound_raw k hkn) le_rfl))
  · filter_upwards [actual_density_cover hn r hr,higherGoodSet_full L hL (higherUniformBound n)
        (higherUniformBound_finite n) hplane] with x hx hgood
    intro m k E p hk hp hq hscale
    let q:=∑i,p i
    have hkn(i:Fin m):k i≤n:=plane_dim_le (E i)
    have hBal:=sum_dimension_balance k p hkn hscale
    have H:=higher_countable_numeric hn k hk hkn p (fun i=>(hp i).le) (sub_pos.mpr hq)
      hBal (ENNReal.ofReal (r.value x)) (blConstant E p)⁻¹ (higherStepConstant n q)
      (fun i=>ENNReal.ofReal ((P i).value x)) (fun i j=>L i (k j) (x,E j)) hx
      (fun i=>actual_step_BL_pointwise hn (P i) (A i) (hA i) (hM i) x k E p hp hq hscale)
    have he(i:Fin m):∑'j,geometricWeight j^(k i)*L j (k i) (x,E i)=
        higherNormalization n*G (k i) (x,E i):=higherGlued_eq L (k i) (hk i) (hkn i) x hgood (E i)
    simp_rw [he,ENNReal.mul_rpow_of_nonneg _ _ (hp _).le] at H
    rw [Finset.prod_mul_distrib,ennreal_prod_rpow_sum _ _ (fun i=>(hp i).le),←mul_assoc] at H
    exact H

end
end R529
