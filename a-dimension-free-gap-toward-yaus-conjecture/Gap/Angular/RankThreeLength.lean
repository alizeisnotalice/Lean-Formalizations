module

public import Gap.Geometry.RankThreeHorizontal
public import Gap.Recovery.PositiveTraceTensor

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

open YauGap.Recovery

variable {n : ℕ}

theorem rankThree_inner_eq_basis (V W : RankThree n)
    (e : OrthonormalBasis (Fin (n+2)) ℝ (Amb n)) :
    ⟪V,W⟫_ℝ = ∑ i, ∑ j, ∑ k, rankThreePair V (e i) (e j) (e k)*rankThreePair W (e i) (e j) (e k) := by
  have h := rankThreeSq_eq_basis (V+W) e e e
  rw [norm_add_sq_real] at h
  simp only [rankThreePair_add,add_sq,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] at h
  linarith only [h,rankThreeSq_eq_basis V e e e,rankThreeSq_eq_basis W e e e]

theorem rankThree_covDMetric (hn : 0 < n) {V : Amb n → RankThree n}
    (hV : TangentRankThree V) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (v : Amb n) :
    ⟪V x,fderiv ℝ V x (proj x v)⟫_ℝ = ⟪V x,covDRankThree V x v⟫_ℝ := by
  obtain ⟨b,e,hz,he⟩ := exists_round_adapted_basis hn hx
  obtain ⟨h₁,h₂,h₃⟩ := hV x hx
  let D := fderiv ℝ V x (proj x v)
  change ⟪V x,D⟫_ℝ = ⟪V x,rankThreePullback (proj x) D⟫_ℝ
  rw [rankThree_inner_eq_basis (V x) D e,rankThree_inner_eq_basis _ _ e]
  have hp (i : Fin (n+1)) : proj x (e i.succ) = e i.succ := by
    rw [he]
    exact proj_eq_self_of_tangent ((real_inner_comm _ _).trans
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property))
  have hFirst (a b : Amb n) : rankThreePair (V x) (e 0) a b = 0 := by
    rw [hz]
    change rankThreeForm (V x) ((Real.sqrt ↑n)⁻¹ • x) a b = _
    simp only [map_smul,LinearMap.smul_apply,show rankThreeForm (V x) x a b=0 from h₁ _ _,smul_zero]
  have hSecond (a b : Amb n) : rankThreePair (V x) a (e 0) b = 0 := by
    rw [hz]
    change rankThreeForm (V x) a ((Real.sqrt ↑n)⁻¹ • x) b = _
    simp only [map_smul,LinearMap.smul_apply,show rankThreeForm (V x) a x b=0 from h₂ _ _,smul_zero]
  have hThird (a b : Amb n) : rankThreePair (V x) a b (e 0) = 0 := by
    rw [hz]
    change rankThreeForm (V x) a b ((Real.sqrt ↑n)⁻¹ • x) = _
    simp only [map_smul,show rankThreeForm (V x) a b x=0 from h₃ _ _,smul_zero]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rankThreePair_pullback]
  obtain rfl | ⟨i,rfl⟩ := Fin.eq_zero_or_eq_succ i
  · rw [hFirst,zero_mul,zero_mul]
  obtain rfl | ⟨j,rfl⟩ := Fin.eq_zero_or_eq_succ j
  · rw [hSecond,zero_mul,zero_mul]
  obtain rfl | ⟨k,rfl⟩ := Fin.eq_zero_or_eq_succ k
  · rw [hThird,zero_mul,zero_mul]
  · rw [hp,hp,hp]

theorem regularized_rankThree_length_gradSq_le (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) (hT : TangentRankThree V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖gradS (regularizedLength δ V) x‖^2 ≤ rankThreeGradientSq V x := by
  let C := (rankThreePullback (proj x)).comp ((fderiv ℝ V x).comp (proj x))
  have hC := regularizedLength_gradS_bound hδ hV C (rankThree_covDMetric hn hT hx)
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hC 2
  exact hSq.trans (round_opNorm_sq_le_sum_basis C)

end YauGap.Geometry
