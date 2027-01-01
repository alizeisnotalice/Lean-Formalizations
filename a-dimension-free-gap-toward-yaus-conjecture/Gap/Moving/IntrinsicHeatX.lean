module

public import Gap.Moving.IntrinsicEuler
public import Gap.Moving.ObstacleForcing

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace NNReal Topology

namespace YauGap.Moving

open YauGap.Selection YauGap.Selection.Compact YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The same implicit Euler step acting on the actual H² graph. -/
def intrinsicEulerGraph (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {η : ℝ} (hη : 0 < η) : RoundDomain n →L[ℝ] RoundDomain n :=
  (intrinsicEulerShift hn p h hη).symm.toContinuousLinearMap.comp (weightedH2Value p)

theorem intrinsicEulerGraph_response (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {η : ℝ} (hη : 0 < η) (q : RoundDomain n) :
    weightedH2Value p (intrinsicEulerGraph hn p h hη q) +
      η • weightedH2L p A h.2.1.continuous (intrinsicEulerGraph hn p h hη q) =
        weightedH2Value p q := (intrinsicEulerShift hn p h hη).apply_symm_apply _

theorem intrinsicEulerGraph_X_contracts (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {η : ℝ} (hη : 0 < η) {s : ℝ} (hs : 0 < s) (q : RoundDomain n) :
    let v := intrinsicEulerGraph hn p h hη q
    ⟪weightedH2Value p v, weightedH2X p h.1.continuous s v⟫_ℝ ≤
      ⟪weightedH2Value p q, weightedH2X p h.1.continuous s q⟫_ℝ := by
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let X := weightedH2X p h.1.continuous s
  let v := intrinsicEulerGraph hn p h hη q
  let e := q-v
  have hVe : V e = η • L v := by
    change V (q-v) = _
    rw [map_sub, ← intrinsicEulerGraph_response hn p h hη q, add_sub_cancel_left]
  have hqe : q = v + e := by unfold e; abel
  have hsym : ⟪V v,X e⟫_ℝ = ⟪V e,X v⟫_ℝ := by
    change ⟪weightedH2Value p v, weightedH2X p h.1.continuous s e⟫_ℝ =
      ⟪weightedH2Value p e, weightedH2X p h.1.continuous s v⟫_ℝ
    rw [weighted_graph_green hn h p s v e, weighted_graph_green hn h p s e v, real_inner_comm]
  have he := (weighted_value_pair_nonneg hn p h hs.le e).2
  have hv := (weighted_value_pair_nonneg hn p h hs.le v).2
  have hLX : 0 ≤ ⟪L v,X v⟫_ℝ := (div_nonneg hv (by norm_num)).trans
    (weighted_cross_ge_half hn p h hs v)
  have hLX' : 0 ≤ ⟪V e, X v⟫_ℝ := by
    rw [hVe, real_inner_smul_left]
    exact mul_nonneg hη.le hLX
  change ⟪V v,X v⟫_ℝ ≤ ⟪V q,X q⟫_ℝ
  conv_rhs => rw [hqe]
  rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right, hsym]
  linarith only [hLX', he]

theorem intrinsicShift_euler_semiconj (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {η : ℝ} (hη : 0 < η) :
    Function.Semiconj (intrinsicShift hn p h) (intrinsicEulerGraph hn p h hη)
      (intrinsicEulerStep hn p h hη) := by
  intro u
  let b := (intrinsicCompact hn p h).spectralBasis
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [intrinsicShift_repr, intrinsicEulerStep_repr, intrinsicShift_repr]
  have hv : weightedH2Value p (intrinsicEulerGraph hn p h hη u) =
      intrinsicEulerStep hn p h hη (weightedH2Value p u) := rfl
  rw [hv, intrinsicEulerStep_repr]
  ring

theorem intrinsicShift_heat_comm (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (t : ℝ≥0) (ht : 0 < (t : ℝ)) (u : RoundDomain n) :
    intrinsicShift hn p h (intrinsicHeatGraph hn p h t ht (weightedH2Value p u)) =
      intrinsicHeatFlow hn p h t (intrinsicShift hn p h u) := by
  let b := (intrinsicCompact hn p h).spectralBasis
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [intrinsicHeatGraph_repr, intrinsicHeatFlow_repr, intrinsicShift_repr]
  ring

theorem tendsto_intrinsicEulerGraph (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) (q : RoundDomain n) :
    Tendsto (fun m : ℕ => (intrinsicEulerGraph hn p h
      (div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos m))))^[m+1] q)
      atTop (𝓝 (intrinsicHeatGraph hn p h t ht (weightedH2Value p q))) := by
  let b := intrinsicShift hn p h
  have he := b.symm.continuous.continuousAt.tendsto.comp
    (tendsto_intrinsicEuler hn p h t ht (b q))
  rw [← intrinsicShift_heat_comm hn p h t ht q, b.symm_apply_apply] at he
  refine he.congr ?_
  intro m
  have hm := (intrinsicShift_euler_semiconj hn p h
      (div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos m)))).iterate_right (m+1) q
  change b _ = _ at hm
  rw [Function.comp_apply, ← hm, b.symm_apply_apply]

/-- The charge form decreases under the genuine positive-time stress heat. -/
theorem intrinsicHeatGraph_X_contracts (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (t : ℝ≥0) (ht : 0 < (t : ℝ)) {s : ℝ} (hs : 0 < s)
    (q : RoundDomain n) :
    let v := intrinsicHeatGraph hn p h t ht (weightedH2Value p q)
    ⟪weightedH2Value p v, weightedH2X p h.1.continuous s v⟫_ℝ ≤
      ⟪weightedH2Value p q, weightedH2X p h.1.continuous s q⟫_ℝ := by
  let V := weightedH2Value p
  let X := weightedH2X p h.1.continuous s
  let Q := fun u : RoundDomain n => ⟪V u, X u⟫_ℝ
  let v := intrinsicHeatGraph hn p h t ht (V q)
  change Q v ≤ Q q
  have hQc : Continuous Q := V.continuous.inner X.continuous
  exact le_of_tendsto' (hQc.continuousAt.tendsto.comp (tendsto_intrinsicEulerGraph hn p h t ht q))
    (fun m => by
      let η := (t : ℝ) / (m+1 : ℕ)
      have hη : 0 < η := div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos m))
      let F := intrinsicEulerGraph hn p h hη
      change Q (F^[m+1] q) ≤ Q q
      have hstep (k : ℕ) : Q (F^[k] q) ≤ Q q := by
        induction k with
        | zero => exact le_rfl
        | succ k hk =>
          rw [Function.iterate_succ_apply']
          exact (intrinsicEulerGraph_X_contracts hn p h hη hs (F^[k] q)).trans hk
      exact hstep (m+1))

end YauGap.Moving
