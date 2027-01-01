module

public import Gap.Selection.CenteredResolvent

@[expose] public noncomputable section

open MeasureTheory InnerProductSpace Filter Set
open scoped InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- A compact operator without a fixed nonzero vector has invertible complement. -/
theorem one_sub_bijective_of_no_fixed
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (P : H →L[ℝ] H) (hCompact : IsCompactOperator P) (hFixed : ∀ z, P z = z → z = 0) :
    Function.Bijective (ContinuousLinearMap.id ℝ H - P) := by
  rcases hCompact.hasEigenvalue_or_mem_resolventSet (μ := 1) one_ne_zero with h | h
  · obtain ⟨z,hz⟩ := h.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff] at hz
    have hEq : P z = (1 : ℝ) • z := Module.End.mem_eigenspace_iff.mp hz.1
    exact (hz.2 (hFixed z (by simpa only [one_smul] using hEq))).elim
  · rw [spectrum.mem_resolventSet_iff, ContinuousLinearMap.isUnit_iff_bijective] at h
    convert h using 1
    funext z
    simp [Algebra.algebraMap_eq_smul_one]

/-- The shift (I-P_1) is a genuine isomorphism of the centered weighted
Hilbert space, by the compact-operator Fredholm alternative. -/
def centeredResolventComplementIso (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) [IsFiniteMeasure (weighted ρ)] :
    centeredWeighted ρ ≃L[ℝ] centeredWeighted ρ := by
  let P := centeredWeightedResolvent hn hPair p (s := 1) zero_lt_one
  let F := ContinuousLinearMap.id ℝ (centeredWeighted ρ) - P
  have hBij : Function.Bijective F := one_sub_bijective_of_no_fixed P
    (centered_resolvent_compact hn hPair p zero_lt_one)
    (centered_resolvent_fixed_zero hn hPair p zero_lt_one)
  exact ContinuousLinearEquiv.ofBijective F (LinearMap.ker_eq_bot.mpr hBij.1)
    (LinearMap.range_eq_top.mpr hBij.2)

theorem centeredResolventComplementIso_apply (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) [IsFiniteMeasure (weighted ρ)] (u : centeredWeighted ρ) :
    centeredResolventComplementIso hn hPair p u =
      u-centeredWeightedResolvent hn hPair p (s := 1) zero_lt_one u := rfl

/-- The actual inverse Poisson operator (T=P_1(I-P_1)^{-1}) on the
centered weighted space. -/
def centeredWeightedPoisson (hn : 0 < n) (hPair : SmoothPair ρ A) (p : RoundDensityBounds ρ)
    [IsFiniteMeasure (weighted ρ)] : centeredWeighted ρ →L[ℝ] centeredWeighted ρ :=
  (centeredWeightedResolvent hn hPair p (s := 1) zero_lt_one).comp
    (centeredResolventComplementIso hn hPair p).symm.toContinuousLinearMap

theorem centeredWeightedPoisson_compact (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) [IsFiniteMeasure (weighted ρ)] :
    IsCompactOperator (centeredWeightedPoisson hn hPair p) :=
  (centered_resolvent_compact hn hPair p (s := 1) zero_lt_one).comp_clm
    (centeredResolventComplementIso hn hPair p).symm.toContinuousLinearMap

theorem centeredWeightedPoisson_symmetric (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) [IsFiniteMeasure (weighted ρ)] :
    (centeredWeightedPoisson hn hPair p).IsSymmetric := by
  let P := centeredWeightedResolvent hn hPair p (s := 1) zero_lt_one
  let T := centeredResolventComplementIso hn hPair p
  intro f g
  let u := T.symm f
  let v := T.symm g
  have hU : u-P u = f := T.apply_symm_apply f
  have hV : v-P v = g := T.apply_symm_apply g
  have hSym : ⟪P u,v⟫_ℝ = ⟪u,P v⟫_ℝ :=
    weighted_resolvent_symmetric hn hPair p (s := 1) zero_lt_one u.val v.val
  change ⟪P u,g⟫_ℝ = ⟪f,P v⟫_ℝ
  rw [← hU, ← hV,inner_sub_left,inner_sub_right,hSym]

theorem centeredWeightedPoisson_positive (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) [IsFiniteMeasure (weighted ρ)]
    (f : centeredWeighted ρ) (hf : f ≠ 0) :
    0 < ⟪f,centeredWeightedPoisson hn hPair p f⟫_ℝ := by
  let P := centeredWeightedResolvent hn hPair p (s := 1) zero_lt_one
  let T := centeredResolventComplementIso hn hPair p
  let v := T.symm f
  let G := weightedGraphShift hn p hPair.1.continuous (s := 1) zero_lt_one
  let u := G.symm v.val
  have hv : v-P v = f := T.apply_symm_apply f
  have hu : weightedH2Value p u + weightedH2X p hPair.1.continuous 1 u = v.val :=
    (weightedGraphShift_apply hn p hPair.1.continuous zero_lt_one u).symm.trans (G.apply_symm_apply v.val)
  have hValue : (P v).val = weightedH2Value p u := rfl
  have hX : f.val = weightedH2X p hPair.1.continuous 1 u := by
    have hv' : v.val - (P v).val = f.val := congrArg Subtype.val hv
    rw [← hv', hValue, ← hu, add_sub_cancel_left]
  change 0 < ⟪f.val,(P v).val⟫_ℝ
  rw [hValue, hX,
    show ⟪weightedH2X p hPair.1.continuous 1 u,weightedH2Value p u⟫_ℝ =
      ⟪weightedH2Value p u,weightedH2X p hPair.1.continuous 1 u⟫_ℝ from real_inner_comm _ _,
    weighted_graph_green hn hPair p 1 u u, one_mul, real_inner_self_eq_norm_sq]
  apply sq_pos_of_ne_zero
  intro h
  have hG : roundH2Gradient u = 0 := norm_eq_zero.mp h
  have hC : weightedH2Value p u ∈ centeredWeighted ρ := hValue ▸ (P v).property
  have hZ := weighted_graph_gradient_zero hn hPair p u hG hC
  have hvZero : v.val = 0 := by
    by_contra hvNe
    have hP := weighted_resolvent_positive hn hPair p (s := 1) zero_lt_one v.val hvNe
    change 0 < ⟪v.val,weightedH2Value p u⟫_ℝ at hP
    rw [hZ,inner_zero_right] at hP
    exact (lt_irrefl _ hP)
  have hv0 : v = 0 := Subtype.ext hvZero
  rw [hv0,map_zero,sub_self] at hv
  exact hf hv.symm

/-- Compact, self-adjoint, strictly positive inverse on the actual
centered weighted Hilbert space, as used for scale integration. -/
def actualWeightedPoisson (hn : 0 < n) (hPair : SmoothPair ρ A) (p : RoundDensityBounds ρ)
    [IsFiniteMeasure (weighted ρ)] : Compact.PositiveCompact (centeredWeighted ρ) where
  op := centeredWeightedPoisson hn hPair p
  compact := centeredWeightedPoisson_compact hn hPair p
  symmetric := centeredWeightedPoisson_symmetric hn hPair p
  positive := centeredWeightedPoisson_positive hn hPair p

/-- Graph verification of (T(ho^{-1}D u)=u) after weighted centering. -/
theorem centeredWeightedPoisson_graph (hn : 0 < n) (hPair : SmoothPair ρ A) (p : RoundDensityBounds ρ)
    [IsFiniteMeasure (weighted ρ)] (u : RoundDomain n)
    (hCenter : weightedH2Value p u ∈ centeredWeighted ρ) :
    centeredWeightedPoisson hn hPair p
      ⟨weightedH2X p hPair.1.continuous 1 u, weighted_graph_X_centered hn hPair p 1 u⟩ =
        ⟨weightedH2Value p u,hCenter⟩ := by
  let G := weightedGraphShift hn p hPair.1.continuous (s := 1) zero_lt_one
  let P := centeredWeightedResolvent hn hPair p (s := 1) zero_lt_one
  let T := centeredResolventComplementIso hn hPair p
  let f : centeredWeighted ρ :=
    ⟨weightedH2X p hPair.1.continuous 1 u, weighted_graph_X_centered hn hPair p 1 u⟩
  let v : centeredWeighted ρ := ⟨weightedH2Value p u,hCenter⟩
  have hG : G u = (v+f).val := weightedGraphShift_apply hn p hPair.1.continuous zero_lt_one u
  have hInv : G.symm (v+f).val = u := by rw [← hG, G.symm_apply_apply]
  have hP : P (v+f) = v := by
    apply Subtype.ext
    change weightedH2Value p (G.symm (v+f).val) = weightedH2Value p u
    rw [hInv]
  have hT : T (v+f) = f := by
    change v+f-P (v+f) = f
    rw [hP,add_sub_cancel_left]
  have hSolve : T.symm f = v+f :=
    (congrArg T.symm hT).symm.trans (T.symm_apply_apply (v+f))
  change P (T.symm f) = v
  rw [hSolve,hP]

end YauGap.Selection
