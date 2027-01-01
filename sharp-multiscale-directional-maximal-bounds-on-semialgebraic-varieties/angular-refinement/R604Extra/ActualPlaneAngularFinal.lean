module
public import R604.ActualPlaneTheorem12
public import R604Extra.ActualPlaneAngularRefinement
@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter Polynomial
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1500000
theorem actual_plane_angular_theorem_upper_fixed (n d k j:ℕ)(hd:0<d):
    ∃M:ℕ,1≤M∧∀{D N:ℕ},2≤D→1≤N→∀{Z:Set (PlaneMatrix (n+1))},PlaneCarrier d k D Z→
      (∀e:Fin d↪Fin (n+1),∀ᵐ ω:sphere (0:Ambient d) 1 ∂(volume:Measure (Ambient d)).toSphere,
        realDimensionLE (planeChartDirections Z e (ω:Ambient d)) j)→
      worstSubsetNorm Z N (planeMaximal d) 2≤
        (M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi j N):=by
  obtain ⟨p,hP⟩:=actual_plane_angular_upper_poly n d k j hd
  obtain ⟨M,hM,hBound⟩:=actual_plane_poly_power p (actualPlaneChartNormFactor (n+1) d)
    (actualPlaneChartNormFactor_finite (n+1) d)
  refine ⟨M,hM,?_⟩
  intro D N hD hN Z hZ hAngular
  exact (hP hN hZ hAngular).trans (mul_le_mul' (hBound D hD) le_rfl)

/-- Section 12, almost-everywhere angular slope-dimension refinement.
The single constant depends on ambient dimension alone. The hypothesis
is the actual dimension of the chart image for a.e. sphere direction
on every member of the finite chart family. -/
theorem actual_plane_angular_theorem_upper (n:ℕ):
    ∃M:ℕ,1≤M∧∀d k j D N:ℕ,0<d→d<n→j≤k→2≤D→1≤N→∀Z:Set (PlaneMatrix n),
      PlaneCarrier d k D Z→
      (∀e:Fin d↪Fin n,∀ᵐ ω:sphere (0:Ambient d) 1 ∂(volume:Measure (Ambient d)).toSphere,
        realDimensionLE (planeChartDirections Z e (ω:Ambient d)) j)→
      worstSubsetNorm Z N (planeMaximal d) 2≤
        (M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi j N):=by
  cases n with
  | zero=>exact ⟨1,by norm_num,by intro d k j D N hd hdn;omega⟩
  | succ n=>
    let I:=Fin (n+1)×Fin ((n+1)*(n+1)+1)×Fin ((n+1)*(n+1)+1)
    have hBound:∀i:I,∃M:ℕ,1≤M∧∀D N:ℕ,0 < i.1.val→2≤D→1≤N→∀Z:Set (PlaneMatrix (n+1)),
        PlaneCarrier i.1.val i.2.1.val D Z→
        (∀e:Fin i.1.val↪Fin (n+1),∀ᵐ ω:sphere (0:Ambient i.1.val) 1
          ∂(volume:Measure (Ambient i.1.val)).toSphere,
          realDimensionLE (planeChartDirections Z e (ω:Ambient i.1.val)) i.2.2.val)→
        worstSubsetNorm Z N (planeMaximal i.1.val) 2≤
          (M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi i.2.2.val N):=by
      intro i
      by_cases h:0 < i.1.val
      · obtain ⟨M,hM,H⟩:=actual_plane_angular_theorem_upper_fixed n i.1.val i.2.1.val i.2.2.val h
        exact ⟨M,hM,fun D N _ hD hN Z hZ hAngular=>H hD hN hZ hAngular⟩
      · exact ⟨1,by norm_num,fun D N hi=>False.elim (h hi)⟩
    choose M hM hH using hBound
    let K:=1+∑i:I,M i
    refine ⟨K,by dsimp [K];omega,?_⟩
    intro d k j D N hd hdn hj hD hN Z hZ hAngular
    have hk:k≤(n+1)*(n+1):=realDimensionEq_le_ambient hZ.2.2
    let i:I:=(⟨d,hdn⟩,⟨k,by omega⟩,⟨j,by omega⟩)
    have HH:=hH i D N hd hD hN Z hZ hAngular
    have hMK:M i≤K:=le_trans (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)) (by dsimp [K];omega)
    exact HH.trans (mul_le_mul' (mul_le_mul' (by exact_mod_cast hMK)
      (pow_le_pow_right₀ (by exact_mod_cast (show 1≤D by omega)) hMK)) le_rfl)
end
end R604
