module
public import R604.ActualPlaneSharpLower
public import R604.ActualPlaneChartCoverNorm
@[expose] public section
namespace R604
open Set MeasureTheory Polynomial
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000

theorem actual_plane_poly_power (p:ℕ[X])(C:ℝ≥0∞)(hC:C≠⊤):
    ∃M:ℕ,1≤M∧∀D:ℕ,2≤D→C*((p.eval D:ℕ):ℝ≥0∞)≤(M:ℝ≥0∞)*(D:ℝ≥0∞)^M:=by
  obtain ⟨c,hc⟩:=exists_nat_ge C.toReal
  let M:=max 1 (max (c*p.eval 1*2^p.natDegree) p.natDegree)
  refine ⟨M,le_max_left _ _,?_⟩
  intro D hD
  have hC':C≤(c:ℝ≥0∞):=by
    rw [←ENNReal.ofReal_toReal hC,←ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hc
  have hP:p.eval D≤p.eval 1*(2*D)^p.natDegree:=
    (actual_nat_polynomial_power_bound p D).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have H:c*p.eval D≤M*D^M:=by
    calc
      _≤c*(p.eval 1*(2*D)^p.natDegree):=Nat.mul_le_mul_left _ hP
      _=(c*p.eval 1*2^p.natDegree)*D^p.natDegree:=by rw [mul_pow];ring
      _≤_:=Nat.mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
        (Nat.pow_le_pow_right (by omega) ((le_max_right _ _).trans (le_max_right _ _)))
  exact (mul_le_mul' hC' le_rfl).trans (by exact_mod_cast H)

theorem actual_plane_theorem_upper_fixed (n d k:ℕ)(hd:0<d):
    ∃M:ℕ,1≤M∧∀{D N:ℕ},2≤D→1≤N→∀{Z:Set (PlaneMatrix (n+1))},PlaneCarrier d k D Z→
      worstSubsetNorm Z N (planeMaximal d) 2≤
        (M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi (min k (n+1-d)) N):=by
  obtain ⟨p,hP⟩:=actual_plane_codimension_upper_poly n d k hd
  obtain ⟨M,hM,hBound⟩:=actual_plane_poly_power p (actualPlaneChartNormFactor (n+1) d)
    (actualPlaneChartNormFactor_finite (n+1) d)
  refine ⟨M,hM,?_⟩
  intro D N hD hN Z hZ
  exact (hP hN hZ).trans (mul_le_mul' (hBound D hD) le_rfl)

/-- Sharp lower for every admissible Grassmannian dimension. The
carrier and its polynomial complexity are fixed before N. -/
theorem actual_plane_theorem_lower_fixed (n d k:ℕ)(hd:0<d)(hdn:d<n)
    (hk:k≤d*(n-d)):
    ∃D:ℕ,∃Z:Set (PlaneMatrix n),∃C:ℝ≥0∞,0<C∧C≠⊤∧PlaneCarrier d k D Z∧
      ∀N:ℕ,1≤N→C*ENNReal.ofReal (directionalPhi (min k (n-d)) N)≤
        worstSubsetNorm Z N (planeMaximal d) 2:=by
  let a:=d-1
  let c:=n-d
  have hd':d=a+1:=by dsimp [a];omega
  have hn:n=a+(1+c):=by dsimp [a,c];omega
  have hC:n-d=c:=rfl
  have hc:k≤(a+1)*c:=by rw [←hd'];exact hk
  have H:∃D:ℕ,∃Z:Set (PlaneMatrix (a+(1+c))),∃C:ℝ≥0∞,
      0<C∧C≠⊤∧PlaneCarrier (a+1) k D Z∧∀N:ℕ,1≤N→C*ENNReal.ofReal (directionalPhi (min k c) N)≤
        worstSubsetNorm Z N (planeMaximal (a+1)) 2:=by
    obtain ⟨D,hD⟩:=actualPlaneSharpCarrier_spec a c k hc
    obtain ⟨C,hC,hCf,hL⟩:=actual_plane_sharp_lower_aux a c k hc
    exact ⟨D,actualPlaneSharpCarrier a c k hc,C,hC,hCf,hD,hL⟩
  rw [←hd',←hn,←hC] at H
  exact H

theorem actual_plane_theorem_upper (n:ℕ):
    ∃M:ℕ,1≤M∧∀d k D N:ℕ,0<d→d<n→2≤D→1≤N→∀Z:Set (PlaneMatrix n),
      PlaneCarrier d k D Z→worstSubsetNorm Z N (planeMaximal d) 2≤
        (M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi (min k (n-d)) N):=by
  cases n with
  | zero=>exact ⟨1,by norm_num,by intro d k D N hd hdn;omega⟩
  | succ n=>
    let I:=Fin (n+1)×Fin ((n+1)*(n+1)+1)
    have hBound:∀i:I,∃M:ℕ,1≤M∧∀D N:ℕ,0 < i.1.val→2≤D→1≤N→∀Z:Set (PlaneMatrix (n+1)),
        PlaneCarrier i.1.val i.2.val D Z→worstSubsetNorm Z N (planeMaximal i.1.val) 2≤
          (M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi (min i.2.val (n+1-i.1.val)) N):=by
      intro i
      by_cases h:0 < i.1.val
      · obtain ⟨M,hM,H⟩:=actual_plane_theorem_upper_fixed n i.1.val i.2.val h
        exact ⟨M,hM,fun D N _ hD hN Z hZ=>H hD hN hZ⟩
      · exact ⟨1,by norm_num,fun D N hi=>False.elim (h hi)⟩
    choose M hM hH using hBound
    let K:=1+∑i:I,M i
    refine ⟨K,by dsimp [K];omega,?_⟩
    intro d k D N hd hdn hD hN Z hZ
    have hk:k≤(n+1)*(n+1):=realDimensionEq_le_ambient hZ.2.2
    let i:I:=(⟨d,hdn⟩,⟨k,by omega⟩)
    have HH:=hH i D N hd hD hN Z hZ
    have hMK:M i≤K:=le_trans (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)) (by dsimp [K];omega)
    exact HH.trans (mul_le_mul' (mul_le_mul' (by exact_mod_cast hMK)
      (pow_le_pow_right₀ (by exact_mod_cast (show 1≤D by omega)) hMK)) le_rfl)

/-- Original Theorem 1.2, including every ambient plane family upper
and a fixed bounded-complexity sharp carrier for every possible k. -/
theorem actual_theorem_1_2 (n:ℕ):
    (∃M:ℕ,1≤M∧∀d k D N:ℕ,0<d→d<n→2≤D→1≤N→∀Z:Set (PlaneMatrix n),
      PlaneCarrier d k D Z→worstSubsetNorm Z N (planeMaximal d) 2≤
        (M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi (min k (n-d)) N)) ∧
    (∀d k:ℕ,0<d→d<n→k≤d*(n-d)→∃D:ℕ,∃Z:Set (PlaneMatrix n),∃C:ℝ≥0∞,
      0<C∧C≠⊤∧PlaneCarrier d k D Z∧∀N:ℕ,1≤N→C*ENNReal.ofReal (directionalPhi (min k (n-d)) N)≤
        worstSubsetNorm Z N (planeMaximal d) 2):=
  ⟨actual_plane_theorem_upper n,fun d k hd hdn hk=>actual_plane_theorem_lower_fixed n d k hd hdn hk⟩
end
end R604
