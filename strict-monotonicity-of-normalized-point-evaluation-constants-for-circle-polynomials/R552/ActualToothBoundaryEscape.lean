module
public import R552.ActualToothDomainConnected
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_rootsBefore_le {n : ℕ} (p : StrictExponent) (t : ℝ) : rootsBefore n p t≤n := by
  let S := (extremalPolynomial n p).roots.toFinset
  have hcard : S.card=n := by
    rw [show S=(extremalPolynomial n p).roots.toFinset from rfl,Multiset.toFinset_card_of_nodup (actual_extremal_roots_nodup n p)]
    exact actual_extremal_roots_card n p
  exact (Finset.card_filter_le _ _).trans hcard.le

theorem actualToothMap_boundary_output_in_tooth {n : ℕ} (p : StrictExponent) {t : ℝ}
    (ht : toothGap n p t) (k : ℤ) :
    ∃ j : Fin (n+1), toothBoundaryMap n p t+((k:ℝ)*toothPeriod n p:ℝ)∈closedTooth
      (toothCenter p j.val+(k:ℝ)*toothPeriod n p) := by
  let j : Fin (n+1) := ⟨rootsBefore n p t,Nat.lt_succ_of_le (actual_rootsBefore_le p t)⟩
  refine ⟨j,?_⟩
  rw [actual_tooth_boundary_arc p ht]
  let θ := toothBoundaryAngle n p t
  have he : ((((toothCenter p j.val+θ:ℝ):ℂ)+Complex.I*(Real.log (Real.cos θ):ℂ)+((k:ℝ)*toothPeriod n p:ℝ)).re-
      (toothCenter p j.val+(k:ℝ)*toothPeriod n p))=θ := by
    simp [Complex.add_re,Complex.mul_re]
  change |(((toothCenter p j.val+θ:ℝ):ℂ)+Complex.I*(Real.log (Real.cos θ):ℂ)+((k:ℝ)*toothPeriod n p:ℝ)).re-
      (toothCenter p j.val+(k:ℝ)*toothPeriod n p)|<Real.pi/2 ∧ _
  rw [he]
  refine ⟨actual_toothBoundaryAngle_range p ht,?_⟩
  change (((toothCenter p j.val+θ:ℝ):ℂ)+Complex.I*(Real.log (Real.cos θ):ℂ)+((k:ℝ)*toothPeriod n p:ℝ)).im≤Real.log (Real.cos θ)
  simp [Complex.add_im,Complex.mul_im]

theorem actualToothMap_no_finite_boundary_limit {n : ℕ} (hn : 0<n) (p : StrictExponent)
    {x : ℕ→ℂ} {z w : ℂ} (hx : ∀ i,x i∈upperHalfPlane)
    (hz : z.im=0) (hl : Tendsto x atTop (𝓝 z))
    (hW : Tendsto (fun i => actualToothMap n p (x i)) atTop (𝓝 w))
    (hw : w∈actualToothDomain n p) : False := by
  have hP : 0<2*Real.pi := by positivity
  let t := toIcoMod hP 0 z.re
  let k := toIcoDiv hP 0 z.re
  have ht : t∈Ico 0 (2*Real.pi) := by simpa [t] using toIcoMod_mem_Ico hP 0 z.re
  have he : t+(k:ℝ)*(2*Real.pi)=z.re := by
    simpa [t,k,zsmul_eq_mul] using toIcoMod_add_toIcoDiv_zsmul hP 0 z.re
  let X (i : ℕ) := x i-((k:ℝ)*(2*Real.pi):ℝ)
  have hX (i : ℕ) : X i∈upperHalfPlane := by
    change 0<(x i-((k:ℝ)*(2*Real.pi):ℝ)).im
    have hi : 0<(x i).im := hx i
    simpa [Complex.sub_im] using hi
  have hXL : Tendsto X atTop (𝓝 (t:ℂ)) := by
    have H := hl.sub_const (((k:ℝ)*(2*Real.pi):ℝ):ℂ)
    have hZ : z-(((k:ℝ)*(2*Real.pi):ℝ):ℂ)=(t:ℂ) := by
      apply Complex.ext
      · simp [Complex.sub_re]; linarith
      · simp [Complex.sub_im,hz]
    rw [hZ] at H; exact H
  have hXL' : Tendsto X atTop (𝓝[upperHalfPlane] (t:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hXL,Eventually.of_forall hX⟩
  have hWL : Tendsto (fun i => actualToothMap n p (X i)) atTop (𝓝 (w-((k:ℝ)*toothPeriod n p:ℝ))) := by
    apply (hW.sub_const (((k:ℝ)*toothPeriod n p:ℝ):ℂ)).congr'
    filter_upwards with i
    have H := actualToothMap_int_period n p (X i) k
    dsimp [X] at H
    rw [sub_add_cancel] at H
    exact sub_eq_of_eq_add H
  by_cases hroot : periodicExp (t:ℂ)=1 ∨ periodicExp (t:ℂ)∈(extremalPolynomial n p).roots
  · have hbot := (actualToothMap_endpoint_im_atBot hn p hroot).comp hXL'
    exact (not_tendsto_nhds_of_tendsto_atBot hbot _) (Complex.continuous_im.continuousAt.tendsto.comp hWL)
  · have ht0 : 0<t := by
      by_contra! h
      have hz : t=0 := le_antisymm h ht.1
      exact hroot (Or.inl (by rw [hz]; simp [periodicExp]))
    have hgap : toothGap n p t := ⟨ht0,ht.2,fun h => hroot (Or.inr ((Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mpr h))⟩
    have hLim := (actualToothMap_boundary_limit p hgap).comp hXL'
    have H := tendsto_nhds_unique hWL hLim
    have hW' : w=toothBoundaryMap n p t+((k:ℝ)*toothPeriod n p:ℝ) := eq_add_of_sub_eq H
    obtain ⟨j,hj⟩ := actualToothMap_boundary_output_in_tooth p hgap k
    exact hw j k (hW'.symm ▸ hj)
end R552
