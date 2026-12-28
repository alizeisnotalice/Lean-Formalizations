module
public import R552.ActualToothArcMonotone
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actualToothMap_unique_boundary_limit {n : ℕ} (hn : 0<n) (p : StrictExponent)
    {x : ℕ→ℂ} {z w : ℂ} (hx : ∀ i,x i∈upperHalfPlane)
    (hz : z.im=0) (hl : Tendsto x atTop (𝓝 z))
    (hW : Tendsto (fun i => actualToothMap n p (x i)) atTop (𝓝 w))
    {u : ℝ} (hu : toothGap n p u) (hw : w=toothBoundaryMap n p u) : z=(u:ℂ) := by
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
    exact False.elim ((not_tendsto_nhds_of_tendsto_atBot hbot _) (Complex.continuous_im.continuousAt.tendsto.comp hWL))
  · have ht0 : 0<t := by
      by_contra! h
      have hz : t=0 := le_antisymm h ht.1
      exact hroot (Or.inl (by rw [hz]; simp [periodicExp]))
    have hgap : toothGap n p t := ⟨ht0,ht.2,fun h => hroot (Or.inr ((Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mpr h))⟩
    have hLim := (actualToothMap_boundary_limit p hgap).comp hXL'
    have H := tendsto_nhds_unique hWL hLim
    have hW' : w=toothBoundaryMap n p t+((k:ℝ)*toothPeriod n p:ℝ) := eq_add_of_sub_eq H

    obtain ⟨j,hj,_⟩ := actual_toothGap_unique_node p hgap
    obtain ⟨l,hl,_⟩ := actual_toothGap_unique_node p hu
    have hre := congrArg Complex.re (hW'.symm.trans hw)
    simp only [Complex.add_re,Complex.ofReal_re,actualToothBoundaryMap_re p hgap,
      actualToothBoundaryMap_re p hu,actual_rootsBefore_gap_rank p j hj,actual_rootsBefore_gap_rank p l hl] at hre
    have ha : |toothBoundaryAngle n p t|<Real.pi/2 := actual_toothBoundaryAngle_range p hgap
    have hb : |toothBoundaryAngle n p u|<Real.pi/2 := actual_toothBoundaryAngle_range p hu
    have he' : j=l ∧ k=0 := by
      by_contra! hne
      have hsep := actual_toothCenter_separation p j l k 0 (by by_cases h : j=l; exact Or.inr (hne h); exact Or.inl h)
      simp only [Int.cast_zero,zero_mul,add_zero] at hsep
      have HH : |toothCenter p j.val+(k:ℝ)*toothPeriod n p-toothCenter p l.val|<Real.pi := by
        rw [show toothCenter p j.val+(k:ℝ)*toothPeriod n p-toothCenter p l.val=
          toothBoundaryAngle n p u-toothBoundaryAngle n p t by linarith]
        exact (abs_sub _ _).trans_lt (by linarith)
      linarith
    obtain ⟨rfl,hk⟩ := he'
    have htu : toothBoundaryAngle n p t=toothBoundaryAngle n p u := by
      rw [hk,Int.cast_zero,zero_mul,add_zero] at hre
      linarith
    have htU := (actual_toothBoundaryAngle_strictMono hn p j).injOn hj hl htu
    have hRe : z.re=u := by rw [hk,Int.cast_zero,zero_mul,add_zero,htU] at he; exact he.symm
    exact Complex.ext hRe (by simpa using hz)

end R552
