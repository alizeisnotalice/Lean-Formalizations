module
public import R604.ActualGeneralCurveGroupBound
public import R604.ActualTwoDimensionalInitial
public import R604.ActualCanonicalSampleGeometry

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

/-- Initial comparison curve cost, for an actual finite partition
into prepared one-dimensional labels. No comparison operator bound
is assumed: both positive curve and substitution estimates are
the verified physical ones. -/
theorem actual_twoDimensional_general_initial (n s d K:ℕ):
    ∃M:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{α β:Type*}[DecidableEq β]{v:α→Fin s→Ambient (n+1)}
      (F:ActualComparisonFamily (n+1) s d K α v)(E:Finset α)(g:α→β)
      (D:ℕ)(y:α→Ambient 1)
      (hGeo:∀a∈E.image g,∃U:Set (Ambient 1),∃V:Ambient 1→Fin d→Ambient (n+1),
        GroupCarrier D 1 U V∧∀z∈comparisonGroup g E a,y z∈U∧V (y z)=F.w z)
      (f:AmbientL2 (n+1)),
      (∫⁻x,(F.maxRat E f x)^2∂volume)≤C*(ENNReal.ofReal F.B)^M*(((curveGroupCoverBudgetPoly (n+1) d).eval D:ℕ):ℝ≥0∞)*
        ((E.image g).card:ℝ≥0∞)*(ENNReal.ofReal (Real.log (2+(E.card:ℝ))))^2*
         ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨M,A,hA,H⟩:=actualComparisonFamily_pointwise n s d K
  obtain ⟨C,hC,HC⟩:=actual_one_parameter_group_log_bound n d
  refine ⟨2*M,(ENNReal.ofReal A)^2*C,by finiteness,?_⟩
  intro α β _ v F E g D y hGeo f
  let V:=fun a=>∫⁻x,(groupMaximal (comparisonGroup g E a) F.w f x)^2∂volume
  have hPt:∀ᵐx:Ambient (n+1)∂volume,(F.maxRat E f x)^2≤
    ((ENNReal.ofReal A)^2*(ENNReal.ofReal F.B)^(2*M))*
      ∑a∈E.image g,(groupMaximal (comparisonGroup g E a) F.w f x)^2:=by
    filter_upwards [H F E f] with x hx
    have hAF:ENNReal.ofReal (A*F.B^M)=ENNReal.ofReal A*(ENNReal.ofReal F.B)^M:=by
      rw [ENNReal.ofReal_mul hA.le,ENNReal.ofReal_pow (by linarith [F.hB])]
    rw [hAF] at hx
    apply (pow_le_pow_left' hx 2).trans
    simp only [mul_pow,←pow_mul]
    rw [Nat.mul_comm M 2]
    exact mul_le_mul' le_rfl (groupMaximal_partition_square g E F.w f x)
  apply (lintegral_mono_ae hPt).trans
  have hMeas:AEMeasurable (fun x:Ambient (n+1)=>∑a∈E.image g,(groupMaximal (comparisonGroup g E a) F.w f x)^2) volume:=by
    have h:=Finset.aemeasurable_sum (E.image g) (fun a _=>(groupMaximalL2_aemeasurable (comparisonGroup g E a) F.w f).pow_const 2)
    convert h using 1
    funext x
    rw [Finset.sum_apply]
  rw [lintegral_const_mul'' _ hMeas,lintegral_finsetSum' _ (fun a _=>(groupMaximalL2_aemeasurable _ _ _).pow_const 2)]
  have hSum:∑a∈E.image g,V a≤∑a∈E.image g,C*(((curveGroupCoverBudgetPoly (n+1) d).eval D:ℕ):ℝ≥0∞)*(ENNReal.ofReal (Real.log (2+(E.card:ℝ))))^2*ENNReal.ofReal ‖f‖^2:=by
    apply Finset.sum_le_sum
    intro a ha
    have hCard:(comparisonGroup g E a).card≤E.card:=Finset.card_filter_le _ _
    obtain ⟨U,V,hU,hW⟩:=hGeo a ha
    have hEq:∀x,groupMaximal (comparisonGroup g E a) F.w f x=
        groupMaximal (comparisonGroup g E a) (fun z=>V (y z)) f x:=by
      intro x
      unfold groupMaximal
      apply iSup_congr;intro z
      apply iSup_congr;intro hz
      rw [←(hW z hz).2]
    -- the group maximum agrees with the true carrier on its own labels
    change (∫⁻x,(groupMaximal (comparisonGroup g E a) F.w f x)^2∂volume)≤_
    simp_rw [hEq]
    apply (HC hU (comparisonGroup g E a) y (fun z hz=>(hW z hz).1) f).trans
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left hCard 2))) _)) le_rfl
  apply (mul_le_mul' le_rfl hSum).trans_eq
  simp only [Finset.sum_const,nsmul_eq_mul]
  ring

end
end R604
