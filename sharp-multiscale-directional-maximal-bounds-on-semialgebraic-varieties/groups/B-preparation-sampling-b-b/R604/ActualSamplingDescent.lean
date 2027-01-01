module
public import R604.PublicPaperVocabulary
public import R604.ActualComparisonError

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: comparisonGroup

theorem groupMaximal_partition_square {n s:ℕ}{α β:Type*} [DecidableEq β]
    (g:α→β) (E:Finset α) (v:α→Fin s→Ambient n) (f:Ambient n→ℂ) (x:Ambient n):
    (groupMaximal E v f x)^2≤∑a∈E.image g,(groupMaximal (comparisonGroup g E a) v f x)^2:=by
  unfold groupMaximal
  simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
  apply iSup_le;intro z
  apply iSup_le;intro hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  have ha:g z∈E.image g:=Finset.mem_image_of_mem g hz
  have hza:z∈comparisonGroup g E (g z):=Finset.mem_filter.mpr ⟨hz,rfl⟩
  let V:=fun a=> groupMaximal (comparisonGroup g E a) v f x ^2
  apply LE.le.trans (b:=V (g z))
  · unfold V groupMaximal
    simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
    exact le_iSup_of_le z (le_iSup_of_le hza (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  · simpa [V,groupMaximal,ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)] using Finset.single_le_sum (f:=V) (fun _ _=>zero_le) ha

/-- Actual comparison group cost and individual bad-frequency
error, jointly for every finite set and deterministic sample. -/
theorem actualComparisonFamily_descent (n s d K:ℕ):
    ∃N:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{α β:Type*}[DecidableEq β]{v:α→Fin s→Ambient (n+1)}
      (F:ActualComparisonFamily (n+1) s d K α v) (E:Finset α) (g:α→β) (f:AmbientL2 (n+1)),
      (∫⁻x,(smoothGroupMaxRat E v f x)^2∂volume)≤
        C*(ENNReal.ofReal F.B)^N*
          ((∑a∈E.image g,∫⁻x,(groupMaximal (comparisonGroup g E a) F.w f x)^2∂volume)+
            ∑z∈E,ENNReal.ofReal ‖F.proj z f‖^2):=by
  obtain ⟨n₁,C₁,hC₁,H₁⟩:=actualComparisonFamily_pointwise n s d K
  obtain ⟨n₂,C₂,hC₂,H₂⟩:=actualComparisonFamily_error_square n s d K
  let C:ℝ≥0∞:=2*((ENNReal.ofReal C₁)^2+C₂)
  let N:=2*n₁+n₂
  refine ⟨N,C,by dsimp [C];finiteness,?_⟩
  intro α β _ v F E g f
  let B:=ENNReal.ofReal F.B
  have hb:1≤B:=by simpa [B] using ENNReal.ofReal_le_ofReal F.hB
  let T:=fun x:Ambient (n+1)=>∑a∈E.image g,(groupMaximal (comparisonGroup g E a) F.w f x)^2
  have hT:AEMeasurable T volume:=by
    have HT:AEMeasurable (∑a∈E.image g,fun x=> (groupMaximal (comparisonGroup g E a) F.w f x)^2) volume:=
      Finset.aemeasurable_sum _ (fun a _=>(groupMaximalL2_aemeasurable _ _ _).pow_const 2)
    have hEq:T=(∑a∈E.image g,fun x=> (groupMaximal (comparisonGroup g E a) F.w f x)^2):=by
      funext x
      rw [Finset.sum_apply]
    rwa [hEq]
  have H:∀ᵐx:Ambient (n+1)∂volume,(F.maxRat E f x)^2≤(ENNReal.ofReal C₁)^2*B^(2*n₁)*T x:=by
    filter_upwards [H₁ F E f] with x hx
    have hB:ENNReal.ofReal (C₁*F.B^n₁)=ENNReal.ofReal C₁*B^n₁:=by
      simp [B,ENNReal.ofReal_mul hC₁.le,ENNReal.ofReal_pow (by linarith [F.hB]:0≤F.B)]
    rw [hB] at hx
    apply (pow_le_pow_left' hx 2).trans
    simp only [mul_pow,←pow_mul]
    rw [Nat.mul_comm n₁ 2]
    exact mul_le_mul' le_rfl (groupMaximal_partition_square g E F.w f x)
  have hOrig:∀ᵐx:Ambient (n+1)∂volume,(smoothGroupMaxRat E v f x)^2≤
      2*((F.maxRat E f x)^2+(F.errMaxRat E f x)^2):=
    (actualComparisonFamily_original_le F E f).mono (fun _ hx=>(pow_le_pow_left' hx 2).trans (ennreal_add_sq_le _ _))
  apply (lintegral_mono_ae hOrig).trans
  have hSUM:Measurable (fun x=>(F.maxRat E f x)^2+(F.errMaxRat E f x)^2):=
    ((F.maxRat_measurable E f).pow_const 2).add ((F.errMaxRat_measurable E f).pow_const 2)
  rw [lintegral_const_mul _ hSUM,lintegral_add_left ((F.maxRat_measurable E f).pow_const 2)]
  apply (mul_le_mul' le_rfl (add_le_add (lintegral_mono_ae H) (H₂ F E f))).trans
  rw [lintegral_const_mul'' _ hT]
  unfold T
  rw [lintegral_finsetSum' _ (fun a _=>(groupMaximalL2_aemeasurable _ _ _).pow_const 2)]
  let X:=∑a∈E.image g,∫⁻x,(groupMaximal (comparisonGroup g E a) F.w f x)^2∂volume
  let Y:=∑z∈E,ENNReal.ofReal ‖F.proj z f‖^2
  change 2*((ENNReal.ofReal C₁)^2*B^(2*n₁)*X+C₂*B^n₂*Y)≤C*B^N*(X+Y)
  have hM₁:B^(2*n₁)≤B^N:=pow_le_pow_right' hb (by dsimp [N];omega)
  have hM₂:B^n₂≤B^N:=pow_le_pow_right' hb (by dsimp [N];omega)
  apply (mul_le_mul' le_rfl (add_le_add (mul_le_mul' (mul_le_mul' le_rfl hM₁) le_rfl)
    (mul_le_mul' (mul_le_mul' le_rfl hM₂) le_rfl))).trans
  let A:=ENNReal.ofReal C₁^2
  change 2*(A*B^N*X+C₂*B^N*Y)≤C*B^N*(X+Y)
  calc
    _≤2*((A+C₂)*B^N*X+(A+C₂)*B^N*Y):=
      mul_le_mul' le_rfl (add_le_add (mul_le_mul' (mul_le_mul' le_self_add le_rfl) le_rfl)
        (mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl))
    _=_:=by unfold C A;rw [←mul_add];ac_rfl

end
end R604
