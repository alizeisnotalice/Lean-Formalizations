module

public import R543.ActualImageArcModel

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 10000000

/-- Positive moment summation over an actual finite arc cover; overlaps
are permitted because the kernel is nonnegative only after squaring. -/
theorem finitePositiveCover_moment {d p:ℕ}{ι:Type*}[Fintype ι]
    (A:ι→Set (EVec d))
    (σ:Measure (EVec d))[IsProbabilityMeasure σ](hAE:∀ᵐx∂σ,x∈⋃i,A i)
    (hp:0< p)(hpEven:Even p){ε:ℝ}(K:ι→ℝ)(hK:∀i,0≤ K i)
    (hMoment:∀i,∀R≥ 1,ballFourierMoment (σ.restrict (A i)) p R≤ K i*R^ε):
    ∃C≥ 0,∀R≥ 1,ballFourierMoment σ p R≤ C*R^ε :=by
  let ν (i:ι):=σ.restrict (A i)
  let M:=∑i,K i
  have hM:0≤ M:=Finset.sum_nonneg (fun i _=>hK i)
  let η:=groupedPositiveSum Finset.univ (fun _:ι=>1) ν
  have hDom:σ≤η:=by
    apply Measure.le_iff.mpr
    intro S hS
    have hRestr:σ.restrict (⋃i,A i)=σ:=Measure.restrict_eq_self_of_ae_mem hAE
    have he:σ S=σ (S∩⋃i,A i):=by
      conv_lhs => rw [←hRestr,Measure.restrict_apply hS]
    unfold η groupedPositiveSum
    simp only [ENNReal.ofReal_one,one_smul,Measure.finsetSum_apply]
    rw [he]
    have he':S∩(⋃i,A i)=⋃i,S∩A i:=Set.inter_iUnion _ _
    rw [he']
    have h:=measure_iUnion_le (fun i:ι=>S∩A i) (μ:=σ)
    rw [tsum_fintype] at h
    simpa only [ν,Measure.restrict_apply hS] using h
  obtain ⟨h,rfl⟩:=hpEven
  have hh:0< h:=by omega
  let C:ℝ:=(Fintype.card ι:ℝ)^(h+h)*(2:ℝ)^d*M*4^ε
  have hC:0≤ C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro R hR
  have hR0:0< R:=zero_lt_one.trans_le hR
  letI:=positiveFrequency_finite (d:=d) hR0
  have hP:∀i∈(Finset.univ:Finset (ι)),(∫ξ,‖fourierMeasure (ν i) ξ‖^(h+h) ∂positiveFrequency d R)≤(2:ℝ)^d*M*(4*R)^ε:=by
    intro i hi
    have hiK:K i≤ M:=Finset.single_le_sum (fun j _=>hK j) (Finset.mem_univ i)
    refine (positiveFrequency_moment_upper (ν i) (h+h) hR0).trans ((mul_le_mul_of_nonneg_left (hMoment i (4*R) (by linarith)) (by positivity)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hiK (Real.rpow_nonneg (by positivity) ε)) (by positivity)
  have hJ:=actual_grouped_sum_moment (positiveFrequency d R) Finset.univ (fun _:ι=>1) ν
    (fun _ _=>zero_le_one) (by omega :0< h+h) (show 0≤(2:ℝ)^d*M*(4*R)^ε by positivity)
    (show ∑i:ι,(1:ℝ)≤(Fintype.card ι:ℝ) by simp) hP
  calc
    _≤∫ξ,‖fourierMeasure σ ξ‖^(h+h) ∂positiveFrequency d R:=positiveFrequency_moment_lower σ _ hR0
    _≤∫ξ,‖fourierMeasure η ξ‖^(h+h) ∂positiveFrequency d R:=by
      simpa only [two_mul] using positiveFourierMoment_mono hR0 σ η hDom h
    _≤_ := hJ.trans_eq (by unfold C;rw [Real.mul_rpow (by norm_num) hR0.le];ring)

/-- Full finite-family image theorem with a single uniform order. -/
theorem actual_finite_type_image_flattening (n k:ℕ)(hd:2≤ n+1)(hk:2≤ k)
    {D β ε:ℝ}(hD:1< D)(hβ:0< β)(hβ1:β< 1)(hε:0< ε):
    ∃p:ℕ,0< p ∧ Even p ∧ ∀N:ℕ,∀γ:Fin N→ℝ→EVec (n+1),∀a b:Fin N→ℝ,
      (∀i,finiteTypeCurve (γ i) (a i) (b i) k)→
      ∀σ:Measure (EVec (n+1)),IsProbabilityMeasure σ→σ.support⊆⋃i,γ i '' Icc (a i) (b i)→
      ∀dstar>0,dstar≤ Metric.diam σ.support→uniformlyPerfect σ D β→
      ∃C≥ 0,∀R≥ 1,ballFourierMoment σ p R≤ C*R^ε :=by
  have hβtan:0< reverseExponent D β/((k-1:ℕ):ℝ):=
    div_pos (reverseExponent_pos hD hβ hβ1) (by exact_mod_cast (show 0< k-1 by omega))
  obtain ⟨p,hp,hpEven,hMain⟩:=actual_curve_model_uniform_moment n (k-1) (by omega)
    hβtan (commonLineConstant_pos (D:=D) hβ).le (commonLineExponent_pos hD hβ hβ1) hε
  refine ⟨p,hp,hpEven,?_⟩
  intro N γ a b hγ σ hProb hSupport dstar hdstar hdiam hUP
  letI:=hProb
  have hLocal (i:Fin N):∃L:ℕ,0< L ∧ ∃P:Fin L→CurveHalfPiece (γ i) (a i) (b i) k,
      Icc (a i) (b i)=⋃j,Icc (P j).l (P j).r:=finite_half_curve_cover hd hk (γ i) (hγ i)
  choose L hL P hCover using hLocal
  let I:=Σi:Fin N,Fin (L i)
  let A (i:I):=halfPieceArc (P i.1 i.2)
  have hSet:(⋃i,γ i '' Icc (a i) (b i))=⋃j:I,A j:=by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      obtain ⟨t,ht,rfl⟩:=hi
      rw [hCover i] at ht
      obtain ⟨j,hj⟩:=mem_iUnion.mp ht
      exact mem_iUnion.mpr ⟨⟨i,j⟩,⟨t,hj,rfl⟩⟩
    · intro hx
      obtain ⟨⟨i,j⟩,t,ht,rfl⟩:=mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i,⟨t,(P i j).sub ht,rfl⟩⟩
  have hBound (i:Fin N):∃R≥ 1,∀t∈Icc (a i) (b i),‖γ i t‖≤ R:=by
    simpa only [curveJet_zero] using curveJet_uniform_bound (j:=0) (γ i) (hγ i) (by omega)
  choose C hC hC' using hBound
  let R:=1+∑i,C i
  have hR:1≤ R:=by unfold R;have h:(0:ℝ)≤∑i,C i:=Finset.sum_nonneg (fun i _=>zero_le_one.trans (hC i));linarith
  have hAE:∀ᵐx∂σ,x∈⋃i,γ i '' Icc (a i) (b i):=measure_mono_null (compl_subset_compl.mpr hSupport) Measure.measure_compl_support
  have hσR:∀ᵐx∂σ,‖x‖≤ R:=by
    filter_upwards [hAE] with x hx
    obtain ⟨i,t,ht,rfl⟩:=mem_iUnion.mp hx
    refine (hC' i t ht).trans ?_
    have h:=Finset.single_le_sum (fun j _=>zero_le_one.trans (hC j)) (Finset.mem_univ i)
    unfold R
    linarith
  have hEach (i:I):∃C≥ 0,∀R≥ 1,ballFourierMoment (σ.restrict (A i)) p R≤ C*R^ε:=by
    obtain ⟨X,hX⟩:=imageArc_model hk (γ i.1) (hγ i.1) (P i.1 i.2) σ hR hσR hD hβ hβ1 hdstar hdiam hUP
    change ∃C≥ 0,∀R≥ 1,ballFourierMoment (σ.restrict (halfPieceArc (P i.1 i.2))) p R≤ C*R^ε
    rw [←hX]
    exact hMain X
  choose B hB hMom using hEach
  rw [hSet] at hAE
  exact finitePositiveCover_moment A σ hAE hp hpEven B hB hMom

end
end R543.Actual
