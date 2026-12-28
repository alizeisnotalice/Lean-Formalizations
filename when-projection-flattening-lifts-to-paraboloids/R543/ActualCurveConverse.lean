module

public import R543.ActualFlatArcSlab
public import R543.ActualImageCurve

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 9000000

theorem incompatible_small_powers {c C a b r₀ r₁:ℝ}(hc:0< c)(hC:0≤ C)(hab:a< b)
    (hr₀:0< r₀)(hr₁:0< r₁)
    (H:∀r:ℝ,0< r→ r≤ r₀→ r≤ r₁→ c*r^a≤ C*r^b):False :=by
  let t:=b-a
  have ht:0< t:=sub_pos.mpr hab
  let u:=c/(2*(C+1))
  have hu:0< u:=by unfold u;positivity
  let v:=u^(1/t)
  have hv:0< v:=by unfold v;positivity
  let r:=min r₀ (min r₁ v)
  have hr:0< r:=lt_min hr₀ (lt_min hr₁ hv)
  have hr0:r≤ r₀:=min_le_left _ _
  have hr1:r≤ r₁:=(min_le_right _ _).trans (min_le_left _ _)
  have hrv:r≤ v:=(min_le_right _ _).trans (min_le_right _ _)
  have hV:v^t=u:=by unfold v;rw [←Real.rpow_mul hu.le,one_div_mul_cancel ht.ne',Real.rpow_one]
  have hRt:r^t≤ u:=(Real.rpow_le_rpow hr.le hrv ht.le).trans_eq hV
  have h:=H r hr hr0 hr1
  have he:r^b=r^a*r^t:=by rw [←Real.rpow_add hr];congr 1;unfold t;ring
  rw [he,←mul_assoc,mul_comm C (r^a),mul_assoc] at h
  have hcu:c≤ C*r^t:=(mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hr a)).mp (by simpa [mul_comm c] using h)
  have hUlt:C*u< c:=by
    unfold u
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  exact (not_lt_of_ge ((hcu.trans (mul_le_mul_of_nonneg_left hRt hC)))) hUlt

/-- Failure of full-order spanning gives the same actual Ahlfors one
probability on a one-sided arc for all positive losses below one and all
real finite orders p≥ 1. -/
theorem actual_nonflattening_smooth_arc {n:ℕ}(γ:ℝ→ EVec (n+1)){a b t₀:ℝ}(hab:a< b)
    (hγ:∀j:ℕ,ContDiffOn ℝ j γ (Icc a b))(ht₀:t₀∈Icc a b)
    (hMotion:∃j:ℕ,curveJet γ a b (j+1) t₀≠0)
    (hFail:Submodule.span ℝ (Set.range (fun j:ℕ=>curveJet γ a b (j+1) t₀))≠⊤):
    ∃σ:Measure (EVec (n+1)),IsProbabilityMeasure σ ∧ σ.support⊆γ '' Icc a b ∧
      0< Metric.diam σ.support ∧ actualAhlforsOne σ ∧ uniformlyPerfect σ 16 (1/2) ∧
      ∀ε:ℝ,0< ε→ ε< 1→∀p≥ 1,¬∃K≥ 0,∀R≥ 1,realBallFourierMoment σ p R≤ K*R^ε :=by
  have hNorm:∃θ:EVec (n+1),‖θ‖=1 ∧ ∀j:ℕ,⟪θ,curveJet γ a b (j+1) t₀⟫=0:=by
    by_contra! H
    apply hFail
    apply allNormals_span
    intro θ hθ
    exact H θ hθ
  obtain ⟨θ,hθ,hZ⟩:=hNorm
  obtain ⟨l,r,m,P,hSub,hEnd⟩:=smooth_first_motion_half γ hab hγ ht₀ hMotion
  let σ:=halfArcLaw P
  refine ⟨σ,inferInstance,(halfArcLaw_support_subset P).trans (Set.image_mono hSub),
    halfArcLaw_diam_pos P,halfArcLaw_ahlfors P,halfArcLaw_UP P,?_⟩
  intro ε hε hε1 p hp hMom
  obtain ⟨K,hK,hK'⟩:=hMom
  let M:=⌈p⌉₊+1
  have hM:0< M:=by unfold M;omega
  have hpM:p≤ 2*(M:ℝ):=by
    have h:=Nat.le_ceil p
    unfold M
    push_cast
    linarith
  have hEven:∀R≥ 1,ballFourierMoment σ (2*M) R≤ K*R^ε:=by
    intro R hR
    exact (realMoment_to_even σ hM hpM (zero_le_one.trans hp) (zero_lt_one.trans_le hR)).trans (hK' R hR)
  obtain ⟨z,hz,hMax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    (((hγ 0).continuousOn.sub continuousOn_const).norm : ContinuousOn (fun t=>‖γ t-γ t₀‖) (Icc a b))
  let A:=‖γ z-γ t₀‖
  have hA:0≤ A:=norm_nonneg _
  have hσ:∀ᵐx∂σ,‖x-γ t₀‖≤ A:=by
    have hAE:∀ᵐx∂σ,x∈γ '' Icc a b:=measure_mono_null (compl_subset_compl.mpr ((halfArcLaw_support_subset P).trans (Set.image_mono hSub))) Measure.measure_compl_support
    filter_upwards [hAE] with x hx
    obtain ⟨t,ht,rfl⟩:=hx
    exact hMax ht
  obtain ⟨r₀,hr₀,C,hC,hUpper⟩:=actual_thin_slab_bound σ θ hθ (γ t₀) hA hσ hM hK hEven
  let β:ℝ:=(1-ε)/(2*(M:ℝ))
  have hβ:0< β:=div_pos (sub_pos.mpr hε1) (by positivity)
  let N:=⌈1/β⌉₊+1
  have hN:0< N:=by unfold N;omega
  have hNβ:1/(N:ℝ)< β:=by
    apply (div_lt_iff₀ (by positivity :0<(N:ℝ))).mpr
    have hh:=Nat.le_ceil (1/β)
    have hh':1/β<(N:ℝ):=by unfold N;push_cast;linarith
    have hhh:1<(N:ℝ)*β:=(div_lt_iff₀ hβ).mp hh'
    simpa [mul_comm] using hhh
  obtain ⟨Q,hQ,hPow⟩:=actual_flat_graph_power γ hab hγ ht₀ θ hθ hZ P hSub hEnd N
  obtain ⟨r₁,hr₁,c,hc,hLower⟩:=halfArc_flat_slab_lower P hEnd θ hN hQ hPow
  apply incompatible_small_powers hc hC hNβ hr₀ hr₁
  intro s hs hs0 hs1
  exact (hLower s hs hs1).trans (hUpper s hs hs0)

/-- Nondegenerate UP probabilities are the class of the manuscript:
positive support diameter excludes the vacuous single-atom case. -/
def actualUniversalImageFlattening {d:ℕ}(γ:ℝ→ EVec d)(a b:ℝ):Prop:=
  ∀σ:Measure (EVec d),IsProbabilityMeasure σ→ σ.support⊆γ '' Icc a b→
    0< Metric.diam σ.support→∀D β:ℝ,1< D→0< β→ β< 1→ uniformlyPerfect σ D β→ actualFourierFlattening σ

theorem actual_smooth_curve_flattening_iff (n:ℕ)(hd:2≤ n+1)(γ:ℝ→ EVec (n+1)){a b:ℝ}
    (hab:a< b)(hγ:∀j:ℕ,ContDiffOn ℝ j γ (Icc a b))
    (hMotion:∀t∈Icc a b,∃j:ℕ,curveJet γ a b (j+1) t≠0):
    actualUniversalImageFlattening γ a b ↔
      ∀t∈Icc a b,Submodule.span ℝ (Set.range (fun j:ℕ=>curveJet γ a b (j+1) t))=⊤ :=by
  constructor
  · intro H t ht
    by_contra hFail
    obtain ⟨σ,hσ,hSupp,hDiam,_,hUP,hCounter⟩:=actual_nonflattening_smooth_arc γ hab hγ ht (hMotion t ht) hFail
    obtain ⟨p,hp,K,hK,h⟩:=H σ hσ hSupp hDiam 16 (1/2) (by norm_num) (by norm_num) (by norm_num) hUP (1/2) (by norm_num)
    exact hCounter (1/2) (by norm_num) (by norm_num) p hp ⟨K,hK,h⟩
  · intro H σ hσ hSupp hDiam D β hD hβ hβ1 hUP ε hε
    obtain ⟨k,hk,hFT⟩:=smooth_allJets_finiteType γ hab hγ H
    obtain ⟨p,hp,hEven,hMain⟩:=actual_finite_type_image_flattening n k hd hk hD hβ hβ1 hε
    have hSupp':σ.support⊆⋃i:Fin 1,(fun _=>γ) i '' Icc ((fun _=>a) i) ((fun _=>b) i):=fun x hx=>mem_iUnion.mpr ⟨0,hSupp hx⟩
    obtain ⟨C,hC,h⟩:=hMain 1 (fun _=>γ) (fun _=>a) (fun _=>b) (fun _=>hFT) σ hσ hSupp'
      (Metric.diam σ.support) hDiam le_rfl hUP
    refine ⟨(p:ℝ),by exact_mod_cast hp,C,hC,?_⟩
    intro R hR
    unfold realBallFourierMoment
    simp_rw [Real.rpow_natCast]
    exact h R hR

end
end R543.Actual
