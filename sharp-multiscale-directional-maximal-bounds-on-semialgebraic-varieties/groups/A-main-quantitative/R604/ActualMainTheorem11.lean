module
public import R604.ActualMainTheoremReceiver
public import R604.HelperHilbertFinalNormReceiver
@[expose] public section
namespace R604
open Set MeasureTheory
open scoped ENNReal
noncomputable section

theorem actual_hilbert_projective_l2_upper (n k:ℕ):
    ∃M:ℕ,1≤M∧∀D N:ℕ,2≤D→1≤N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D k Z→
      worstSubsetNorm Z N lineHilbertMaximal 2≤(M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi k N):=by
  apply actual_hilbert_projective_from_local n k
  obtain ⟨p,C,A,hC,hA,H⟩:=actual_hilbert_augmented_local_norm n k
  exact ⟨p,C,A,hC,hA,fun D N _ S hS E hE hV hN B hB hNorm=>H hS E hE hV hN B hB hNorm⟩

theorem actual_main_strong_below_two (n k:ℕ)(hk:2≤k){p:ℝ}(hp:1<p)(hp2:p<2):
    ∃c:ℝ,∃L H:ℕ,0<c∧1≤L∧1≤H∧∀D N:ℕ,2≤D→1≤N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D k Z→
      let R:=((N:ℝ)^((((k:ℝ)+1)/p-1)/k))
      ENNReal.ofReal (c*R)≤worstSubsetNorm Z N lineMaximal (ENNReal.ofReal p) ∧
      worstSubsetNorm Z N lineMaximal (ENNReal.ofReal p)≤
        ENNReal.ofReal (actualInterpolationRateConstant p 3 ((L:ℝ)*(D:ℝ)^L))*ENNReal.ofReal R ∧
      ENNReal.ofReal (c*R)≤worstSubsetNorm Z N lineHilbertMaximal (ENNReal.ofReal p) ∧
      worstSubsetNorm Z N lineHilbertMaximal (ENNReal.ofReal p)≤
        ENNReal.ofReal (actualInterpolationRateConstant p 400000 ((H:ℝ)*(D:ℝ)^H))*ENNReal.ofReal R:=by
  obtain ⟨c,hc,hLow⟩:=actual_section13_line_lower n k hk hp hp2
  obtain ⟨L,hL,hUp⟩:=actual_line_strong_p_upper n k hk hp hp2
  obtain ⟨H,hH,hHil⟩:=actual_hilbert_p_upper_from_l2 n k hk hp hp2 (actual_hilbert_projective_l2_upper n k)
  exact ⟨c,L,H,hc,hL,hH,fun D N hD hN Z hZ=>⟨(hLow D N hN Z hZ).1,hUp D N hD hN Z hZ,
    (hLow D N hN Z hZ).2,hHil D N hD hN Z hZ⟩⟩

theorem actual_main_weak_linear (n k:ℕ)(hk:0<k):
    ∃c:ℝ,0<c∧∀D N:ℕ,1≤N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D k Z→
      ENNReal.ofReal (c*(N:ℝ))≤worstSubsetWeakOne Z N lineMaximal∧
      worstSubsetWeakOne Z N lineMaximal≤(N:ℝ≥0∞)*3∧
      ENNReal.ofReal (c*(N:ℝ))≤worstSubsetWeakOne Z N lineHilbertMaximal∧
      worstSubsetWeakOne Z N lineHilbertMaximal≤(N:ℝ≥0∞)*400000:=by
  obtain ⟨c,hc,hLow⟩:=actual_section13_line_weak_lower n k hk
  exact ⟨c,hc,fun D N hN Z hZ=>⟨(hLow D N hN Z hZ).1,actual_line_weak_upper n,
    (hLow D N hN Z hZ).2,actual_hilbert_weak_upper n (fun v hv=>projectiveRep_ne_zero (hZ.2.1 v hv))⟩⟩

/-- Complete original Theorem 1.1, the ambient-only two-sided L²
constants for all nonempty projective semialgebraic carriers and every
N, both physical all-radius maxima, with the exact sharp p<2 and weak
linear statements supplied by separate audited declarations below. -/
theorem actual_theorem_1_1 (n:ℕ):
    ∃c:ℝ,∃M:ℕ,0<c∧1≤M∧∀D k N:ℕ,2≤D→1≤N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D k Z→
      ENNReal.ofReal (c*directionalPhi k N)≤worstSubsetNorm Z N lineMaximal 2∧
      worstSubsetNorm Z N lineMaximal 2≤(M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi k N)∧
      ENNReal.ofReal (c*directionalPhi k N)≤worstSubsetNorm Z N lineHilbertMaximal 2∧
      worstSubsetNorm Z N lineHilbertMaximal 2≤(M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi k N):=by
  obtain ⟨c,hc,hLow⟩:=actual_section11_sharp_lower n
  obtain ⟨M,hM,hUp⟩:=actual_main_upper_uniform n (actual_hilbert_projective_l2_upper n)
  exact ⟨c,M,hc,hM,fun D k N hD hN Z hZ=>⟨(hLow D k N hN Z hZ).1,(hUp D k N hD hN Z hZ).1,
    (hLow D k N hN Z hZ).2,(hUp D k N hD hN Z hZ).2⟩⟩
end
end R604
