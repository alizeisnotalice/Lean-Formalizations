module
public import R604.ActualCurveFinalLower

@[expose] public section
namespace R604
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def lineDimensionLower (n k:ℕ):ℝ:=
  if k=0 then lowerDimensionConstant n 0 2 else if k=1 then curveCriticalConstant n
  else lowerDimensionConstant n k 2/(2:ℝ)^(((k:ℝ)+1)/2-1)

theorem lineDimensionLower_pos {n:ℕ} (hn:0<n) (k:ℕ):0<lineDimensionLower n k:=by
  unfold lineDimensionLower
  split
  · exact lowerDimensionConstant_pos hn (by norm_num)
  · split
    · exact curveCriticalConstant_pos hn
    · exact div_pos (lowerDimensionConstant_pos hn (by norm_num)) (Real.rpow_pos_of_pos (by norm_num) _)

theorem directionalPhi_nonneg {k N:ℕ} (hN:0<N):0≤directionalPhi k N:=by
  unfold directionalPhi
  split
  · norm_num
  · split
    · exact (curve_log_card N hN).1.le
    · positivity

theorem actual_L2_lower_by_dimension (n k N:ℕ) (hN:0<N) (Z:Set (Ambient (n+1)))
    (hRep:∀v∈Z,IsProjectiveRep v) (hDim:hasCoordinateInterior Z k):
    ENNReal.ofReal (lineDimensionLower (n+1) k*directionalPhi k N)≤worstSubsetNorm Z N lineMaximal 2 ∧
    ENNReal.ofReal (lineDimensionLower (n+1) k*directionalPhi k N)≤worstSubsetNorm Z N lineHilbertMaximal 2:=by
  by_cases h0:k=0
  · subst k
    have H:=actual_projective_grid_rate n 0 1 (by norm_num) Z hRep hDim (p:=2) (by norm_num)
    have H1:ENNReal.ofReal (lowerDimensionConstant (n+1) 0 2)≤worstSubsetNorm Z 1 lineMaximal 2:=by simpa using H.1
    have H2:ENNReal.ofReal (lowerDimensionConstant (n+1) 0 2)≤worstSubsetNorm Z 1 lineHilbertMaximal 2:=by simpa using H.2.1
    simp [lineDimensionLower,directionalPhi]
    exact ⟨H1.trans (worstSubsetNorm_mono Z hN _ _),H2.trans (worstSubsetNorm_mono Z hN _ _)⟩
  by_cases h1:k=1
  · subst k
    simpa [lineDimensionLower,directionalPhi] using actual_curve_allN_lower n N hN Z hRep hDim
  have hk:0<k:=Nat.pos_of_ne_zero h0
  have hk2:2≤k:=by omega
  have hk2':2≤(k:ℝ):=by exact_mod_cast hk2
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have H:=actual_projective_card_rates n k N hN hk Z hRep hDim (p:=2) (by norm_num) (by linarith: (2:ℝ)≤(k:ℝ)+1)
  have HE:(((k:ℝ)+1)/2-1)/(k:ℝ)=((k:ℝ)-1)/(2*(k:ℝ)):=by field_simp <;> ring
  simpa only [lineDimensionLower,if_neg h0,if_neg h1,directionalPhi,ENNReal.ofReal_ofNat,HE] using And.intro H.1 H.2.1

/-- Complete literal sharp lower half of Theorem 1.1 for L², with one
positive constant depending only on ambient dimension, including k=0,
the multiscale logarithm for k=1 and all higher-dimensional powers. -/
theorem actual_main_lower_two (n:ℕ):
    ∃c:ℝ,0<c ∧ ∀(k N:ℕ),0<N→∀Z:Set (Ambient (n+1)),
      (∀v∈Z,IsProjectiveRep v) → realDimensionEq Z k→
      ENNReal.ofReal (c*directionalPhi k N)≤worstSubsetNorm Z N lineMaximal 2 ∧
      ENNReal.ofReal (c*directionalPhi k N)≤worstSubsetNorm Z N lineHilbertMaximal 2:=by
  classical
  let C:Finset ℝ:=(Finset.range (n+2)).image (lineDimensionLower (n+1))
  have hC:C.Nonempty:=⟨lineDimensionLower (n+1) 0,Finset.mem_image.mpr ⟨0,by simp, rfl⟩⟩
  let c:=C.min' hC
  have hc:0<c:=by
    obtain ⟨k,hk,hEq⟩:=Finset.mem_image.mp (C.min'_mem hC)
    rw [show c=C.min' hC from rfl,←hEq]
    exact lineDimensionLower_pos (Nat.succ_pos n) _
  refine ⟨c,hc,?_⟩
  intro k N hN Z hRep hDim
  have hk:k≤n+1:=realDimensionEq_le_ambient hDim
  have hkC:lineDimensionLower (n+1) k∈C:=Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩
  have hCk:c≤lineDimensionLower (n+1) k:=C.min'_le _ hkC
  have H:=actual_L2_lower_by_dimension n k N hN Z hRep hDim.1
  have hLE:=ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCk (directionalPhi_nonneg (k:=k) hN))
  exact ⟨hLE.trans H.1,hLE.trans H.2⟩

theorem actual_main_lower_p (n k:ℕ) (hk:2≤k) {p:ℝ} (hp:1<p) (hp2:p<2):
    ∃c:ℝ,0<c ∧ ∀N:ℕ,0<N→∀Z:Set (Ambient (n+1)),
      (∀v∈Z,IsProjectiveRep v) → realDimensionEq Z k→
      ENNReal.ofReal (c*(N:ℝ)^((((k:ℝ)+1)/p-1)/k))≤worstSubsetNorm Z N lineMaximal (ENNReal.ofReal p) ∧
      ENNReal.ofReal (c*(N:ℝ)^((((k:ℝ)+1)/p-1)/k))≤worstSubsetNorm Z N lineHilbertMaximal (ENNReal.ofReal p):=by
  have hk0:0<k:=by omega
  have hp0:0<p:=by linarith
  have hkR:2≤(k:ℝ):=by exact_mod_cast hk
  refine ⟨lowerDimensionConstant (n+1) k p/(2:ℝ)^(((k:ℝ)+1)/p-1),
    div_pos (lowerDimensionConstant_pos (Nat.succ_pos n) hp0) (Real.rpow_pos_of_pos (by norm_num) _),?_⟩
  intro N hN Z hRep hDim
  have H:=actual_projective_card_rates n k N hN hk0 Z hRep hDim.1 hp0 (by linarith)
  exact ⟨H.1,H.2.1⟩

theorem actual_main_lower_weak (n k:ℕ) (hk:0<k):
    ∃c:ℝ,0<c ∧ ∀N:ℕ,0<N→∀Z:Set (Ambient (n+1)),
      (∀v∈Z,IsProjectiveRep v) → realDimensionEq Z k→
      ENNReal.ofReal (c*(N:ℝ))≤worstSubsetWeakOne Z N lineMaximal ∧
      ENNReal.ofReal (c*(N:ℝ))≤worstSubsetWeakOne Z N lineHilbertMaximal:=by
  refine ⟨lowerDimensionConstant (n+1) k 1/(2:ℝ)^k,
    div_pos (lowerDimensionConstant_pos (Nat.succ_pos n) zero_lt_one) (by positivity),?_⟩
  intro N hN Z hRep hDim
  have H:=actual_projective_card_rates n k N hN hk Z hRep hDim.1 (p:=1) zero_lt_one (by linarith [show (0:ℝ)≤k by positivity])
  exact H.2.2

end
end R604
