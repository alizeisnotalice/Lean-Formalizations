module
public import R587.ActualCodingScale
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator

/-- Deterministic stitching bound on an actual good word, derived
from its genuine isolated gap sums and the shared truncated mean. -/
theorem coding_good_H_bound {n k M c K:ℕ}(hk:0  <  k)(hM:0  <  M)
    (p:GapPattern n k)(hp:p.validGaps)
    (μ U G D₀:ℝ)(hμ:0 ≤ μ)(hU:μ ≤ U*(M:ℝ)^2)(hU₀:0 ≤ U)
    (hG:0 ≤ G)(hD:0 ≤ D₀)
    (hwidth:bitWidth n k ≤ (4+K)*M)
    (hdegree:(p.d:ℝ) ≤ D₀*(M:ℝ)^4)
    (hspread:|(p.d:ℝ)-c| ≤ (K:ℝ)*(M:ℝ)^3)
    (hgap:|((p.gaps.map isolatedGapLength).sum:ℝ)-((p.d:ℝ)+1)*μ| ≤ G*(M:ℝ)^5):
    |(markedH hk p.word:ℝ)-((c:ℝ)+1)*μ| ≤ 
      (4*(10+K)*(D₀+2)+G+K*U)*(M:ℝ)^5:=by
  let H:ℝ:=markedH hk p.word
  let S:ℝ:=(p.gaps.map isolatedGapLength).sum
  have hm1:(1:ℝ) ≤ M:=by exact_mod_cast hM
  have hm4:1 ≤ (M:ℝ)^4:=one_le_pow₀ hm1
  have hwidth':(bitWidth n k:ℝ) ≤ (4+K:ℝ)*M:=by exact_mod_cast hwidth
  have hs_int:=gap_stitching_literal p hk hp
  have hs:|H-S| ≤ 4*(6+(bitWidth n k:ℝ))*((p.d:ℝ)+2):=by
    dsimp [H,S]
    exact_mod_cast hs_int
  have hs':|H-S| ≤ 4*(10+K)*(D₀+2)*(M:ℝ)^5:=by
    have h₁:6+(bitWidth n k:ℝ) ≤ (10+K:ℝ)*M:=by nlinarith
    have h₂:(p.d:ℝ)+2 ≤ (D₀+2)*(M:ℝ)^4:=by nlinarith
    calc
      _ ≤ _:=hs
      _ ≤ 4*((10+K:ℝ)*M)*((D₀+2)*(M:ℝ)^4):=by gcongr
      _=_:=by ring
  have ht:|((p.d:ℝ)+1)*μ-((c:ℝ)+1)*μ| ≤ K*U*(M:ℝ)^5:=by
    rw [show ((p.d:ℝ)+1)*μ-((c:ℝ)+1)*μ=((p.d:ℝ)-c)*μ by ring,abs_mul,abs_of_nonneg hμ]
    calc
      _ ≤ ((K:ℝ)*(M:ℝ)^3)*(U*(M:ℝ)^2):=mul_le_mul hspread hU hμ (by positivity)
      _=_:=by ring
  have htriangle:=abs_sub_le H S (((c:ℝ)+1)*μ)
  have htriangle₂:=abs_sub_le S (((p.d:ℝ)+1)*μ) (((c:ℝ)+1)*μ)
  change |H-((c:ℝ)+1)*μ| ≤ _
  change |S-((p.d:ℝ)+1)*μ| ≤ _ at hgap
  calc
    _ ≤ |H-S|+|S-((c:ℝ)+1)*μ|:=htriangle
    _ ≤ |H-S|+(|S-((p.d:ℝ)+1)*μ|+|((p.d:ℝ)+1)*μ-((c:ℝ)+1)*μ|):=
      add_le_add_right htriangle₂ _
    _ ≤ 4*(10+K)*(D₀+2)*(M:ℝ)^5+(G*(M:ℝ)^5+K*U*(M:ℝ)^5):=
      add_le_add hs' (add_le_add hgap ht)
    _=_:=by ring

/-- Uniform rounding for every N above a fixed M^8 budget. The exact
paper's chosen L and α appear in the conclusion, with no rounding
modification or special subsequence of cutoffs. -/
theorem coding_uniform_rounding {k c H M N P₀:ℕ}
    {μ U E C₁ K η:ℝ}
    (hM:0  <  M)(hP:0  <  P₀)(hη:0  <  η)
    (hμ:0 ≤ μ)(hU:μ ≤ U*(M:ℝ)^2)(hU0:0 ≤ U)
    (hE:0 ≤ E)(hC₁:0 ≤ C₁)(hK:0 ≤ K)
    (hk:(k:ℝ) ≤ K*(M:ℝ)^3)(hc:(c:ℝ) ≤ C₁*(M:ℝ)^4)
    (hH:|(H:ℝ)-((c:ℝ)+1)*μ| ≤ E*(M:ℝ)^5)
    (hMlarge:2 ≤ η*M)
    (hPlarge:2*(E+(K+C₁+1)) ≤ η*P₀)
    (hN:((P₀:ℝ)*(K+C₁+1)+(C₁+1)*U)*(M:ℝ)^8 ≤ N):
    0 < chosenL (((c:ℝ)+1)*μ) k c N ∧
    |((integerAlpha H (chosenL (((c:ℝ)+1)*μ) k c N) k c N:ℤ):ℝ)|/(M:ℝ) ≤ η:=by
  let den:ℝ:=K+C₁+1
  let center:ℝ:=((c:ℝ)+1)*μ
  have hm1:(1:ℝ) ≤ M:=by exact_mod_cast hM
  have hm4:1 ≤ (M:ℝ)^4:=one_le_pow₀ hm1
  have hmp:(0:ℝ) < M:=by exact_mod_cast hM
  have hpp:(0:ℝ) < P₀:=by exact_mod_cast hP
  have hpow₃₄:(M:ℝ)^3 ≤ (M:ℝ)^4:=pow_le_pow_right₀ hm1 (by norm_num)
  have hpow₄₅:(M:ℝ)^4 ≤ (M:ℝ)^5:=pow_le_pow_right₀ hm1 (by norm_num)
  have hpow₆₈:(M:ℝ)^6 ≤ (M:ℝ)^8:=pow_le_pow_right₀ hm1 (by norm_num)
  have hden:(k:ℝ)+1+c ≤ den*(M:ℝ)^4:=by
    dsimp [den]
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hpow₃₄)]
  have hcμ:center ≤ (C₁+1)*U*(M:ℝ)^6:=by
    dsimp [center]
    calc
      _ ≤ ((C₁+1)*(M:ℝ)^4)*(U*(M:ℝ)^2):=mul_le_mul (by nlinarith) hU hμ (by positivity)
      _=_:=by ring
  have hNL:((P₀*M^4:ℕ):ℝ)*(k+1+c)+center ≤ N:=by
    push_cast
    calc
      _ ≤ ((P₀:ℝ)*(M:ℝ)^4)*(den*(M:ℝ)^4)+(C₁+1)*U*(M:ℝ)^6:=
        add_le_add (mul_le_mul_of_nonneg_left hden (by positivity)) hcμ
      _ ≤ ((P₀:ℝ)*(M:ℝ)^4)*(den*(M:ℝ)^4)+(C₁+1)*U*(M:ℝ)^8:=
        add_le_add_right (mul_le_mul_of_nonneg_left hpow₆₈ (show 0≤(C₁+1)*U by positivity)) _
      _=((P₀:ℝ)*den+(C₁+1)*U)*(M:ℝ)^8:=by ring
      _ ≤ N:=hN
  have hP₀:0 < P₀*M^4:=Nat.mul_pos hP (Nat.pow_pos hM)
  have hL:=chosenL_ge hNL
  refine ⟨hP₀.trans_le hL,?_⟩
  apply chosenL_good_shift (M:=M) (L₀:=P₀*M^4) hM hP₀ hNL hH
  have hd':(k:ℝ)+1+c ≤ den*(M:ℝ)^5:=
    hden.trans (mul_le_mul_of_nonneg_left hpow₄₅ (by dsimp [den];positivity))
  have Hbudget:(E*(M:ℝ)^5+(k:ℝ)+1+c)/((P₀*M^4:ℕ):ℝ) ≤ η*M/2:=by
    push_cast
    apply (div_le_iff₀ (by positivity)).mpr
    have HH:(E+den)*(M:ℝ)^5 ≤ (η*(P₀:ℝ)/2)*(M:ℝ)^5:=
      mul_le_mul_of_nonneg_right (by dsimp [den];linarith) (by positivity)
    calc
      _ ≤ (E+den)*(M:ℝ)^5:=by linarith [hd']
      _ ≤ _:=HH
      _=_:=by ring
  linarith

end PaperGenerator
end R587
