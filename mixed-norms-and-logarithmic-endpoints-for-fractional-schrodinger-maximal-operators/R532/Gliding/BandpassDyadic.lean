module
public import R532.Gliding.BandpassBessel
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform Finset
open scoped Classical ENNReal Topology BigOperators FourierTransform SchwartzMap ContDiff
noncomputable section

theorem glidePaperInverse_norm_bound {α γ κ:ℝ}(hα:0<α){η:ℝ}(hη:0 < |η|)
    (hW:1≤actualLogWeight 0 γ κ (2*Real.pi*η)):
    ‖glidePaperSymbol (-α/2) 0 (-γ) (-κ) η‖^2≤ |η| ^(-α):=by
  let J:=actualJapanese (2*Real.pi*η)
  let W:=actualLogWeight 0 γ κ (2*Real.pi*η)
  have hJ:0<J:=zero_lt_one.trans_le (actualJapanese_ge_one _)
  have hJ':|η|≤J:=by
    have hB:=actualJapanese_abs_le (2*Real.pi*η)
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)] at hB
    refine (le_mul_of_one_le_left (abs_nonneg η) ?_).trans hB
    linarith [Real.pi_gt_three]
  have hWP:0<W:=zero_lt_one.trans_le hW
  have hWInv:actualLogWeight 0 (-γ) (-κ) (2*Real.pi*η)=W⁻¹:=by
    unfold W actualLogWeight
    rw [Real.rpow_zero,Real.rpow_neg (actualLogLevel_pos _ _).le,Real.rpow_neg (actualLogLevel_pos _ _).le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos (actualLogLevel_pos 2 _) γ),ne_of_gt (Real.rpow_pos_of_pos (actualLogLevel_pos 3 _) κ)]
  unfold glidePaperSymbol
  rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hJ.le _) (actualLogWeight_pos _ _ _ _).le),hWInv]
  change (J^(-α/2)*W⁻¹)^2≤_
  rw [mul_pow,← Real.rpow_natCast (J^(-α/2)) 2,← Real.rpow_mul hJ.le]
  have hExp:(-α/2)*((2:ℕ):ℝ)=-α:=by push_cast;ring
  rw [hExp]
  have hWi:W⁻¹≤1:=inv_le_one_of_one_le₀ hW
  calc
    _ ≤ J^(-α)*1:=mul_le_mul_of_nonneg_left (by simpa only [one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr hWP.le) hWi 2) (Real.rpow_nonneg hJ.le _)
    _ ≤ _:=by rw [mul_one];exact Real.rpow_le_rpow_of_nonpos hη hJ' (by linarith)

theorem glideBandpass_zero_high {R S:ℝ}(hR:0<R)(hS:0<S)(hSR:S≤R){η:ℝ}(hη:2*R≤ |η|):
    glideBandpass R S hR hS η=0:=by
  rw [glideBandpass_apply,glideCutoff_zero (by rwa [abs_div,abs_of_pos hR,le_div_iff₀ hR]),
    glideCutoff_zero (by rw [abs_div,abs_of_pos hS,le_div_iff₀ hS];linarith),sub_self,Complex.ofReal_zero]

def glideDyadScale (S:ℝ)(j:ℕ):ℝ:=S*2^j

theorem glideDyadScale_pos {S:ℝ}(hS:0<S)(j:ℕ):0<glideDyadScale S j:=by unfold glideDyadScale;positivity

theorem glideDyadScale_succ (S:ℝ)(j:ℕ):glideDyadScale S (j+1)=2*glideDyadScale S j:=by unfold glideDyadScale;rw [pow_succ];ring

def glideDyadAnnulus (S:ℝ)(j:ℕ):Set ℝ:={η|glideDyadScale S j≤ |η| ∧ |η|≤2*glideDyadScale S j}

theorem glideDyadAnnulus_measurable (S:ℝ)(j:ℕ):MeasurableSet (glideDyadAnnulus S j):=
  (measurableSet_le measurable_const continuous_abs.measurable).inter (measurableSet_le continuous_abs.measurable measurable_const)

theorem glideDyad_cover {S:ℝ}(hS:0<S)(J:ℕ){η:ℝ}(hL:S≤ |η|)(hU:|η| <glideDyadScale S J):
    ∃j∈Finset.range J,η∈glideDyadAnnulus S j:=by
  induction J with
  | zero=>simp [glideDyadScale] at hU;linarith
  | succ J ih=>
    by_cases hb:|η| <glideDyadScale S J
    · obtain ⟨j,hj,hjη⟩:=ih hb
      exact ⟨j,Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self _)),hjη⟩
    · refine ⟨J,Finset.mem_range.mpr (Nat.lt_succ_self _),le_of_not_gt hb,?_⟩
      rw [glideDyadScale_succ] at hU
      exact hU.le

theorem glideDyad_choose {R S:ℝ}(hR:0<R)(hS:0<S)(hSR:S≤R):
    ∃J:ℕ,0<J ∧ 2*R≤glideDyadScale S J ∧ glideDyadScale S J<4*R:=by
  have hT:Tendsto (glideDyadScale S) atTop atTop:=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).const_mul_atTop hS
  have hex:∃j,2*R≤glideDyadScale S j:=(hT.eventually_ge_atTop (2*R)).exists
  let J:=Nat.find hex
  have hJ:2*R≤glideDyadScale S J:=Nat.find_spec hex
  have hp:0<J:=by
    by_contra! h
    have he:J=0:=by omega
    rw [he,glideDyadScale,pow_zero,mul_one] at hJ
    linarith
  have hPrev:glideDyadScale S (J-1)<2*R:=lt_of_not_ge (Nat.find_min hex (by omega))
  refine ⟨J,hp,hJ,?_⟩
  rw [show J=J-1+1 by omega,glideDyadScale_succ]
  linarith

theorem glideDyad_sum {S p:ℝ}(hS:0<S)(hp:0<p)(J:ℕ):
    ∑j∈Finset.range J,(glideDyadScale S j)^p≤(glideDyadScale S J)^p/(2^p-1):=by
  let A:ℝ:=(2:ℝ)^p
  have hA:1<A:=Real.one_lt_rpow (by norm_num) hp
  have hD:0<A-1:=sub_pos.mpr hA
  have H:∀j,(glideDyadScale S j)^p=S^p*A^j:=by
    intro j
    unfold glideDyadScale A
    rw [Real.mul_rpow hS.le (by positivity),← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      mul_comm (j:ℝ) p,Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
  simp_rw [H,← Finset.mul_sum]
  rw [geom_sum_eq (ne_of_gt hA)]
  apply (le_div_iff₀ hD).mpr
  field_simp
  have hP:0≤S^p:=Real.rpow_nonneg hS.le _
  linarith

end
end R532
