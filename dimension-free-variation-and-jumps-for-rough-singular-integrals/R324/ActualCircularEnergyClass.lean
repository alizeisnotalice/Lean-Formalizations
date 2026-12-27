module

public import R324.ActualOffsetGeometry
public import R324.ActualAngularSymbolLinearity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import R324.ActualJumpPerturbation

/-! ## R324.ActualOffsetLocalization -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2100000

lemma low_envelope_offset_case {h j k:ℤ}(hh:h < 0)(hj:j < k):
    ((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat)≤2*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let l:ℕ:=(k-j-1).toNat
  let d:=dyadicDistance j (k+h)
  have hl:(l:ℤ)=k-j-1:=Int.toNat_of_nonneg (by omega)
  have hL:((2:ℝ)⁻¹)^l=2*(2:ℝ)^h*(2:ℝ)^(j-(k+h)):=by
    rw [inv_pow,←zpow_natCast,←zpow_neg,hl]
    have he:-(k-j-1)=1+h+(j-(k+h)):=by omega
    rw [he,zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one]
  have hm:((2:ℝ)⁻¹)^l≤2*(2:ℝ)^h*(2:ℝ)^d:=by
    rw [hL]
    exact mul_le_mul_of_nonneg_left (dyadic_signed_le_distance j (k+h)) (by positivity)
  have he:=ENNReal.ofReal_le_ofReal hm
  rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

lemma low_envelope_offset_other {h j k:ℤ}(hh:h < 0)(hj:k ≤ j):
    1≤2*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let d:=dyadicDistance j (k+h)
  have hd:h+(d:ℤ)≥0:=by unfold d dyadicDistance;omega
  have hR:1≤(2:ℝ)^h*(2:ℝ)^d:=by
    rw [←zpow_natCast,←zpow_add₀ (by norm_num)]
    exact one_le_zpow₀ (by norm_num) hd
  have hm:1≤2*(2:ℝ)^h*(2:ℝ)^d:=by nlinarith only [mul_le_mul_of_nonneg_left hR (by norm_num:0≤(2:ℝ))]
  have he:=ENNReal.ofReal_le_ofReal hm
  rw [ENNReal.ofReal_one,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

lemma high_envelope_offset_case {h j k:ℤ}(hh:0 ≤ h)(hj:k ≤ j):
    annularHighRatio^((j-k).toNat)≤ ENNReal.ofReal (qReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let l:ℕ:=(j-k).toNat
  let d:=dyadicDistance j (k+h)
  have hl:(l:ℤ)=j-k:=Int.toNat_of_nonneg (by omega)
  have hL:qReal^l=qReal^h*qReal^(j-(k+h)):=by
    rw [←zpow_natCast,←zpow_add₀ qReal_pos.ne',hl]
    congr 1
    omega
  have hm:qReal^l≤ qReal^h*(2:ℝ)^d:=by
    rw [hL]
    exact mul_le_mul_of_nonneg_left (qReal_signed_le_distance j (k+h)) (zpow_nonneg qReal_pos.le h)
  have he:=ENNReal.ofReal_le_ofReal hm
  rw [ENNReal.ofReal_pow qReal_pos.le,ENNReal.ofReal_mul (zpow_nonneg qReal_pos.le h),
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

lemma high_envelope_offset_other {h j k:ℤ}(hh:0 ≤ h)(hj:j < k):
    1≤ ENNReal.ofReal (qReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let d:=dyadicDistance j (k+h)
  have hd:h ≤ (d:ℤ):=by unfold d dyadicDistance;omega
  have hq:qReal^h≥((2:ℝ)⁻¹)^h:=by
    rw [←Int.toNat_of_nonneg hh,zpow_natCast,zpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by simpa using qReal_ge_half) _
  have hR:1≤ qReal^h*(2:ℝ)^d:=by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (by positivity))
    rw [inv_zpow,←zpow_neg,←zpow_natCast,←zpow_add₀ (by norm_num)]
    exact one_le_zpow₀ (by norm_num) (by omega)
  have he:=ENNReal.ofReal_le_ofReal hR
  rw [ENNReal.ofReal_one,ENNReal.ofReal_mul (zpow_nonneg qReal_pos.le h),
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

/-- Given true annular low, uniform and high envelopes at center k,
transport to the offset center k+h with at most dyadic linear growth. -/
theorem dyadic_envelope_transport (a:ℤ→ℝ≥0∞)(A:ℝ≥0∞)(m:ℕ)(k h j:ℤ)
    (hU:∀j,a j≤ A)
    (hL:∀j,j < k→a j≤ A*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat))
    (hR:∀j,k ≤ j→a j≤((2:ℝ≥0∞)^m*A)*annularHighRatio^((j-k).toNat)):
    a j≤2*A*offsetFactor m h*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  by_cases hNeg:h < 0
  · rw [offsetFactor,if_pos hNeg]
    rw [show 2*A*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h)=
      A*(2*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h)) by ring]
    by_cases hj:j < k
    · exact (hL j hj).trans (mul_le_mul_right (low_envelope_offset_case hNeg hj) _)
    · exact (hU j).trans (by simpa only [mul_one] using mul_le_mul_right (low_envelope_offset_other hNeg (le_of_not_gt hj)) A)
  · have h0:0 ≤ h:=le_of_not_gt hNeg
    rw [offsetFactor,if_neg hNeg]
    by_cases hm:h < ((3*m:ℕ):ℤ)
    · rw [if_pos hm,mul_one]
      refine (hU j).trans ?_
      have h1:1≤(2:ℝ≥0∞)^dyadicDistance j (k+h):=one_le_pow₀ (by norm_num)
      calc
        A≤2*A:=le_mul_of_one_le_left' (by norm_num)
        _≤_:=le_mul_of_one_le_right' h1
    · rw [if_neg hm]
      have hE:2*A*((2:ℝ≥0∞)^m*ENNReal.ofReal (qReal^h))*(2:ℝ≥0∞)^dyadicDistance j (k+h)=
        2*(((2:ℝ≥0∞)^m*A)*(ENNReal.ofReal (qReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h))):=by ring
      rw [hE]
      refine le_trans ?_ (le_mul_of_one_le_left' (by norm_num))
      by_cases hj:k ≤ j
      · exact (hR j hj).trans (mul_le_mul_right (high_envelope_offset_case h0 hj) _)
      · exact (hU j).trans (by
          have hP:1≤(2:ℝ≥0∞)^m:=one_le_pow₀ (by norm_num)
          have hQ:=high_envelope_offset_other h0 (lt_of_not_ge hj)
          calc
            A≤(2:ℝ≥0∞)^m*A:=le_mul_of_one_le_left' hP
            _≤_:=le_mul_of_one_le_right' hQ)
end
end R324

end

/-! ## R324.ActualLocalizedAnnularSymbol -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2100000

def localizedAnnularSymbol (K:Circle→ℂ)(j h:ℤ)(ξ:Plane):ℂ:=
  actualAnnularSymbol K ((2:ℝ)^j) ξ*(heatPhiDiff (j-h) ξ:ℂ)

theorem actual_localized_annular_symbol_bound {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:annularL1 K≤ A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*A){ξ:Plane}(hξ:0<‖ξ‖){k:ℤ}
    (hC:1≤ frequencySize k ξ∧frequencySize k ξ<2)(j h:ℤ):
    ENNReal.ofReal ‖localizedAnnularSymbol K j h ξ‖≤16*A*offsetFactor m h*((2:ℝ≥0∞)⁻¹)^dyadicDistance j (k+h):=by
  let d:=dyadicDistance j (k+h)
  have hEnv:=dyadic_envelope_transport (fun j=>ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖) A m k h j
    (fun j=>(annularSymbol_uniform hmK hK hξ).trans hLA)
    (fun j hj=>(annularSymbol_relative_low hmK hK hZero hξ hC.2 hj).trans (mul_le_mul_left hLA _))
    (fun j hj=>(annularSymbol_relative_high hmK hK hξ hC.1 hj).trans (mul_le_mul_left hAtom _))
  have hD:dyadicDistance (j-h) k=d:=by unfold d dyadicDistance;ring_nf
  have hDiff:=ENNReal.ofReal_le_ofReal (heatPhiDiff_geometric hξ hC (j-h))
  rw [hD,ENNReal.ofReal_mul (by norm_num:0≤(8:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat] at hDiff
  unfold localizedAnnularSymbol
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (heatPhiDiff_nonneg _ _),ENNReal.ofReal_mul (norm_nonneg _)]
  refine (mul_le_mul' hEnv hDiff).trans_eq ?_
  rw [two_mul d,pow_add,←ENNReal.inv_pow]
  have hCancel:(2:ℝ≥0∞)^d*((2:ℝ≥0∞)^d)⁻¹=1:=
    ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  calc
    _=16*A*offsetFactor m h*((2:ℝ≥0∞)^d*((2:ℝ≥0∞)^d)⁻¹)*((2:ℝ≥0∞)^d)⁻¹:=by ring
    _=_:=by rw [hCancel,mul_one,ENNReal.inv_pow]

lemma localizedAnnularSymbol_zero {K:Circle→ℂ}(j h:ℤ):localizedAnnularSymbol K j h 0=0:=by
  unfold localizedAnnularSymbol heatPhiDiff heatPhi frequencySize
  simp
end
end R324

end

/-! ## R324.ActualCenteredGeometricBudget -/

@[expose] public section
namespace R324
open Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000
def halfGeom:ℝ≥0∞:=(2:ℝ≥0∞)⁻¹
lemma halfGeom_le_one:halfGeom≤1:=by unfold halfGeom;norm_num
lemma halfGeom_sum:(1-halfGeom)⁻¹=2:=by unfold halfGeom;norm_num
lemma halfGeom_pow_le {m n:ℕ}(h:m ≤ n):halfGeom^n≤ halfGeom^m:=
  pow_le_pow_right_of_le_one' halfGeom_le_one h

theorem centered_geometric_sum (a:ℤ→ℝ≥0∞)(B:ℝ≥0∞)(c:ℤ)(S:Finset ℤ)
    (ha:∀j,a j≤ B*halfGeom^dyadicDistance j c):
    ∑j∈S,a j≤4*B:=by
  have hh:=dyadic_two_tail_sum a S c B B halfGeom
    (fun j hj=>by
      refine (ha j).trans (mul_le_mul_right ?_ _)
      rw [distance_low hj.le]
      exact halfGeom_pow_le (by omega))
    (fun j hj=>by simpa [distance_high hj] using ha j)
  exact hh.trans_eq (by rw [halfGeom_sum];ring)

theorem centered_geometric_right (a:ℤ→ℝ≥0∞)(B:ℝ≥0∞){c k:ℤ}(hk:c ≤ k)(S:Finset ℤ)
    (ha:∀j,a j≤ B*halfGeom^dyadicDistance j c):
    ∑j∈S.filter (fun j=>k ≤ j),a j≤2*B*halfGeom^dyadicDistance k c:=by
  have h:=dyadic_high_sum a S k (B*halfGeom^dyadicDistance k c) halfGeom (fun j hj=>by
    refine (ha j).trans_eq ?_
    rw [distance_high hk,distance_high (hk.trans hj),show (j-c).toNat=(k-c).toNat+(j-k).toNat by omega,pow_add,mul_assoc])
  have he:S.filter (fun j=>k ≤ j)=S.filter (fun j=>¬j < k):=by ext j;simp
  rw [he]
  exact h.trans_eq (by rw [halfGeom_sum];ring)

theorem centered_geometric_left (a:ℤ→ℝ≥0∞)(B:ℝ≥0∞){c k:ℤ}(hk:k ≤ c)(S:Finset ℤ)
    (ha:∀j,a j≤ B*halfGeom^dyadicDistance j c):
    ∑j∈S.filter (fun j=>j < k),a j≤2*B*halfGeom^dyadicDistance k c:=by
  have h:=dyadic_low_sum a S k (B*halfGeom^dyadicDistance k c) (fun j hj=>by
    refine (ha j).trans ?_
    rw [distance_low hk,distance_low (hj.le.trans hk),show (c-j).toNat=(c-k).toNat+(k-j-1).toNat+1 by omega,pow_add,pow_add,mul_assoc]
    have hh:halfGeom^((c-k).toNat+(k-j-1).toNat)*halfGeom^1≤ halfGeom^((c-k).toNat+(k-j-1).toNat):=mul_le_of_le_one_right' (by simpa using halfGeom_le_one)
    rw [pow_add] at hh
    exact (show B*(halfGeom^((c-k).toNat)*(halfGeom^((k-j-1).toNat)*halfGeom^1))≤ B*halfGeom^((c-k).toNat)*halfGeom^((k-j-1).toNat) by
      calc
        _=B*(halfGeom^((c-k).toNat)*halfGeom^((k-j-1).toNat)*halfGeom^1):=by ring
        _≤ B*(halfGeom^((c-k).toNat)*halfGeom^((k-j-1).toNat)):=mul_le_mul_right hh B
        _=_:=by ring))
  exact h.trans_eq (by ring)

/-- Cumulative frequency split, with arbitrary holes in the finite scale
set. Each boundary error decays around its true frequency center. -/
theorem centered_geometric_boundary (a:ℤ→ℝ≥0∞)(B:ℝ≥0∞)(c k:ℤ)(S:Finset ℤ)
    (p q:ℝ≥0∞)(hp:p≤1)(hq:q≤1)
    (hPL:k ≤ c→p≤2*halfGeom^(2*dyadicDistance k c))
    (hQR:c ≤ k→q≤2*halfGeom^(2*dyadicDistance k c))
    (ha:∀j,a j≤ B*halfGeom^dyadicDistance j c):
    p*(∑j∈S.filter (fun j=>k ≤ j),a j)+q*(∑j∈S.filter (fun j=>j < k),a j)≤
      10*B*halfGeom^dyadicDistance k c:=by
  let d:=dyadicDistance k c
  have hPow:halfGeom^(2*d)≤ halfGeom^d:=halfGeom_pow_le (by omega)
  have hG:=centered_geometric_sum a B c S ha
  have hL:(∑j∈S.filter (fun j=>j < k),a j)≤4*B:=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hG
  have hR:(∑j∈S.filter (fun j=>k ≤ j),a j)≤4*B:=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hG
  by_cases hk:k ≤ c
  · have hL2:=centered_geometric_left a B hk S ha
    calc
      _≤(2*halfGeom^(2*d))*(4*B)+1*(2*B*halfGeom^d):=add_le_add (mul_le_mul' (hPL hk) hR) (mul_le_mul' hq hL2)
      _≤(2*halfGeom^d)*(4*B)+1*(2*B*halfGeom^d):=add_le_add_left (mul_le_mul_left (mul_le_mul_right hPow _) _) _
      _=_:=by ring
  · have hk':c ≤ k:=le_of_lt (lt_of_not_ge hk)
    have hR2:=centered_geometric_right a B hk' S ha
    calc
      _≤1*(2*B*halfGeom^d)+(2*halfGeom^(2*d))*(4*B):=add_le_add (mul_le_mul' hp hR2) (mul_le_mul' (hQR hk') hL)
      _≤1*(2*B*halfGeom^d)+(2*halfGeom^d)*(4*B):=add_le_add_right (mul_le_mul_left (mul_le_mul_right hPow _) _) _
      _=_:=by ring
end
end R324

end

/-! ## R324.ActualHeatBoundarySymbol -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma heatPhi_left_geometric {c:ℤ}{ξ:Plane}(hC:frequencySize c ξ<2){j:ℤ}(hj:j ≤ c):
    1-heatPhi j ξ≤2*((2:ℝ)⁻¹)^(2*dyadicDistance j c):=by
  let l:=dyadicDistance j c
  have hL:(l:ℤ)=c-j:=by rw [show l=(c-j).toNat from distance_low hj,Int.toNat_of_nonneg (by omega)]
  have hE:frequencySize j ξ=(2:ℝ)⁻¹^l*frequencySize c ξ:=by
    rw [frequencySize_from_center j c ξ,show j-c=-(l:ℤ) by omega,zpow_neg,zpow_natCast,inv_pow]
  have hU:frequencySize j ξ≤2*((2:ℝ)⁻¹)^l:=by
    rw [hE]
    exact (mul_le_mul_of_nonneg_left hC.le (by positivity)).trans_eq (mul_comm _ _)
  refine (one_sub_heatPhi_low j ξ).trans ?_
  have hh:=pow_le_pow_left₀ (frequencySize_nonneg _ _) hU 2
  calc
    _≤(2*((2:ℝ)⁻¹)^l)^2/2:=div_le_div_of_nonneg_right hh (by norm_num)
    _=_:=by rw [mul_pow,←pow_mul,mul_comm l 2];ring
lemma heatPhi_right_geometric {c:ℤ}{ξ:Plane}(hξ:0<‖ξ‖)(hC:1≤ frequencySize c ξ){j:ℤ}(hj:c ≤ j):
    heatPhi j ξ≤2*((2:ℝ)⁻¹)^(2*dyadicDistance j c):=by
  let l:=dyadicDistance j c
  have hL:(l:ℤ)=j-c:=by rw [show l=(j-c).toNat from distance_high hj,Int.toNat_of_nonneg (by omega)]
  have hE:frequencySize j ξ=(2:ℝ)^l*frequencySize c ξ:=by
    rw [frequencySize_from_center j c ξ,←hL,zpow_natCast]
  have hLo:(2:ℝ)^l≤ frequencySize j ξ:=by
    rw [hE]
    exact le_mul_of_one_le_right (by positivity) hC
  refine (heatPhi_high j hξ).trans ?_
  calc
    _≤2/((2:ℝ)^l)^2:=div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) hLo 2)
    _=2*((2:ℝ)⁻¹)^(2*l):=by rw [←pow_mul,div_eq_mul_inv,←inv_pow,mul_comm l 2]
def localizedTotalSymbol (K:Circle→ℂ)(S:Finset ℤ)(h:ℤ)(ξ:Plane):ℂ:=
  ∑j∈S,localizedAnnularSymbol K j h ξ
def localizedTailSymbol (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(ξ:Plane):ℂ:=
  ∑j∈S.filter (fun j=>l ≤ j),localizedAnnularSymbol K j h ξ
def localizedBoundarySymbol (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(ξ:Plane):ℂ:=
  localizedTailSymbol K S h l ξ-(heatPhi (l-h) ξ:ℂ)*localizedTotalSymbol K S h ξ

lemma localizedBoundarySymbol_bound (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(ξ:Plane):
    ENNReal.ofReal ‖localizedBoundarySymbol K S h l ξ‖≤
      ENNReal.ofReal (1-heatPhi (l-h) ξ)*(∑j∈S.filter (fun j=>l ≤ j),ENNReal.ofReal ‖localizedAnnularSymbol K j h ξ‖)+
      ENNReal.ofReal (heatPhi (l-h) ξ)*(∑j∈S.filter (fun j=>j < l),ENNReal.ofReal ‖localizedAnnularSymbol K j h ξ‖):=by
  let p:=heatPhi (l-h) ξ
  let T:=localizedTailSymbol K S h l ξ
  let L:=∑j∈S.filter (fun j=>j < l),localizedAnnularSymbol K j h ξ
  have he:T+L=localizedTotalSymbol K S h ξ:=by
    unfold T L localizedTailSymbol localizedTotalSymbol
    have hEq:S.filter (fun j=>l ≤ j)=S.filter (fun j=>¬j < l):=by ext j;simp
    rw [hEq,add_comm,Finset.sum_filter_add_sum_filter_not]
  have hE:localizedBoundarySymbol K S h l ξ=((1:ℂ)-(p:ℂ))*T-(p:ℂ)*L:=by
    unfold localizedBoundarySymbol
    change T-(p:ℂ)*localizedTotalSymbol K S h ξ=_
    rw [←he]
    ring
  rw [hE]
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
  rw [norm_mul,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (heatPhi_le_one _ _)),abs_of_pos (heatPhi_pos _ _),
    ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr (heatPhi_le_one _ _)) (norm_nonneg _))
      (mul_nonneg (heatPhi_pos _ _).le (norm_nonneg _)),
    ENNReal.ofReal_mul (sub_nonneg.mpr (heatPhi_le_one _ _)),ENNReal.ofReal_mul (heatPhi_pos _ _).le]
  apply add_le_add
  · apply mul_le_mul_right
    unfold T localizedTailSymbol
    exact (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans_eq (ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _))
  · apply mul_le_mul_right
    unfold L
    exact (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans_eq (ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _))

theorem actual_localized_boundary_geometric (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(ξ:Plane){c:ℤ}(hξ:0<‖ξ‖)
    (hC:1≤ frequencySize c ξ∧frequencySize c ξ<2)(B:ℝ≥0∞)
    (hB:∀j,ENNReal.ofReal ‖localizedAnnularSymbol K j h ξ‖≤ B*halfGeom^dyadicDistance j (c+h)):
    ENNReal.ofReal ‖localizedBoundarySymbol K S h l ξ‖≤10*B*halfGeom^dyadicDistance l (c+h):=by
  refine (localizedBoundarySymbol_bound K S h l ξ).trans ?_
  apply centered_geometric_boundary _ B (c+h) l S _ _
  · exact ENNReal.ofReal_le_one.mpr (by linarith [(heatPhi_pos (l-h) ξ).le])
  · exact ENNReal.ofReal_le_one.mpr (heatPhi_le_one _ _)
  · intro hl
    have he:dyadicDistance (l-h) c=dyadicDistance l (c+h):=by unfold dyadicDistance;ring_nf
    have hh:=ENNReal.ofReal_le_ofReal (heatPhi_left_geometric hC.2 (show l-h ≤ c by omega))
    rw [he,ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat] at hh
    exact hh
  · intro hl
    have he:dyadicDistance (l-h) c=dyadicDistance l (c+h):=by unfold dyadicDistance;ring_nf
    have hh:=ENNReal.ofReal_le_ofReal (heatPhi_right_geometric hξ hC.1 (show c ≤ l-h by omega))
    rw [he,ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat] at hh
    exact hh
  · exact hB
end
end R324

end

/-! ## R324.ActualOffsetSymbolBudgets -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem actual_localized_total_symbol_bound {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:annularL1 K≤ A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*A)(S:Finset ℤ)(h:ℤ)(ξ:Plane):
    ENNReal.ofReal ‖localizedTotalSymbol K S h ξ‖≤64*A*offsetFactor m h:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [localizedTotalSymbol,localizedAnnularSymbol_zero]
  have hξp:0<‖ξ‖:=norm_pos_iff.mpr hξ
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (2*π*‖ξ‖) (by positivity)
  have hC:1≤ frequencySize k ξ∧frequencySize k ξ<2:=⟨hk1,hk2⟩
  unfold localizedTotalSymbol
  refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  have hh:=centered_geometric_sum (fun j=>ENNReal.ofReal ‖localizedAnnularSymbol K j h ξ‖)
    (16*A*offsetFactor m h) (k+h) S (fun j=>actual_localized_annular_symbol_bound hmK hK hZero m A hLA hAtom hξp hC j h)
  exact hh.trans_eq (by ring)

theorem actual_localized_boundary_squared_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:annularL1 K≤ A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*A)(S L:Finset ℤ)(h:ℤ)(ξ:Plane):
    ∑l∈L,ENNReal.ofReal (‖localizedBoundarySymbol K S h l ξ‖^2)≤(320*A*offsetFactor m h)^2:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [localizedBoundarySymbol,localizedTotalSymbol,localizedTailSymbol,localizedAnnularSymbol_zero]
  have hξp:0<‖ξ‖:=norm_pos_iff.mpr hξ
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (2*π*‖ξ‖) (by positivity)
  have hC:1≤ frequencySize k ξ∧frequencySize k ξ<2:=⟨hk1,hk2⟩
  let B:=16*A*offsetFactor m h
  have hP:∀l,ENNReal.ofReal (‖localizedBoundarySymbol K S h l ξ‖^2)≤(10*B)^2*halfGeom^dyadicDistance l (k+h):=by
    intro l
    have hh:=actual_localized_boundary_geometric K S h l ξ hξp hC B
      (fun j=>actual_localized_annular_symbol_bound hmK hK hZero m A hLA hAtom hξp hC j h)
    have h2:=pow_le_pow_left' hh 2
    rw [←ENNReal.ofReal_pow (norm_nonneg _),mul_pow,←pow_mul,mul_comm (dyadicDistance l (k+h)) 2] at h2
    exact h2.trans (mul_le_mul_right (halfGeom_pow_le (by omega)) _)
  have hh:=centered_geometric_sum _ ((10*B)^2) (k+h) L hP
  exact hh.trans_eq (by unfold B;ring)
end
end R324

end

/-! ## R324.ActualLocalizedAnnulusOperators -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2100000

def heatDifference (j:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  heatConvolution (heatScale j) f x-heatConvolution (heatScale (j+1)) f x
def localizedAnnulusOperator (K:Circle→ℂ)(j h:ℤ)(f:Plane→ℂ):Plane→ℂ:=
  dyadicAnnulusOperator K j (heatDifference (j-h) f)
def localizedTotalOperator (K:Circle→ℂ)(S:Finset ℤ)(h:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑j∈S,localizedAnnulusOperator K j h f x
def localizedTailOperator (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑j∈S.filter (fun j=>l ≤ j),localizedAnnulusOperator K j h f x
def localizedBoundaryOperator (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  localizedTailOperator K S h l f x-heatConvolution (heatScale (l-h)) (localizedTotalOperator K S h f) x

lemma FourierFunctionClass.heatDifference (j:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    FourierFunctionClass (heatDifference j f):=(hf.heat _).sub (hf.heat _)
lemma FourierFunctionClass.localizedAnnulus {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(j h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (localizedAnnulusOperator K j h f):=
  (hf.heatDifference (j-h)).annulus hmK hK j
lemma FourierFunctionClass.localizedTotal {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (localizedTotalOperator K S h f):=
  FourierFunctionClass.sum S _ (fun j _=>hf.localizedAnnulus hmK hK j h)
lemma FourierFunctionClass.localizedTail {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h l:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (localizedTailOperator K S h l f):=
  hf.localizedTotal hmK hK (S.filter (fun j=>l ≤ j)) h
lemma FourierFunctionClass.localizedBoundary {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h l:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (localizedBoundaryOperator K S h l f):=
  (hf.localizedTail hmK hK S h l).sub ((hf.localizedTotal hmK hK S h).heat (heatScale (l-h)))

lemma actual_heatDifference_fourier (j:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (heatDifference j f) ξ=(heatPhiDiff j ξ:ℂ)*𝓕 f ξ:=by
  unfold heatDifference
  rw [actual_fourier_sub (hf.heat _).integrable (hf.heat _).integrable]
  simp_rw [heatConvolution_eq_shift,actual_shiftConvolution_fourier (planeGaussian _) measurable_const (integrable_const _) measurable_id hf.continuous.measurable hf.integrable]
  change gaussianMultiplier (heatScale j) ξ*𝓕 f ξ-gaussianMultiplier (heatScale (j+1)) ξ*𝓕 f ξ=_
  rw [heatPhi_eq_multiplier,heatPhi_eq_multiplier]
  unfold heatPhiDiff
  push_cast
  ring
local instance : SigmaFinite annulusParamMeasure:=by unfold annulusParamMeasure;infer_instance
lemma actual_localizedAnnulus_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(j h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (localizedAnnulusOperator K j h f) ξ=localizedAnnularSymbol K j h ξ*𝓕 f ξ:=by
  unfold localizedAnnulusOperator dyadicAnnulusOperator
  rw [actual_shiftConvolution_fourier annulusParamMeasure (annulusWeight_measurable hmK) (annulusWeight_integrable hmK hK)
    (annulusShift_measurable _) (hf.heatDifference _).continuous.measurable (hf.heatDifference _).integrable,actual_heatDifference_fourier _ hf]
  unfold localizedAnnularSymbol actualAnnularSymbol;ring

lemma actual_localizedTotal_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (localizedTotalOperator K S h f) ξ=localizedTotalSymbol K S h ξ*𝓕 f ξ:=by
  unfold localizedTotalOperator localizedTotalSymbol
  rw [actual_fourier_sum S _ (fun j _=>(hf.localizedAnnulus hmK hK j h).integrable)]
  simp_rw [actual_localizedAnnulus_fourier hmK hK _ h hf ξ]
  rw [Finset.sum_mul]
lemma actual_localizedTail_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h l:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (localizedTailOperator K S h l f) ξ=localizedTailSymbol K S h l ξ*𝓕 f ξ:=
  actual_localizedTotal_fourier hmK hK (S.filter (fun j=>l ≤ j)) h hf ξ
lemma actual_localizedBoundary_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h l:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (localizedBoundaryOperator K S h l f) ξ=localizedBoundarySymbol K S h l ξ*𝓕 f ξ:=by
  unfold localizedBoundaryOperator
  rw [actual_fourier_sub (hf.localizedTail hmK hK S h l).integrable ((hf.localizedTotal hmK hK S h).heat _).integrable,
    actual_localizedTail_fourier hmK hK S h l hf ξ]
  rw [heatConvolution_eq_shift,actual_shiftConvolution_fourier _ measurable_const (integrable_const _) measurable_id
    (hf.localizedTotal hmK hK S h).continuous.measurable (hf.localizedTotal hmK hK S h).integrable,
    actual_localizedTotal_fourier hmK hK S h hf ξ]
  change localizedTailSymbol K S h l ξ*𝓕 f ξ-gaussianMultiplier (heatScale (l-h)) ξ*(localizedTotalSymbol K S h ξ*𝓕 f ξ)=_
  rw [heatPhi_eq_multiplier]
  unfold localizedBoundarySymbol
  ring
end
end R324

end

/-! ## R324.ActualLocalizedL2Budgets -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 1700000

theorem actual_localized_total_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:annularL1 K≤ A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*A)(S:Finset ℤ)(h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):
    (∫⁻x,ENNReal.ofReal (‖localizedTotalOperator K S h f x‖^2))≤
      (64*A*offsetFactor m h)^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  rw [fourierFunction_parseval (hf.localizedTotal hmK hK S h),fourierFunction_parseval hf]
  simp_rw [actual_localizedTotal_fourier hmK hK S h hf,norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  let F:Plane→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖𝓕 f ξ‖^2)
  have hmF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  rw [←lintegral_const_mul _ hmF]
  apply lintegral_mono
  intro ξ
  rw [←mul_pow,←mul_pow]
  change ENNReal.ofReal (‖localizedTotalSymbol K S h ξ‖^2)*F ξ≤(64*A*offsetFactor m h)^2*F ξ
  apply mul_le_mul_left
  rw [ENNReal.ofReal_pow (norm_nonneg _)]
  exact pow_le_pow_left' (actual_localized_total_symbol_bound hmK hK hZero m A hLA hAtom S h ξ) 2

theorem actual_localized_boundary_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:annularL1 K≤ A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*A)(S L:Finset ℤ)(h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):
    ∑l∈L,∫⁻x,ENNReal.ofReal (‖localizedBoundaryOperator K S h l f x‖^2)≤
      (320*A*offsetFactor m h)^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  have hP:∀l,(∫⁻x,ENNReal.ofReal (‖localizedBoundaryOperator K S h l f x‖^2))=
      ∫⁻ξ,ENNReal.ofReal (‖𝓕 (localizedBoundaryOperator K S h l f) ξ‖^2):=
    fun l=>fourierFunction_parseval (hf.localizedBoundary hmK hK S h l)
  simp_rw [hP]
  have hm:∀l,Measurable (fun ξ=>ENNReal.ofReal (‖𝓕 (localizedBoundaryOperator K S h l f) ξ‖^2)):=fun l=>
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner (hf.localizedBoundary hmK hK S h l).integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  rw [←lintegral_finsetSum L (fun l _=>hm l),fourierFunction_parseval hf]
  simp_rw [actual_localizedBoundary_fourier hmK hK S h _ hf,norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  let F:Plane→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖𝓕 f ξ‖^2)
  have hmF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  rw [←lintegral_const_mul _ hmF]
  apply lintegral_mono
  intro ξ
  change (∑l∈L,ENNReal.ofReal (‖localizedBoundarySymbol K S h l ξ‖^2)*F ξ)≤_
  rw [←Finset.sum_mul]
  rw [←mul_pow,←mul_pow]
  exact mul_le_mul_left (actual_localized_boundary_squared_sum hmK hK hZero m A hLA hAtom S L h ξ) _
end
end R324

end

/-! ## R324.ActualLocalizedJumpL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma offsetFactor_positive (m:ℕ)(h:ℤ):0<offsetFactor m h:=by
  unfold offsetFactor
  split_ifs
  · exact ENNReal.ofReal_pos.mpr (by positivity)
  · exact zero_lt_one
  · exact pos_iff_ne_zero.mpr (mul_ne_zero (by positivity) (ne_of_gt (ENNReal.ofReal_pos.mpr (zpow_pos qReal_pos _))))
lemma offsetFactor_finite (m:ℕ)(h:ℤ):offsetFactor m h≠⊤:=by
  unfold offsetFactor
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.one_ne_top
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ENNReal.ofReal_ne_top

def offsetCost (m:ℕ)(A:ℝ)(h:ℤ):ℝ:=A*(offsetFactor m h).toReal
lemma offsetCost_pos (m:ℕ){A:ℝ}(hA:0<A)(h:ℤ):0<offsetCost m A h:=
  mul_pos hA (ENNReal.toReal_pos (ne_of_gt (offsetFactor_positive _ _)) (offsetFactor_finite _ _))
lemma offsetCost_ofReal (m:ℕ){A:ℝ}(hA:0≤ A)(h:ℤ):ENNReal.ofReal (offsetCost m A h)=ENNReal.ofReal A*offsetFactor m h:=by
  unfold offsetCost
  rw [ENNReal.ofReal_mul hA,ENNReal.ofReal_toReal (offsetFactor_finite _ _)]

theorem actual_localized_tail_jump_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S:Finset ℤ)(h:ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>localizedTailOperator K S h (l i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal ((6000*offsetCost m A h*J)^2):=by
  let C:=offsetCost m A h
  have hC:0<C:=offsetCost_pos m hA h
  let g:=localizedTotalOperator K S h f
  have hg:FourierFunctionClass g:=hf.localizedTotal hmK hK S h
  let t:Time N→ℝ≥0:=fun i=>heatScale (l i-h)
  have ht:Monotone t:=fun i j hij=>heatScale_mono (sub_le_sub_right (hl.monotone hij) h)
  let a:Plane→Time N→ℂ:=fun x i=>heatConvolution (t i) g x
  let b:Plane→Time N→ℂ:=fun x i=>localizedBoundaryOperator K S h (l i) f x
  obtain ⟨M,hM⟩:=hg.bounded
  have hG:∫⁻x,ENNReal.ofReal (‖g x‖^2)≤ ENNReal.ofReal ((128*C*J/2)^2):=by
    refine (actual_localized_total_L2 hmK hK hZero m (ENNReal.ofReal A) hLA hAtom S h hf).trans ?_
    refine (mul_le_mul_right hBudget _).trans_eq ?_
    rw [mul_assoc,←offsetCost_ofReal m hA.le h]
    rw [←ENNReal.ofReal_ofNat (n:=64),←ENNReal.ofReal_mul (by norm_num:0≤(64:ℝ)),←ENNReal.ofReal_pow (by positivity),
      ←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hAJ:=actual_complex_heat_sequence_jump_L2 t ht hg.continuous.measurable hg.integrable hM
    (lam:=lam/2) (J:=128*C*J) (by positivity) (by positivity) hG
  have hE:∑i:Time N,∫⁻x,ENNReal.ofReal (‖b x i‖^2)≤ ENNReal.ofReal ((320*C*J)^2):=by
    let L:=Finset.univ.image l
    have he:∑i:Time N,∫⁻x,ENNReal.ofReal (‖b x i‖^2)=
        ∑j∈L,∫⁻x,ENNReal.ofReal (‖localizedBoundaryOperator K S h j f x‖^2):=by
      unfold L
      rw [Finset.sum_image (fun _ _ _ _ he=>hl.injective he)]
    rw [he]
    refine (actual_localized_boundary_L2 hmK hK hZero m (ENNReal.ofReal A) hLA hAtom S L h hf).trans ?_
    refine (mul_le_mul_right hBudget _).trans_eq ?_
    rw [mul_assoc,←offsetCost_ofReal m hA.le h]
    rw [←ENNReal.ofReal_ofNat (n:=320),←ENNReal.ofReal_mul (by norm_num:0≤(320:ℝ)),←ENNReal.ofReal_pow (by positivity),
      ←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have ha:∀i,Measurable (fun x=>a x i):=fun i=>(hg.heat (t i)).continuous.measurable
  have hb:∀i,Measurable (fun x=>b x i):=fun i=>(hf.localizedBoundary hmK hK S h (l i)).continuous.measurable
  have hP:=actual_jump_L2_perturbation volume a b ha hb (lam:=lam/2) (by positivity)
  have he:∀x i,a x i+b x i=localizedTailOperator K S h (l i) f x:=by intro x i;unfold a b localizedBoundaryOperator t g;ring
  simp_rw [he,show 2*(lam/2)=lam by ring] at hP
  have hL:ENNReal.ofReal (lam^2)=4*ENNReal.ofReal ((lam/2)^2):=by
    rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
    congr 1
    ring
  rw [hL,mul_assoc]
  refine (mul_le_mul_right hP 4).trans ?_
  refine (mul_le_mul_right (add_le_add hAJ (mul_le_mul_right hE 4)) _).trans ?_
  change (4:ℝ≥0∞)*(ENNReal.ofReal (384*(128*C*J)^2)+4*ENNReal.ofReal ((320*C*J)^2))≤_
  have he1:(4:ℝ≥0∞)*ENNReal.ofReal ((320*C*J)^2)=ENNReal.ofReal (4*(320*C*J)^2):=by
    rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
  rw [he1,←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (C*J)]
end
end R324

end

/-! ## R324.ActualFiniteWeightedSumJump -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2100000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {X:Type*}[MeasurableSpace X]

/-- Actual arbitrary finite sum of families with nonuniform L² jump budgets.
The nonlinear jump quasi-seminorm incurs a single universal loss, not a
loss depending on the number of summands. -/
theorem actual_finite_weighted_sum_jump_L2 (μ:Measure X)[SigmaFinite μ]
    {ι:Type*}[Fintype ι]
    (a:ι→X→Time N→E)(ha:∀j i,Measurable (fun x=>a j x i))
    (w:ι→ℝ)(hw:∀j,0<w j){H:ℝ}(hH:0<H)(hSum:∑j,w j=H)
    {lam:ℝ}(hlam:0<lam)
    (hJump:∀j u,0<u→ENNReal.ofReal (u^2)*(∫⁻x,(finiteJumpCount (a j x) u:ℝ≥0∞) ∂μ)≤
      ENNReal.ofReal ((w j)^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i=>∑j,a j x i) lam:ℝ≥0∞) ∂μ)≤
      ENNReal.ofReal (48*H^2):=by
  letI:MeasurableSpace ι:=⊤
  letI:DiscreteMeasurableSpace ι:=⟨fun _=>trivial⟩
  let ν:Measure ι:=Measure.count
  have hM:∀i,Measurable (fun z:ι×X=>a z.1 z.2 i):=by
    intro i
    exact (measurable_from_prod_countable_left (f:=fun z:X×ι=>a z.2 z.1 i) (fun j=>ha j i)).comp measurable_swap
  have hI:∀x i,Integrable (fun j=>a j x i) ν:=by
    intro x i
    exact Integrable.of_finite
  have hInt:∫⁻j,ENNReal.ofReal (w j) ∂ν=ENNReal.ofReal H:=by
    rw [lintegral_count,tsum_fintype,←ENNReal.ofReal_sum_of_nonneg (fun j _=>(hw j).le),hSum]
  have hJ:∀ᵐ j ∂ν,∀u,0<u→positiveMoment μ 1 (fun x=>(finiteJumpCount (a j x) u:ℝ≥0∞))≤
      ENNReal.ofReal ((w j/u)^(2*min 1 (1:ℝ))):=by
    apply Eventually.of_forall
    intro j u hu
    simp only [positiveMoment,le_refl,if_true,one_div_one,ENNReal.rpow_one,min_self,mul_one,Real.rpow_two]
    have h:=hJump j u hu
    have he:ENNReal.ofReal (u^2)*ENNReal.ofReal ((w j/u)^2)=ENNReal.ofReal ((w j)^2):=by
      rw [←ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      field_simp
    rw [←he] at h
    exact (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr (show 0<u^2 by positivity))) ENNReal.ofReal_ne_top).1 h
  have h := actual_weighted_finite_jump_average μ ν (fun z=>a z.1 z.2) hM hI w (measurable_of_countable _) hw H hH hInt (r:=1) (s:=1) (lam:=lam/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) hJ
  have he:∀x i,(∫j,a j x i ∂ν)=∑j,a j x i:=fun x i=>integral_count _
  simp_rw [he,show 4*(lam/4)=lam by ring] at h
  simp only [positiveMoment,le_refl,if_true,one_div_one,ENNReal.rpow_one,min_self,mul_one,Real.rpow_two] at h
  have hGeo:geometricJumpFactor 1 1=3:=by
    unfold geometricJumpFactor
    have he:(1-2:ℝ)*min 1 1=(-1:ℝ):=by norm_num
    simp_rw [he,Real.rpow_neg (by positivity:0≤(2:ℝ)^_),Real.rpow_one,←inv_pow,
        ENNReal.ofReal_pow (by positivity:0≤(2:ℝ)⁻¹),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat]
    rw [ENNReal.tsum_geometric]
    norm_num
  rw [hGeo] at h
  refine (mul_le_mul_right h (ENNReal.ofReal (lam^2))).trans_eq ?_
  rw [←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_ofNat (n:=3),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp <;> ring
end
end R324

end

/-! ## R324.ActualSummedOffsetJumpL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma offsetFactor_real_sum (m:ℕ)(S:Finset ℤ):
    ∑h∈S,(offsetFactor m h).toReal≤2+3*(m:ℝ)+annularGeom.toReal:=by
  have h:=offsetFactor_sum m S
  have h1:(∑h∈S,offsetFactor m h)≠⊤:=ENNReal.sum_ne_top.mpr (fun h _=>offsetFactor_finite m h)
  change ∑h∈S,offsetFactor m h≤2+((3*m:ℕ):ℝ≥0∞)+annularGeom at h
  have hNat:(((3*m:ℕ):ℝ≥0∞))≠⊤:=ENNReal.natCast_ne_top _
  have hAdd:(2+((3*m:ℕ):ℝ≥0∞))≠⊤:=ENNReal.add_ne_top.mpr ⟨by norm_num,hNat⟩
  have h2:(2+((3*m:ℕ):ℝ≥0∞)+annularGeom)≠⊤:=ENNReal.add_ne_top.mpr ⟨hAdd,annularGeom_ne_top⟩
  have hh:=ENNReal.toReal_mono h2 h
  rw [ENNReal.toReal_sum (fun h _=>offsetFactor_finite m h),ENNReal.toReal_add hAdd annularGeom_ne_top,
    ENNReal.toReal_add (by norm_num) hNat] at hh
  simpa using hh

def offsetSumBudget (m:ℕ)(A J:ℝ):ℝ:=6000*A*J*(2+3*(m:ℝ)+annularGeom.toReal)

theorem actual_summed_offset_tail_jump_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S H:Finset ℤ)(hH:H.Nonempty)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>∑h∈H,localizedTailOperator K S h (l i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*(offsetSumBudget m A J)^2):=by
  let w:H→ℝ:=fun h=>6000*offsetCost m A h*J
  have hw:∀h:H,0<w h:=fun h=>mul_pos (mul_pos (by norm_num) (offsetCost_pos m hA _)) hJ
  have hW:0<∑h:H,w h:=Finset.sum_pos (fun h _=>hw h) (by simpa using hH)
  have h:=actual_finite_weighted_sum_jump_L2 volume
    (fun (h:H) x i=>localizedTailOperator K S h.1 (l i) f x)
    (fun h i=>(hf.localizedTail hmK hK S h.1 (l i)).continuous.measurable)
    w hw hW rfl hlam
    (fun h u hu=>actual_localized_tail_jump_L2 hmK hK hZero m hA hLA hAtom S h.1 l hl hf hJ hu hBudget)
  have he:∀x i,(∑h:H,localizedTailOperator K S h.1 (l i) f x)=∑h∈H,localizedTailOperator K S h (l i) f x:=by
    intro x i
    exact Finset.sum_attach H (fun h:ℤ=>localizedTailOperator K S h (l i) f x)
  simp_rw [he] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW.le ?_ 2) (by norm_num)))
  unfold w offsetSumBudget offsetCost
  calc
    _=6000*A*J*∑h∈H,(offsetFactor m h).toReal:=by
      rw [Finset.mul_sum,←(Finset.sum_attach H (fun h:ℤ=>6000*A*J*(offsetFactor m h).toReal))]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _≤_:=mul_le_mul_of_nonneg_left (offsetFactor_real_sum m H) (by positivity)
end
end R324

end

/-! ## R324.ActualOffsetExhaustionSymbol -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def centeredOffsets (n:ℕ):Finset ℤ:=
  (Finset.range (2*n+1)).image (fun k:ℕ=>(n:ℤ)-(k:ℤ))
lemma centeredOffsets_nonempty (n:ℕ):(centeredOffsets n).Nonempty:=by
  unfold centeredOffsets
  exact ⟨n,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),by simp⟩⟩
lemma heatDiff_telescopes (j:ℤ)(n:ℕ)(ξ:Plane):
    ∑k∈Finset.range n,heatPhiDiff (j+(k:ℤ)) ξ=heatPhi j ξ-heatPhi (j+(n:ℤ)) ξ:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ,ih,heatPhiDiff]
    push_cast
    ring_nf
lemma centeredOffsets_telescopes (j:ℤ)(n:ℕ)(ξ:Plane):
    ∑h∈centeredOffsets n,heatPhiDiff (j-h) ξ=heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ:=by
  unfold centeredOffsets
  rw [Finset.sum_image (fun a _ b _ he=>by omega)]
  have he:∀k:ℕ,j-((n:ℤ)-(k:ℤ))=j-(n:ℤ)+(k:ℤ):=by intro k;ring
  simp_rw [he]
  rw [heatDiff_telescopes]
  push_cast
  congr 2
  ring
lemma centeredOffsets_prefactor_nonneg (j:ℤ)(n:ℕ)(ξ:Plane):
    0≤ heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ:=by
  rw [←centeredOffsets_telescopes]
  exact Finset.sum_nonneg (fun h _=>heatPhiDiff_nonneg _ _)
lemma centeredOffsets_prefactor_le_one (j:ℤ)(n:ℕ)(ξ:Plane):
    heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ≤1:=
  (sub_le_self _ (heatPhi_pos _ _).le).trans (heatPhi_le_one _ _)

lemma heatPhi_left_tendsto (j:ℤ)(ξ:Plane):
    Tendsto (fun n:ℕ=>heatPhi (j-(n:ℤ)) ξ) atTop (𝓝 1):=by
  have he:∀n:ℕ,frequencySize (j-(n:ℤ)) ξ=frequencySize j ξ*((2:ℝ)⁻¹)^n:=by
    intro n
    rw [frequencySize_from_center _ j ξ,show j-(n:ℤ)-j=-(n:ℤ) by ring,zpow_neg,zpow_natCast,inv_pow,mul_comm]
  have ht:Tendsto (fun n:ℕ=>frequencySize (j-(n:ℤ)) ξ) atTop (𝓝 0):=by
    simp_rw [he]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(2:ℝ)⁻¹) (by norm_num: (2:ℝ)⁻¹<1)).const_mul (frequencySize j ξ)
  have h:Continuous (fun t:ℝ=>Real.exp (-t^2/2)):=by fun_prop
  simpa [heatPhi,Function.comp_def] using (h.continuousAt.tendsto.comp ht)

lemma heatPhi_right_tendsto (j:ℤ){ξ:Plane}(hξ:ξ≠0):
    Tendsto (fun n:ℕ=>heatPhi (j+(n:ℤ)+1) ξ) atTop (𝓝 0):=by
  have hc:0<frequencySize (j+1) ξ:=by unfold frequencySize;exact mul_pos (zpow_pos (by norm_num) _) (mul_pos (by positivity) (norm_pos_iff.mpr hξ))
  have he:∀n:ℕ,frequencySize (j+(n:ℤ)+1) ξ=frequencySize (j+1) ξ*(2:ℝ)^n:=by
    intro n
    rw [frequencySize_from_center _ (j+1) ξ,show j+(n:ℤ)+1-(j+1)=(n:ℤ) by ring,zpow_natCast,mul_comm]
  have hB:∀n:ℕ,heatPhi (j+(n:ℤ)+1) ξ≤(2/(frequencySize (j+1) ξ)^2)*((2:ℝ)⁻¹)^(2*n):=by
    intro n
    refine (heatPhi_high _ (norm_pos_iff.mpr hξ)).trans_eq ?_
    rw [he,mul_pow,pow_mul,inv_pow,inv_pow]
    rw [←pow_mul,←pow_mul,mul_comm 2 n]
    field_simp <;> ring
  have ht:Tendsto (fun n:ℕ=>(2/(frequencySize (j+1) ξ)^2)*((2:ℝ)⁻¹)^(2*n)) atTop (𝓝 0):=by
    simp_rw [pow_mul,←pow_mul]
    have hh:Tendsto (fun n:ℕ=>(((2:ℝ)⁻¹)^2)^n) atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_mul] using hh.const_mul (2/(frequencySize (j+1) ξ)^2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun n=>(heatPhi_pos _ _).le) hB

lemma actual_summedOffset_symbol_eq (K:Circle→ℂ)(S:Finset ℤ)(l:ℤ)(n:ℕ)(ξ:Plane):
    ∑h∈centeredOffsets n,localizedTailSymbol K S h l ξ=
    ∑j∈S.filter (fun j=>l ≤ j),actualAnnularSymbol K ((2:ℝ)^j) ξ*
      ((heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ):ℂ):=by
  unfold localizedTailSymbol localizedAnnularSymbol
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Finset.mul_sum,←Complex.ofReal_sum,centeredOffsets_telescopes,Complex.ofReal_sub]

lemma actual_summedOffset_symbol_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(l:ℤ)(ξ:Plane):
    Tendsto (fun n:ℕ=>∑h∈centeredOffsets n,localizedTailSymbol K S h l ξ) atTop
      (𝓝 (∑j∈S.filter (fun j=>l ≤ j),actualAnnularSymbol K ((2:ℝ)^j) ξ)):=by
  simp_rw [actual_summedOffset_symbol_eq]
  apply tendsto_finsetSum
  intro j hj
  by_cases hξ:ξ=0
  · subst ξ
    have hz:=annularSymbol_at_zero hmK hK hZero ((2:ℝ)^j)
    simp [hz]
  · have ht: Tendsto (fun n:ℕ=>heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ) atTop (𝓝 1):=by
      simpa using (heatPhi_left_tendsto j ξ).sub (heatPhi_right_tendsto j hξ)
    have hh:=Complex.continuous_ofReal.continuousAt.tendsto.comp ht
    simpa using hh.const_mul (actualAnnularSymbol K ((2:ℝ)^j) ξ)
end
end R324

end

/-! ## R324.ActualFourierPointwiseLimit -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2200000

/-- Genuine pointwise recovery by Fourier inversion and dominated
convergence; all functions belong to actual Fourier-L1 class. -/
theorem actual_fourier_dominated_pointwise_limit
    (g:ℕ→Plane→ℂ)(f:Plane→ℂ)(hg:∀n,FourierFunctionClass (g n))(hf:FourierFunctionClass f)
    (bound:Plane→ℝ)(hI:Integrable bound)(hB:∀n ξ,‖𝓕 (g n) ξ‖≤ bound ξ)
    (hLim:∀ξ,Tendsto (fun n=>𝓕 (g n) ξ) atTop (𝓝 (𝓕 f ξ)))(x:Plane):
    Tendsto (fun n=>g n x) atTop (𝓝 (f x)):=by
  let c:Plane→ℂ:=fun ξ=>Complex.exp ((↑(2*π*⟪ξ,x⟫)*Complex.I))
  have hc:Continuous c:=by unfold c;fun_prop
  have hc1:∀ξ,‖c ξ‖=1:=by intro ξ;unfold c;rw [Complex.norm_exp];simp
  have hme:∀n,Measurable (fun ξ=>c ξ*𝓕 (g n) ξ):=fun n=>
    hc.measurable.mul (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner (hg n).integrable).measurable
  have h:=tendsto_integral_of_dominated_convergence (μ:=volume) (F:=fun n ξ=>c ξ*𝓕 (g n) ξ)
    (f:=fun ξ=>c ξ*𝓕 f ξ) bound (fun n=>(hme n).aestronglyMeasurable) hI
    (fun n=>Eventually.of_forall fun ξ=>by rw [norm_mul,hc1,one_mul];exact hB n ξ)
    (Eventually.of_forall fun ξ=>(hLim ξ).const_mul (c ξ))
  have he:∀n,(∫ξ,c ξ*𝓕 (g n) ξ)=g n x:=by
    intro n
    conv_rhs => rw [←(hg n).continuous.fourierInv_fourier_eq (hg n).integrable (hg n).fourier]
    rw [Real.fourierInv_eq']
    simp only [c,smul_eq_mul]
  have heF:(∫ξ,c ξ*𝓕 f ξ)=f x:=by
    conv_rhs => rw [←hf.continuous.fourierInv_fourier_eq hf.integrable hf.fourier]
    rw [Real.fourierInv_eq']
    simp only [c,smul_eq_mul]
  simpa only [he,heF] using h
end
end R324

end

/-! ## R324.ActualOffsetExhaustion -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def summedOffsetTail (K:Circle→ℂ)(S:Finset ℤ)(l:ℤ)(n:ℕ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑h∈centeredOffsets n,localizedTailOperator K S h l f x
def annularTail (K:Circle→ℂ)(S:Finset ℤ)(l:ℤ)(f:Plane→ℂ):Plane→ℂ:=
  dyadicAnnuliSum (S.filter (fun j=>l ≤ j)) K f

lemma FourierFunctionClass.summedOffsetTail {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ)(n:ℕ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    FourierFunctionClass (summedOffsetTail K S l n f):=
  FourierFunctionClass.sum _ _ (fun h _=>hf.localizedTail hmK hK S h l)
lemma FourierFunctionClass.annularTail {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    FourierFunctionClass (annularTail K S l f):=
  FourierFunctionClass.sum _ _ (fun j _=>hf.annulus hmK hK j)
lemma actual_summedOffset_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ)(n:ℕ){f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (summedOffsetTail K S l n f) ξ=
    (∑h∈centeredOffsets n,localizedTailSymbol K S h l ξ)*𝓕 f ξ:=by
  unfold summedOffsetTail
  rw [actual_fourier_sum _ _ (fun h _=>(hf.localizedTail hmK hK S h l).integrable)]
  simp_rw [actual_localizedTail_fourier hmK hK S _ l hf ξ]
  rw [Finset.sum_mul]

/-- Pointwise (not merely a.e.) actual finite tails recovered from all
Gaussian frequency offsets. Only the genuine mean-zero kernel assumed. -/
theorem actual_summedOffset_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(x:Plane):
    Tendsto (fun n=>summedOffsetTail K S l n f x) atTop (𝓝 (annularTail K S l f x)):=by
  let B:ℝ:=(S.card:ℝ)*(∫p,‖annulusWeight K p‖ ∂annulusParamMeasure)
  have hB:0≤ B:=by unfold B;positivity
  apply actual_fourier_dominated_pointwise_limit _ _
    (fun n=>hf.summedOffsetTail hmK hK S l n) (hf.annularTail hmK hK S l)
    (fun ξ=>B*‖𝓕 f ξ‖) (hf.fourier.norm.const_mul B) _ _ x
  · intro n ξ
    rw [actual_summedOffset_fourier hmK hK S l n hf ξ,norm_mul,actual_summedOffset_symbol_eq]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    have h1:∀j:ℤ,‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖*
        (heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ)≤∫p,‖annulusWeight K p‖ ∂annulusParamMeasure:=by
      intro j
      calc
        _≤‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖*1:=mul_le_mul_of_nonneg_left (centeredOffsets_prefactor_le_one j n ξ) (norm_nonneg _)
        _≤_:=by rw [mul_one];exact shiftMultiplier_bound _ ξ
    refine (Finset.sum_le_sum (g:=fun _=>∫p,‖annulusWeight K p‖ ∂annulusParamMeasure) (fun j _=>?_)).trans ?_
    · rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (centeredOffsets_prefactor_nonneg j n ξ)]
      exact h1 j
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (integral_nonneg fun _=>norm_nonneg _)
  · intro ξ
    unfold annularTail
    simp_rw [actual_summedOffset_fourier hmK hK S l _ hf ξ,dyadicAnnuliSum_fourier hmK hK _ hf.continuous.measurable hf.integrable ξ]
    exact (actual_summedOffset_symbol_tendsto hmK hK hZero S l ξ).mul_const (𝓕 f ξ)
end
end R324

end

/-! ## R324.ActualJumpPointwiseLimit -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

lemma finiteJumpCount_eventually_le_of_tendsto (a:ℕ→Time N→E)(b:Time N→E)
    (h:∀i,Tendsto (fun n=>a n i) atTop (𝓝 (b i)))(lam:ℝ):
    ∀ᶠ n in (atTop:Filter ℕ),finiteJumpCount b lam≤ finiteJumpCount (a n) lam:=by
  unfold finiteJumpCount at *
  have hne:((allFamilies N).filter (FiniteJumpFamily b lam)).Nonempty:=
    ⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N,by simp⟩⟩
  obtain ⟨S,hS,he⟩:=Finset.exists_mem_eq_sup' hne Finset.card
  rw [←Finset.sup'_eq_sup hne,he]
  have hD:FiniteJumpFamily b lam S:=(Finset.mem_filter.mp hS).2
  have hJ:∀ᶠ n in (atTop:Filter ℕ),∀p∈S,lam<‖a n p.2-a n p.1‖:=by
    rw [Finset.eventually_all]
    intro p hp
    exact ((h p.2).sub (h p.1)).norm.eventually (eventually_gt_nhds (hD.2 p hp))
  filter_upwards [hJ] with n hn
  exact finiteJumpCount_ge ⟨hD.1,hn⟩

variable {X:Type*}[MeasurableSpace X]
variable [MeasurableSpace E][BorelSpace E][MeasurableSub₂ E]
/-- Uniform finite strict-threshold jump bounds survive actual
pointwise convergence by lower semicontinuity and Fatou. -/
theorem actual_jump_L2_pointwise_limit (μ:Measure X)(a:ℕ→X→Time N→E)(b:X→Time N→E)
    (ha:∀n i,Measurable (fun x=>a n x i))
    (h:∀x i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)))
    {lam:ℝ}(hlam:0<lam)(B:ℝ≥0∞)
    (hBound:∀n,ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (a n x) lam:ℝ≥0∞) ∂μ)≤ B):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (b x) lam:ℝ≥0∞) ∂μ)≤ B:=by
  let c:=ENNReal.ofReal (lam^2)
  have hc:0<c:=ENNReal.ofReal_pos.mpr (by positivity)
  have hcT:c≠⊤:=ENNReal.ofReal_ne_top
  let F:ℕ→X→ℝ≥0∞:=fun n x=>(finiteJumpCount (a n x) lam:ℝ≥0∞)
  have hMe:∀n,Measurable (F n):=fun n=>jumpCount_ennreal_measurable _ (ha n) _
  have hPoint:∀x,(finiteJumpCount (b x) lam:ℝ≥0∞)≤ liminf (fun n=>F n x) atTop:=by
    intro x
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [finiteJumpCount_eventually_le_of_tendsto (fun n=>a n x) (b x) (h x) lam] with n hn
    change (finiteJumpCount (b x) lam:ℝ≥0∞)≤(finiteJumpCount (a n x) lam:ℝ≥0∞)
    exact_mod_cast hn
  have hB:∀n,(∫⁻x,F n x ∂μ)≤ B/c:=by
    intro n
    apply (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hcT)).2
    rw [mul_comm]
    exact hBound n
  have hL:liminf (fun n=>∫⁻x,F n x ∂μ) atTop≤ B/c:=by
    exact (liminf_le_liminf (Eventually.of_forall hB)).trans_eq (liminf_const _)
  have hFin:(∫⁻x,(finiteJumpCount (b x) lam:ℝ≥0∞) ∂μ)≤ B/c:=
    (lintegral_mono hPoint).trans ((lintegral_liminf_le hMe).trans hL)
  rw [mul_comm]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hcT)).1 hFin
end
end R324

end

/-! ## R324.ActualAnnularTailJumpAtom -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 1900000

/-- Genuine rough annular long jump L² with logarithmic atomic cost
for the full frequency offset sum. Arbitrary finite dyadic annulus
set and finite strictly increasing (not necessarily consecutive) samples. -/
theorem actual_annular_tail_jump_atom_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>annularTail K S (l i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*(offsetSumBudget m A J)^2):=by
  exact actual_jump_L2_pointwise_limit volume
    (fun n x i=>summedOffsetTail K S (l i) n f x)
    (fun x i=>annularTail K S (l i) f x)
    (fun n i=>(hf.summedOffsetTail hmK hK S (l i) n).continuous.measurable)
    (fun x i=>actual_summedOffset_tendsto hmK hK hZero S (l i) hf x) hlam _
    (fun n=>actual_summed_offset_tail_jump_L2 hmK hK hZero m hA hLA hAtom S
      (centeredOffsets n) (centeredOffsets_nonempty n) l hl hf hJ hlam hBudget)
end
end R324

end

/-! ## R324.ActualRadialTailGeometry -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators Interval
noncomputable section
set_option maxHeartbeats 2200000

lemma actual_radial_integrand_integrableOn {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Plane){u v:ℝ}(hu:0<u):
    IntegrableOn (fun r:ℝ=>(r:ℂ)⁻¹*circularConvolution K r f x) (Set.Ioc u v) volume:=by
  have hN:0≤ M:=(norm_nonneg (f x)).trans (hM x)
  have hMe:Measurable (fun r:ℝ=>circularConvolution K r f x):=
    (circularConvolution_joint_measurable hmK hmf).comp (measurable_id.prodMk measurable_const)
  have hB:∀r,‖circularConvolution K r f x‖≤ M*(∫z,‖K z‖ ∂circleProb):=fun r=>
    shiftConvolution_bound circleProb K (circularShift r) f hK (circularShift_measurable r) hmf hM x
  apply (integrableOn_const (C:=u⁻¹*(M*(∫z,‖K z‖ ∂circleProb))) measure_Ioc_lt_top.ne).mono'
    ((Complex.continuous_ofReal.measurable.inv.mul hMe).aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  change ‖(r:ℂ)⁻¹*circularConvolution K r f x‖ ≤ u⁻¹*(M*(∫z,‖K z‖ ∂circleProb))
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hu.trans hr.1)]
  exact mul_le_mul (inv_anti₀ hu hr.1.le) (hB r) (norm_nonneg _) (inv_nonneg.mpr hu.le)

lemma actual_radial_annulus_add {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Plane){u v w:ℝ}(hu:0<u)(huv:u≤ v)(hvw:v≤ w):
    euclideanPlaneAnnulus K f u v x+euclideanPlaneAnnulus K f v w x=euclideanPlaneAnnulus K f u w x:=by
  let a:ℝ→ℂ:=fun r=>(r:ℂ)⁻¹*circularConvolution K r f x
  have h1:IntervalIntegrable a volume u v:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    exact actual_radial_integrand_integrableOn hmK hK hmf hM x hu
  have h2:IntervalIntegrable a volume v w:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hvw]
    exact actual_radial_integrand_integrableOn hmK hK hmf hM x (hu.trans_le huv)
  have h:=intervalIntegral.integral_add_adjacent_intervals h1 h2
  simpa [euclideanPlaneAnnulus,weightedRadialIntegral,a,intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_of_le hvw,intervalIntegral.integral_of_le (huv.trans hvw)] using h
lemma euclideanPlaneAnnulus_self (K:Circle→ℂ)(f:Plane→ℂ)(u:ℝ)(x:Plane):euclideanPlaneAnnulus K f u u x=0:=by
  simp [euclideanPlaneAnnulus,weightedRadialIntegral]

lemma actual_dyadic_annulus_eq {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(j:ℤ)(x:Plane):
    dyadicAnnulusOperator K j f x=euclideanPlaneAnnulus K f ((2:ℝ)^j) ((2:ℝ)^(j+1)) x:=by
  let R:ℝ:=(2:ℝ)^j
  have hR:0<R:=by unfold R;positivity
  have hf:Measurable (fun p:Circle×ℝ=>f (x-annulusShift R p)):=
    hmf.comp (measurable_const.sub (annulusShift_measurable _))
  have hi:Integrable (fun p:Circle×ℝ=>annulusWeight K p*f (x-annulusShift R p)) annulusParamMeasure:=by
    simpa only [mul_comm] using (annulusWeight_integrable hmK hK).bdd_mul_uniform hf.aestronglyMeasurable ⟨M,fun p=>hM _⟩
  unfold dyadicAnnulusOperator shiftConvolution
  change (∫p,annulusWeight K p*f (x-annulusShift R p) ∂annulusParamMeasure)=_
  rw [annulusParamMeasure,integral_prod_symm _ hi]
  have he:∀t:ℝ,(∫z,annulusWeight K (z,t)*f (x-annulusShift R (z,t)) ∂circleProb)=
      (t:ℂ)⁻¹*circularConvolution K (R*t) f x:=by
    intro t
    unfold circularConvolution shiftConvolution
    rw [←integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall _)
    intro z
    change K z*(t:ℂ)⁻¹*f (x-(R*t)•euclideanCircle z)=(t:ℂ)⁻¹*(K z*f (x-(R*t)•euclideanCircle z))
    ring
  simp_rw [he]
  change weightedRadialIntegral (fun t=>circularConvolution K (R*t) f x) 1 2=_
  rw [weightedRadialIntegral_scale (fun r=>circularConvolution K r f x) hR (show (1:ℝ)≤2 by norm_num),mul_one]
  unfold R euclideanPlaneAnnulus
  rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one]

lemma dyadicFloor_exists {t:ℝ}(ht:0<t):∃k:ℤ,(2:ℝ)^k≤ t∧t<(2:ℝ)^(k+1):=by
  obtain ⟨k,h1,h2⟩:=dyadicFrequency_base t ht
  refine ⟨-k,?_,?_⟩
  · rw [zpow_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    simpa [mul_comm] using h1
  · rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_neg,zpow_one,inv_mul_eq_div,lt_div_iff₀ (by positivity)]
    simpa [mul_comm] using h2
def dyadicFloor (t:ℝ):ℤ:=if ht:0<t then Classical.choose (dyadicFloor_exists ht) else 0
lemma dyadicFloor_bounds {t:ℝ}(ht:0<t):
    (2:ℝ)^(dyadicFloor t)≤ t∧t<(2:ℝ)^(dyadicFloor t+1):=by
  unfold dyadicFloor
  rw [dif_pos ht]
  exact Classical.choose_spec (dyadicFloor_exists ht)
lemma dyadicFloor_mono {s t:ℝ}(hs:0<s)(hst:s≤ t):dyadicFloor s≤ dyadicFloor t:=by
  by_contra h
  have hu:dyadicFloor t+1≤ dyadicFloor s:=by omega
  have he:(2:ℝ)^(dyadicFloor t+1)≤(2:ℝ)^(dyadicFloor s):=zpow_le_zpow_right₀ (by norm_num) hu
  exact (not_lt_of_ge (he.trans ((dyadicFloor_bounds hs).1.trans hst))) (dyadicFloor_bounds (hs.trans_le hst)).2
end
end R324

end

/-! ## R324.ActualDyadicTailIdentity -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2100000

lemma actual_radial_dyadic_telescoping {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Plane)(j:ℤ)(n:ℕ):
    ∑k∈Finset.Ico j (j+(n:ℤ)),dyadicAnnulusOperator K k f x=
      euclideanPlaneAnnulus K f ((2:ℝ)^j) ((2:ℝ)^(j+(n:ℤ))) x:=by
  induction n with
  | zero=>simp [euclideanPlaneAnnulus_self]
  | succ n ih=>
    push_cast
    have he:j+((n:ℤ)+1)=j+(n:ℤ)+1:=by ring
    rw [he,←Finset.insert_Ico_right_eq_Ico_add_one (show j≤ j+(n:ℤ) by omega),Finset.sum_insert (by simp),ih,
      actual_dyadic_annulus_eq hmK hK hmf hM]
    rw [add_comm]
    exact actual_radial_annulus_add hmK hK hmf hM x (by positivity)
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) (zpow_le_zpow_right₀ (by norm_num) (by omega))

lemma actual_annularTail_Ico_eq {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Plane){a b l:ℤ}(hal:a≤ l)(hlb:l≤ b):
    annularTail K (Finset.Ico a b) l f x=euclideanPlaneAnnulus K f ((2:ℝ)^l) ((2:ℝ)^b) x:=by
  have hE:(Finset.Ico a b).filter (fun j=>l≤ j)=Finset.Ico l b:=by
    ext j
    simp only [Finset.mem_filter,Finset.mem_Ico]
    omega
  unfold annularTail dyadicAnnuliSum
  rw [hE]
  have hN:(l+((b-l).toNat:ℤ))=b:=by omega
  simpa only [hN] using actual_radial_dyadic_telescoping hmK hK hmf hM x l (b-l).toNat

lemma actual_radial_tail_jump_invariance {K:Circle→ℂ}{f:Plane→ℂ}
    (hmK:Measurable K)(hK:Integrable K circleProb)(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)
    (x:Plane){N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    (R B:ℝ)(hR:∀i,r i≤ R)(hB:∀i,r i≤ B)(lam:ℝ):
    finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam=
    finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) B x) lam:=by
  unfold finiteJumpCount
  congr 1
  apply Finset.filter_congr
  intro T hT
  constructor <;> intro h
  · refine ⟨h.1,fun p hp=>?_⟩
    have hA:=actual_radial_annulus_add hmK hK hmf hM x (hr0 p.1) (hr (h.1.1 p hp).le) (hR p.2)
    have hD:=actual_radial_annulus_add hmK hK hmf hM x (hr0 p.1) (hr (h.1.1 p hp).le) (hB p.2)
    have he:euclideanPlaneAnnulus K f (r p.2) R x-euclideanPlaneAnnulus K f (r p.1) R x=
      euclideanPlaneAnnulus K f (r p.2) B x-euclideanPlaneAnnulus K f (r p.1) B x:=by rw [←hA,←hD];ring
    rw [←he]
    exact h.2 p hp
  · refine ⟨h.1,fun p hp=>?_⟩
    have hA:=actual_radial_annulus_add hmK hK hmf hM x (hr0 p.1) (hr (h.1.1 p hp).le) (hR p.2)
    have hD:=actual_radial_annulus_add hmK hK hmf hM x (hr0 p.1) (hr (h.1.1 p hp).le) (hB p.2)
    have he:euclideanPlaneAnnulus K f (r p.2) R x-euclideanPlaneAnnulus K f (r p.1) R x=
      euclideanPlaneAnnulus K f (r p.2) B x-euclideanPlaneAnnulus K f (r p.1) B x:=by rw [←hA,←hD];ring
    rw [he]
    exact h.2 p hp
end
end R324

end

/-! ## R324.ActualBlockErrorJump -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

/-- Across disjoint genuine intervals crossing distinct blocks, each
starting block and each ending block is used at most once. -/
lemma crossBlock_inj_start {k:Time N→ℤ}(hk:Monotone k){T:Finset (Interval N)}
    (hT:DisjointFamily T)(hCross:∀p∈T,k p.1<k p.2):
    Set.InjOn (fun p:Interval N=>k p.1) (↑T:Set (Interval N)):=by
  intro p hp q hq he
  by_contra hn
  rcases hT.2 p hp q hq hn with h|h
  · exact (not_le_of_gt (hCross p hp)) (by simpa only [←he] using hk h)
  · exact (not_le_of_gt (hCross q hq)) (by simpa only [he] using hk h)
lemma crossBlock_inj_end {k:Time N→ℤ}(hk:Monotone k){T:Finset (Interval N)}
    (hT:DisjointFamily T)(hCross:∀p∈T,k p.1<k p.2):
    Set.InjOn (fun p:Interval N=>k p.2) (↑T:Set (Interval N)):=by
  intro p hp q hq he
  by_contra hn
  rcases hT.2 p hp q hq hn with h|h
  · exact (not_le_of_gt (hCross q hq)) (by simpa only [he] using hk h)
  · exact (not_le_of_gt (hCross p hp)) (by simpa only [←he] using hk h)

/-- Actual finite short-error square estimate. All crossings cost at
most one start and end per shell; adjacent same-shell intervals are
charged to the single disjoint radial budget of that shell. -/
theorem finiteBlock_path_square_budget (a:Time N→E)(k:Time N→ℤ)(hk:Monotone k)
    (S:Finset ℤ)(hS:∀i,k i∈S)(B:ℤ→ℝ≥0∞)
    (hOne:∀i,ENNReal.ofReal (‖a i‖^2)≤ B (k i))
    (hSame:∀j∈S,∀T:Finset (Interval N),DisjointFamily T→
      (∀p∈T,k p.1=j∧k p.2=j)→
      (∑p∈T,ENNReal.ofReal (‖a p.2-a p.1‖^2))≤ B j)
    (T:Finset (Interval N))(hT:DisjointFamily T):
    ∑p∈T,ENNReal.ofReal (‖a p.2-a p.1‖^2)≤5*∑j∈S,B j:=by
  classical
  let T₀:=T.filter (fun p=>k p.1=k p.2)
  let T₁:=T.filter (fun p=>k p.1≠k p.2)
  let F:Interval N→ℝ≥0∞:=fun p=>ENNReal.ofReal (‖a p.2-a p.1‖^2)
  have hD0:DisjointFamily T₀:=disjointFamily_subset hT (Finset.filter_subset _ _)
  have hD1:DisjointFamily T₁:=disjointFamily_subset hT (Finset.filter_subset _ _)
  have hCross:∀p∈T₁,k p.1<k p.2:=by
    intro p hp
    exact lt_of_le_of_ne (hk (hD1.1 p hp).le) (Finset.mem_filter.mp hp).2
  have hEq:(∑p∈T₀,F p)+(∑p∈T₁,F p)=∑p∈T,F p:=Finset.sum_filter_add_sum_filter_not T _ F
  have h0:(∑p∈T₀,F p)≤∑j∈S,B j:=by
    rw [←Finset.sum_fiberwise_of_maps_to (s:=T₀) (t:=S) (g:=fun p=>k p.1) (fun p _=>hS p.1) F]
    apply Finset.sum_le_sum
    intro j hj
    apply hSame j hj _ (disjointFamily_subset hD0 (Finset.filter_subset _ _))
    intro p hp
    have hh:=Finset.mem_filter.mp hp
    exact ⟨hh.2,((Finset.mem_filter.mp hh.1).2).symm.trans hh.2⟩
  have hL:∑p∈T₁,B (k p.1)≤∑j∈S,B j:=by
    rw [←Finset.sum_image (crossBlock_inj_start hk hD1 hCross)]
    exact Finset.sum_le_sum_of_subset (by
      intro j hj;obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hj;exact hS p.1)
  have hR:∑p∈T₁,B (k p.2)≤∑j∈S,B j:=by
    rw [←Finset.sum_image (crossBlock_inj_end hk hD1 hCross)]
    exact Finset.sum_le_sum_of_subset (by
      intro j hj;obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hj;exact hS p.2)
  have hP:∀p:Interval N,F p≤2*(B (k p.1)+B (k p.2)):=by
    intro p
    have h:=ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a p.2) (a p.1)) 2).trans
      (show (‖a p.2‖+‖a p.1‖)^2≤2*(‖a p.1‖^2+‖a p.2‖^2) by nlinarith only [sq_nonneg (‖a p.2‖-‖a p.1‖)]))
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at h
    exact h.trans (mul_le_mul_right (add_le_add (hOne _) (hOne _)) _)
  have h1:(∑p∈T₁,F p)≤4*∑j∈S,B j:=by
    refine (Finset.sum_le_sum (fun p _=>hP p)).trans ?_
    rw [←Finset.mul_sum,Finset.sum_add_distrib]
    exact (mul_le_mul_right (add_le_add hL hR) 2).trans_eq (by ring)
  rw [←hEq]
  exact (add_le_add h0 h1).trans_eq (by ring)

theorem finiteBlock_jump_bound (a:Time N→E)(k:Time N→ℤ)(hk:Monotone k)
    (S:Finset ℤ)(hS:∀i,k i∈S)(B:ℤ→ℝ≥0∞)
    (hOne:∀i,ENNReal.ofReal (‖a i‖^2)≤ B (k i))
    (hSame:∀j∈S,∀T:Finset (Interval N),DisjointFamily T→
      (∀p∈T,k p.1=j∧k p.2=j)→
      (∑p∈T,ENNReal.ofReal (‖a p.2-a p.1‖^2))≤ B j)
    {lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(finiteJumpCount a lam:ℝ≥0∞)≤5*∑j∈S,B j:=by
  unfold finiteJumpCount
  have hn:((allFamilies N).filter (FiniteJumpFamily a lam)).Nonempty:=
    ⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N,by simp⟩⟩
  obtain ⟨T,hT,he⟩:=Finset.exists_mem_eq_sup' hn Finset.card
  rw [←Finset.sup'_eq_sup hn,he]
  have hJ:FiniteJumpFamily a lam T:=(Finset.mem_filter.mp hT).2
  have h1:ENNReal.ofReal (lam^2)*(T.card:ℝ≥0∞)≤∑p∈T,ENNReal.ofReal (‖a p.2-a p.1‖^2):=by
    rw [mul_comm,←nsmul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum (fun p hp=>ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hlam.le (hJ.2 p hp).le 2))
  exact h1.trans (finiteBlock_path_square_budget a k hk S hS B hOne hSame T hJ.1)
end
end R324

end

/-! ## R324.ActualPhysicalShellError -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000

theorem actual_physical_short_shell_bound {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hmf:Measurable f)
    (j:ℤ)(x:Plane){I:Type*}(S:Finset I)(u v:I→ℝ)
    (hU:∀i∈S,(2:ℝ)^j≤ u i)(hV:∀i∈S,v i≤(2:ℝ)^(j+1))(hUV:∀i∈S,u i≤ v i)
    (hDis:Set.PairwiseDisjoint (↑S:Set I) (fun i=>Set.Ioc (u i) (v i))):
    ∑i∈S,ENNReal.ofReal (‖euclideanPlaneAnnulus K f (u i) (v i) x‖^2)≤
      spatialCircularEnergy K ((2:ℝ)^j) f x:=by
  let R:ℝ:=(2:ℝ)^j
  have hR:0<R:=by unfold R;positivity
  have hR2:(2:ℝ)^(j+1)=2*R:=by unfold R;rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one];ring
  let U:=fun i=>u i/R
  let V:=fun i=>v i/R
  have hD:Set.PairwiseDisjoint (↑S:Set I) (fun i=>Set.Ioc (U i) (V i)):=by
    intro i hi k hk hik
    apply Set.disjoint_left.mpr
    intro t ht ht'
    have h1:R*t∈Set.Ioc (u i) (v i):=
      ⟨by simpa [U,mul_comm R t] using (div_lt_iff₀ hR).1 ht.1,
        by simpa [V,mul_comm R t] using (le_div_iff₀ hR).1 ht.2⟩
    have h2:R*t∈Set.Ioc (u k) (v k):=
      ⟨by simpa [U,mul_comm R t] using (div_lt_iff₀ hR).1 ht'.1,
        by simpa [V,mul_comm R t] using (le_div_iff₀ hR).1 ht'.2⟩
    exact Set.disjoint_left.mp (hDis hi hk hik) h1 h2
  have hh:=actual_short_euclidean_shell_bound hmK hmf j x S U V
    (fun i hi=>(le_div_iff₀ hR).2 (by simpa using hU i hi))
    (fun i hi=>(div_le_iff₀ hR).2 ((hV i hi).trans_eq hR2))
    (fun i hi=>div_le_div_of_nonneg_right (hUV i hi) hR.le) hD
  have he:∀t:ℝ,R*(t/R)=t:=fun t=>by field_simp
  change ∑i∈S,ENNReal.ofReal (‖euclideanPlaneAnnulus K f (R*U i) (R*V i) x‖^2)≤_ at hh
  simpa only [U,V,he] using hh

def radialShortError (K:Circle→ℂ)(f:Plane→ℂ)(r:ℝ)(x:Plane):ℂ:=
  euclideanPlaneAnnulus K f ((2:ℝ)^(dyadicFloor r)) r x

lemma radialShortError_one {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hmf:Measurable f)
    {r:ℝ}(hr:0<r)(x:Plane):
    ENNReal.ofReal (‖radialShortError K f r x‖^2)≤ spatialCircularEnergy K ((2:ℝ)^(dyadicFloor r)) f x:=by
  have hB:=dyadicFloor_bounds hr
  simpa [radialShortError] using actual_physical_short_shell_bound hmK hmf (dyadicFloor r) x ({()}:Finset Unit)
    (fun _=>(2:ℝ)^(dyadicFloor r)) (fun _=>r) (fun _ _=>le_rfl) (fun _ _=>hB.2.le)
    (fun _ _=>hB.1) (by intro i hi j hj hn;exact False.elim (hn (Subsingleton.elim _ _)))

theorem actual_shortError_jump_pointwise {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M){N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    (S:Finset ℤ)(hS:∀i,dyadicFloor (r i)∈S)(x:Plane){lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>radialShortError K f (r i) x) lam:ℝ≥0∞)≤
      5*∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x:=by
  let k:=fun i=>dyadicFloor (r i)
  let a:=fun i=>radialShortError K f (r i) x
  have hk:Monotone k:=fun i q h=>dyadicFloor_mono (hr0 i) (hr h)
  apply finiteBlock_jump_bound a k hk S hS (fun j=>spatialCircularEnergy K ((2:ℝ)^j) f x)
    (fun i=>radialShortError_one hmK hmf (hr0 i) x) _ hlam
  intro j hj T hT hSame
  have hU:∀p∈T,(2:ℝ)^j≤ r p.1:=by
    intro p hp
    rw [←(hSame p hp).1]
    exact (dyadicFloor_bounds (hr0 p.1)).1
  have hV:∀p∈T,r p.2≤(2:ℝ)^(j+1):=by
    intro p hp
    rw [←(hSame p hp).2]
    exact (dyadicFloor_bounds (hr0 p.2)).2.le
  have hUV:∀p∈T,r p.1≤ r p.2:=fun p hp=>hr (hT.1 p hp).le
  have hD:Set.PairwiseDisjoint (↑T:Set (Interval N)) (fun p=>Set.Ioc (r p.1) (r p.2)):=by
    intro p hp q hq hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rcases hT.2 p hp q hq hne with h|h
    · exact (not_lt_of_ge (hz.2.trans (hr h))) hz'.1
    · exact (not_lt_of_ge (hz'.2.trans (hr h))) hz.1
  have he:∀p∈T,a p.2-a p.1=euclideanPlaneAnnulus K f (r p.1) (r p.2) x:=by
    intro p hp
    unfold a radialShortError
    change euclideanPlaneAnnulus K f ((2:ℝ)^(k p.2)) (r p.2) x-
      euclideanPlaneAnnulus K f ((2:ℝ)^(k p.1)) (r p.1) x=_
    rw [(hSame p hp).1,(hSame p hp).2]
    rw [←actual_radial_annulus_add hmK hK hmf hM x (show 0<(2:ℝ)^j by positivity) (hU p hp) (hUV p hp)]
    ring
  rw [Finset.sum_congr rfl (fun p hp=>by rw [he p hp])]
  exact actual_physical_short_shell_bound hmK hmf j x T (fun p=>r p.1) (fun p=>r p.2) hU hV hUV hD
end
end R324

end

/-! ## R324.ActualAngularJumpCost -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def angularJumpAtomA (K:Circle→ℂ)(m:ℕ):ℝ:=
  2*angularAtomMass K (angularDyadicBand K m)+16*((2:ℝ)⁻¹)^m
lemma angularJumpAtomA_pos (K:Circle→ℂ)(m:ℕ):0<angularJumpAtomA K m:=by
  unfold angularJumpAtomA
  have h:=angularAtom_mass_nonneg K (angularDyadicBand K m)
  positivity
lemma angularJumpAtomA_ofReal (K:Circle→ℂ)(m:ℕ):
    ENNReal.ofReal (angularJumpAtomA K m)=2*angularDyadicCost K m+16*((2:ℝ≥0∞)⁻¹)^m:=by
  unfold angularJumpAtomA angularDyadicCost
  have hh:=angularAtom_mass_nonneg K (angularDyadicBand K m)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_mul (by norm_num:0≤(16:ℝ)),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]

lemma angularJumpAtom_cost_bounds {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(m:ℕ):
    annularL1 (angularAtom K (angularDyadicBand K m))≤ ENNReal.ofReal (angularJumpAtomA K m) ∧
    annularL2 (angularAtom K (angularDyadicBand K m))≤(2:ℝ≥0∞)^(4*m+4)*ENNReal.ofReal (angularJumpAtomA K m):=by
  rw [angularJumpAtomA_ofReal]
  constructor
  · exact (dyadicBand_annularL1 hK hmK m).trans le_self_add
  · by_cases h:angularDyadicActive K m
    · refine (active_angular_annular_ratio hmK hK m h).trans (mul_le_mul_right ?_ _)
      exact (le_mul_of_one_le_left' (by norm_num:1≤(2:ℝ≥0∞))).trans le_self_add
    · refine (rare_angular_annular_budget hmK hK m h).trans ?_
      exact le_trans le_add_self (le_mul_of_one_le_left' (one_le_pow₀ (show 1≤(2:ℝ≥0∞) by norm_num)))
lemma angularJumpLow_cost_bounds {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb):
    annularL1 (angularAtom K (angularLowBand K))≤ ENNReal.ofReal 8 ∧
    annularL2 (angularAtom K (angularLowBand K))≤(2:ℝ≥0∞)^0*ENNReal.ofReal 8:=by
  let E:=angularLowBand K
  have hmE:MeasurableSet E:=angularLowBand_measurable hmK
  have hμ:circleProb E≤1:=by simpa using (measure_mono (Set.subset_univ E):circleProb E≤ circleProb univ)
  have hM:∀z∈E,‖K z‖≤1:=fun z hz=>le_of_lt hz
  have ha:=angularAtom_mass_upper hK hmE (by norm_num:0≤(1:ℝ)) hM
  simp only [ENNReal.ofReal_one,one_mul] at ha
  constructor
  · refine (angularAtom_L1 hK hmE).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
    exact ((mul_le_mul_right (ha.trans hμ) 2).trans_eq (mul_one _)).trans (by norm_num)
  · rw [pow_zero,one_mul,ENNReal.ofReal_ofNat]
    refine (angularAtom_annularL2 hK hmE (by norm_num:0≤(1:ℝ)) hM).trans ?_
    rw [ENNReal.ofReal_one,mul_one]
    exact (mul_le_mul_right (by simpa using ENNReal.rpow_le_rpow hμ (by norm_num:0≤(1/2:ℝ))) 8).trans_eq (mul_one _)

lemma angular_cost_real_modular_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hFin:orliczModular circleProb K 1<⊤)(S:Finset ℕ):
    ∑m∈S,(m+1:ℝ)*angularAtomMass K (angularDyadicBand K m)≤
      (1+(Real.log 2)⁻¹)*(orliczModular circleProb K 1).toReal:=by
  have h:=angularDyadic_modular_sum hmK hK S
  have h1:(ENNReal.ofReal (1+(Real.log 2)⁻¹)*orliczModular circleProb K 1)≠⊤:=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin.ne
  have hh:=ENNReal.toReal_mono h1 h
  have hlog:=Real.log_pos (by norm_num:1<(2:ℝ))
  have hfin':∀m∈S,(((m+1:ℕ):ℝ≥0∞)*angularDyadicCost K m)≠⊤:=fun m _=>ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_sum hfin',
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hh
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,angularDyadicCost,
    ENNReal.toReal_ofReal (angularAtom_mass_nonneg K _),Nat.cast_add,Nat.cast_one] at hh
  exact hh

lemma weighted_half_geometric_sum (n:ℕ):
    ∑m∈Finset.range n,(m+1:ℝ)*((2:ℝ)⁻¹)^m=4-2*(n+2:ℝ)*((2:ℝ)⁻¹)^n:=by
  induction n with
  | zero=>norm_num
  | succ n ih=>
    rw [Finset.sum_range_succ,ih,pow_succ]
    push_cast
    ring

lemma angularJumpAtom_weighted_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hFin:orliczModular circleProb K 1<⊤)(n:ℕ):
    ∑m∈Finset.range n,(m+1:ℝ)*angularJumpAtomA K m≤
      2*(1+(Real.log 2)⁻¹)*(orliczModular circleProb K 1).toReal+64:=by
  unfold angularJumpAtomA
  simp_rw [mul_add,show ∀(a b:ℝ),a*(2*b)=2*(a*b) by intro a b;ring,
    show ∀(a b:ℝ),a*(16*b)=16*(a*b) by intro a b;ring]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have h1:=angular_cost_real_modular_sum hmK hK hFin (Finset.range n)
  have h2:(∑m∈Finset.range n,(m+1:ℝ)*((2:ℝ)⁻¹)^m)≤4:=by
    rw [weighted_half_geometric_sum]
    exact sub_le_self _ (by positivity)
  nlinarith only [h1,h2]
end
end R324

end
/-! ## R324.ActualAngularTailCutoff -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def angularPiece {n:ℕ}(K:Circle→ℂ):Option (Fin n)→Circle→ℂ
  | none=>angularAtom K (angularLowBand K)
  | some m=>angularAtom K (angularDyadicBand K m.1)
lemma angularPiece_measurable {K:Circle→ℂ}(hmK:Measurable K){n:ℕ}(i:Option (Fin n)):
    Measurable (angularPiece K i):=by
  cases i with
  | none=>exact angularAtom_measurable hmK (angularLowBand_measurable hmK)
  | some m=>exact angularAtom_measurable hmK (angularDyadicBand_measurable hmK m.1)
lemma angularPiece_integrable {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb){n:ℕ}(i:Option (Fin n)):
    Integrable (angularPiece K i) circleProb:=by
  cases i with
  | none=>exact angularAtom_integrable hK (angularLowBand_measurable hmK)
  | some m=>exact angularAtom_integrable hK (angularDyadicBand_measurable hmK m.1)

lemma FourierFunctionClass.ext_of_fourier {f g:Plane→ℂ}(hf:FourierFunctionClass f)(hg:FourierFunctionClass g)
    (h:∀ξ,𝓕 f ξ=𝓕 g ξ):f=g:=by
  have he:𝓕 f=𝓕 g:=funext h
  funext x
  calc
    f x=𝓕⁻ (𝓕 f) x:=(congrFun (hf.continuous.fourierInv_fourier_eq hf.integrable hf.fourier) x).symm
    _=𝓕⁻ (𝓕 g) x:=by rw [he]
    _=g x:=congrFun (hg.continuous.fourierInv_fourier_eq hg.integrable hg.fourier) x

lemma annularTail_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (annularTail K S l f) ξ=(∑j∈S.filter (fun j=>l ≤ j),actualAnnularSymbol K ((2:ℝ)^j) ξ)*𝓕 f ξ:=
  dyadicAnnuliSum_fourier hmK hK _ hf.continuous.measurable hf.integrable ξ

lemma actual_annularTail_cutoff_eq {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ)(n:ℕ){f:Plane→ℂ}(hf:FourierFunctionClass f)(x:Plane):
    annularTail (angularAtom K (angularCutoff K n)) S l f x=
      ∑i:Option (Fin n),annularTail (angularPiece K i) S l f x:=by
  let Q:=angularAtom K (angularCutoff K n)
  have hmQ:=angularAtom_measurable hmK (angularCutoff_measurable hmK n)
  have hQ:=angularAtom_integrable hK (angularCutoff_measurable hmK n)
  have hC:∀i:Option (Fin n),FourierFunctionClass (annularTail (angularPiece K i) S l f):=
    fun i=>hf.annularTail (angularPiece_measurable hmK i) (angularPiece_integrable hmK hK i) S l
  apply congrFun (FourierFunctionClass.ext_of_fourier (hf.annularTail hmQ hQ S l)
    (FourierFunctionClass.sum Finset.univ _ (fun i _=>hC i)) _)
  intro ξ
  rw [annularTail_fourier hmQ hQ S l hf ξ,
    actual_fourier_sum Finset.univ _ (fun i _=>(hC i).integrable)]
  simp_rw [annularTail_fourier (angularPiece_measurable hmK _) (angularPiece_integrable hmK hK _) S l hf ξ]
  rw [←Finset.sum_mul,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Fintype.sum_option]
  change actualAnnularSymbol Q ((2:ℝ)^j) ξ=actualAnnularSymbol (angularAtom K (angularLowBand K)) ((2:ℝ)^j) ξ+
    ∑m:Fin n,actualAnnularSymbol (angularAtom K (angularDyadicBand K m.1)) ((2:ℝ)^j) ξ
  rw [Fin.sum_univ_eq_sum_range (fun m:ℕ=>actualAnnularSymbol (angularAtom K (angularDyadicBand K m)) ((2:ℝ)^j) ξ) n]
  exact actualAnnularSymbol_sum_cutoff hmK hK n _ _

lemma angularAtom_mass_le_total {K:Circle→ℂ}(hK:Integrable K circleProb){E:Set Circle}(hmE:MeasurableSet E):
    angularAtomMass K E≤∫z,‖K z‖ ∂circleProb:=by
  unfold angularAtomMass
  apply integral_mono (hK.indicator hmE).norm hK.norm
  intro z
  by_cases hz:z∈E <;> simp [hz]
lemma annularSymbol_cutoff_uniform {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (n:ℕ)(R:ℝ)(ξ:Plane):
    ‖actualAnnularSymbol (angularAtom K (angularCutoff K n)) R ξ‖≤2*(∫z,‖K z‖ ∂circleProb):=by
  let E:=angularCutoff K n
  have hmE:=angularCutoff_measurable hmK n
  have hQ:=angularAtom_integrable hK hmE
  have hmQ:=angularAtom_measurable hmK hmE
  by_cases hξ:ξ=0
  · subst ξ
    rw [annularSymbol_at_zero hmQ hQ (angularAtom_zero hK hmE),norm_zero]
    positivity
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
  exact (annularSymbol_uniform hmQ hQ (R:=R) (norm_pos_iff.mpr hξ)).trans <|
    (angularAtom_L1 hK hmE).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (angularAtom_mass_le_total hK hmE) (by norm_num)))

/-- Actual cutoff family converges pointwise on all genuine Fourier-L1
test functions, by exact angular-symbol convergence and inversion. -/
theorem actual_annularTail_cutoff_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(x:Plane):
    Tendsto (fun n=>annularTail (angularAtom K (angularCutoff K n)) S l f x) atTop (𝓝 (annularTail K S l f x)):=by
  let Q:ℕ→Circle→ℂ:=fun n=>angularAtom K (angularCutoff K n)
  let B:ℝ:=S.card*(2*(∫z,‖K z‖ ∂circleProb))
  have hmQ:∀n,Measurable (Q n):=fun n=>angularAtom_measurable hmK (angularCutoff_measurable hmK n)
  have hQ:∀n,Integrable (Q n) circleProb:=fun n=>angularAtom_integrable hK (angularCutoff_measurable hmK n)
  apply actual_fourier_dominated_pointwise_limit _ _ (fun n=>hf.annularTail (hmQ n) (hQ n) S l)
    (hf.annularTail hmK hK S l) (fun ξ=>B*‖𝓕 f ξ‖) (hf.fourier.norm.const_mul B) _ _ x
  · intro n ξ
    rw [annularTail_fourier (hmQ n) (hQ n) S l hf ξ,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _=>annularSymbol_cutoff_uniform hmK hK n ((2:ℝ)^j) ξ)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
  · intro ξ
    simp_rw [annularTail_fourier (hmQ _) (hQ _) S l hf ξ,annularTail_fourier hmK hK S l hf ξ]
    exact (tendsto_finsetSum _ (fun j _=>actualAnnularSymbol_cutoff_tendsto hmK hK hZero ((2:ℝ)^j) ξ)).mul_const (𝓕 f ξ)
end
end R324

end

/-! ## R324.ActualLlogLAnnularTailJump -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def angularPieceJumpBudget {n:ℕ}(K:Circle→ℂ)(J:ℝ):Option (Fin n)→ℝ
  | none=>7*offsetSumBudget 0 8 J
  | some m=>7*offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J
lemma angularPieceJumpBudget_pos {n:ℕ}(K:Circle→ℂ){J:ℝ}(hJ:0<J)(i:Option (Fin n)):
    0<angularPieceJumpBudget K J i:=by
  cases i with
  | none=>unfold angularPieceJumpBudget offsetSumBudget; positivity
  | some m=>
    unfold angularPieceJumpBudget offsetSumBudget
    have h:=angularJumpAtomA_pos K m.1
    positivity

def angularTotalJumpBudget (K:Circle→ℂ)(J:ℝ):ℝ:=
  42000*J*(8*(2+annularGeom.toReal)+(14+annularGeom.toReal)*
    (2*(1+(Real.log 2)⁻¹)*(orliczModular circleProb K 1).toReal+64))

lemma angularPieceJumpBudget_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hFin:orliczModular circleProb K 1<⊤){J:ℝ}(hJ:0<J)(n:ℕ):
    ∑i:Option (Fin n),angularPieceJumpBudget K J i≤ angularTotalJumpBudget K J:=by
  rw [Fintype.sum_option]
  change 7*offsetSumBudget 0 8 J+
    ∑m:Fin n,7*offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J≤_
  rw [Fin.sum_univ_eq_sum_range (fun m:ℕ=>7*offsetSumBudget (4*m+4) (angularJumpAtomA K m) J) n]
  have h1:∀m:ℕ,7*offsetSumBudget (4*m+4) (angularJumpAtomA K m) J≤
      (42000*J*(14+annularGeom.toReal))*((m+1:ℝ)*angularJumpAtomA K m):=by
    intro m
    unfold offsetSumBudget
    push_cast
    have hA:=angularJumpAtomA_pos K m
    have hm:0≤(m:ℝ):=by positivity
    have hg:0≤ annularGeom.toReal:=ENNReal.toReal_nonneg
    have he:2+3*(4*(m:ℝ)+4)+annularGeom.toReal≤(14+annularGeom.toReal)*(m+1):=by
      nlinarith only [hm,hg,mul_nonneg hm hg]
    calc
      _=(42000*J*angularJumpAtomA K m)*(2+3*(4*(m:ℝ)+4)+annularGeom.toReal):=by ring
      _≤(42000*J*angularJumpAtomA K m)*((14+annularGeom.toReal)*(m+1)):=mul_le_mul_of_nonneg_left he (by positivity)
      _=_:=by ring
  refine (add_le_add_right (Finset.sum_le_sum (fun m _=>h1 m)) _).trans ?_
  rw [←Finset.mul_sum]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (angularJumpAtom_weighted_sum hmK hK hFin n) (by positivity)) _).trans_eq ?_
  unfold angularTotalJumpBudget offsetSumBudget
  push_cast
  ring

theorem actual_angular_cutoff_annularTail_jump_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)(n:ℕ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>annularTail
      (angularAtom K (angularCutoff K n)) S (l i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*(angularTotalJumpBudget K J)^2):=by
  let w:Option (Fin n)→ℝ:=angularPieceJumpBudget K J
  have hw:∀i,0<w i:=angularPieceJumpBudget_pos K hJ
  have hW:0<∑i,w i:=Finset.sum_pos (fun i _=>hw i) ⟨none,Finset.mem_univ _⟩
  have hM:∀i:Option (Fin n),∀u,0<u→ENNReal.ofReal (u^2)*(∫⁻x,
      (finiteJumpCount (fun k:Time N=>annularTail (angularPiece K i) S (l k) f x) u:ℝ≥0∞))≤
      ENNReal.ofReal ((w i)^2):=by
    intro i u hu
    cases i with
    | none=>
      have hmE:=angularLowBand_measurable hmK
      have h:=actual_annular_tail_jump_atom_L2 (angularAtom_measurable hmK hmE) (angularAtom_integrable hK hmE)
        (angularAtom_zero hK hmE) 0 (show 0<(8:ℝ) by norm_num)
        (angularJumpLow_cost_bounds hmK hK).1 (angularJumpLow_cost_bounds hmK hK).2 S l hl hf hJ hu hBudget
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      change 48*(offsetSumBudget 0 8 J)^2≤(7*offsetSumBudget 0 8 J)^2
      nlinarith only [sq_nonneg (offsetSumBudget 0 8 J)]
    | some m=>
      have hmE:=angularDyadicBand_measurable hmK m.1
      have h:=actual_annular_tail_jump_atom_L2 (angularAtom_measurable hmK hmE) (angularAtom_integrable hK hmE)
        (angularAtom_zero hK hmE) (4*m.1+4) (angularJumpAtomA_pos K m.1)
        (angularJumpAtom_cost_bounds hmK hK m.1).1 (angularJumpAtom_cost_bounds hmK hK m.1).2 S l hl hf hJ hu hBudget
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      change 48*(offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J)^2≤
        (7*offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J)^2
      nlinarith only [sq_nonneg (offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J)]
  have h:=actual_finite_weighted_sum_jump_L2 volume
    (fun (i:Option (Fin n)) x k=>annularTail (angularPiece K i) S (l k) f x)
    (fun i k=>(hf.annularTail (angularPiece_measurable hmK i) (angularPiece_integrable hmK hK i) S (l k)).continuous.measurable)
    w hw hW rfl hlam hM
  simp_rw [←actual_annularTail_cutoff_eq hmK hK S _ n hf] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hW.le (angularPieceJumpBudget_sum hmK hK hFin hJ n) 2) (by norm_num)))

/-- Full genuine planar L² long jump of arbitrary measurable mean-zero
LlogL circle kernel, all finite dyadic annuli and increasing samples;
unit modular at scale 1 need not be bounded by 1, only finite. -/
theorem actual_LlogL_annularTail_jump_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>annularTail K S (l i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*(angularTotalJumpBudget K J)^2):=by
  exact actual_jump_L2_pointwise_limit volume
    (fun n x i=>annularTail (angularAtom K (angularCutoff K n)) S (l i) f x)
    (fun x i=>annularTail K S (l i) f x)
    (fun n i=>(hf.annularTail (angularAtom_measurable hmK (angularCutoff_measurable hmK n))
      (angularAtom_integrable hK (angularCutoff_measurable hmK n)) S (l i)).continuous.measurable)
    (fun x i=>actual_annularTail_cutoff_tendsto hmK hK hZero S (l i) hf x) hlam _
    (fun n=>actual_angular_cutoff_annularTail_jump_L2 hmK hK hFin S n l hl hf hJ hlam hBudget)
end
end R324

end

/-! ## R324.ActualMonotoneJumpReindex -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000
variable {N M:ℕ}{E:Type*}[NormedAddCommGroup E]

/-- Non-strict monotone reindex, repetitions cause no additional
positive-threshold jumps. Injection is only on genuine jump pairs. -/
lemma finiteJumpCount_monotone_subsequence (a:Time N→E)(e:Time M→Time N)(he:Monotone e)
    {lam:ℝ}(hlam:0<lam):
    finiteJumpCount (fun i=>a (e i)) lam≤ finiteJumpCount a lam:=by
  classical
  unfold finiteJumpCount
  apply Finset.sup_le
  intro S hS
  have hJ:FiniteJumpFamily (fun i=>a (e i)) lam S:=(Finset.mem_filter.mp hS).2
  have hStrict:∀p∈S,e p.1<e p.2:=by
    intro p hp
    refine lt_of_le_of_ne (he (hJ.1.1 p hp).le) ?_
    intro h
    have hh:=hJ.2 p hp
    change lam<‖a (e p.2)-a (e p.1)‖ at hh
    rw [h,sub_self,norm_zero] at hh
    exact (not_lt_of_ge hlam.le) hh
  let g:Interval M→Interval N:=fun p=>(e p.1,e p.2)
  have hg:∀p∈S,∀q∈S,g p=g q→p=q:=by
    intro p hp q hq heq
    by_contra hn
    have h1:e p.1=e q.1:=congrArg Prod.fst heq
    have h2:e p.2=e q.2:=congrArg Prod.snd heq
    rcases hJ.1.2 p hp q hq hn with h|h
    · exact (not_le_of_gt (hStrict p hp)) (h1 ▸ he h)
    · exact (not_le_of_gt (hStrict q hq)) (h1.symm ▸ he h)
  let T:=S.image g
  have hT:FiniteJumpFamily a lam T:=by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact hStrict q hq
    · intro p hp q hq hpq
      obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨q',hq',rfl⟩:=Finset.mem_image.mp hq
      exact (hJ.1.2 p' hp' q' hq' (fun h=>hpq (congrArg g h))).imp (fun h=>he h) (fun h=>he h)
    · intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact hJ.2 q hq
  rw [←Finset.card_image_of_injOn hg]
  exact finiteJumpCount_ge hT
end
end R324

end

/-! ## R324.ActualAnnularMonotoneJump -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2100000

theorem actual_LlogL_annularTail_jump_L2_monotone {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:Monotone l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>annularTail K S (l i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*(angularTotalJumpBudget K J)^2):=by
  let M:ℕ:=(l (Fin.last N)-l 0).toNat
  have hM:(M:ℤ)=l (Fin.last N)-l 0:=Int.toNat_of_nonneg (sub_nonneg.mpr (hl (Fin.zero_le _)))
  let L:Time M→ℤ:=fun i=>l 0+(i.1:ℤ)
  have hL:StrictMono L:=by intro i j hij;change l 0+(i.1:ℤ)<l 0+(j.1:ℤ);exact add_lt_add_right (show (i.1:ℤ)<(j.1:ℤ) by exact_mod_cast hij) _
  have h1:∀i:Time N,0≤ l i-l 0:=fun i=>sub_nonneg.mpr (hl (Fin.zero_le _))
  have h2:∀i:Time N,l i-l 0≤ M:=fun i=>by rw [hM];exact sub_le_sub_right (hl (Fin.le_last _)) _
  let e:Time N→Time M:=fun i=>⟨(l i-l 0).toNat,by have h:=h2 i;omega⟩
  have he:Monotone e:=by
    intro i j hij
    exact Int.toNat_le_toNat (sub_le_sub_right (hl hij) _)
  have hEq:∀i,L (e i)=l i:=by
    intro i
    change l 0+((l i-l 0).toNat:ℤ)=l i
    rw [Int.toNat_of_nonneg (h1 i)]
    ring
  have h:=actual_LlogL_annularTail_jump_L2 hmK hK hZero hFin S L hL hf hJ hlam hBudget
  apply le_trans _ h
  apply mul_le_mul_right
  apply lintegral_mono
  intro x
  have hh:=finiteJumpCount_monotone_subsequence (fun i=>annularTail K S (L i) f x) e he hlam
  simp_rw [hEq] at hh
  change (finiteJumpCount (fun i=>annularTail K S (l i) f x) lam:ℝ≥0∞)≤(finiteJumpCount (fun i=>annularTail K S (L i) f x) lam:ℝ≥0∞)
  exact_mod_cast hh
end
end R324

end

/-! ## R324.ActualPlanarAllRadiiJumpL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def longUnitJumpBudget:ℝ:=42000*(8*(2+annularGeom.toReal)+(14+annularGeom.toReal)*(2*(1+(Real.log 2)⁻¹)+64))
lemma longUnitJumpBudget_pos:0<longUnitJumpBudget:=by
  unfold longUnitJumpBudget
  have h:=Real.log_pos (by norm_num:1<(2:ℝ))
  positivity
lemma angularTotalJumpBudget_unit {K:Circle→ℂ}(hMod:orliczModular circleProb K 1≤1){J:ℝ}(hJ:0<J):
    angularTotalJumpBudget K J≤ longUnitJumpBudget*J:=by
  have hM: (orliczModular circleProb K 1).toReal≤1:=by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hMod
  unfold angularTotalJumpBudget longUnitJumpBudget
  have hlog:=Real.log_pos (by norm_num:1<(2:ℝ))
  have h:=mul_le_mul_of_nonneg_left hM (show 0≤2*(1+(Real.log 2)⁻¹) by positivity)
  calc
    _≤42000*J*(8*(2+annularGeom.toReal)+(14+annularGeom.toReal)*(2*(1+(Real.log 2)⁻¹)+64)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left (h.trans_eq (mul_one _)) _) (by positivity)) _
    _=_:=by ring

def planarUnitJumpBudget:ℝ≥0∞:=4*(ENNReal.ofReal (48*longUnitJumpBudget^2)+5*shortUnitBudget^2)
lemma planarUnitJumpBudget_finite:planarUnitJumpBudget≠⊤:=by
  unfold planarUnitJumpBudget
  apply ENNReal.mul_ne_top (by norm_num)
  apply ENNReal.add_ne_top.mpr
  exact ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by
    unfold shortUnitBudget
    exact ENNReal.mul_ne_top shortAtomConstant_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.ofReal_ne_top⟩)))⟩

/-- Genuine all finite positive radial samples, arbitrary monotone
(not just dyadic), actual mean-zero unit LlogL kernel, Schwartz data.
Long heat-offset argument and short radial square budget are combined
with the exact same physical outer truncation radius. -/
theorem actual_planar_unit_jump_all_radii_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤ R)
    (f:SchwartzMap Plane ℂ){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞))≤
      planarUnitJumpBudget*ENNReal.ofReal (J^2):=by
  have hFin:=hMod.trans_lt ENNReal.one_lt_top
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) hFin
  have hf:=fourierFunction_schwartz f
  obtain ⟨M,hM⟩:=hf.bounded
  let k:=fun i=>dyadicFloor (r i)
  have hk:Monotone k:=fun i j hij=>dyadicFloor_mono (hr0 i) (hr hij)
  let a:=k 0
  let b:=k (Fin.last N)+1
  let S:=Finset.Ico a b
  have hS:∀i,k i∈S:=fun i=>Finset.mem_Ico.mpr ⟨hk (Fin.zero_le _),lt_of_le_of_lt (hk (Fin.le_last _)) (by unfold b;omega)⟩
  let B:ℝ:=(2:ℝ)^b
  have hB:∀i,r i≤ B:=by
    intro i
    have hb:dyadicFloor (r i)+1≤ b:=show k i+1≤ k (Fin.last N)+1 from add_le_add_left (hk (Fin.le_last i)) 1
    exact (dyadicFloor_bounds (hr0 i)).2.le.trans (zpow_le_zpow_right₀ (by norm_num) hb)
  let long:Plane→Time N→ℂ:=fun x i=>annularTail K S (k i) f x
  let short:Plane→Time N→ℂ:=fun x i=>radialShortError K f (r i) x
  let U:Plane→ℝ≥0∞:=fun x=>(finiteJumpCount (long x) (lam/2):ℝ≥0∞)
  let V:Plane→ℝ≥0∞:=fun x=>∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x
  have hU:Measurable U:=jumpCount_ennreal_measurable _ (fun i=>(hf.annularTail hmK hK S (k i)).continuous.measurable) _
  have hV:Measurable V:=S.measurable_sum (fun j _=>spatialCircularEnergy_measurable hmK f.continuous.measurable _)
  have he:∀x i,euclideanPlaneAnnulus K f (r i) B x=long x i-short x i:=by
    intro x i
    unfold long short radialShortError S
    change euclideanPlaneAnnulus K f (r i) B x=annularTail K (Finset.Ico a b) (k i) f x-
      euclideanPlaneAnnulus K f ((2:ℝ)^(k i)) (r i) x
    rw [actual_annularTail_Ico_eq hmK hK f.continuous.measurable hM x (Finset.mem_Ico.mp (hS i)).1 (Finset.mem_Ico.mp (hS i)).2.le]
    unfold B
    rw [←actual_radial_annulus_add hmK hK f.continuous.measurable hM x (show 0<(2:ℝ)^(k i) by positivity) (dyadicFloor_bounds (hr0 i)).1 (hB i)]
    ring
  have hNeg:∀x,finiteJumpCount (fun i=>-short x i) (lam/2)=finiteJumpCount (short x) (lam/2):=by
    intro x
    unfold finiteJumpCount
    congr 1
    apply Finset.filter_congr
    intro T hT
    unfold FiniteJumpFamily
    simp_rw [show ∀a b:ℂ,-a- -b=-(a-b) by intro a b;ring,norm_neg]
  let c:=ENNReal.ofReal ((lam/2)^2)
  have hPt:∀x,c*(finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞)≤ c*U x+5*V x:=by
    intro x
    rw [actual_radial_tail_jump_invariance hmK hK f.continuous.measurable hM x r hr hr0 R B hR hB lam]
    simp_rw [he]
    have h:=finiteJumpCount_add (long x) (fun i=>-short x i) (lam/2) (lam/2)
    rw [show lam/2+lam/2=lam by ring,hNeg x] at h
    have h':(finiteJumpCount (fun i=>long x i-short x i) lam:ℝ≥0∞)≤
      U x+(finiteJumpCount (short x) (lam/2):ℝ≥0∞):=by
      change (finiteJumpCount (fun i=>long x i-short x i) lam:ℝ≥0∞)≤
        (finiteJumpCount (long x) (lam/2):ℝ≥0∞)+(finiteJumpCount (short x) (lam/2):ℝ≥0∞)
      exact_mod_cast (by simpa only [sub_eq_add_neg] using h)
    refine (mul_le_mul_right h' c).trans ?_
    rw [mul_add]
    exact add_le_add_right (actual_shortError_jump_pointwise hmK hK f.continuous.measurable hM r hr hr0 S hS x (show 0<lam/2 by positivity)) _
  have hMe:Measurable (fun x:Plane=>(finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞)):=by
    apply jumpCount_ennreal_measurable
    intro i
    simp_rw [actual_euclideanPlaneAnnulus_eq hmK hK f.continuous.measurable hM (hr0 i) (hR i)]
    exact (planeAnnulus_measurable hmK (f.continuous.measurable.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).symm.continuous.measurable) (r i) R).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).continuous.measurable
  have hJoin:c*(∫⁻x,(finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞))≤
      c*(∫⁻x,U x)+5*(∫⁻x,V x):=by
    rw [←lintegral_const_mul _ hMe,←lintegral_const_mul _ hU,←lintegral_const_mul _ hV,
      ←lintegral_add_left (f:=fun x=>c*U x) (measurable_const.mul hU) (fun x=>5*V x)]
    exact lintegral_mono hPt
  have hLong:c*(∫⁻x,U x)≤ ENNReal.ofReal (48*(longUnitJumpBudget*J)^2):=
    (actual_LlogL_annularTail_jump_L2_monotone hmK hK hZero hFin S k hk hf hJ (by positivity) hInput).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold angularTotalJumpBudget;have hlog:=Real.log_pos (by norm_num:1<(2:ℝ));positivity)
        (angularTotalJumpBudget_unit hMod hJ) 2) (by norm_num)))
  have hShort:(∫⁻x,V x)≤ shortUnitBudget^2*ENNReal.ofReal (J^2):=
    (actual_LlogL_unit_short_energy hmK hZero hMod S f).trans (mul_le_mul_right hInput _)
  have hLambda:ENNReal.ofReal (lam^2)=4*c:=by
    unfold c
    rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
    congr 1
    ring
  rw [hLambda,mul_assoc]
  refine (mul_le_mul_right hJoin 4).trans ((mul_le_mul_right (add_le_add hLong (mul_le_mul_right hShort 5)) 4).trans_eq ?_)
  have hE:ENNReal.ofReal (48*(longUnitJumpBudget*J)^2)=ENNReal.ofReal (48*longUnitJumpBudget^2)*ENNReal.ofReal (J^2):=by
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hE]
  unfold planarUnitJumpBudget
  ring
end
end R324

end

/-! ## R324.ActualCircularEnergyParsevalClass -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2500000

/-- Tonelli + actual Fourier squared identity, for continuous angular
averages of translates, at every real radius and all Schwartz input. -/
theorem actual_circular_energy_parseval_class {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {f:Plane→ℂ}(hf:FourierFunctionClass f)(R:ℝ):
    (∫⁻x,spatialCircularEnergy K R f x)=∫⁻ξ,frequencyCircularEnergy K R ξ*ENNReal.ofReal (‖𝓕 (f:Plane→ℂ) ξ‖^2):=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  let A:Plane×ℝ→ℝ≥0∞:=fun p=>radialEnergyWeight p.2*ENNReal.ofReal (‖circularConvolution K (R*p.2) f p.1‖^2)
  let B:Plane×ℝ→ℝ≥0∞:=fun p=>radialEnergyWeight p.2*ENNReal.ofReal (‖circularSymbol K (R*p.2) p.1‖^2)
  let F:Plane→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖𝓕 (f:Plane→ℂ) ξ‖^2)
  have hM:Measurable (fun p:Plane×ℝ=>(R*p.2,p.1)):=(measurable_const.mul measurable_snd).prodMk measurable_fst
  have hmA:Measurable A:=(radialEnergyWeight_measurable.comp measurable_snd).mul
    (((circularConvolution_joint_measurable hmK hf.continuous.measurable).comp hM).norm.pow_const 2 |>.ennreal_ofReal)
  have hmB:Measurable B:=(radialEnergyWeight_measurable.comp measurable_snd).mul
    (((circularSymbol_joint_measurable hmK).comp hM).norm.pow_const 2 |>.ennreal_ofReal)
  have hmF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  have hmBF:Measurable (fun p:Plane×ℝ=>B p*F p.1):=hmB.mul (hmF.comp measurable_fst)
  have hL:(∫⁻x,spatialCircularEnergy K R f x)=∫⁻t,∫⁻x,A (x,t) ∂volume ∂η:=by
    change (∫⁻x,∫⁻t,A (x,t) ∂η ∂volume)=_
    rw [←lintegral_prod _ hmA.aemeasurable,lintegral_prod_symm _ hmA.aemeasurable]
  have hR:(∫⁻ξ,frequencyCircularEnergy K R ξ*F ξ)=∫⁻t,∫⁻ξ,B (ξ,t)*F ξ ∂volume ∂η:=by
    change (∫⁻ξ,(∫⁻t,B (ξ,t) ∂η)*F ξ)=_
    have he:∀ξ:Plane,(∫⁻t,B (ξ,t) ∂η)*F ξ=∫⁻t,B (ξ,t)*F ξ ∂η:=by
      intro ξ
      exact (lintegral_mul_const _ (hmB.comp (measurable_const.prodMk measurable_id))).symm
    simp_rw [he]
    rw [←lintegral_prod _ hmBF.aemeasurable,lintegral_prod_symm _ hmBF.aemeasurable]
  rw [hL,hR]
  apply lintegral_congr
  intro t
  have hClass:FourierFunctionClass (circularConvolution K (R*t) f):=hf.shift circleProb hmK hK (circularShift_measurable _)
  have hEq:=fourierFunction_parseval hClass
  simp_rw [show ∀ξ,𝓕 (circularConvolution K (R*t) f) ξ=circularSymbol K (R*t) ξ*𝓕 f ξ by
    intro ξ;exact actual_shiftConvolution_fourier circleProb hmK hK (circularShift_measurable _) hf.continuous.measurable hf.integrable ξ,norm_mul,mul_pow] at hEq
  have hSym:Measurable (circularSymbol K (R*t)):=shiftMultiplier_measurable circleProb hmK (circularShift_measurable _)
  have hC:Measurable (circularConvolution K (R*t) f):=
    ((circularConvolution_joint_measurable hmK hf.continuous.measurable).comp (measurable_const.prodMk measurable_id))
  have hFm:Measurable (fun ξ:Plane=>‖𝓕 (f:Plane→ℂ) ξ‖^2):=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2
  have hProd:Measurable (fun ξ:Plane=>ENNReal.ofReal (‖circularSymbol K (R*t) ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2)):=
    ((hSym.norm.pow_const 2).mul hFm).ennreal_ofReal
  have hAlin:(∫⁻x,A (x,t) ∂volume)=radialEnergyWeight t*(∫⁻x,ENNReal.ofReal (‖circularConvolution K (R*t) f x‖^2)):=by
    change (∫⁻x:Plane,radialEnergyWeight t*ENNReal.ofReal (‖circularConvolution K (R*t) f x‖^2) ∂(volume:Measure Plane))=_
    exact lintegral_const_mul (μ:=volume) (radialEnergyWeight t) (hC.norm.pow_const 2 |>.ennreal_ofReal)
  have hBlin:(∫⁻ξ,B (ξ,t)*F ξ ∂volume)=radialEnergyWeight t*(∫⁻ξ,ENNReal.ofReal (‖circularSymbol K (R*t) ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2)):=by
    have hEqPoint:∀ξ:Plane,B (ξ,t)*F ξ=radialEnergyWeight t*ENNReal.ofReal (‖circularSymbol K (R*t) ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2):=by
      intro ξ
      unfold B F
      rw [ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]
    simp_rw [hEqPoint]
    exact lintegral_const_mul (μ:=volume) (radialEnergyWeight t) hProd
  rw [hAlin,hBlin,hEq]
end
end R324

end

/-! ## R324.ActualCircularEnergyClass -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000
theorem actual_circular_spatial_energy_receiver_class {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(B:ℝ≥0∞)
    (hB:∀ξ:Plane,∑j∈S,ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)≤ B):
    (∫⁻x,∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x)≤ B*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let E:ℤ→Plane→ℝ≥0∞:=fun j=>spatialCircularEnergy K ((2:ℝ)^j) f
  let W:ℤ→Plane→ℝ≥0∞:=fun j=>frequencyCircularEnergy K ((2:ℝ)^j)
  let F:Plane→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖𝓕 (f:Plane→ℂ) ξ‖^2)
  have hE:∀j,Measurable (E j):=fun j=>spatialCircularEnergy_measurable hmK hf.continuous.measurable _
  have hW:∀j,Measurable (W j):=fun j=>frequencyCircularEnergy_measurable hmK _
  have hF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  change (∫⁻x,∑j∈S,E j x)≤_
  rw [lintegral_finsetSum S (fun j _=>hE j)]
  have hEq:∀j,(∫⁻x,E j x)=∫⁻ξ,W j ξ*F ξ:=fun j=>actual_circular_energy_parseval_class hmK hK hf _
  simp_rw [hEq]
  rw [←lintegral_finsetSum (f:=fun j ξ=>W j ξ*F ξ) S (fun j _=>(hW j).mul hF)]
  have hh:(∫⁻ξ,∑j∈S,W j ξ*F ξ)≤∫⁻ξ,B*F ξ:=by
    apply lintegral_mono
    intro ξ
    change (∑j∈S,W j ξ*F ξ)≤ B*F ξ
    rw [←Finset.sum_mul]
    apply mul_le_mul_left
    unfold W
    simp_rw [frequencyCircularEnergy_eq K hmK]
    exact hB ξ
  exact hh.trans_eq (by rw [lintegral_const_mul _ hF];unfold F;rw [←fourierFunction_parseval hf])
theorem actual_LlogL_unit_short_energy_class {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (S:Finset ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    (∫⁻x,∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x)≤ shortUnitBudget^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  apply actual_circular_spatial_energy_receiver_class hmK hK S hf (shortUnitBudget^2)
  intro ξ
  have h:=actual_frequencyEnergyNorm_LlogL_budget hmK hK hZero S ξ
  have hB:shortModularBudget K≤ shortUnitBudget:=by
    unfold shortModularBudget shortUnitBudget
    apply mul_le_mul_right
    exact add_le_add_right (mul_le_of_le_one_right' hMod) _
  have hh:=ENNReal.rpow_le_rpow (h.trans hB) (by norm_num:0≤(2:ℝ))
  unfold frequencyEnergyNorm at hh
  rw [←ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one] at hh
  simp_rw [frequencyCircularEnergy_eq K hmK] at hh
  simpa only [show shortUnitBudget^(2:ℝ)=shortUnitBudget^(2:ℕ) from ENNReal.rpow_natCast shortUnitBudget 2] using hh
end
end R324

end

