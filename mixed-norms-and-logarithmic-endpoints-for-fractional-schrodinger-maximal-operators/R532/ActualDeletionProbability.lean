module
public import R532.ActualDeletionCounting
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1500000

def actualDeletionFine (c C δ:ℝ):ℝ:=min c C*δ/4

def actualDeletionBig (C δ:ℝ):ℝ:=2*C/δ

def actualDeletionScaleConstant (c C:ℝ):ℝ:=8*C/min c C

theorem actualDeletion_ratio {c C δ:ℝ}(hc:0<c)(hC:0<C)(hδ:0<δ):
    actualDeletionBig C δ/actualDeletionFine c C δ=actualDeletionScaleConstant c C*(1/δ)^2:=by
  unfold actualDeletionBig actualDeletionFine actualDeletionScaleConstant
  field_simp[ne_of_gt (lt_min hc hC),hδ.ne'] <;> ring

theorem actualDeletion_parameter_bounds {c C lam δ:ℝ}(hc:0<c)(hC:0<C)(hLam:1<lam)(hδ:0<δ)(hδ1:δ<1/8):
    let A:=actualDeletionFine c C δ
    let B:=actualDeletionBig C δ
    let m:=Nat.ceil (Real.log (B/A)/Real.log lam)+1
    let K:=Nat.ceil (Real.log (1/δ)/Real.log 2)+1
    let C0:=actualDeletionScaleConstant c C
    let D:ℝ:=(2+(Real.log C0+2)/Real.log lam)*(2+1/Real.log 2)
    0<A ∧ 0<B ∧ B≤A*lam^m ∧ Real.log (1/δ)/Real.log 2<(K:ℝ) ∧
      ((m:ℝ)*(K:ℝ))≤D*(1+Real.log (1/δ))^2 := by
  let A:=actualDeletionFine c C δ
  let B:=actualDeletionBig C δ
  let C0:=actualDeletionScaleConstant c C
  let ell:=Real.log (1/δ)
  let m:=Nat.ceil (Real.log (B/A)/Real.log lam)+1
  let K:=Nat.ceil (ell/Real.log 2)+1
  have hmin:0<min c C:=lt_min hc hC
  have hA:0<A:=by dsimp[A,actualDeletionFine];positivity
  have hB:0<B:=by dsimp[B,actualDeletionBig];positivity
  have hC0:1≤C0:=by
    dsimp[C0,actualDeletionScaleConstant]
    exact (one_le_div hmin).2 ((min_le_right _ _).trans (by linarith))
  have hLogC:0≤Real.log C0:=Real.log_nonneg hC0
  have hInv:1≤1/δ:=(one_le_div hδ).2 (by linarith)
  have hEll:0≤ell:=Real.log_nonneg hInv
  have hL:0<Real.log lam:=Real.log_pos hLam
  have h2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hRatio:1≤B/A:=by
    rw[actualDeletion_ratio hc hC hδ]
    exact one_le_mul_of_one_le_of_one_le hC0 (one_le_pow₀ hInv)
  have hlogratio:Real.log (B/A)=Real.log C0+2*ell:=by
    rw[actualDeletion_ratio hc hC hδ,Real.log_mul (by linarith: C0≠0) (by positivity),Real.log_pow]
    rfl
  have hmr:Real.log (B/A)/Real.log lam≤(m:ℝ):=by
    have H:=Nat.le_ceil (Real.log (B/A)/Real.log lam)
    dsimp[m];push_cast;linarith
  have hGap:B≤A*lam^m:=by
    rw[mul_comm A]
    apply (div_le_iff₀ hA).1
    apply (Real.log_le_log_iff (div_pos hB hA) (by positivity)).1
    rw[Real.log_pow]
    exact (div_le_iff₀ hL).1 hmr
  have hK:ell/Real.log 2<(K:ℝ):=by
    have H:=Nat.le_ceil (ell/Real.log 2)
    dsimp[K];push_cast;linarith
  have hmBound:(m:ℝ)≤(2+(Real.log C0+2)/Real.log lam)*(1+ell):=by
    have H:=Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hRatio) hL.le)
    have hM:(m:ℝ)≤2+Real.log (B/A)/Real.log lam:=by dsimp[m];push_cast;linarith
    rw[hlogratio,add_div,mul_div_assoc] at hM
    have hX:0≤Real.log C0/Real.log lam:=div_nonneg hLogC hL.le
    have hY:0≤2/Real.log lam:=by positivity
    have hE:2*ell/Real.log lam=(2/Real.log lam)*ell:=by ring
    rw[←mul_div_assoc,hE] at hM
    rw[add_div]
    nlinarith [mul_nonneg hX hEll,mul_nonneg hY hEll]
  have hKBound:(K:ℝ)≤(2+1/Real.log 2)*(1+ell):=by
    have H:=Nat.ceil_lt_add_one (div_nonneg hEll h2.le)
    have hN:(K:ℝ)≤2+ell/Real.log 2:=by dsimp[K];push_cast;linarith
    have hE:ell/Real.log 2=(1/Real.log 2)*ell:=by ring
    rw[hE] at hN
    nlinarith [show 0≤1/Real.log 2 by positivity,mul_nonneg hEll (show 0≤1/Real.log 2 by positivity)]
  refine ⟨hA,hB,hGap,hK,?_⟩
  exact (mul_le_mul hmBound hKBound (Nat.cast_nonneg K) (by positivity)).trans_eq (by ring)

def actualDeletionBudget (c C lam:ℝ):ℝ:=(2+(Real.log (actualDeletionScaleConstant c C)+2)/Real.log lam)*(2+1/Real.log 2)

/-- Lemma 4.1 on the normalized actual input law; arbitrary probability
space, arbitrary measurable time selection, geometric scales. -/
theorem actual_time_deletion_probability_fixed {X:Type*}[MeasurableSpace X](ν:Measure X)[IsProbabilityMeasure ν]
    (T:X→ℝ)(hT:Measurable T){c C lam:ℝ}(hc:0<c)(hC:0<C)(hLam:1<lam):
    let D:=actualDeletionBudget c C lam
    0≤D∧∀a:ℕ→ℝ,(∀j,0<a j)→(∀j,lam*a j≤a (j+1))→∀δ:ℝ,0<δ→δ<1/8→
      ∃S:ℕ→Set X,(∀j,MeasurableSet (S j))∧
        (∑'j,ν (S j))≤ENNReal.ofReal (D*(1+Real.log (1/δ))^2) ∧
        ∀j x,x∉S j→ν {y|c*δ*a j≤dist (T y) (T x)∧dist (T y) (T x)≤C*δ⁻¹*a j∧y∉S j}≤ENNReal.ofReal δ:=by
  let C0:=actualDeletionScaleConstant c C
  let D:ℝ:=(2+(Real.log C0+2)/Real.log lam)*(2+1/Real.log 2)
  have hC0:1≤C0:=by
    dsimp[C0,actualDeletionScaleConstant]
    exact (one_le_div (lt_min hc hC)).2 ((min_le_right _ _).trans (by linarith))
  have hCLog:0≤Real.log C0:=Real.log_nonneg hC0
  have hL:0<Real.log lam:=Real.log_pos hLam
  have h2:0<Real.log 2:=Real.log_pos (by norm_num)
  refine ⟨by dsimp[actualDeletionBudget];change 0≤D;dsimp[D];positivity,?_⟩
  intro a ha hStep δ hδ hδ1
  let A:=actualDeletionFine c C δ
  let B:=actualDeletionBig C δ
  let m:=Nat.ceil (Real.log (B/A)/Real.log lam)+1
  let K:=Nat.ceil (Real.log (1/δ)/Real.log 2)+1
  obtain ⟨hA,hB,hGap,hK,hBudget⟩:=actualDeletion_parameter_bounds hc hC hLam hδ hδ1
  let S:=fun j=>actualTimeDeleted ν T (A*a j) (B*a j) δ
  have hS:∀j,MeasurableSet (S j):=fun _=>actualTimeDeleted_measurable ν hT _ _ _
  refine ⟨S,hS,?_,?_⟩
  · rw[tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    have H:=sum_deleted_mass_le (ν:=ν) s (D:=S) (fun j _=>hS j)
      (B:=((m:ℝ)*(K:ℝ))) (fun x=>by
        have HH:=actual_deletion_count_finite ν T x s a ha hLam hA hB hδ (by linarith) hStep m K hGap hK
        exact_mod_cast HH)
    exact H.trans (ENNReal.ofReal_le_ofReal hBudget)
  · intro j x hx
    let b:=C*δ⁻¹*a j
    have hbb:0≤b:=mul_nonneg (mul_nonneg hC.le (inv_nonneg.mpr hδ.le)) (ha j).le
    have hFine1:A*a j≤b:=by
      have H:min c C≤C:=min_le_right _ _
      have hδle:δ/4≤δ⁻¹:=by
        rw[←one_div]
        apply (le_div_iff₀ hδ).2
        change δ/4*δ≤1
        nlinarith [show 0≤δ*δ by positivity]
      dsimp[A,actualDeletionFine,b]
      calc
        _=(min c C)*(δ/4)*a j:=by ring
        _≤C*δ⁻¹*a j:=mul_le_mul_of_nonneg_right (mul_le_mul H hδle (by positivity) hC.le) (ha j).le
    have hFine2:2*(A*a j)<c*δ*a j:=by
      have H:min c C≤c:=min_le_left _ _
      have H':min c C*δ*a j≤c*δ*a j:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H hδ.le) (ha j).le
      have hp:0<c*δ*a j:=mul_pos (mul_pos hc hδ) (ha j)
      dsimp[A,actualDeletionFine]
      nlinarith
    have hEq:B*a j=2*b:=by dsimp[B,actualDeletionBig,b];ring
    change x∉actualTimeDeleted ν T (A*a j) (B*a j) δ at hx
    rw[hEq] at hx
    have H:=actualTime_surviving_row ν hT (mul_nonneg hA.le (ha j).le) hFine1 hFine2 hbb hδ hx
    change ν {y|c*δ*a j≤dist (T y) (T x)∧dist (T y) (T x)≤b∧y∉actualTimeDeleted ν T (A*a j) (B*a j) δ}≤_
    rw[hEq]
    exact H


theorem actual_time_deletion_probability {X:Type*}[MeasurableSpace X](ν:Measure X)[IsProbabilityMeasure ν]
    (T:X→ℝ)(hT:Measurable T){c C lam:ℝ}(hc:0<c)(hC:0<C)(hLam:1<lam):
    ∃D:ℝ,0≤D∧∀a:ℕ→ℝ,(∀j,0<a j)→(∀j,lam*a j≤a (j+1))→∀δ:ℝ,0<δ→δ<1/8→
      ∃S:ℕ→Set X,(∀j,MeasurableSet (S j))∧
        (∑'j,ν (S j))≤ENNReal.ofReal (D*(1+Real.log (1/δ))^2) ∧
        ∀j x,x∉S j→ν {y|c*δ*a j≤dist (T y) (T x)∧dist (T y) (T x)≤C*δ⁻¹*a j∧y∉S j}≤ENNReal.ofReal δ:=
  ⟨actualDeletionBudget c C lam,actual_time_deletion_probability_fixed ν T hT hc hC hLam⟩

end
end R532
