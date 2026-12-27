module

public import R256.ActualNorms
public import R256.ActualBinaryMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Integral.Layercake

/-! ## R256.ActualEndpointGrowth -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

noncomputable def psiLowerConstant : ℝ := (3/4)/(1+Real.log 2)
noncomputable def psiUpperU : ℝ := max 1 (Real.sqrt (orliczL 1 / psiLowerConstant))
noncomputable def growthLogConstant : ℝ :=
  max 1 (((Real.log (Real.exp 1+Real.log 2+1)+1)/Real.log 2+1 +
        psiUpperU*orliczL 1/Real.log 2)/psiLowerConstant)

theorem psiLowerConstant_pos : 0 < psiLowerConstant := by
  unfold psiLowerConstant
  have h := Real.log_pos (by norm_num : (1:ℝ)<2)
  positivity

theorem psiAlpha_one_eq : orliczPsiAlpha 1 = orliczPsi := by
  funext u
  unfold orliczPsiAlpha orliczPsi
  simp [Real.rpow_one]

theorem psi_unit_support {u : ℝ} (hu : 0<u) (h : orliczPsi u≤1) : u ≤ psiUpperU := by
  by_cases hu1 : u≤1
  · exact hu1.trans (le_max_left ..)
  · have hL0 := orliczL_pos hu
    have hL := orliczL_antitone (by norm_num : 0<(1:ℝ)) (le_of_not_ge hu1)
    have hlower := (orliczPsi_ge hu).trans h
    change psiLowerConstant*(u^2/orliczL u)≤1 at hlower
    have hh : u^2 ≤ orliczL 1 / psiLowerConstant := by
      apply (le_div_iff₀ psiLowerConstant_pos).mpr
      rw [← mul_div_assoc,div_le_iff₀ hL0,one_mul] at hlower
      nlinarith
    have hsq : u ≤ Real.sqrt (orliczL 1 / psiLowerConstant) := by
      have hh' := Real.sqrt_le_sqrt hh
      rwa [Real.sqrt_sq hu.le] at hh'
    exact hsq.trans (le_max_right ..)

theorem small_u_doublelog {u : ℝ} (hu : 0<u) (hu1 : u≤1) :
    orliczL u ≤ Real.log (Real.exp 1+Real.log 2+1) + Real.log (2+(-Real.log u)) := by
  let v := -Real.log u
  have hv : 0≤v := neg_nonneg.mpr (Real.log_nonpos hu.le hu1)
  have hexp : Real.exp v = 1/u := by unfold v; rw [Real.exp_neg,Real.exp_log hu,one_div]
  let E := Real.exp 1
  have hE : 0<E := Real.exp_pos _
  have hsum : Real.exp E + Real.exp v ≤ 2 * Real.exp (E+v) := by
    have h1 := Real.exp_le_exp.mpr (show E≤E+v by linarith)
    have h2 := Real.exp_le_exp.mpr (show v≤E+v by linarith)
    linarith
  have hlog := Real.log_le_log (show 0<Real.exp E+Real.exp v by positivity) hsum
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hlog
  have hbound : Real.log (Real.exp E+Real.exp v) ≤ (E+Real.log 2+1)*(2+v) := by
    have hl2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    nlinarith
  unfold orliczL
  rw [← hexp]
  change Real.log (Real.log (Real.exp E+Real.exp v)) ≤ _
  have hpos : 0 < Real.log (Real.exp E+Real.exp v) := by
    rw [hexp]
    exact lt_trans (Real.exp_pos _) (exp_one_lt_log_arg hu)
  have hh := Real.log_le_log hpos hbound
  rw [Real.log_mul (by have := Real.log_pos (by norm_num : (1:ℝ)<2); positivity)
                  (by positivity)] at hh
  exact hh

theorem psi_rpow_modular_control (r u : ℝ) (hr : 2<r) (hr3 : r≤3)
    (hu : 0≤u) (hmod : orliczPsi u≤1) :
    u^r ≤ growthLogConstant*(growthA r)^2*orliczPsi u := by
  by_cases huz : u=0
  · simp [huz, Real.zero_rpow (ne_of_gt (show 0<r by linarith)),orliczPsi]
  have hu0 : 0<u := lt_of_le_of_ne hu (Ne.symm huz)
  let G := Real.log (2+1/(r-2))
  have hG0 : 0<G := Real.log_pos (two_lt_two_add_inv hr |>.trans' (by norm_num))
  have hG : Real.log 2 ≤ G := log_two_le_log_growth_arg hr
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  let C := Real.log (Real.exp 1+Real.log 2+1)
  have hC : 0≤C := by unfold C; apply Real.log_nonneg; linarith [Real.exp_pos 1]
  have hGc : 0<growthLogConstant := by unfold growthLogConstant; exact lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hbound : u^(r-2)*orliczL u ≤
      ((C+1)/Real.log 2+1+psiUpperU*orliczL 1/Real.log 2)*G := by
    by_cases hu1 : u≤1
    · let v := -Real.log u
      have hv : 0≤v := neg_nonneg.mpr (Real.log_nonpos hu hu1)
      have hE : u^(r-2)=Real.exp (-(r-2)*v) := by
        rw [Real.rpow_def_of_pos hu0]
        congr 1
        unfold v
        ring
      have hE1 : Real.exp (-(r-2)*v)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hsmall := small_u_doublelog hu0 hu1
      have h := endpoint_implies_growth_bound hr hv
      have hh : u^(r-2)*orliczL u ≤ C + G + 1 := by
        rw [hE]
        refine (mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le).trans ?_
        have hmul := mul_le_mul_of_nonneg_right hE1 hC
        unfold v at h
        change Real.exp (-(r-2)*v)*Real.log (2+v)≤G+1 at h
        nlinarith
      refine hh.trans ?_
      have hratio : 1≤G/Real.log 2 := (le_div_iff₀ hlog2).mpr (by simpa using hG)
      have hpos : 0≤psiUpperU*orliczL 1/Real.log 2 := by
        have hU : 0≤psiUpperU := (zero_le_one.trans (le_max_left ..))
        exact div_nonneg (mul_nonneg hU (orliczL_pos zero_lt_one).le) hlog2.le
      have hcG : C+1 ≤ ((C+1)/Real.log 2)*G := by
        calc C+1 = ((C+1)/Real.log 2)*Real.log 2 := by field_simp [ne_of_gt hlog2]
          _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)
      nlinarith [mul_nonneg hpos hG0.le]
    · have huge : 1≤u := le_of_not_ge hu1
      have hpow : u^(r-2)≤u := by
        calc u^(r-2) ≤ u^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le huge (by linarith)
          _ = _ := Real.rpow_one _
      have hU := psi_unit_support hu0 hmod
      have hL := orliczL_antitone zero_lt_one huge
      have hh := mul_le_mul (hpow.trans hU) hL (orliczL_pos hu0).le
        (show 0≤psiUpperU from zero_le_one.trans (le_max_left ..))
      refine hh.trans ?_
      have hratio : 1≤G/Real.log 2 := (le_div_iff₀ hlog2).mpr (by simpa using hG)
      have hpos : 0≤psiUpperU*orliczL 1 :=
        mul_nonneg (zero_le_one.trans (le_max_left ..)) (orliczL_pos zero_lt_one).le
      have hpre : 0≤(C+1)/Real.log 2+1 := by positivity
      have hcG : psiUpperU*orliczL 1 ≤ (psiUpperU*orliczL 1/Real.log 2)*G := by
        calc psiUpperU*orliczL 1 = (psiUpperU*orliczL 1/Real.log 2)*Real.log 2 := by field_simp [ne_of_gt hlog2]
          _ ≤ _ := mul_le_mul_of_nonneg_left hG (div_nonneg hpos hlog2.le)
      nlinarith [mul_nonneg hpre hG0.le]
  have hL := orliczL_pos hu0
  have hlow := orliczPsi_ge hu0
  change psiLowerConstant*(u^2/orliczL u) ≤ orliczPsi u at hlow
  have hK : ((C+1)/Real.log 2+1+psiUpperU*orliczL 1/Real.log 2) ≤
      growthLogConstant*psiLowerConstant := by
    apply (div_le_iff₀ psiLowerConstant_pos).mp
    exact le_max_right ..
  have hh := hbound.trans (mul_le_mul_of_nonneg_right hK hG0.le)
  have hf : u^2/orliczL u ≥ 0 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hh hf
  have hfact : u^(r-2)*orliczL u*(u^2/orliczL u)=u^r := by
    calc u^(r-2)*orliczL u*(u^2/orliczL u) = u^(r-2)*u^2 := by
          field_simp [ne_of_gt hL] <;> ring
        _ = u^r := by
          rw [← Real.rpow_natCast (u) 2,← Real.rpow_add hu0]
          congr 1
          ring
  rw [hfact] at hmul
  rw [growthA_sq hr]
  change _ ≤ growthLogConstant*G*orliczPsi u
  calc u^r ≤ growthLogConstant*psiLowerConstant*G*(u^2/orliczL u) := hmul
    _ = growthLogConstant*G*(psiLowerConstant*(u^2/orliczL u)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)


noncomputable def endpointGrowthC : ℝ :=
  Real.sqrt (max (1/Real.log 2) growthLogConstant)

theorem endpointGrowthC_pos : 0 < endpointGrowthC := by
  unfold endpointGrowthC
  apply Real.sqrt_pos.mpr
  exact lt_of_lt_of_le (one_div_pos.mpr (Real.log_pos (by norm_num))) (le_max_left ..)

theorem partition_endpoint_controls_growth {H : Type*} [NormedAddCommGroup H]
    (r : ℝ) (hr : 2<r) (hr3 : r≤3) (m : ℕ→H) {n : ℕ}
    (π : Fin (n+1)→ℕ) :
    rPartition r m π ≤ ENNReal.ofReal (endpointGrowthC*growthA r) *
      luxPartition (orliczPsiAlpha 1) m π := by
  let D := endpointGrowthC*growthA r
  have hD : 0<D := mul_pos endpointGrowthC_pos (growthA_pos hr)
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hA := growthA_pos hr
  have hDC : growthLogConstant*(growthA r)^2 ≤ D^2 := by
    unfold D endpointGrowthC
    rw [mul_pow,Real.sq_sqrt (by
      exact le_trans (one_div_pos.mpr hlog2).le (le_max_left ..))]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)
  have hD1 : 1≤D := by
    have hsq : 1≤D^2 := by
      unfold D endpointGrowthC
      rw [mul_pow,Real.sq_sqrt (le_trans (one_div_pos.mpr hlog2).le (le_max_left ..)),growthA_sq hr]
      calc (1:ℝ) = (1/Real.log 2)*Real.log 2 := by field_simp [ne_of_gt hlog2]
        _ ≤ _ := mul_le_mul (le_max_left ..) (log_two_le_log_growth_arg hr) hlog2.le
          ((one_div_pos.mpr hlog2).le.trans (le_max_left ..))
    nlinarith
  change rPartition r m π ≤ ENNReal.ofReal D * _
  rw [mul_comm]
  apply (ENNReal.div_le_iff_le_mul (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hD))) (Or.inl ENNReal.ofReal_ne_top)).mp
  apply le_sInf
  rintro _ ⟨b,hb,hmod,rfl⟩
  apply (ENNReal.div_le_iff_le_mul (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hD))) (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [← ENNReal.ofReal_mul hb.le]
  unfold rPartition
  apply ENNReal.ofReal_le_ofReal
  rw [psiAlpha_one_eq] at hmod
  have hnonneg (i : Fin n) : 0 ≤ increment m π i / b := div_nonneg (norm_nonneg _) hb.le
  have hpsi (i : Fin n) : 0≤orliczPsi (increment m π i/b) := by
    rw [← psiAlpha_one_eq]
    exact PsiAlpha_nonneg (by norm_num) (hnonneg i)
  have hpoint (i : Fin n) : orliczPsi (increment m π i/b)≤1 := by
    exact (Finset.single_le_sum (f:=fun j=>orliczPsi (increment m π j/b)) (fun j _ => hpsi j) (Finset.mem_univ i)).trans hmod
  have hsum : (∑ i : Fin n, increment m π i ^ r) ≤ b^r*(D^2) := by
    calc (∑ i : Fin n, increment m π i ^ r)
        = ∑ i : Fin n, b^r*(increment m π i/b)^r := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Real.mul_rpow hb.le (hnonneg i)]
          congr 1
          field_simp [hb.ne']
      _ ≤ ∑ i : Fin n, b^r*(D^2*orliczPsi (increment m π i/b)) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left ((psi_rpow_modular_control r _ hr hr3 (hnonneg i) (hpoint i)).trans
            (mul_le_mul_of_nonneg_right hDC (hpsi i))) (Real.rpow_nonneg hb.le _)
      _ = b^r * (D^2 * ∑ i : Fin n, orliczPsi (increment m π i/b)) := by
          rw [Finset.mul_sum,Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [modular] using mul_le_mul_of_nonneg_left hmod (sq_nonneg D)) (Real.rpow_nonneg hb.le _)
  have hr0 : 0<r := by linarith
  calc (∑ i : Fin n, increment m π i ^ r)^(1/r) ≤ (b^r*(D^2))^(1/r) :=
      Real.rpow_le_rpow (Finset.sum_nonneg (fun i _=>Real.rpow_nonneg (norm_nonneg _) _)) hsum (one_div_pos.mpr hr0).le
    _ = b * D^(2/r) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hb.le _) (sq_nonneg D),← Real.rpow_mul hb.le,
          show r*(1/r)=1 by field_simp [ne_of_gt hr0],Real.rpow_one,← Real.rpow_natCast D 2,
          ← Real.rpow_mul hD.le]
        congr 2
        push_cast
        ring
    _ ≤ b*D := by
      apply mul_le_mul_of_nonneg_left _ hb.le
      calc D^(2/r) ≤ D^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 ((div_le_one₀ hr0).mpr hr.le)
        _ = D := Real.rpow_one _

theorem actual_endpoint_controls_variation {H : Type*} [NormedAddCommGroup H]
    (r : ℝ) (hr : 2<r) (hr3 : r≤3) (m : ℕ→H) :
    variationR r m ≤ ENNReal.ofReal (endpointGrowthC*growthA r) *
      variationLux (orliczPsiAlpha 1) m := by
  unfold variationR variationLux
  rw [ENNReal.mul_iSup]
  refine iSup_le fun n => iSup_le fun π => ?_
  by_cases hπ : StrictMono π
  · rw [if_pos hπ]
    refine (partition_endpoint_controls_growth r hr hr3 m π).trans ?_
    apply le_iSup_of_le n
    rw [ENNReal.mul_iSup]
    apply le_iSup_of_le π
    simp [hπ]
  · simp [hπ]


theorem rPartition_antitone {H : Type*} [NormedAddCommGroup H] (m : ℕ→H)
    {n : ℕ} (π : Fin (n+1)→ℕ) {s r : ℝ} (hs : 0<s) (hsr : s≤r) :
    rPartition r m π ≤ rPartition s m π := by
  let B := (∑ i : Fin n, increment m π i ^ s)^(1/s)
  have hB0 : 0≤B := Real.rpow_nonneg (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)) _
  have hSum0 : 0 ≤ ∑ i : Fin n, increment m π i ^ s :=
    Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hBs : B^s = ∑ i : Fin n, increment m π i ^ s := by
    unfold B
    rw [← Real.rpow_mul hSum0,
      show (1/s)*s=1 by field_simp [hs.ne'],Real.rpow_one]
  have hr : 0<r := hs.trans_le hsr
  have hinc (i : Fin n) : increment m π i ≤ B := by
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) hB0 hs).mp
    rw [hBs]
    exact Finset.single_le_sum (f:=fun j=>increment m π j ^ s)
      (fun j _=>Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i)
  by_cases hB : B=0
  · have hzero (i : Fin n) : increment m π i = 0 :=
      le_antisymm (by simpa [hB] using hinc i) (norm_nonneg _)
    unfold rPartition
    rw [show (∑ i : Fin n, increment m π i ^ r)=0 by simp [hzero,Real.zero_rpow hr.ne']]
    simp [Real.zero_rpow (ne_of_gt (inv_pos.mpr hr))]
  · have hBp : 0<B := lt_of_le_of_ne hB0 (Ne.symm hB)
    have hsum : ∑ i : Fin n, increment m π i ^ r ≤ B^r := by
      calc (∑ i : Fin n, increment m π i ^ r)
          = B^r * ∑ i : Fin n, (increment m π i/B)^r := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            rw [← Real.mul_rpow hB0 (div_nonneg (show 0 ≤ increment m π i from norm_nonneg _) hB0)]
            congr 1
            field_simp [hB]
        _ ≤ B^r * ∑ i : Fin n, (increment m π i/B)^s := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hB0 _)
          apply Finset.sum_le_sum
          intro i hi
          by_cases hz : increment m π i=0
          · simp [hz,Real.zero_rpow hr.ne',Real.zero_rpow hs.ne']
          · exact Real.rpow_le_rpow_of_exponent_ge
              (div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) hBp)
              ((div_le_one₀ hBp).mpr (hinc i)) hsr
        _ = B^r := by
          have hsum' : (∑ i : Fin n, (increment m π i/B)^s)=1 := by
            have hdiv (i : Fin n) : (increment m π i/B)^s=increment m π i ^ s/B^s :=
              Real.div_rpow (norm_nonneg _) hB0 s
            simp_rw [hdiv]
            rw [← Finset.sum_div, ← hBs,div_self (Real.rpow_pos_of_pos hBp s).ne']
          rw [hsum',mul_one]
    unfold rPartition
    change ENNReal.ofReal ((∑ i : Fin n, increment m π i ^ r)^(1/r)) ≤ ENNReal.ofReal B
    apply ENNReal.ofReal_le_ofReal
    refine (Real.rpow_le_rpow (Finset.sum_nonneg (fun i _=>Real.rpow_nonneg (norm_nonneg _) _)) hsum (by positivity)).trans ?_
    rw [← Real.rpow_mul hB0,show r*(1/r)=1 by field_simp [hr.ne'],Real.rpow_one]

theorem variationR_antitone {H : Type*} [NormedAddCommGroup H] (m : ℕ→H)
    {s r : ℝ} (hs : 0<s) (hsr : s≤r) :
    variationR r m ≤ variationR s m := by
  unfold variationR
  refine iSup_le fun n => iSup_le fun π => ?_
  by_cases hπ : StrictMono π
  · rw [if_pos hπ]
    apply le_iSup_of_le n
    apply le_iSup_of_le π
    rw [if_pos hπ]
    exact rPartition_antitone m π hs hsr
  · simp [hπ]

noncomputable def allGrowthC : ℝ :=
    endpointGrowthC * max 1 (growthA 3 / Real.sqrt (Real.log 2))

theorem actual_endpoint_controls_all_variation {H : Type*} [NormedAddCommGroup H]
    (r : ℝ) (hr : 2<r) (m : ℕ→H) :
    variationR r m ≤ ENNReal.ofReal (allGrowthC*growthA r) *
      variationLux (orliczPsiAlpha 1) m := by
  have hC := endpointGrowthC_pos
  have hA := growthA_pos hr
  have hL := Real.sqrt_pos.mpr (Real.log_pos (by norm_num : (1:ℝ)<2))
  by_cases hr3 : r≤3
  · refine (actual_endpoint_controls_variation r hr hr3 m).trans ?_
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    unfold allGrowthC
    have hmax := le_max_left 1 (growthA 3/Real.sqrt (Real.log 2))
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hC.le) hA.le
    simpa using hh
  · refine (variationR_antitone m (show (0:ℝ)<3 by norm_num) (le_of_not_ge hr3)).trans
      ((actual_endpoint_controls_variation 3 (by norm_num) le_rfl m).trans ?_)
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    unfold allGrowthC
    have hlow := sqrt_log_two_le_growthA hr
    have hratio : growthA 3 / Real.sqrt (Real.log 2) * growthA r ≥ growthA 3 := by
      have hh := mul_le_mul_of_nonneg_left hlow (div_nonneg (growthA_nonneg (by norm_num : (2:ℝ)<3)) hL.le)
      rw [div_mul_cancel₀ _ hL.ne'] at hh
      exact hh
    have hh := mul_le_mul_of_nonneg_right (le_max_right 1 (growthA 3/Real.sqrt (Real.log 2))) hA.le
    nlinarith

end R256.Actual

end

/-! ## R256.ActualOrliczEnvelope -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory
open scoped ENNReal BigOperators

noncomputable def windowPowerConstant : ℝ := Real.log (4/Real.log 2+2)+1

theorem small_window_log (k : ℕ) {d : ℝ} (hd : 0<d)
    (hs : d≤(2:ℝ)^(-(k:ℝ)/4)) :
    Real.log ((k:ℝ)+2) ≤ windowPowerConstant*orliczL d := by
  let A := Real.log (Real.exp (Real.exp 1)+1/d)
  have hA : Real.exp 1 < A := exp_one_lt_log_arg hd
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hinv : (2:ℝ)^((k:ℝ)/4) ≤ 1/d := by
    have h := inv_anti₀ hd hs
    rw [← Real.rpow_neg (by norm_num : (0:ℝ)≤2)] at h
    rw [one_div]
    convert h using 1 <;> ring
  have h := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) (hinv.trans (by linarith [Real.exp_pos (Real.exp 1)] : 1/d ≤ Real.exp (Real.exp 1)+1/d))
  rw [Real.log_rpow (by norm_num : (0:ℝ)<2)] at h
  change ((k:ℝ)/4)*Real.log 2 ≤ A at h
  have hk : (k:ℝ) ≤ (4/Real.log 2)*A := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hlog2).mpr
    nlinarith
  have hA1 : 1≤A := by linarith [Real.add_one_le_exp 1]
  have hb : (k:ℝ)+2 ≤ (4/Real.log 2+2)*A := by nlinarith
  have hh := Real.log_le_log (show 0<(k:ℝ)+2 by positivity) hb
  rw [Real.log_mul (by positivity) (by positivity)] at hh
  have hK : 0 ≤ Real.log (4/Real.log 2+2) := Real.log_nonneg (by linarith [div_pos (by norm_num : (0:ℝ)<4) hlog2])
  have hL : 1≤Real.log A := one_le_orliczL hd
  unfold windowPowerConstant
  change _ ≤ (Real.log (4/Real.log 2+2)+1)*Real.log A
  change _ ≤ Real.log (4/Real.log 2+2)+Real.log A at hh
  nlinarith [show 1≤Real.log A from hL, mul_nonneg hK (show 0≤Real.log A-1 by linarith [hL])]

theorem windowPowerConstant_nonneg : 0≤windowPowerConstant := by
  unfold windowPowerConstant
  have h : 1≤4/Real.log 2+2 := by
    have hh := div_pos (by norm_num : (0:ℝ)<4) (Real.log_pos (by norm_num : (1:ℝ)<2))
    linarith
  linarith [Real.log_nonneg h]

theorem small_window_modular (k : ℕ) {d : ℝ} (hd : 0≤d)
    (hs : d≤(2:ℝ)^(-(k:ℝ)/4)) :
    orliczPsi d ≤ windowPowerConstant*d^2/Real.log ((k:ℝ)+2) := by
  rcases eq_or_lt_of_le hd with rfl | hp
  · simp [orliczPsi]
  have hL := orliczL_pos hp
  have hlog : 0<Real.log ((k:ℝ)+2) := Real.log_pos (by linarith [show (0:ℝ)≤(k:ℝ) by positivity])
  have hbound := small_window_log k hp hs
  refine (orliczPsi_le hp).trans ?_
  rw [div_le_div_iff₀ hL hlog]
  nlinarith [mul_le_mul_of_nonneg_left hbound (sq_nonneg d)]

variable {H : Type*} [NormedAddCommGroup H]

noncomputable def windowSq (m : ℝ→H) (k : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ s : Icc (0:ℝ) 1, ⨆ t : Icc (0:ℝ) 1, windowTermPhi (fun d=>d^2) m k s t x

noncomputable def lowOrliczEnvelope (m : ℝ→H) (x : ℝ) : ℝ≥0∞ :=
  ⨆ k : ℕ, windowSq m k x / ENNReal.ofReal (Real.log ((k:ℝ)+2))

noncomputable def highOrliczEnvelope (m : ℝ→H) (x : ℝ) : ℝ≥0∞ :=
  ⨆ k : ℕ, if ENNReal.ofReal ((2:ℝ)^((k:ℝ)/2)) < windowSq m k x
    then windowSq m k x else 0

theorem actual_orlicz_envelope (m : ℝ→H) (x : ℝ) :
    allocationPhi orliczPsi m x ≤ ENNReal.ofReal windowPowerConstant*lowOrliczEnvelope m x +
        highOrliczEnvelope m x := by
  unfold allocationPhi
  refine iSup_le fun k=>iSup_le fun s=>iSup_le fun t=>?_
  by_cases hst : |(s:ℝ)-x|<(2:ℝ)^(-(k:ℤ)) ∧ |(t:ℝ)-x|<(2:ℝ)^(-(k:ℤ))
  · rw [windowTermPhi,if_pos hst]
    let d := ‖m t - m s‖
    have hd : 0≤d := norm_nonneg _
    have hO : ENNReal.ofReal ((2:ℝ)^k*d^2) ≤ windowSq m k x := by
      unfold windowSq
      apply le_iSup_of_le s
      apply le_iSup_of_le t
      rw [windowTermPhi,if_pos hst]
    by_cases hlow : d≤(2:ℝ)^(-(k:ℝ)/4)
    · have hh := small_window_modular k hd hlow
      have hlog : 0<Real.log ((k:ℝ)+2) := Real.log_pos (by linarith [show (0:ℝ)≤(k:ℝ) by positivity])
      have h1 : ENNReal.ofReal ((2:ℝ)^k * orliczPsi d) ≤
          ENNReal.ofReal windowPowerConstant *
             (ENNReal.ofReal ((2:ℝ)^k*d^2) / ENNReal.ofReal (Real.log ((k:ℝ)+2))) := by
        rw [← ENNReal.ofReal_div_of_pos hlog,← ENNReal.ofReal_mul windowPowerConstant_nonneg]
        apply ENNReal.ofReal_le_ofReal
        have h := mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤(2:ℝ)^k by positivity)
        convert h using 1 <;> ring
      refine h1.trans ((mul_le_mul_right ((ENNReal.div_le_div_right hO _).trans (le_iSup (fun k=>windowSq m k x / ENNReal.ofReal (Real.log ((k:ℝ)+2))) k)) _).trans le_self_add)
    · have hd0 : 0<d := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) (le_of_not_ge hlow)
      have hpow : (2:ℝ)^((k:ℝ)/2) < (2:ℝ)^k*d^2 := by
        have hsq := pow_lt_pow_left₀ (lt_of_not_ge hlow) (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _) (by norm_num : (2:ℕ)≠0)
        have hmul := mul_lt_mul_of_pos_left hsq (show 0<(2:ℝ)^k by positivity)
        rw [← Real.rpow_natCast ((2:ℝ)^(-(k:ℝ)/4)) 2,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
          ← Real.rpow_natCast (2:ℝ) k,← Real.rpow_add (by norm_num : (0:ℝ)<2)] at hmul
        convert hmul using 1 <;> simp [Real.rpow_natCast] <;> ring
      have hbig : ENNReal.ofReal ((2:ℝ)^((k:ℝ)/2)) < windowSq m k x :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hpow |>.trans_le hO
      have hhi : windowSq m k x ≤ highOrliczEnvelope m x := by
        unfold highOrliczEnvelope
        apply le_iSup_of_le k
        rw [if_pos hbig]
      have hmod : orliczPsi d ≤ d^2 :=
        (orliczPsi_le hd0).trans (div_le_self (sq_nonneg _) (one_le_orliczL hd0))
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmod (by positivity))).trans
        (hO.trans (hhi.trans le_add_self))
  · rw [windowTermPhi,if_neg hst]
    exact bot_le

end R256.Actual

end

/-! ## R256.ActualContinuousLux -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory
open scoped ENNReal BigOperators

variable {H : Type*} [NormedAddCommGroup H]

noncomputable def continuousLuxPartition (Φ : ℝ→ℝ) (m : ℝ→H) {n : ℕ}
    (π : Fin (n+1)→ℝ) : ℝ≥0∞ :=
  sInf {v | ∃ b : ℝ, 0<b ∧
     (∑ i : Fin n, Φ (‖m (π i.succ)-m (π i.castSucc)‖/b)) ≤ 1 ∧
       v=ENNReal.ofReal b}

noncomputable def continuousLux (Φ : ℝ→ℝ) (m : ℝ→H) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ π : Fin (n+1)→ℝ, if StrictMono π ∧ ∀ i,π i∈Icc 0 1
    then continuousLuxPartition Φ m π else 0

theorem psi_nonneg {d : ℝ} (hd : 0≤d) : 0≤orliczPsi d := by
  rw [← psiAlpha_one_eq]
  exact PsiAlpha_nonneg (by norm_num) hd

theorem psi_scale_zero {s d : ℝ} (hs : 0<s) (hs1 : s≤1) (hd : 0≤d) :
    orliczPsi (s*d) ≤ s^2*orliczPsi d := by
  rcases eq_or_lt_of_le hd with rfl | hp
  · simp [orliczPsi]
  · exact orliczPsi_scale hs hs1 hp

theorem actual_continuousLux_unit (m : ℝ→H)
    (hfinite : (2*∫⁻ x in Icc (0:ℝ) 1, allocationPhi orliczPsi m x) ≠ ⊤) :
    continuousLux orliczPsi m ≤ ENNReal.ofReal (max 1 (Real.sqrt
      ((2*∫⁻ x in Icc (0:ℝ) 1, allocationPhi orliczPsi m x).toReal))) := by
  let W := (2*∫⁻ x in Icc (0:ℝ) 1, allocationPhi orliczPsi m x).toReal
  let b := max 1 (Real.sqrt W)
  have hb : 0<b := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hb1 : 1≤b := le_max_left ..
  have hW0 : 0≤W := ENNReal.toReal_nonneg
  have hWb : W≤b^2 := by
    rw [← Real.sq_sqrt hW0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right ..) 2
  unfold continuousLux
  refine iSup_le fun n => iSup_le fun π => ?_
  by_cases hπ : StrictMono π ∧ ∀ i, π i∈Icc 0 1
  · rw [if_pos hπ]
    apply sInf_le
    refine ⟨b,hb,?_,rfl⟩
    have hsum := lengthPhi_partition orliczPsi (fun d hd=>psi_nonneg hd) m π hπ.1 hπ.2
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => psi_nonneg (norm_nonneg _))] at hsum
    have hsum' : ∑ i : Fin n, orliczPsi ‖m (π i.succ)-m (π i.castSucc)‖ ≤ W :=
      (ENNReal.ofReal_le_iff_le_toReal hfinite).mp hsum
    calc ∑ i : Fin n, orliczPsi (‖m (π i.succ)-m (π i.castSucc)‖/b)
        ≤ ∑ i : Fin n, b⁻¹^2 * orliczPsi ‖m (π i.succ)-m (π i.castSucc)‖ := by
          apply Finset.sum_le_sum
          intro i hi
          rw [div_eq_inv_mul]
          exact psi_scale_zero (inv_pos.mpr hb) ((inv_le_one₀ hb).mpr hb1) (norm_nonneg _)
      _ = b⁻¹^2 * (∑ i : Fin n, orliczPsi ‖m (π i.succ)-m (π i.castSucc)‖) := by rw [Finset.mul_sum]
      _ ≤ b⁻¹^2*W := mul_le_mul_of_nonneg_left hsum' (sq_nonneg _)
      _ ≤ 1 := by
        rw [inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos hb),mul_one]
        exact hWb
  · rw [if_neg hπ]
    exact bot_le

end R256.Actual

end

/-! ## R256.ActualWindowMeasurable -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory
open scoped ENNReal BigOperators

abbrev RatUnit := {q : ℚ // (q:ℝ) ∈ Icc 0 1}

def ratToUnit (q : RatUnit) : Icc (0:ℝ) 1 := ⟨q.1,q.2⟩

theorem ratToUnit_dense : DenseRange ratToUnit := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  by_cases hx0 : (x:ℝ)=0
  · refine ⟨⟨0,by norm_num⟩,?_⟩
    rw [Subtype.dist_eq,Real.dist_eq,hx0]
    simpa [ratToUnit] using hε
  · have hx : 0<(x:ℝ) := lt_of_le_of_ne x.property.1 (Ne.symm hx0)
    have hlt : max 0 ((x:ℝ)-ε) < (x:ℝ) := max_lt hx (by linarith)
    obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn hlt
    have hq : (q:ℝ)∈Icc 0 1 := ⟨(le_max_left ..).trans hq₁.le,hq₂.le.trans x.property.2⟩
    refine ⟨⟨q,hq⟩,?_⟩
    rw [Subtype.dist_eq,Real.dist_eq]
    change |(x:ℝ)-(q:ℝ)| < ε
    rw [abs_of_pos (sub_pos.mpr hq₂)]
    exact (sub_lt_comm.mp ((le_max_right ..).trans_lt hq₁))

variable {H : Type*} [NormedAddCommGroup H]

theorem windowSq_eq_rat (m : ℝ→H) (hm : ContinuousOn m (Icc 0 1))
    (k : ℕ) (x : ℝ) :
    windowSq m k x = ⨆ s : RatUnit, ⨆ t : RatUnit,
       windowTermPhi (fun d=>d^2) m k (ratToUnit s) (ratToUnit t) x := by
  apply le_antisymm
  · unfold windowSq
    refine iSup_le fun s=>iSup_le fun t=>?_ 
    by_cases hst : |(s:ℝ)-x|<(2:ℝ)^(-(k:ℤ)) ∧ |(t:ℝ)-x|<(2:ℝ)^(-(k:ℤ))
    · rw [windowTermPhi,if_pos hst]
      let B := ⨆ s : RatUnit, ⨆ t : RatUnit, windowTermPhi (fun d=>d^2) m k (ratToUnit s) (ratToUnit t) x
      change _ ≤ B
      by_contra! h
      let U : Set (Icc (0:ℝ) 1 × Icc (0:ℝ) 1) :=
        {z | |(z.1:ℝ)-x|<(2:ℝ)^(-(k:ℤ)) ∧ |(z.2:ℝ)-x|<(2:ℝ)^(-(k:ℤ)) ∧
           B < ENNReal.ofReal ((2:ℝ)^k*‖m z.2-m z.1‖^2)}
      have hc : Continuous (fun s : Icc (0:ℝ) 1 => m s) := continuousOn_iff_continuous_restrict.mp hm
      have hnorm : Continuous (fun z : Icc (0:ℝ) 1 × Icc (0:ℝ) 1 =>
          ENNReal.ofReal ((2:ℝ)^k*‖m z.2-m z.1‖^2)) :=
        ENNReal.continuous_ofReal.comp (continuous_const.mul (((hc.comp continuous_snd).sub (hc.comp continuous_fst)).norm.pow 2))
      have hU : IsOpen U :=
        (isOpen_lt (show Continuous (fun z : Icc (0:ℝ) 1 × Icc (0:ℝ) 1 => |(z.1:ℝ)-x|) by fun_prop) continuous_const).inter
         ((isOpen_lt (show Continuous (fun z : Icc (0:ℝ) 1 × Icc (0:ℝ) 1 => |(z.2:ℝ)-x|) by fun_prop) continuous_const).inter
           (isOpen_lt continuous_const hnorm))
      have hmem : (s,t) ∈ U := ⟨hst.1,hst.2,h⟩
      obtain ⟨⟨a,b⟩,hab⟩ := (ratToUnit_dense.prodMap ratToUnit_dense).exists_mem_open hU ⟨(s,t),hmem⟩
      have hab' : |(ratToUnit a:ℝ)-x|<(2:ℝ)^(-(k:ℤ)) ∧ |(ratToUnit b:ℝ)-x|<(2:ℝ)^(-(k:ℤ)) ∧
           B < ENNReal.ofReal ((2:ℝ)^k*‖m (ratToUnit b)-m (ratToUnit a)‖^2) := hab
      have hle : windowTermPhi (fun d=>d^2) m k (ratToUnit a) (ratToUnit b) x ≤ B := by
        unfold B
        exact le_iSup_of_le a (le_iSup_of_le b le_rfl)
      rw [windowTermPhi,if_pos ⟨hab'.1,hab'.2.1⟩] at hle
      exact (not_lt_of_ge hle) hab'.2.2
    · rw [windowTermPhi,if_neg hst]
      exact bot_le
  · refine iSup_le fun s=>iSup_le fun t=>?_
    unfold windowSq
    exact le_iSup_of_le (ratToUnit s) (le_iSup_of_le (ratToUnit t) le_rfl)

section Random
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem windowSq_joint_measurable (m : Ω→ℝ→H)
    (hm : ∀ y, Measurable (fun ω=>m ω y)) (hc : ∀ ω, ContinuousOn (m ω) (Icc 0 1))
    (k : ℕ) :
    Measurable (fun z : Ω×ℝ=>windowSq (m z.1) k z.2) := by
  have heq : (fun z : Ω×ℝ=>windowSq (m z.1) k z.2) =
      fun z=>⨆ s : RatUnit,⨆ t : RatUnit,windowTermPhi (fun d=>d^2) (m z.1) k (ratToUnit s) (ratToUnit t) z.2 :=
    funext fun z=>windowSq_eq_rat (m z.1) (hc z.1) k z.2
  rw [heq]
  apply Measurable.iSup
  intro s
  apply Measurable.iSup
  intro t
  let A : Set (Ω×ℝ) := {z | |(ratToUnit s:ℝ)-z.2|<(2:ℝ)^(-(k:ℤ)) ∧ |(ratToUnit t:ℝ)-z.2|<(2:ℝ)^(-(k:ℤ))}
  have hA : MeasurableSet A := by
    exact (measurableSet_lt (show Measurable (fun z : Ω×ℝ=> |(ratToUnit s:ℝ)-z.2|) by fun_prop)
      (measurable_const (a:=(2:ℝ)^(-(k:ℤ))))).inter
      (measurableSet_lt (show Measurable (fun z : Ω×ℝ=> |(ratToUnit t:ℝ)-z.2|) by fun_prop) measurable_const)
  unfold windowTermPhi
  apply Measurable.ite hA
  · apply ENNReal.measurable_ofReal.comp
    apply measurable_const.mul
    exact ((((hm (ratToUnit t)).comp measurable_fst).sub ((hm (ratToUnit s)).comp measurable_fst)).norm.pow_const (2:ℕ))
  · exact measurable_const

end Random
end R256.Actual

end

/-! ## R256.ActualTailMoments -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory
open scoped ENNReal BigOperators

theorem ennreal_le_integer_tail_sum (z : ℝ≥0∞) :
    z ≤ ∑' n : ℕ, if (n:ℝ≥0∞)<z then 1 else 0 := by
  classical
  by_cases hz : z=⊤
  · subst z
    have h (m : ℕ) : (m:ℝ≥0∞) ≤ ∑' n : ℕ, if (n:ℝ≥0∞)<⊤ then 1 else 0 := by
      rw [ENNReal.tsum_eq_iSup_nat]
      apply le_iSup_of_le m
      simp [ENNReal.natCast_lt_top]
    calc ⊤ = ⨆ n : ℕ, (n:ℝ≥0∞) := ENNReal.iSup_natCast.symm
      _ ≤ _ := iSup_le h
  · let m := Nat.ceil z.toReal
    have hm : z≤(m:ℝ≥0∞) := (ENNReal.toReal_le_toReal hz (by simp)).mp (by simpa using Nat.le_ceil z.toReal)
    refine hm.trans ?_
    rw [ENNReal.tsum_eq_iSup_nat]
    apply le_iSup_of_le m
    have hlt (n : ℕ) (hn : n∈Finset.range m) : (n:ℝ≥0∞)<z :=
      (ENNReal.toReal_lt_toReal (by simp) hz).mp (by
        rw [ENNReal.toReal_natCast]
        exact Nat.lt_ceil.mp (Finset.mem_range.mp hn))
    simpa only [hlt,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using
      (show (m:ℝ≥0∞) ≤ ∑ n ∈ Finset.range m, if (n:ℝ≥0∞)<z then 1 else 0 by
        rw [Finset.sum_congr rfl (fun n hn=>if_pos (hlt n hn))]
        simp [nsmul_eq_mul])

theorem lintegral_le_tsum_integer_tails {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : Ω→ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x ∂μ ≤ ∑' n : ℕ, μ {x | (n:ℝ≥0∞)<g x} := by
  let E : ℕ→Set Ω := fun n=>{x | (n:ℝ≥0∞)<g x}
  have hpoint (x : Ω) : g x ≤ ∑' n : ℕ, (E n).indicator (fun _=>1) x := by
    simpa [E,Set.indicator_apply] using ennreal_le_integer_tail_sum (g x)
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_tsum (fun n=>(measurable_const.indicator (measurableSet_lt measurable_const hg)).aemeasurable)]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [lintegral_indicator (measurableSet_lt measurable_const hg),lintegral_const,Measure.restrict_apply_univ,one_mul]

theorem summable_shifted_inverse_square : Summable (fun k : ℕ => ((k:ℝ)+2)^(-2:ℝ)) := by
  have h := (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ)< -1))
  have h' := (summable_nat_add_iff (f:=fun n:ℕ=>(n:ℝ)^(-2:ℝ)) 2).mpr h
  simpa [Nat.cast_add] using h'

theorem exp_geometric_tsum_finite (c : ℝ) (hc : 0<c) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (-c*(n:ℝ)))) ≠ ⊤ := by
  have hq : Real.exp (-c)<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hs := summable_geometric_of_lt_one (Real.exp_pos (-c)).le hq
  have heq (n : ℕ) : Real.exp (-c*(n:ℝ)) = (Real.exp (-c))^n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n=>pow_nonneg (Real.exp_pos (-c)).le _) hs]
  exact ENNReal.ofReal_ne_top


section Exponential
variable {Ω : Type*} [MeasurableSpace Ω]

theorem low_tail_bound (μ : Measure Ω) [IsFiniteMeasure μ] (Z : ℕ→Ω→ℝ≥0∞)
    (hZ : ∀ k, Measurable (Z k)) (C c : ℝ) (hC : 0≤C) (hc : 0<c)
    (hTail : ∀ k (u : ℝ), 0≤u → μ {x | ENNReal.ofReal u < Z k x} ≤ ENNReal.ofReal (C*Real.exp (-c*u))) :
    ∫⁻ x, ⨆ k, Z k x / ENNReal.ofReal (Real.log ((k:ℝ)+2)) ∂μ ≤
      ENNReal.ofReal (4/c) * (μ Set.univ +
        ENNReal.ofReal C * (∑' k : ℕ, ENNReal.ofReal (((k:ℝ)+2)^(-2:ℝ))) *
          (∑' n : ℕ, ENNReal.ofReal (Real.exp (-(2*Real.log 2)*(n:ℝ))))) := by
  let B := 4/c
  have hB : 0<B := by unfold B; positivity
  let G : Ω→ℝ≥0∞ := fun x=>⨆ k, Z k x/ENNReal.ofReal (B*Real.log ((k:ℝ)+2))
  have hG : Measurable G := Measurable.iSup (fun k => (hZ k).div_const _)
  let S := ∑' k : ℕ, ENNReal.ofReal (((k:ℝ)+2)^(-2:ℝ))
  have hS : S≠⊤ := by
    unfold S
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k=>Real.rpow_nonneg (by positivity) _) summable_shifted_inverse_square]
    exact ENNReal.ofReal_ne_top
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hbound (n : ℕ) (hn : 1≤n) :
      μ {x | (n:ℝ≥0∞)<G x} ≤
        ENNReal.ofReal C * S * ENNReal.ofReal (Real.exp (-(2*Real.log 2)*(n:ℝ))) := by
    have heq : {x | (n:ℝ≥0∞)<G x} = ⋃ k : ℕ,
        {x | ENNReal.ofReal ((n:ℝ)*B*Real.log ((k:ℝ)+2)) < Z k x} := by
      ext x
      unfold G
      simp only [mem_iUnion,mem_setOf_eq,lt_iSup_iff]
      apply exists_congr
      intro k
      have hlog : 0<Real.log ((k:ℝ)+2) := Real.log_pos (by linarith [show (0:ℝ)≤(k:ℝ) by positivity])
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hB hlog)))) (Or.inl ENNReal.ofReal_ne_top)]
      have hreal : ENNReal.ofReal ((n:ℝ)*B*Real.log ((k:ℝ)+2)) =
          (n:ℝ≥0∞)*ENNReal.ofReal (B*Real.log ((k:ℝ)+2)) := by
        rw [mul_assoc,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
      rw [hreal]
    rw [heq]
    refine (measure_iUnion_le _).trans ?_
    have hpoint (k : ℕ) :
        μ {x | ENNReal.ofReal ((n:ℝ)*B*Real.log ((k:ℝ)+2)) < Z k x} ≤
          ENNReal.ofReal C * ENNReal.ofReal (((k:ℝ)+2)^(-2:ℝ)) *
            ENNReal.ofReal (Real.exp (-(2*Real.log 2)*(n:ℝ))) := by
      have hlog0 : 0≤Real.log ((k:ℝ)+2) := Real.log_nonneg (by linarith [show (0:ℝ)≤(k:ℝ) by positivity])
      have hh := hTail k ((n:ℝ)*B*Real.log ((k:ℝ)+2)) (mul_nonneg (by positivity) hlog0)
      refine hh.trans ?_
      rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hassoc : C*((k:ℝ)+2)^(-2:ℝ)*Real.exp (-(2*Real.log 2)*(n:ℝ)) =
          C*(((k:ℝ)+2)^(-2:ℝ)*Real.exp (-(2*Real.log 2)*(n:ℝ))) := mul_assoc ..
      rw [hassoc]
      apply mul_le_mul_of_nonneg_left _ hC
      have hlog : Real.log 2 ≤ Real.log ((k:ℝ)+2) :=
        Real.log_le_log (by norm_num) (by linarith [show (0:ℝ)≤(k:ℝ) by positivity])
      have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
      have he : c * ((n:ℝ)*B*Real.log ((k:ℝ)+2)) = 4*(n:ℝ)*Real.log ((k:ℝ)+2) := by
        have hcb : c*B=4 := by unfold B; field_simp [hc.ne']
        calc c*((n:ℝ)*B*Real.log ((k:ℝ)+2)) = c*B*((n:ℝ)*Real.log ((k:ℝ)+2)) := by ring
          _ = _ := by rw [hcb]; ring
      have hpow : -c*((n:ℝ)*B*Real.log ((k:ℝ)+2)) ≤
          (-2:ℝ)*Real.log ((k:ℝ)+2) - (2*Real.log 2)*(n:ℝ) := by
        rw [neg_mul,he]
        nlinarith [mul_nonneg (show 0≤(n:ℝ)-1 by linarith) (show 0≤Real.log ((k:ℝ)+2) by linarith [hlog]),
          mul_le_mul_of_nonneg_left hlog (show (0:ℝ)≤(n:ℝ) by positivity)]
      rw [Real.rpow_def_of_pos (show (0:ℝ)<(k:ℝ)+2 by positivity),mul_comm (Real.log ((k:ℝ)+2)),
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    refine (ENNReal.tsum_le_tsum hpoint).trans_eq ?_
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
  have hGbound : (∫⁻ x, G x ∂μ) ≤ μ Set.univ +
        ENNReal.ofReal C*S * ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(2*Real.log 2)*(n:ℝ))) := by
    have htail := lintegral_le_tsum_integer_tails μ G hG
    have hsum0 : (∑' n : ℕ, μ {x | (n:ℝ≥0∞)<G x}) ≤
        (∑' n : ℕ, ((if n=0 then μ Set.univ else 0) +
            ENNReal.ofReal C*S*ENNReal.ofReal (Real.exp (-(2*Real.log 2)*(n:ℝ))))) := by
      apply ENNReal.tsum_le_tsum
      intro n
      by_cases hn : n=0
      · exact (measure_mono (subset_univ _)).trans (by simp [hn])
      · simpa [hn] using hbound n (Nat.one_le_iff_ne_zero.mpr hn)
    rw [ENNReal.tsum_add,ENNReal.tsum_mul_left] at hsum0
    have heq : (∑' n : ℕ, if n=0 then μ Set.univ else 0) = μ Set.univ := by simp
    rw [heq] at hsum0
    exact htail.trans hsum0
  have heq : (fun x=>⨆ k, Z k x / ENNReal.ofReal (Real.log ((k:ℝ)+2))) =
      (fun x=>ENNReal.ofReal B * G x) := by
    funext x
    unfold G
    rw [ENNReal.mul_iSup]
    congr 1
    funext k
    have hlog : 0<Real.log ((k:ℝ)+2) := Real.log_pos (by linarith [show (0:ℝ)≤(k:ℝ) by positivity])
    rw [ENNReal.ofReal_mul hB.le]
    simp only [div_eq_mul_inv]
    rw [ENNReal.mul_inv (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hB))) (Or.inl ENNReal.ofReal_ne_top)]
    symm
    calc ENNReal.ofReal B * (Z k x * ((ENNReal.ofReal B)⁻¹*(ENNReal.ofReal (Real.log ((k:ℝ)+2)))⁻¹)) =
        (ENNReal.ofReal B*(ENNReal.ofReal B)⁻¹)*(Z k x*(ENNReal.ofReal (Real.log ((k:ℝ)+2)))⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hB)) ENNReal.ofReal_ne_top,one_mul]
  rw [heq,lintegral_const_mul _ hG]
  exact mul_le_mul_right hGbound _


theorem high_tail_bound (μ : Measure Ω) [IsFiniteMeasure μ] (Z : ℕ→Ω→ℝ≥0∞)
    (hZ : ∀ k, Measurable (Z k)) (C c : ℝ) (hC : 0≤C) (hc : 0<c)
    (hTail : ∀ k (u : ℝ), 0≤u → μ {x | ENNReal.ofReal u < Z k x} ≤ ENNReal.ofReal (C*Real.exp (-c*u))) :
    ∫⁻ x, ⨆ k : ℕ, if ENNReal.ofReal ((2:ℝ)^((k:ℝ)/2)) < Z k x then Z k x else 0 ∂μ ≤
      ENNReal.ofReal C * (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(c*Real.log 2/4)*(k:ℝ)))) *
        (∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c/2)*(n:ℝ)))) := by
  let G : Ω→ℝ≥0∞ := fun x=>⨆ k : ℕ, if ENNReal.ofReal ((2:ℝ)^((k:ℝ)/2)) < Z k x then Z k x else 0
  have hG : Measurable G := by
    apply Measurable.iSup
    intro k
    exact Measurable.ite (measurableSet_lt measurable_const (hZ k)) (hZ k) measurable_const
  let S := ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(c*Real.log 2/4)*(k:ℝ)))
  have hl2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hS : S≠⊤ := exp_geometric_tsum_finite _ (by positivity)
  have hbound (n : ℕ) : μ {x | (n:ℝ≥0∞)<G x} ≤
      ENNReal.ofReal C * S * ENNReal.ofReal (Real.exp (-(c/2)*(n:ℝ))) := by
    have heq : {x | (n:ℝ≥0∞)<G x} = ⋃ k : ℕ,
        {x | ENNReal.ofReal (max (n:ℝ) ((2:ℝ)^((k:ℝ)/2))) < Z k x} := by
      ext x
      unfold G
      simp only [mem_setOf_eq,mem_iUnion,lt_iSup_iff]
      apply exists_congr
      intro k
      by_cases hk : ENNReal.ofReal ((2:ℝ)^((k:ℝ)/2)) < Z k x
      · rw [if_pos hk]
        constructor
        · intro hn
          rcases le_total (n:ℝ) ((2:ℝ)^((k:ℝ)/2)) with h | h
          · simpa [max_eq_right h] using hk
          · simpa [max_eq_left h] using hn
        · intro h
          have hh := (ENNReal.ofReal_le_ofReal (le_max_left ..)).trans_lt h
          simpa using hh
      · rw [if_neg hk]
        exact iff_of_false (not_lt_of_ge bot_le)
          (fun h => hk ((ENNReal.ofReal_le_ofReal (le_max_right ..)).trans_lt h))
    rw [heq]
    refine (measure_iUnion_le _).trans ?_
    have hpoint (k : ℕ) :
        μ {x | ENNReal.ofReal (max (n:ℝ) ((2:ℝ)^((k:ℝ)/2))) < Z k x} ≤
          ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(c*Real.log 2/4)*(k:ℝ))) *
            ENNReal.ofReal (Real.exp (-(c/2)*(n:ℝ))) := by
      refine (hTail k _ (le_trans (Nat.cast_nonneg n) (le_max_left ..))).trans ?_
      rw [← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hT : (k:ℝ)/2*Real.log 2 ≤ (2:ℝ)^((k:ℝ)/2) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
        linarith [Real.add_one_le_exp (Real.log 2*((k:ℝ)/2))]
      have hmax1 := le_max_left (n:ℝ) ((2:ℝ)^((k:ℝ)/2))
      have hmax2 := le_max_right (n:ℝ) ((2:ℝ)^((k:ℝ)/2))
      nlinarith
    refine (ENNReal.tsum_le_tsum hpoint).trans_eq ?_
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
  have hsum := (lintegral_le_tsum_integer_tails μ G hG).trans (ENNReal.tsum_le_tsum hbound)
  rw [ENNReal.tsum_mul_left] at hsum
  exact hsum

end Exponential
end R256.Actual

end

/-! ## R256.ActualWindowBound -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory
open scoped ENNReal BigOperators

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H]

noncomputable def squareSeries : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (((k:ℝ)+2)^(-2:ℝ))
noncomputable def geometricExpSeries (a : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (Real.exp (-a*(n:ℝ)))
noncomputable def lowWindowBound (C c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (4/c) * (1 + ENNReal.ofReal C*squareSeries*geometricExpSeries (2*Real.log 2))
noncomputable def highWindowBound (C c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal C * geometricExpSeries (c*Real.log 2/4) * geometricExpSeries (c/2)
noncomputable def actualWindowSecondMomentBound (C c : ℝ) : ℝ≥0∞ :=
  1+2*(ENNReal.ofReal windowPowerConstant*lowWindowBound C c+highWindowBound C c)

theorem actualWindowSecondMomentBound_finite (C c : ℝ) (hc : 0<c) :
    actualWindowSecondMomentBound C c ≠ ⊤ := by
  have hs : squareSeries≠⊤ := by
    unfold squareSeries
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k=>Real.rpow_nonneg (by positivity) _) summable_shifted_inverse_square]
    exact ENNReal.ofReal_ne_top
  have hg (a : ℝ) (ha : 0<a) : geometricExpSeries a ≠ ⊤ := exp_geometric_tsum_finite a ha
  have hl2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold actualWindowSecondMomentBound lowWindowBound highWindowBound
  apply ENNReal.add_ne_top.mpr
  refine ⟨ENNReal.one_ne_top,?_⟩
  apply ENNReal.mul_ne_top (by norm_num)
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs) (hg _ (by positivity))⟩)),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hg _ (by positivity))) (hg _ (by positivity))⟩

theorem continuousLux_sq_le_envelope (m : ℝ→H) :
    (continuousLux orliczPsi m)^2 ≤ 1 + 2*∫⁻ x in Icc (0:ℝ) 1, allocationPhi orliczPsi m x := by
  let W := 2*∫⁻ x in Icc (0:ℝ) 1, allocationPhi orliczPsi m x
  change _ ≤ 1+W
  by_cases hW : W=⊤
  · simp [hW]
  · have h := actual_continuousLux_unit m hW
    change continuousLux orliczPsi m ≤ ENNReal.ofReal (max 1 (Real.sqrt W.toReal)) at h
    refine (pow_le_pow_left' h 2).trans ?_
    have heq : 1+W = ENNReal.ofReal (1+W.toReal) := by
      rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,ENNReal.ofReal_toReal hW]
    rw [← ENNReal.ofReal_pow (by positivity),heq]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total 1 (Real.sqrt W.toReal) with hh | hh
    · rw [max_eq_right hh,Real.sq_sqrt ENNReal.toReal_nonneg]; linarith
    · rw [max_eq_left hh]; nlinarith [ENNReal.toReal_nonneg (a:=W)]

set_option maxHeartbeats 2000000 in
/-- Real window L² estimate with only the genuinely probabilistic local exponential
oscillation bound left as an input. No maximal variation bound is assumed. -/
theorem actual_window_second_moment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : Ω→ℝ→H) (hm : ∀ t,Measurable (fun ω=>m ω t))
    (hcpath : ∀ ω,ContinuousOn (m ω) (Icc 0 1))
    (C c : ℝ) (hC : 0≤C) (hc : 0<c)
    (hTail : ∀ k x, x∈Icc (0:ℝ) 1 → ∀ u : ℝ, 0≤u →
      μ {ω | ENNReal.ofReal u < windowSq (m ω) k x} ≤ ENNReal.ofReal (C*Real.exp (-c*u))) :
    ∫⁻ ω, (continuousLux orliczPsi (m ω))^2 ∂μ ≤ actualWindowSecondMomentBound C c := by
  let ν := volume.restrict (Icc (0:ℝ) 1)
  have νuniv : ν Set.univ = 1 := by
    unfold ν
    rw [Measure.restrict_apply_univ,Real.volume_Icc]; norm_num
  letI : IsProbabilityMeasure ν := ⟨νuniv⟩
  let Z : ℕ→(ℝ×Ω)→ℝ≥0∞ := fun k z => windowSq (m z.2) k z.1
  have hZ (k : ℕ) : Measurable (Z k) := by
    change Measurable ((fun z : Ω×ℝ => windowSq (m z.1) k z.2) ∘ (Prod.swap : ℝ×Ω→Ω×ℝ))
    exact (windowSq_joint_measurable m hm hcpath k).comp measurable_swap
  have hZT (k : ℕ) (u : ℝ) (hu : 0≤u) :
      (ν.prod μ) {z | ENNReal.ofReal u < Z k z} ≤ ENNReal.ofReal (C*Real.exp (-c*u)) := by
    have hmset : MeasurableSet {z | ENNReal.ofReal u < Z k z} := measurableSet_lt measurable_const (hZ k)
    rw [Measure.prod_apply hmset]
    refine (lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
      convert hTail k x hx u hu using 1
      rfl)).trans_eq ?_
    rw [lintegral_const,νuniv,mul_one]
  let Low : (ℝ×Ω)→ℝ≥0∞ := fun z=>lowOrliczEnvelope (m z.2) z.1
  let High : (ℝ×Ω)→ℝ≥0∞ := fun z=>highOrliczEnvelope (m z.2) z.1
  have hLow : Measurable Low := by
    unfold Low lowOrliczEnvelope
    exact Measurable.iSup fun k=> (hZ k).div_const _
  have hHigh : Measurable High := by
    unfold High highOrliczEnvelope
    exact Measurable.iSup fun k=>Measurable.ite (measurableSet_lt measurable_const (hZ k)) (hZ k) measurable_const
  have hlow : ∫⁻ z, Low z ∂ν.prod μ ≤ lowWindowBound C c := by
    have h := low_tail_bound (ν.prod μ) Z hZ C c hC hc hZT
    simpa [Low,Z,lowOrliczEnvelope,lowWindowBound,squareSeries,geometricExpSeries] using h
  have hhigh : ∫⁻ z, High z ∂ν.prod μ ≤ highWindowBound C c := by
    exact high_tail_bound (ν.prod μ) Z hZ C c hC hc hZT
  let Y : (ℝ×Ω)→ℝ≥0∞ := fun z=>ENNReal.ofReal windowPowerConstant*Low z+High z
  have hY : Measurable Y := (measurable_const.mul hLow).add hHigh
  have hYint : ∫⁻ z, Y z ∂ν.prod μ ≤
      ENNReal.ofReal windowPowerConstant*lowWindowBound C c+highWindowBound C c := by
    unfold Y
    have hML : Measurable (fun z : ℝ×Ω => ENNReal.ofReal windowPowerConstant * Low z) := measurable_const.mul hLow
    rw [lintegral_add_left hML,lintegral_const_mul _ hLow]
    exact add_le_add (mul_le_mul_right hlow _) hhigh
  have hpath (ω : Ω) : (continuousLux orliczPsi (m ω))^2 ≤
      1+2*∫⁻ x, Y (x,ω) ∂ν :=
    (continuousLux_sq_le_envelope (m ω)).trans (add_le_add_right (mul_le_mul_right
      (lintegral_mono (fun x=>actual_orlicz_envelope (m ω) x)) 2) 1)
  refine (lintegral_mono hpath).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  change 1+∫⁻ ω, (2:ℝ≥0∞)*∫⁻ x, (Y ∘ (Prod.swap : Ω×ℝ→ℝ×Ω)) (ω,x) ∂ν ∂μ ≤ _
  rw [lintegral_const_mul _ (hY.comp measurable_swap).lintegral_prod_right']
  rw [← lintegral_prod (μ:=μ) (ν:=ν) (Y ∘ (Prod.swap : Ω×ℝ→ℝ×Ω)) (hY.comp measurable_swap).aemeasurable]
  simp only [Function.comp_apply]
  rw [← lintegral_map (μ:=μ.prod ν) hY measurable_swap,Measure.prod_swap]
  exact add_le_add_right (mul_le_mul_right hYint _) _

end R256.Actual

end

/-! ## R256.ActualBinaryWindowMoment -/

@[expose] public section

/-! Actual finite uniform binary path, all real predictable-energy
windows. The previously proved analytic unit-window lemma can now be
applied without a stochastic tail assumption for this true class. -/
namespace R256.Actual
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_binary_windowSq_tail (n:ℕ) (v:List Bool→H) (w:List Bool)
    (k:ℕ) (x:ℝ) (hx:x∈Icc (0:ℝ) 1) {u:ℝ} (hu:0≤u) :
    binaryLeafMeasure n {p | ENNReal.ofReal u<windowSq (binaryInterp v w p.val) k x}≤
      ENNReal.ofReal ((2*Real.exp 1)*Real.exp (-(1/64)*u)) := by
  let δ := (2:ℝ)^(-(k:ℤ))
  let a := max 0 (x-δ)
  let B := 2*δ
  let R := Real.sqrt (u*δ)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδeq : δ=((2:ℝ)^k)⁻¹ := by simp [δ,zpow_neg]
  have ha : 0≤a := le_max_left _ _
  have hB : 0<B := by dsimp [B]; positivity
  have hR : 0≤R := Real.sqrt_nonneg _
  apply le_trans (measure_mono (t:={p:BinaryLeaf n | binaryWindowEvent v w a B R p.val}) ?_)
  · rw [binaryLeafMeasure_event]
    apply ENNReal.ofReal_le_ofReal
    have H := actual_binary_window_tail n v w ha hB hR
    have he : -R^2/(32*B)=-(1/64)*u := by
      dsimp [R,B]
      rw [Real.sq_sqrt (mul_nonneg hu hδ.le)]
      field_simp [hδ.ne'] <;> ring
    rwa [he] at H
  · intro p hp
    change ENNReal.ofReal u<windowSq (binaryInterp v w p.val) k x at hp
    unfold windowSq at hp
    obtain ⟨s,hs⟩ := lt_iSup_iff.mp hp
    obtain ⟨t,ht⟩ := lt_iSup_iff.mp hs
    unfold windowTermPhi at ht
    split at ht
    next hst =>
      have H := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu).mp ht
      have H' : u*δ<‖binaryInterp v w p.val t-binaryInterp v w p.val s‖^2 := by
        rw [hδeq,←div_eq_mul_inv]
        apply (div_lt_iff₀ (by positivity : 0<(2:ℝ)^k)).mpr
        simpa [mul_comm] using H
      have hnorm : R<‖binaryInterp v w p.val t-binaryInterp v w p.val s‖ := by
        dsimp [R]
        rw [←Real.sqrt_sq (norm_nonneg (binaryInterp v w p.val t-binaryInterp v w p.val s))]
        exact Real.sqrt_lt_sqrt (mul_nonneg hu hδ.le) H'
      have hs' : a≤(s:ℝ) ∧ (s:ℝ)≤a+B := by
        have Hs := abs_lt.mp hst.1
        change -δ<(s:ℝ)-x ∧ (s:ℝ)-x<δ at Hs
        exact ⟨max_le s.property.1 (by linarith [Hs.1]),
          by dsimp [a,B]; linarith [le_max_right (0:ℝ) (x-δ),Hs.2]⟩
      have ht' : a≤(t:ℝ) ∧ (t:ℝ)≤a+B := by
        have Ht := abs_lt.mp hst.2
        change -δ<(t:ℝ)-x ∧ (t:ℝ)-x<δ at Ht
        exact ⟨max_le t.property.1 (by linarith [Ht.1]),
          by dsimp [a,B]; linarith [le_max_right (0:ℝ) (x-δ),Ht.2]⟩
      change binaryWindowEvent v w a B R p.val
      rcases le_total (s:ℝ) (t:ℝ) with h|h
      · exact ⟨s,t,hs'.1,h,ht'.2,hnorm⟩
      · exact ⟨t,s,ht'.1,h,hs'.2,by rwa [norm_sub_rev]⟩
    next _ => exact (not_lt_of_ge bot_le ht).elim

theorem actual_binary_unit_window_L2 (n:ℕ) (v:List Bool→H) (w:List Bool) :
    (∫⁻ p : BinaryLeaf n,(continuousLux orliczPsi (binaryInterp v w p.val))^2 ∂binaryLeafMeasure n)
      ≤actualWindowSecondMomentBound (2*Real.exp 1) (1/64) := by
  apply actual_window_second_moment (binaryLeafMeasure n) (fun p=>binaryInterp v w p.val)
    (fun t s hs=>MeasurableSpace.measurableSet_top) (fun p=>(binaryInterp_continuous v w p.val).continuousOn)
    (2*Real.exp 1) (1/64) (by positivity) (by positivity)
  exact fun k x hx u hu=>actual_binary_windowSq_tail n v w k x hx hu

end
end R256.Actual

end

/-! ## R256.ActualGaugeGeometry -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators

theorem continuousOn_psi : ContinuousOn orliczPsi (Ici 0) := by
  intro u hu
  have hu0 : 0≤u := hu
  have hI := intervalIntegrable_orliczPsi (show 0≤u+1 by linarith)
  have hin : IntegrableOn (fun t : ℝ=>2*t/orliczL t) (uIcc 0 (u+1)) := by
    rw [uIcc_of_le (show (0:ℝ)≤u+1 by linarith)]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (show (0:ℝ)≤u+1 by linarith)).mp hI
  have hcont := intervalIntegral.continuousOn_primitive_interval hin
  rw [uIcc_of_le (show (0:ℝ)≤u+1 by linarith)] at hcont
  have huI : u∈Icc 0 (u+1) := ⟨hu0,by linarith⟩
  apply (hcont u huI).mono_of_mem_nhdsWithin
  have hN : Iio (u+1) ∈ nhdsWithin u (Ici 0) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [hN,self_mem_nhdsWithin] with x hx hx'
  exact ⟨hx',le_of_lt hx⟩

theorem psi_hasDerivAt {u : ℝ} (hu : 0<u) :
    HasDerivAt orliczPsi (2*u/orliczL u) u := by
  unfold orliczPsi
  apply intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_orliczPsi hu.le)
  · have hm : Measurable (fun t : ℝ=>2*t/orliczL t) := by unfold orliczL; fun_prop
    exact hm.stronglyMeasurable.stronglyMeasurableAtFilter
  · have hL : ContinuousAt orliczL u := by
      unfold orliczL
      have h1 : ContinuousAt (fun s : ℝ=>Real.exp (Real.exp 1)+1/s) u :=
        continuousAt_const.add (continuousAt_const.div continuousAt_id hu.ne')
      have h2 := h1.log (ne_of_gt (show 0<Real.exp (Real.exp 1)+1/u by positivity))
      exact h2.log (ne_of_gt (lt_trans (Real.exp_pos 1) (exp_one_lt_log_arg hu)))
    exact ((continuous_const.mul continuous_id).continuousAt).div hL (orliczL_pos hu).ne'

theorem psi_convex : ConvexOn ℝ (Ici 0) orliczPsi := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ici _) continuousOn_psi
  · rw [interior_Ici]
    intro u hu
    exact (psi_hasDerivAt hu).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro u hu v hv huv
    rw [(psi_hasDerivAt hu).deriv,(psi_hasDerivAt hv).deriv]
    have hu0 : 0<u := hu
    have hv0 : 0<v := hv
    exact (div_le_div_of_nonneg_left (by positivity : 0≤2*u) (orliczL_pos hv0)
      (orliczL_antitone hu0 huv)).trans
        (div_le_div_of_nonneg_right (by linarith) (orliczL_pos hv0).le)

theorem psi_modular_triangle {n : ℕ} (x y : Fin n→ℝ) (hx : ∀ i,0≤x i) (hy : ∀ i,0≤y i)
    {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hX : ∑ i, orliczPsi (x i/a)≤1) (hY : ∑ i, orliczPsi (y i/b)≤1) :
    ∑ i, orliczPsi ((x i+y i)/(a+b))≤1 := by
  have hab : 0<a+b := by positivity
  have hw1 : 0≤a/(a+b) := by positivity
  have hw2 : 0≤b/(a+b) := by positivity
  have hw : a/(a+b)+b/(a+b)=1 := by field_simp [hab.ne']
  calc ∑ i, orliczPsi ((x i+y i)/(a+b))
      ≤ ∑ i, (a/(a+b)*orliczPsi (x i/a)+b/(a+b)*orliczPsi (y i/b)) := by
        apply Finset.sum_le_sum
        intro i hi
        have h := psi_convex.2 (show x i/a∈Ici 0 from div_nonneg (hx i) ha.le)
          (show y i/b∈Ici 0 from div_nonneg (hy i) hb.le) hw1 hw2 hw
        simp only [smul_eq_mul] at h
        convert h using 2 <;> field_simp [ha.ne',hb.ne',hab.ne'] <;> ring
    _ = a/(a+b)*(∑ i, orliczPsi (x i/a)) + b/(a+b)*(∑ i, orliczPsi (y i/b)) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    _ ≤ a/(a+b)+b/(a+b) := by
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_left hX hw1)
                      (by simpa using mul_le_mul_of_nonneg_left hY hw2)
    _ = 1 := hw

end R256.Actual

end

/-! ## R256.ActualIntervalLux -/

@[expose] public section

/-! Genuine continuous-time interval Luxemburg variation. The ordinary
partition supremum is used; non-strict clamped partitions needed for time
splitting are justified by continuous perturbation, not assumed equivalent. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1000000

variable {H : Type*} [NormedAddCommGroup H]

def intervalLux (Φ : ℝ→ℝ) (m : ℝ→H) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ π : Fin (n+1)→ℝ, if StrictMono π ∧ ∀ i,π i∈Icc a b
    then continuousLuxPartition Φ m π else 0

theorem intervalLux_unit (Φ : ℝ→ℝ) (m : ℝ→H) :
    intervalLux Φ m 0 1=continuousLux Φ m := rfl

theorem intervalLux_mono (Φ : ℝ→ℝ) (m : ℝ→H) {a b c d : ℝ}
    (h : Icc a b⊆Icc c d) : intervalLux Φ m a b ≤ intervalLux Φ m c d := by
  unfold intervalLux
  refine iSup_le (fun n=>iSup_le (fun π=>?_))
  split_ifs with hπ
  · exact le_iSup_of_le n (le_iSup_of_le π (by rw [if_pos ⟨hπ.1,fun i=>h (hπ.2 i)⟩]))
  · exact bot_le

theorem actual_psi_monotone : MonotoneOn orliczPsi (Ici 0) := by
  rw [←psiAlpha_one_eq]
  exact monotoneOn_PsiAlpha (by norm_num)

theorem partition_modular_of_lux_lt (Φ : ℝ→ℝ) (hΦ : MonotoneOn Φ (Ici 0))
    (m : ℝ→H) {a b t : ℝ} (ht : 0<t) {n : ℕ} (π : Fin (n+1)→ℝ)
    (hπ : StrictMono π) (hmem : ∀ i,π i∈Icc a b)
    (h : intervalLux Φ m a b<ENNReal.ofReal t) :
    (∑ i : Fin n,Φ (‖m (π i.succ)-m (π i.castSucc)‖/t))≤1 := by
  have hP : continuousLuxPartition Φ m π ≤ intervalLux Φ m a b := by
    unfold intervalLux
    exact le_iSup_of_le n (le_iSup_of_le π (by rw [if_pos ⟨hπ,hmem⟩]))
  have ht' := hP.trans_lt h
  unfold continuousLuxPartition at ht'
  obtain ⟨v,⟨s,hs,hS,rfl⟩,hvs⟩ := sInf_lt_iff.mp ht'
  have hst := (ENNReal.ofReal_lt_ofReal_iff ht).mp hvs
  apply le_trans _ hS
  apply Finset.sum_le_sum
  intro i hi
  apply hΦ (by positivity : 0≤‖m (π i.succ)-m (π i.castSucc)‖/t)
    (by positivity : 0≤‖m (π i.succ)-m (π i.castSucc)‖/s)
  exact div_le_div_of_nonneg_left (norm_nonneg _) hs hst.le

theorem intervalLux_le_of_partitions_modular (Φ : ℝ→ℝ) (m : ℝ→H)
    {a b t : ℝ} (ht : 0<t)
    (h : ∀ n (π : Fin (n+1)→ℝ),StrictMono π→(∀ i,π i∈Icc a b) →
      (∑ i : Fin n,Φ (‖m (π i.succ)-m (π i.castSucc)‖/t))≤1) :
    intervalLux Φ m a b≤ENNReal.ofReal t := by
  unfold intervalLux
  refine iSup_le (fun n=>iSup_le (fun π=>?_))
  split_ifs with hπ
  · exact sInf_le ⟨t,ht,h n π hπ.1 hπ.2,rfl⟩
  · exact bot_le

/-- For continuous paths the modular test at a strictly larger Luxemburg
scale holds on arbitrary nondecreasing partitions, including repeated
clamped endpoints. -/
theorem psi_modular_nonstrict_of_intervalLux_lt (m : ℝ→H) {a b t : ℝ}
    (hm : ContinuousOn m (Icc a b)) (hab : a≤b) (ht : 0<t)
    {n : ℕ} (π : Fin (n+1)→ℝ) (hπ : Monotone π) (hmem : ∀ i,π i∈Icc a b)
    (h : intervalLux orliczPsi m a b<ENNReal.ofReal t) :
    (∑ i : Fin n,orliczPsi (‖m (π i.succ)-m (π i.castSucc)‖/t))≤1 := by
  rcases eq_or_lt_of_le hab with he | hab'
  · have hconst (i : Fin (n+1)) : π i=a := le_antisymm (he ▸ (hmem i).2) (hmem i).1
    simp [hconst]
  · let g := fun i : Fin (n+1)=>a+(b-a)*(i.val:ℝ)/(n+1)
    have hgmono : StrictMono g := by
      intro i j hij
      dsimp [g]
      have hi : (i.val:ℝ)<(j.val:ℝ) := by exact_mod_cast hij
      exact add_lt_add_right (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hi (sub_pos.mpr hab')) (by positivity)) _
    have hgmem (i : Fin (n+1)) : g i∈Icc a b := by
      have hi : (i.val:ℝ)≤(n+1:ℝ) := by exact_mod_cast i.isLt.le
      constructor
      · show a≤a+(b-a)*(i.val:ℝ)/(n+1)
        exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)) (by positivity))
      · show a+(b-a)*(i.val:ℝ)/(n+1)≤b
        rw [show a+(b-a)*(i.val:ℝ)/(n+1)=a+(b-a)*((i.val:ℝ)/(n+1)) by ring]
        have H := (div_le_one (by positivity : 0<(n+1:ℝ))).2 hi
        nlinarith [mul_le_mul_of_nonneg_left H (sub_nonneg.mpr hab)]
    let e : ℕ→ℝ := fun j=>1/(j+1:ℝ)
    have he0 (j : ℕ) : 0<e j := by dsimp [e]; positivity
    have he1 (j : ℕ) : e j≤1 := by dsimp [e]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) j]
    let p := fun j i=>(1-e j)*π i+e j*g i
    have hpm (j : ℕ) : StrictMono (p j) := by
      intro i l hil
      exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (hπ hil.le) (sub_nonneg.mpr (he1 j)))
        (mul_lt_mul_of_pos_left (hgmono hil) (he0 j))
    have hpI (j : ℕ) (i : Fin (n+1)) : p j i∈Icc a b :=
      (convex_Icc a b) (hmem i) (hgmem i) (sub_nonneg.mpr (he1 j)) (he0 j).le
        (by ring : 1-e j+e j=1)
    have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim (i : Fin (n+1)) : Tendsto (fun j=>p j i) atTop (𝓝 (π i)) := by
      have H : Tendsto (fun j=> (1-e j)*π i+e j*g i) atTop (𝓝 ((1-0)*π i+0*g i)) :=
        ((tendsto_const_nhds.sub he).mul tendsto_const_nhds).add (he.mul tendsto_const_nhds)
      simpa [p] using H
    have hmlim (i : Fin (n+1)) : Tendsto (fun j=>m (p j i)) atTop (𝓝 (m (π i))) :=
      (hm _ (hmem i)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim i,Eventually.of_forall (fun j=>hpI j i)⟩)
    have hsum : Tendsto (fun j=>∑ i : Fin n,orliczPsi (‖m (p j i.succ)-m (p j i.castSucc)‖/t))
        atTop (𝓝 (∑ i : Fin n,orliczPsi (‖m (π i.succ)-m (π i.castSucc)‖/t))) := by
      apply tendsto_finsetSum
      intro i hi
      have hh := ((hmlim i.succ).sub (hmlim i.castSucc)).norm.div_const t
      exact (continuousOn_psi _ (show ‖m (π i.succ)-m (π i.castSucc)‖/t∈Ici 0 from div_nonneg (norm_nonneg _) ht.le)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hh,Eventually.of_forall (fun j=>(show ‖m (p j i.succ)-m (p j i.castSucc)‖/t∈Ici 0 from div_nonneg (norm_nonneg _) ht.le))⟩)
    apply le_of_tendsto hsum
    exact Eventually.of_forall (fun j=>partition_modular_of_lux_lt orliczPsi actual_psi_monotone
      m ht (p j) (hpm j) (hpI j) h)

/-- On each time interval the clamped increments decompose exactly into
the increments before and after the splitting time. -/
theorem clamped_increment_split (m : ℝ→H) (b s t : ℝ) (hst : s≤t) :
    m t-m s=(m (min t b)-m (min s b))+(m (max t b)-m (max s b)) := by
  rcases le_or_gt t b with ht|ht
  · rw [min_eq_left ht,min_eq_left (hst.trans ht),max_eq_right ht,max_eq_right (hst.trans ht)]
    simp
  · rcases le_or_gt b s with hs|hs
    · rw [min_eq_right (hs.trans hst),min_eq_right hs,max_eq_left (hs.trans hst),max_eq_left hs]
      simp
    · rw [min_eq_right ht.le,min_eq_left hs.le,max_eq_left ht.le,max_eq_right hs.le]
      abel

theorem intervalLux_subadditive (m : ℝ→H) {a b c : ℝ}
    (hab : a≤b) (hbc : b≤c) (hm : ContinuousOn m (Icc a c)) :
    intervalLux orliczPsi m a c ≤ intervalLux orliczPsi m a b+intervalLux orliczPsi m b c := by
  let U := intervalLux orliczPsi m a b
  let V := intervalLux orliczPsi m b c
  change intervalLux orliczPsi m a c≤U+V
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfin
  have hU := (ENNReal.add_lt_top.mp hfin).1.ne
  have hV := (ENNReal.add_lt_top.mp hfin).2.ne
  let x := U.toReal+(ε:ℝ)/2
  let y := V.toReal+(ε:ℝ)/2
  have hx0 : 0<x := by dsimp [x]; positivity
  have hy0 : 0<y := by dsimp [y]; positivity
  have hx : U<ENNReal.ofReal x := by
    rw [←ENNReal.ofReal_toReal hU]
    exact (ENNReal.ofReal_lt_ofReal_iff hx0).2 (by dsimp [x]; exact lt_add_of_pos_right _ (by positivity))
  have hy : V<ENNReal.ofReal y := by
    rw [←ENNReal.ofReal_toReal hV]
    exact (ENNReal.ofReal_lt_ofReal_iff hy0).2 (by dsimp [y]; exact lt_add_of_pos_right _ (by positivity))
  have heq : ENNReal.ofReal (x+y)=U+V+ε := by
    rw [show x+y=U.toReal+V.toReal+(ε:ℝ) by dsimp [x,y]; ring,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hU,ENNReal.ofReal_toReal hV,ENNReal.ofReal_coe_nnreal]
  rw [←heq]
  apply intervalLux_le_of_partitions_modular _ m (add_pos hx0 hy0)
  intro n π hπ hp
  let p := fun i=>min (π i) b
  let q := fun i=>max (π i) b
  have hpI (i : Fin (n+1)) : p i∈Icc a b := ⟨le_min (hp i).1 hab,min_le_right _ _⟩
  have hqI (i : Fin (n+1)) : q i∈Icc b c := ⟨le_max_right _ _,max_le (hp i).2 hbc⟩
  have hps : Icc a b⊆Icc a c := fun z hz=>⟨hz.1,hz.2.trans hbc⟩
  have hqs : Icc b c⊆Icc a c := fun z hz=>⟨hab.trans hz.1,hz.2⟩
  have hP := psi_modular_nonstrict_of_intervalLux_lt m (hm.mono hps) hab hx0 p
    (fun i j hij=>min_le_min_right _ (hπ.monotone hij)) hpI hx
  have hQ := psi_modular_nonstrict_of_intervalLux_lt m (hm.mono hqs) hbc hy0 q
    (fun i j hij=>max_le_max_right _ (hπ.monotone hij)) hqI hy
  let X := fun i : Fin n=>‖m (p i.succ)-m (p i.castSucc)‖
  let Y := fun i : Fin n=>‖m (q i.succ)-m (q i.castSucc)‖
  apply le_trans _ (psi_modular_triangle X Y (fun i=>norm_nonneg _) (fun i=>norm_nonneg _) hx0 hy0 hP hQ)
  apply Finset.sum_le_sum
  intro i hi
  apply actual_psi_monotone (show ‖m (π i.succ)-m (π i.castSucc)‖/(x+y)∈Ici 0 from div_nonneg (norm_nonneg _) (add_pos hx0 hy0).le)
    (show (X i+Y i)/(x+y)∈Ici 0 from div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (add_pos hx0 hy0).le)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [clamped_increment_split m b _ _ (hπ.monotone (Fin.castSucc_le_succ i))]
  exact norm_add_le _ _

end
end R256.Actual

end

/-! ## R256.ActualShortLux -/

@[expose] public section

/-! Absolute continuity of the actual critical Luxemburg variation on
short real intervals, from its actual finite integral envelope. This is a
deterministic receiver: no stochastic martingale conclusion assumed. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H]

def psiDoublingConstant : ℝ := max 1 (4*(1+Real.log 2)/((3/4)/(1+Real.log 2)))

theorem psiDoublingConstant_one_le : 1≤psiDoublingConstant := le_max_left _ _

theorem psi_doubling (u : ℝ) (hu : 0≤u) :
    orliczPsi (2*u)≤psiDoublingConstant*orliczPsi u := by
  rcases eq_or_lt_of_le hu with rfl|hu'
  · simp
  let A : ℝ := 1+Real.log 2
  let c : ℝ := (3/4)/A
  have hA : 0<A := by dsimp [A]; linarith [Real.log_pos (by norm_num : 1<(2:ℝ))]
  have hc : 0<c := by dsimp [c]; positivity
  have hu2 : 0<2*u := by positivity
  have hLu := orliczL_pos hu'
  have hL2 := orliczL_pos hu2
  have hhalf := orliczL_half_le hu2
  rw [show 2*u/2=u by ring] at hhalf
  have hhalf' : orliczL u≤A*orliczL (2*u) := hhalf
  have hcomp : (2*u)^2/orliczL (2*u)≤(4*A)*(u^2/orliczL u) := by
    apply (div_le_iff₀ hL2).2
    calc
      _ = 4*u^2 := by ring
      _ = (4*u^2/orliczL u)*orliczL u := by field_simp
      _ ≤ (4*u^2/orliczL u)*(A*orliczL (2*u)) :=
        mul_le_mul_of_nonneg_left hhalf' (by positivity)
      _ = _ := by ring
  have hlower : c*(u^2/orliczL u)≤orliczPsi u := orliczPsi_ge hu'
  have hcK : 4*A/c≤psiDoublingConstant := le_max_right _ _
  calc
    _ ≤ (2*u)^2/orliczL (2*u) := orliczPsi_le hu2
    _ ≤ (4*A)*(u^2/orliczL u) := hcomp
    _ = (4*A/c)*(c*(u^2/orliczL u)) := by field_simp <;> ring
    _ ≤ (4*A/c)*orliczPsi u := mul_le_mul_of_nonneg_left hlower (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hcK (psi_nonneg hu)

theorem psi_doubling_iterate (u : ℝ) (hu : 0≤u) (N : ℕ) :
    orliczPsi ((2:ℝ)^N*u)≤psiDoublingConstant^N*orliczPsi u := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show (2:ℝ)^(N+1)*u=2*((2:ℝ)^N*u) by rw [pow_succ]; ring]
    calc
      _ ≤ psiDoublingConstant*orliczPsi ((2:ℝ)^N*u) := psi_doubling _ (by positivity)
      _ ≤ psiDoublingConstant*(psiDoublingConstant^N*orliczPsi u) :=
        mul_le_mul_of_nonneg_left ih (zero_le_one.trans psiDoublingConstant_one_le)
      _ = _ := by rw [pow_succ]; ring

/-- Genuine all-u enlargement, for every positive Luxemburg normalization. -/
theorem psi_all_scale (t : ℝ) (ht : 0<t) :
    ∃ K : ℝ,1≤K ∧ ∀ u≥0,orliczPsi (u/t)≤K*orliczPsi u := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1/t) (by norm_num : 1<(2:ℝ))
  refine ⟨psiDoublingConstant^N,one_le_pow₀ psiDoublingConstant_one_le,fun u hu=>?_⟩
  have hb : u/t≤(2:ℝ)^N*u := by simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right hN.le hu
  exact (actual_psi_monotone (show u/t∈Ici 0 from div_nonneg hu ht.le)
    (show (2:ℝ)^N*u∈Ici 0 from mul_nonneg (by positivity) hu) hb).trans (psi_doubling_iterate u hu N)

theorem scaled_allocationPhi_le (m : ℝ→H) {t K : ℝ} (hK : 0≤K)
    (h : ∀ u≥0,orliczPsi (u/t)≤K*orliczPsi u) (x : ℝ) :
    allocationPhi (fun u=>orliczPsi (u/t)) m x≤ENNReal.ofReal K*allocationPhi orliczPsi m x := by
  unfold allocationPhi
  refine iSup_le (fun k=>iSup_le (fun s=>iSup_le (fun v=>?_)))
  have henv : windowTermPhi orliczPsi m k s v x≤
      ⨆ k : ℕ,⨆ s : Icc (0:ℝ) 1,⨆ v : Icc (0:ℝ) 1,windowTermPhi orliczPsi m k s v x :=
    le_iSup_of_le k (le_iSup_of_le s (le_iSup_of_le v le_rfl))
  apply le_trans _ (mul_le_mul_right henv _)
  unfold windowTermPhi
  split_ifs with hw
  · rw [←ENNReal.ofReal_mul hK]
    apply ENNReal.ofReal_le_ofReal
    have H := mul_le_mul_of_nonneg_left (h _ (norm_nonneg (m v-m s))) (show 0≤(2:ℝ)^k by positivity)
    simpa only [mul_comm,mul_left_comm,mul_assoc] using H
  · exact bot_le

/-- Real measure-theoretic uniform small-set integral. This proof is
independent of any stochastic hypothesis and handles unbounded densities. -/
theorem actual_lintegral_small_set {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω→ℝ≥0∞) (hf : Measurable f) (hfin : (∫⁻ x,f x ∂μ)≠⊤)
    (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ S : Set Ω,μ S≤ENNReal.ofReal δ →
      ∫⁻ x in S,f x ∂μ ≤ ENNReal.ofReal ε := by
  let F := fun n : ℕ=>fun x=>if (n:ℝ≥0∞)<f x then f x else 0
  have hFm (n : ℕ) : Measurable (F n) := hf.piecewise (measurableSet_lt measurable_const hf) measurable_const
  have hFle (n : ℕ) : ∀ᵐ x ∂μ,F n x≤f x := Eventually.of_forall (fun x=>by unfold F; split_ifs <;> simp)
  have hpoint : ∀ᵐ x ∂μ,Tendsto (fun n=>F n x) atTop (𝓝 0) := by
    filter_upwards [ae_lt_top hf hfin] with x hx
    obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt hx.ne
    have hEq : (fun n=>F n x)=ᶠ[atTop] (fun _ : ℕ=>(0:ℝ≥0∞)) := by
      change ∀ᶠ n in atTop,F n x=0
      rw [eventually_atTop]
      refine ⟨N,fun n hn=>?_⟩
      have H : f x≤(n:ℝ≥0∞) := hN.le.trans (by exact_mod_cast hn)
      simp [F,not_lt_of_ge H]
    exact tendsto_const_nhds.congr' hEq.symm
  have hT : Tendsto (fun n=>∫⁻ x,F n x ∂μ) atTop (𝓝 0) := by
    have H := tendsto_lintegral_of_dominated_convergence f hFm hFle hfin hpoint
    simpa using H
  have hev := (tendsto_order.1 hT).2 (ENNReal.ofReal (ε/2)) (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  let δ := ε/(2*(N+1:ℝ))
  have hδ : 0<δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,fun S hS=>?_⟩
  have hbound (x : Ω) : f x≤(N:ℝ≥0∞)+F N x := by
    unfold F
    split_ifs with H
    · exact le_add_left (le_refl _)
    · simpa using le_of_not_gt H
  have hNδ : (N:ℝ≥0∞)*ENNReal.ofReal δ≤ENNReal.ofReal (ε/2) := by
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [δ]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  calc
    _ ≤ ∫⁻ x in S,(N:ℝ≥0∞)+F N x ∂μ := lintegral_mono hbound
    _ = (N:ℝ≥0∞)*μ S+∫⁻ x in S,F N x ∂μ := by
      rw [lintegral_add_left measurable_const,setLIntegral_const]
    _ ≤ (N:ℝ≥0∞)*ENNReal.ofReal δ+∫⁻ x,F N x ∂μ :=
      add_le_add (mul_le_mul_right hS _) (lintegral_mono' Measure.restrict_le_self le_rfl)
    _ ≤ ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2) := add_le_add hNδ (hN N le_rfl).le
    _ = _ := by rw [←ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

theorem lengthPhi_subinterval_partition (Φ : ℝ→ℝ) (hΦ : ∀ d≥0, 0≤Φ d) (m : ℝ → H) {n : ℕ}
    {a b : ℝ} (ha : 0≤a) (hb : b≤1)
    (π : Fin (n+1) → ℝ) (hπ : StrictMono π) (hmem : ∀ i, π i ∈ Icc a b) :
    (∑ i : Fin n, ENNReal.ofReal (Φ ‖m (π i.succ) - m (π i.castSucc)‖)) ≤
      2 * ∫⁻ x in Icc a b, allocationPhi Φ m x := by
  calc (∑ i : Fin n, ENNReal.ofReal (Φ ‖m (π i.succ) - m (π i.castSucc)‖))
      ≤ ∑ i : Fin n, 2 * ∫⁻ x in Ioo (π i.castSucc) (π i.succ), allocationPhi Φ m x := by
        apply Finset.sum_le_sum
        intro i hi
        exact lengthPhi_interval Φ hΦ m (ha.trans (hmem i.castSucc).1) ((hmem i.succ).2.trans hb) (hπ (Fin.castSucc_lt_succ (i:=i)))
    _ = 2 * ∑ i : Fin n, ∫⁻ x in Ioo (π i.castSucc) (π i.succ), allocationPhi Φ m x := by
        rw [Finset.mul_sum]
    _ = 2 * ∫⁻ x in ⋃ i : Fin n, Ioo (π i.castSucc) (π i.succ), allocationPhi Φ m x := by
        congr 1
        rw [lintegral_iUnion (fun i => measurableSet_Ioo)]
        · rw [tsum_fintype]
        · intro i j hij
          rcases lt_or_gt_of_ne hij with h | h
          · apply Set.disjoint_left.mpr
            intro x hx hy
            have hle : i.succ ≤ j.castSucc := by
              change i.val + 1 ≤ j.val
              exact Nat.succ_le_of_lt h
            have := hπ.monotone hle
            exact not_lt_of_ge this (hx.2.trans' hy.1)
          · apply Set.disjoint_left.mpr
            intro x hx hy
            have hle : j.succ ≤ i.castSucc := by
              change j.val + 1 ≤ i.val
              exact Nat.succ_le_of_lt h
            have := hπ.monotone hle
            exact not_lt_of_ge this (hy.2.trans' hx.1)
    _ ≤ _ := by
        apply mul_le_mul_right
        apply lintegral_mono' (Measure.restrict_mono _ le_rfl) le_rfl
        intro x hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact ⟨(hmem i.castSucc).1.trans hi.1.le,hi.2.le.trans (hmem i.succ).2⟩

/-- Uniform short-window vanishing of the actual Luxemburg variation,
for every path with finite true allocation envelope. This is stronger
than mere finiteness of the variation and supplies first-crossing
continuity in the stochastic proof. -/
theorem actual_short_intervalLux (m : ℝ→H)
    (hfin : (∫⁻ x in Icc (0:ℝ) 1,allocationPhi orliczPsi m x)≠⊤) :
    ∀ t>0,∃ δ>0,∀ a b : ℝ,0≤a→a≤b→b≤1→b-a≤δ →
      intervalLux orliczPsi m a b≤ENNReal.ofReal t := by
  intro t ht
  obtain ⟨K,hK,hscale⟩ := psi_all_scale t ht
  let μ := volume.restrict (Icc (0:ℝ) 1)
  let F := allocationPhi (fun u=>orliczPsi (u/t)) m
  have hFm : Measurable F := measurable_allocationPhi _ _
  have hfs : (∫⁻ x,F x ∂μ)≠⊤ := by
    have hle : ∫⁻ x,F x ∂μ ≤ ENNReal.ofReal K*∫⁻ x,allocationPhi orliczPsi m x ∂μ := by
      rw [←lintegral_const_mul _ (measurable_allocationPhi _ _)]
      exact lintegral_mono (scaled_allocationPhi_le m (zero_le_one.trans hK) hscale)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
  obtain ⟨δ,hδ,hsmall⟩ := actual_lintegral_small_set μ F hFm hfs (1/2) (by norm_num)
  refine ⟨δ,hδ,fun a b ha hab hb hlen=>?_⟩
  have hS : Icc a b⊆Icc (0:ℝ) 1 := fun x hx=>⟨ha.trans hx.1,hx.2.trans hb⟩
  have hμ : μ (Icc a b)≤ENNReal.ofReal δ := by
    unfold μ
    rw [Measure.restrict_apply measurableSet_Icc,inter_eq_left.mpr hS,Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal hlen
  have hI := hsmall (Icc a b) hμ
  have hI' : ∫⁻ z in Icc a b,F z≤ENNReal.ofReal (1/2) := by
    unfold μ at hI
    rw [Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hS] at hI
    exact hI
  apply intervalLux_le_of_partitions_modular _ m ht
  intro n π hπ hmem
  have H := lengthPhi_subinterval_partition (fun u=>orliczPsi (u/t))
    (fun u hu=>psi_nonneg (div_nonneg hu ht.le)) m ha hb π hπ hmem
  change (∑ i : Fin n,ENNReal.ofReal (orliczPsi (‖m (π i.succ)-m (π i.castSucc)‖/t)))≤
    2*∫⁻ z in Icc a b,F z at H
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>psi_nonneg (div_nonneg (norm_nonneg _) ht.le))] at H
  have h2 : 2*ENNReal.ofReal (1/2)=1 := by
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
    norm_num
  exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.one_ne_top).mp (H.trans (h2 ▸ mul_le_mul_right hI' 2))

/-- Finiteness and uniform continuity of the accumulated path variation,
using only the integrated allocation envelope and actual path continuity. -/
theorem actual_accumulated_intervalLux_continuous (m : ℝ→H)
    (hm : ContinuousOn m (Icc 0 1))
    (hfin : (∫⁻ x in Icc (0:ℝ) 1,allocationPhi orliczPsi m x)≠⊤) :
    (∀ t∈Icc (0:ℝ) 1,intervalLux orliczPsi m 0 t≠⊤) ∧
      UniformContinuousOn (fun t=>(intervalLux orliczPsi m 0 t).toReal) (Icc 0 1) := by
  have hfull : intervalLux orliczPsi m 0 1≠⊤ := by
    rw [intervalLux_unit]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (actual_continuousLux_unit m (ENNReal.mul_ne_top (by norm_num) hfin))
  have hfinite (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : intervalLux orliczPsi m 0 t≠⊤ :=
    ne_top_of_le_ne_top hfull (intervalLux_mono _ m (fun x hx=>⟨hx.1,hx.2.trans ht.2⟩))
  refine ⟨hfinite,?_⟩
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ,hδ,hshort⟩ := actual_short_intervalLux m hfin (ε/2) (by positivity)
  refine ⟨δ,hδ,fun x hx y hy hdist=>?_⟩
  have hdir (a b : ℝ) (ha : a∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1)
      (hab : a≤b) (hlen : b-a≤δ) :
      dist (intervalLux orliczPsi m 0 a).toReal (intervalLux orliczPsi m 0 b).toReal<ε := by
    let U := intervalLux orliczPsi m 0 a
    let V := intervalLux orliczPsi m 0 b
    have hUV : U≤V := intervalLux_mono _ m (fun z hz=>⟨hz.1,hz.2.trans hab⟩)
    have hV : V≤U+ENNReal.ofReal (ε/2) :=
      (intervalLux_subadditive m ha.1 hab (hm.mono (fun z hz=>⟨hz.1,hz.2.trans hb.2⟩))).trans
        (add_le_add_right (hshort a b ha.1 hab hb.2 hlen) _)
    have hUR : U.toReal≤V.toReal := ENNReal.toReal_mono (hfinite _ hb) hUV
    have hVR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinite _ ha,ENNReal.ofReal_ne_top⟩) hV
    rw [ENNReal.toReal_add (hfinite _ ha) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at hVR
    change dist U.toReal V.toReal<ε
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hUR)]
    linarith
  rcases le_total x y with hxy|hyx
  · exact hdir x y hx hy hxy (by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hxy)] at hdist; linarith)
  · rw [dist_comm]
    exact hdir y x hy hx hyx (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hyx)] at hdist; linarith)

end
end R256.Actual

end

/-! ## R256.ActualRationalLux -/

@[expose] public section

/-! Actual rational partition equality on a continuous real-time path and
measurability with only deterministic rational-time measurability. This
supplies adaptedness of the paper's true accumulated Luxemburg process. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H]

def rationalIntervalLux (Φ : ℝ→ℝ) (m : ℝ→H) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ,⨆ q : Fin (n+1)→ℚ,
    if StrictMono q ∧ ∀ i,(q i:ℝ)∈Icc a b
    then continuousLuxPartition Φ m (fun i=>(q i:ℝ)) else 0

theorem rational_approx_in_interval {a b x : ℝ} (hab : a<b) (hx : x∈Icc a b) :
    ∃ q : ℕ→ℚ,(∀ j,(q j:ℝ)∈Ioo a b) ∧ Tendsto (fun j=>(q j:ℝ)) atTop (𝓝 x) := by
  let S := (fun q : ℚ=>(q:ℝ)) '' {q : ℚ | (q:ℝ)∈Ioo a b}
  have hxS : x∈closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hlt : max a (x-ε) < min b (x+ε) := lt_min
      (max_lt hab (by linarith [hx.2]))
      (max_lt (by linarith [hx.1]) (by linarith))
    obtain ⟨q,hql,hqr⟩ := exists_rat_btwn hlt
    refine ⟨q,⟨q,⟨(le_max_left ..).trans_lt hql,hqr.trans_le (min_le_left ..)⟩,rfl⟩,?_⟩
    rw [Real.dist_eq,abs_lt]
    constructor
    · linarith [hqr.trans_le (min_le_right ..)]
    · linarith [(le_max_right a (x-ε)).trans_lt hql]
  obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp hxS
  choose q hq hqu using hu
  refine ⟨q,hq,?_⟩
  convert hlim using 1
  funext i
  exact hqu i

theorem actual_continuous_partition_modular_of_lt (Φ : ℝ→ℝ) (hΦ : MonotoneOn Φ (Ici 0))
    (m : ℝ→H) {n : ℕ} (π : Fin (n+1)→ℝ) {t : ℝ} (ht : 0<t)
    (h : continuousLuxPartition Φ m π<ENNReal.ofReal t) :
    (∑ i : Fin n,Φ (‖m (π i.succ)-m (π i.castSucc)‖/t))≤1 := by
  unfold continuousLuxPartition at h
  obtain ⟨v,⟨s,hs,hS,rfl⟩,hvs⟩ := sInf_lt_iff.mp h
  have hst := (ENNReal.ofReal_lt_ofReal_iff ht).mp hvs
  apply le_trans _ hS
  apply Finset.sum_le_sum
  intro i hi
  apply hΦ (div_nonneg (norm_nonneg _) ht.le) (div_nonneg (norm_nonneg _) hs.le)
  exact div_le_div_of_nonneg_left (norm_nonneg _) hs hst.le

theorem intervalLux_eq_rational (m : ℝ→H) {a b : ℝ} (hab : a<b)
    (hm : ContinuousOn m (Icc a b)) :
    intervalLux orliczPsi m a b=rationalIntervalLux orliczPsi m a b := by
  apply le_antisymm
  · let R := rationalIntervalLux orliczPsi m a b
    change intervalLux orliczPsi m a b≤R
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε hR
    let t := R.toReal+(ε:ℝ)
    have ht : 0<t := by dsimp [t]; positivity
    have htR : R<ENNReal.ofReal t := by
      rw [←ENNReal.ofReal_toReal hR.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff ht).2 (lt_add_of_pos_right _ (by positivity))
    have heq : ENNReal.ofReal t=R+ε := by
      unfold t
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_toReal hR.ne,ENNReal.ofReal_coe_nnreal]
    rw [←heq]
    apply intervalLux_le_of_partitions_modular _ m ht
    intro n π hπ hmem
    choose q hq hlim using fun i : Fin (n+1)=>rational_approx_in_interval hab (hmem i)
    let p := fun j i=>(q i j:ℝ)
    have hpI (j : ℕ) (i : Fin (n+1)) : p j i∈Icc a b := ⟨(hq i j).1.le,(hq i j).2.le⟩
    have hpm : ∀ᶠ j in atTop,StrictMono (p j) := by
      change ∀ᶠ j : ℕ in atTop,∀ i l : Fin (n+1),i<l→p j i<p j l
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro l
      by_cases hil : i<l
      · exact ((hlim i).eventually_lt (hlim l) (hπ hil)).mono (fun j H _=>H)
      · exact Eventually.of_forall (fun _ H=>False.elim (hil H))
    have hQ (j : ℕ) (hj : StrictMono (p j)) :
        continuousLuxPartition orliczPsi m (p j)≤R := by
      let z := fun i : Fin (n+1)=>q i j
      have hz : StrictMono z := by
        intro i l hil
        have H := hj hil
        change (q i j:ℝ)<(q l j:ℝ) at H
        change q i j<q l j
        exact_mod_cast H
      unfold R rationalIntervalLux
      exact le_iSup_of_le n (le_iSup_of_le z (by rw [if_pos ⟨hz, hpI j⟩]))
    have hmlim (i : Fin (n+1)) : Tendsto (fun j=>m (p j i)) atTop (𝓝 (m (π i))) :=
      (hm _ (hmem i)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hlim i,Eventually.of_forall (fun j=>hpI j i)⟩)
    have hsum : Tendsto (fun j=>∑ i : Fin n,orliczPsi (‖m (p j i.succ)-m (p j i.castSucc)‖/t))
        atTop (𝓝 (∑ i : Fin n,orliczPsi (‖m (π i.succ)-m (π i.castSucc)‖/t))) := by
      apply tendsto_finsetSum
      intro i hi
      have hh := ((hmlim i.succ).sub (hmlim i.castSucc)).norm.div_const t
      exact (continuousOn_psi _ (show ‖m (π i.succ)-m (π i.castSucc)‖/t∈Ici 0 from div_nonneg (norm_nonneg _) ht.le)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hh,Eventually.of_forall (fun j=>show ‖m (p j i.succ)-m (p j i.castSucc)‖/t∈Ici 0 from div_nonneg (norm_nonneg _) ht.le)⟩)
    exact le_of_tendsto hsum (hpm.mono (fun j hj=>actual_continuous_partition_modular_of_lt
      _ actual_psi_monotone m (p j) ht ((hQ j hj).trans_lt htR)))
  · unfold rationalIntervalLux intervalLux
    refine iSup_le (fun n=>iSup_le (fun q=>?_))
    split_ifs with hq
    · let π := fun i : Fin (n+1)=>(q i:ℝ)
      have hπ : StrictMono π := by
        intro i j hij
        change (q i:ℝ)<(q j:ℝ)
        exact_mod_cast hq.1 hij
      exact le_iSup_of_le n (le_iSup_of_le π (by rw [if_pos ⟨hπ,hq.2⟩]))
    · exact bot_le

theorem intervalLux_eq_zero_of_le (m : ℝ→H) {a b : ℝ} (hab : b≤a) :
    intervalLux orliczPsi m a b=0 := by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfin
  change intervalLux orliczPsi m a b≤(0:ℝ≥0∞)+ε
  rw [zero_add,←ENNReal.ofReal_coe_nnreal]
  apply intervalLux_le_of_partitions_modular _ m (by exact_mod_cast hε)
  intro n π hπ hmem
  have he (i : Fin (n+1)) : π i=a := le_antisymm ((hmem i).2.trans hab) (hmem i).1
  simp [he]

section Measurable
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

def partitionSample (π : Fin (n+1)→ℝ) (m : ℝ→H) (k : ℕ) : H :=
  m (π ⟨min k n,Nat.lt_succ_of_le (min_le_right _ _)⟩)

theorem continuousLuxPartition_eq_sample {n : ℕ} (π : Fin (n+1)→ℝ)
    (Φ : ℝ→ℝ) (m : ℝ→H) :
    continuousLuxPartition Φ m π=luxPartition Φ (partitionSample π m) (n:=n) (fun i=>i.val) := by
  unfold continuousLuxPartition luxPartition modular increment partitionSample
  have hmin (i : Fin (n+1)) : min i.val n=i.val := min_eq_left (Nat.le_of_lt_succ i.isLt)
  have hs (i : Fin n) : min (i.val+1) n=i.val+1 := min_eq_left i.isLt
  simp [hmin,hs,Fin.succ,Fin.castSucc] <;> rfl

theorem measurable_continuousLuxPartition_psi {n : ℕ} (π : Fin (n+1)→ℝ)
    (m : ℝ→Ω→H) (hm : ∀ i,Measurable (m (π i))) :
    Measurable (fun ω=>continuousLuxPartition orliczPsi (fun t=>m t ω) π) := by
  simp only [continuousLuxPartition_eq_sample,←psiAlpha_one_eq]
  exact measurable_luxPartition_PsiAlpha (α:=1) (by norm_num)
    (fun k ω=>partitionSample π (fun t=>m t ω) k) (n:=n) (fun i=>i.val) (fun k=>hm _)

theorem measurable_rationalIntervalLux_psi (m : ℝ→Ω→H) (a b : ℝ)
    (hm : ∀ r : ℚ,(r:ℝ)∈Icc a b→Measurable (m r)) :
    Measurable (fun ω=>rationalIntervalLux orliczPsi (fun t=>m t ω) a b) := by
  unfold rationalIntervalLux
  apply Measurable.iSup
  intro n
  apply Measurable.iSup
  intro q
  by_cases hq : StrictMono q ∧ ∀ i,(q i:ℝ)∈Icc a b
  · simpa only [if_pos hq] using measurable_continuousLuxPartition_psi
      (fun i=>(q i:ℝ)) m (fun i=>hm (q i) (hq.2 i))
  · simp only [if_neg hq]
    exact measurable_const

/-- Adaptedness receiver at each fixed real time, using only rational-time
measurability up to that time and actual continuous paths. -/
theorem measurable_intervalLux_psi (m : ℝ→Ω→H) (a b : ℝ)
    (hm : ∀ r : ℚ,(r:ℝ)∈Icc a b→Measurable (m r))
    (hc : ∀ ω,ContinuousOn (fun t=>m t ω) (Icc a b)) :
    Measurable (fun ω=>intervalLux orliczPsi (fun t=>m t ω) a b) := by
  by_cases h : a<b
  · have H : (fun ω=>intervalLux orliczPsi (fun t=>m t ω) a b)=
        (fun ω=>rationalIntervalLux orliczPsi (fun t=>m t ω) a b) := funext (fun ω=>intervalLux_eq_rational _ h (hc ω))
    rw [H]
    exact measurable_rationalIntervalLux_psi m a b hm
  · have H : (fun ω=>intervalLux orliczPsi (fun t=>m t ω) a b)=(fun _ : Ω=>(0:ℝ≥0∞)) :=
      funext (fun ω=>intervalLux_eq_zero_of_le _ (le_of_not_gt h))
    rw [H]
    exact measurable_const

end Measurable
end
end R256.Actual

end

/-! ## R256.ActualLuxCrossing -/

@[expose] public section

/-! True first-crossing stopping times and the pathwise good-lambda
receiver for a continuous accumulated Luxemburg clock. The path
continuity and finite analytic envelope are those proved in ActualShortLux.
The conditional martingale window probability estimate remains separate. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def crossingSet (U : ℝ→ℝ) (lam : ℝ) : Set ℝ :=
  Icc 0 1∩U ⁻¹' Ici lam

/-- Time 2 is a finite sentinel when no crossing occurs in the unit window.
Up to and including time 1 the stopping event agrees exactly with
crossing the threshold. -/
def firstCrossing (U : ℝ→ℝ) (lam : ℝ) : ℝ :=
  if (crossingSet U lam).Nonempty then sInf (crossingSet U lam) else 2

theorem crossingSet_compact {U : ℝ→ℝ} (hU : ContinuousOn U (Icc 0 1)) (lam : ℝ) :
    IsCompact (crossingSet U lam) :=
  isCompact_Icc.of_isClosed_subset (hU.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left

theorem firstCrossing_nonneg (U : ℝ→ℝ) (lam : ℝ)
    (hU : ContinuousOn U (Icc 0 1)) : 0 ≤ firstCrossing U lam := by
  unfold firstCrossing
  split_ifs with h
  · exact ((crossingSet_compact hU lam).sInf_mem h).1.1
  · norm_num

theorem firstCrossing_le_two (U : ℝ→ℝ) (lam : ℝ)
    (hU : ContinuousOn U (Icc 0 1)) : firstCrossing U lam ≤ 2 := by
  unfold firstCrossing
  split_ifs with h
  · exact ((crossingSet_compact hU lam).sInf_mem h).1.2.trans (by norm_num)
  · rfl

theorem firstCrossing_le_iff {U : ℝ→ℝ} (hU : ContinuousOn U (Icc 0 1))
    (hm : MonotoneOn U (Icc 0 1)) (lam : ℝ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    firstCrossing U lam ≤ t ↔ lam ≤ U t := by
  let S := crossingSet U lam
  constructor
  · intro h
    have hne : S.Nonempty := by
      by_contra H
      have h' : 2≤t := by simpa [firstCrossing,S,H] using h
      linarith [ht.2]
    have hσ : firstCrossing U lam∈S := by
      simpa [firstCrossing,S,hne] using (crossingSet_compact hU lam).sInf_mem hne
    exact hσ.2.trans (hm hσ.1 ht h)
  · intro h
    have htS : t∈S := ⟨ht,h⟩
    have hne : S.Nonempty := ⟨t,htS⟩
    have hs : sInf S≤t := csInf_le (crossingSet_compact hU lam).bddBelow htS
    simpa [firstCrossing,S,hne] using hs

theorem firstCrossing_eq_level {U : ℝ→ℝ} (hU : ContinuousOn U (Icc 0 1))
    {lam : ℝ} (h0 : U 0 < lam) (hne : (crossingSet U lam).Nonempty) :
    firstCrossing U lam∈Icc (0:ℝ) 1 ∧ U (firstCrossing U lam)=lam := by
  let σ := firstCrossing U lam
  let S := crossingSet U lam
  have hσ : σ∈S := by simpa [σ,firstCrossing,S,hne] using (crossingSet_compact hU lam).sInf_mem hne
  have hmin (s : ℝ) (hs : s∈S) : σ ≤ s := by
    simpa [σ,firstCrossing,S,hne] using csInf_le (crossingSet_compact hU lam).bddBelow hs
  have hsub : Icc (0:ℝ) σ⊆Icc 0 1 := fun x hx=>⟨hx.1,hx.2.trans hσ.1.2⟩
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hσ.1.1 (hU.mono hsub) ⟨h0.le,hσ.2⟩
  have hs' : s∈S := ⟨hsub hs,he.ge⟩
  have heq := le_antisymm (hmin _ hs') hs.2
  rw [←heq] at he
  exact ⟨hσ.1,he⟩

section Stopping
variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- For a pathwise continuous increasing process on the unit interval,
actual sublevel measurability at each deterministic time proves the
first-crossing stopping-time property in the real-index filtration. -/
theorem isStoppingTime_firstCrossing (f : Filtration ℝ m) (U : ℝ→Ω→ℝ)
    (hM : ∀ t∈Icc (0:ℝ) 1,Measurable[f t] (U t))
    (hC : ∀ ω,ContinuousOn (fun t=>U t ω) (Icc 0 1))
    (hMono : ∀ ω,MonotoneOn (fun t=>U t ω) (Icc 0 1)) (lam : ℝ) :
    IsStoppingTime f (fun ω=>firstCrossing (fun t=>U t ω) lam) := by
  classical
  intro t
  change MeasurableSet[f t] {ω | (↑(firstCrossing (fun s=>U s ω) lam):WithTop ℝ) ≤ ↑t}
  simp only [WithTop.coe_le_coe]
  by_cases hneg : t<0
  · have he : {ω | firstCrossing (fun s=>U s ω) lam ≤ t}=∅ := by
      ext ω
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact not_le_of_gt (hneg.trans_le (firstCrossing_nonneg _ _ (hC ω)))
    rw [he]
    letI : MeasurableSpace Ω := f t
    exact MeasurableSet.empty
  · by_cases hle : t≤1
    · have ht : t∈Icc (0:ℝ) 1 := ⟨le_of_not_gt hneg,hle⟩
      have he : {ω | firstCrossing (fun s=>U s ω) lam ≤ t}={ω | lam ≤ U t ω} := by
        ext ω
        exact firstCrossing_le_iff (hC ω) (hMono ω) lam ht
      rw [he]
      letI : MeasurableSpace Ω := f t
      exact measurableSet_le measurable_const (hM t ht)
    · by_cases h2 : t<2
      · have he : {ω | firstCrossing (fun s=>U s ω) lam ≤ t}={ω | lam ≤ U 1 ω} := by
          ext ω
          change firstCrossing (fun s=>U s ω) lam ≤ t ↔ lam ≤ U 1 ω
          constructor
          · intro h
            have hne : (crossingSet (fun s=>U s ω) lam).Nonempty := by
              by_cases H : (crossingSet (fun s=>U s ω) lam).Nonempty
              · exact H
              · have h' : 2≤t := by simpa only [firstCrossing,if_neg H] using h
                exact False.elim ((not_le_of_gt h2) h')
            have hσ : firstCrossing (fun s=>U s ω) lam∈crossingSet (fun s=>U s ω) lam := by
              simpa [firstCrossing,hne] using (crossingSet_compact (hC ω) lam).sInf_mem hne
            exact hσ.2.trans (hMono ω hσ.1 (by norm_num) hσ.1.2)
          · intro h
            exact ((firstCrossing_le_iff (hC ω) (hMono ω) lam (by norm_num)).2 h).trans (le_of_not_ge hle)
        rw [he]
        have H1 : MeasurableSet[f 1] {ω | lam≤U 1 ω} := by
          letI : MeasurableSpace Ω := f 1
          exact measurableSet_le measurable_const (hM 1 (by norm_num))
        exact (f.mono (le_of_not_ge hle)) _ H1
      · have he : {ω | firstCrossing (fun s=>U s ω) lam ≤ t}=univ := by
          ext ω
          simp only [mem_setOf_eq,mem_univ,iff_true]
          exact (firstCrossing_le_two _ _ (hC ω)).trans (le_of_not_gt h2)
        rw [he]
        letI : MeasurableSpace Ω := f t
        exact MeasurableSet.univ
end Stopping

variable {H : Type*} [NormedAddCommGroup H]

def accumulatedLux (m : ℝ→H) (t : ℝ) : ℝ := (intervalLux orliczPsi m 0 t).toReal

theorem accumulatedLux_mono (m : ℝ→H)
    (hfin : ∀ t∈Icc (0:ℝ) 1,intervalLux orliczPsi m 0 t≠⊤) :
    MonotoneOn (accumulatedLux m) (Icc 0 1) := by
  intro a ha b hb hab
  exact ENNReal.toReal_mono (hfin b hb) (intervalLux_mono _ m (fun x hx=>⟨hx.1,hx.2.trans hab⟩))

theorem accumulatedLux_zero (m : ℝ→H) : accumulatedLux m 0=0 := by
  unfold accumulatedLux
  rw [intervalLux_eq_zero_of_le _ le_rfl,ENNReal.toReal_zero]

/-- Exact threshold equality and actual tail variation after first crossing:
the deterministic event implication used in the paper's good-lambda
inequality. The conditional probability input is not assumed here. -/
theorem actual_lux_crossing_tail (m : ℝ→H) (hm : ContinuousOn m (Icc 0 1))
    (hfin : (∫⁻ x in Icc (0:ℝ) 1,allocationPhi orliczPsi m x)≠⊤)
    {lam τ : ℝ} (hlam : 0 < lam) (hτ : τ∈Icc (0:ℝ) 1)
    (h : 2*lam < accumulatedLux m τ) :
    let σ := firstCrossing (accumulatedLux m) lam
    σ≤τ ∧ σ∈Icc (0:ℝ) 1 ∧ accumulatedLux m σ=lam ∧
      lam < (intervalLux orliczPsi m σ τ).toReal := by
  let U := accumulatedLux m
  let σ := firstCrossing U lam
  change 2*lam<U τ at h
  obtain ⟨hf,hUc⟩ := actual_accumulated_intervalLux_continuous m hm hfin
  have hC : ContinuousOn U (Icc 0 1) := hUc.continuousOn
  have hM := accumulatedLux_mono m hf
  have htLam : lam≤U τ := by linarith
  have hσt : σ≤τ := (firstCrossing_le_iff hC hM lam hτ).2 htLam
  have hne : (crossingSet U lam).Nonempty := ⟨τ,⟨hτ,htLam⟩⟩
  have hU0 : U 0 < lam := by change accumulatedLux m 0<lam; rw [accumulatedLux_zero]; exact hlam
  obtain ⟨hσ,he⟩ := firstCrossing_eq_level hC hU0 hne
  refine ⟨hσt,hσ,he,?_⟩
  have htail : intervalLux orliczPsi m σ τ≠⊤ :=
    ne_top_of_le_ne_top (hf 1 (by norm_num)) (intervalLux_mono _ m (fun x hx=>⟨hσ.1.trans hx.1,hx.2.trans hτ.2⟩))
  have hsub := intervalLux_subadditive m hσ.1 hσt (hm.mono (fun x hx=>⟨hx.1,hx.2.trans hτ.2⟩))
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf σ hσ,htail⟩) hsub
  rw [ENNReal.toReal_add (hf σ hσ) htail] at hreal
  change U τ≤U σ+(intervalLux orliczPsi m σ τ).toReal at hreal
  linarith

section Adapted
variable {Ω : Type*} {mspace : MeasurableSpace Ω}
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_accumulatedLux_measurable_at (f : Filtration ℝ mspace) (m : ℝ→Ω→H)
    (hM : ∀ t,Measurable[f t] (m t))
    (hC : ∀ ω,ContinuousOn (fun t=>m t ω) (Icc 0 1))
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Measurable[f t] (fun ω=>accumulatedLux (fun s=>m s ω) t) := by
  letI := f t
  apply ENNReal.measurable_toReal.comp
  apply measurable_intervalLux_psi m 0 t
  · intro r hr
    exact (hM r).mono (f.mono hr.2) le_rfl
  · intro ω
    exact (hC ω).mono (fun x hx=>⟨hx.1,hx.2.trans ht.2⟩)

theorem actual_lux_firstCrossing_isStoppingTime (f : Filtration ℝ mspace) (m : ℝ→Ω→H)
    (hM : ∀ t,Measurable[f t] (m t))
    (hC : ∀ ω,ContinuousOn (fun t=>m t ω) (Icc 0 1))
    (hfin : ∀ ω,(∫⁻ x in Icc (0:ℝ) 1,allocationPhi orliczPsi (fun t=>m t ω) x)≠⊤)
    (lam : ℝ) : IsStoppingTime f (fun ω=>firstCrossing (accumulatedLux (fun s=>m s ω)) lam) := by
  apply isStoppingTime_firstCrossing f (fun t ω=>accumulatedLux (fun s=>m s ω) t)
  · intro t ht
    exact actual_accumulatedLux_measurable_at f m hM hC ht
  · intro ω
    exact (actual_accumulated_intervalLux_continuous _ (hC ω) (hfin ω)).2.continuousOn
  · intro ω
    exact accumulatedLux_mono _ (actual_accumulated_intervalLux_continuous _ (hC ω) (hfin ω)).1
end Adapted

end
end R256.Actual

end

/-! ## R256.ActualGoodLambdaMoment -/

@[expose] public section

/-! Actual good-lambda integration and absorption on a genuine measure
space. The conditional crossing-window probability estimate is an explicit
premise of the application; this lemma itself is the complete
measure-theoretic receiver. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem rpow_scaled_tail_lt {u b p t : ℝ} (hu : 0≤u) (hb : 0<b)
    (hp : 0<p) (ht : 0<t) :
    t<(u/b)^p ↔ b*t^(1/p)<u := by
  have hs : (t^(1/p))^p=t := by
    rw [←Real.rpow_mul ht.le,show 1/p*p=1 by field_simp,Real.rpow_one]
  nth_rewrite 1 [←hs]
  rw [Real.rpow_lt_rpow_iff (Real.rpow_nonneg ht.le _) (div_nonneg hu hb.le) hp,lt_div_iff₀ hb,mul_comm]

theorem rpow_tail_le {u p t : ℝ} (hu : 0≤u) (hp : 0<p) (ht : 0<t) :
    t≤u^p ↔ t^(1/p)≤u := by
  have hs : (t^(1/p))^p=t := by
    rw [←Real.rpow_mul ht.le,show 1/p*p=1 by field_simp,Real.rpow_one]
  nth_rewrite 1 [←hs]
  rw [Real.rpow_le_rpow_iff (Real.rpow_nonneg ht.le _) hu hp]

theorem lintegral_scaled_rpow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω→ℝ) (hU : ∀ x,0≤U x) (hm : Measurable U) (p b : ℝ) (hb : 0<b) :
    ∫⁻ x,ENNReal.ofReal ((U x/b)^p) ∂μ =
      ENNReal.ofReal ((b^p)⁻¹)*∫⁻ x,ENNReal.ofReal (U x^p) ∂μ := by
  rw [←lintegral_const_mul _ (hm.pow_const _).ennreal_ofReal]
  apply lintegral_congr
  intro x
  rw [←ENNReal.ofReal_mul (by positivity),Real.div_rpow (hU _) hb.le]
  congr 1
  rw [div_eq_inv_mul]

/-- Distributional good-lambda estimate integrated at all real p>0. The
strict left and first right tails and weak second right tail are preserved
exactly using the corresponding two versions of the layer-cake theorem.
No assumption that the distributions are atomless. -/
theorem actual_goodLambda_integrated {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U V : Ω→ℝ) (hU : ∀ x,0≤U x) (hV : ∀ x,0≤V x)
    (hUm : Measurable U) (hVm : Measurable V)
    {p δ a : ℝ} (hp : 0<p) (hδ : 0<δ) (ha : 0≤a)
    (hgood : ∀ s>0,μ {x | 2*s<U x}≤μ {x | δ*s<V x}+ENNReal.ofReal a*μ {x | s≤U x}) :
    ENNReal.ofReal (((2:ℝ)^p)⁻¹)*∫⁻ x,ENNReal.ofReal (U x^p) ∂μ ≤
      ENNReal.ofReal ((δ^p)⁻¹)*∫⁻ x,ENNReal.ofReal (V x^p) ∂μ+
        ENNReal.ofReal a*∫⁻ x,ENNReal.ofReal (U x^p) ∂μ := by
  let F := fun x=>(U x/2)^p
  let G := fun x=>(V x/δ)^p
  let J := fun x=>U x^p
  have hFm : Measurable F := (hUm.div_const _).pow_const _
  have hGm : Measurable G := (hVm.div_const _).pow_const _
  have hJm : Measurable J := hUm.pow_const _
  have hFn : 0≤ᵐ[μ] F := Eventually.of_forall (fun x=>Real.rpow_nonneg (div_nonneg (hU _) (by norm_num)) _)
  have hGn : 0≤ᵐ[μ] G := Eventually.of_forall (fun x=>Real.rpow_nonneg (div_nonneg (hV _) hδ.le) _)
  have hJn : 0≤ᵐ[μ] J := Eventually.of_forall (fun x=>Real.rpow_nonneg (hU _) _)
  have htailJ : Measurable (fun t : ℝ=>μ {x | t≤J x}) :=
    (show Antitone (fun t : ℝ=>μ {x | t≤J x}) from fun t s h=>measure_mono (fun x hx=>h.trans hx)).measurable
  have htailG : Measurable (fun t : ℝ=>μ {x | t<G x}) :=
    (show Antitone (fun t : ℝ=>μ {x | t<G x}) from fun t s h=>measure_mono (fun x hx=>h.trans_lt hx)).measurable
  rw [←lintegral_scaled_rpow μ U hU hUm p 2 (by norm_num),
    ←lintegral_scaled_rpow μ V hV hVm p δ hδ]
  change (∫⁻ x,ENNReal.ofReal (F x) ∂μ)≤
    (∫⁻ x,ENNReal.ofReal (G x) ∂μ)+ENNReal.ofReal a*(∫⁻ x,ENNReal.ofReal (J x) ∂μ)
  rw [lintegral_eq_lintegral_meas_lt μ hFn hFm.aemeasurable,
    lintegral_eq_lintegral_meas_lt μ hGn hGm.aemeasurable,
    lintegral_eq_lintegral_meas_le μ hJn hJm.aemeasurable,
    ←lintegral_const_mul _ htailJ,←lintegral_add_left htailG]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have ht0 : 0<t := ht
  let s := t^(1/p)
  have hs : 0<s := Real.rpow_pos_of_pos ht0 _
  have hF : {x | t<F x}={x | 2*s<U x} := by
    ext x
    exact rpow_scaled_tail_lt (hU x) (by norm_num) hp ht0
  have hG : {x | t<G x}={x | δ*s<V x} := by
    ext x
    exact rpow_scaled_tail_lt (hV x) hδ hp ht0
  have hJ : {x | t≤J x}={x | s≤U x} := by ext x; exact rpow_tail_le (hU x) hp ht0
  rw [hF,hG,hJ]
  exact hgood s hs

/-- Actual absorption at any coefficient smaller than 2^{-p}. Finite
U-moment is the truncation input of the original stopped good-lambda proof;
V may have infinite moment, in which case the bound is automatic. -/
theorem actual_goodLambda_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U V : Ω→ℝ) (hU : ∀ x,0≤U x) (hV : ∀ x,0≤V x)
    (hUm : Measurable U) (hVm : Measurable V)
    {p δ a : ℝ} (hp : 0<p) (hδ : 0<δ) (ha : 0≤a)
    (ha' : a<((2:ℝ)^p)⁻¹)
    (hfinite : (∫⁻ x,ENNReal.ofReal (U x^p) ∂μ)≠⊤)
    (hgood : ∀ s>0,μ {x | 2*s<U x}≤μ {x | δ*s<V x}+ENNReal.ofReal a*μ {x | s≤U x}) :
    ∫⁻ x,ENNReal.ofReal (U x^p) ∂μ ≤
      ENNReal.ofReal (((δ^p)⁻¹)/(((2:ℝ)^p)⁻¹-a))*∫⁻ x,ENNReal.ofReal (V x^p) ∂μ := by
  let X := ∫⁻ x,ENNReal.ofReal (U x^p) ∂μ
  let Y := ∫⁻ x,ENNReal.ofReal (V x^p) ∂μ
  let c := ((2:ℝ)^p)⁻¹
  let d := (δ^p)⁻¹
  have hc : 0<c := by dsimp [c]; positivity
  have hd : 0<d := by dsimp [d]; positivity
  have hca : 0<c-a := sub_pos.mpr ha'
  have hcoef : 0<d/(c-a) := div_pos hd hca
  change X≤ENNReal.ofReal (d/(c-a))*Y
  by_cases hY : Y=⊤
  · rw [hY,ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hcoef))]
    exact le_top
  · have H := actual_goodLambda_integrated μ U V hU hV hUm hVm hp hδ ha hgood
    change ENNReal.ofReal c*X≤ENNReal.ofReal d*Y+ENNReal.ofReal a*X at H
    have HR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hY,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite⟩) H
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hY)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite),
      ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc.le,ENNReal.toReal_ofReal hd.le,ENNReal.toReal_ofReal ha] at HR
    have HR' : X.toReal≤d/(c-a)*Y.toReal := by
      rw [←mul_div_right_comm]
      exact (le_div_iff₀ hca).2 (by nlinarith)
    have hX : X≠⊤ := hfinite
    rw [←ENNReal.ofReal_toReal hX,←ENNReal.ofReal_toReal hY,←ENNReal.ofReal_mul hcoef.le]
    exact ENNReal.ofReal_le_ofReal HR'

end
end R256.Actual

end
