module

public import R411.HonzikKernel
public import Mathlib.Data.Int.Log
public import R411.FourierIntegralBridge
public import R411.ActualFamilyUnion
public import R411.AllLpHilbertTrunc

/-! ## R411.HonzikSimplexBlock -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

def honzikUnitBump : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩

def honzikUnitCut (t : ℝ) : ℂ := (honzikUnitBump t:ℂ)

lemma honzikUnitCut_smooth : ContDiff ℝ (↑(⊤:ℕ∞)) honzikUnitCut :=
  Complex.ofRealCLM.contDiff.comp honzikUnitBump.contDiff

lemma honzikUnitCut_compact : HasCompactSupport honzikUnitCut :=
  honzikUnitBump.hasCompactSupport.comp_left Complex.ofReal_zero

lemma honzikUnitCut_one {t : ℝ} (ht : 1 ≤ t ∧ t ≤ 2) : honzikUnitCut t=1 := by
  unfold honzikUnitCut
  rw [honzikUnitBump.one_of_mem_closedBall]
  · norm_num
  · change dist t (3/2) ≤ 1/2
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [ht.1,ht.2]

lemma honzikUnitCut_support {t : ℝ} (ht : honzikUnitCut t≠0) : 1/2 < t ∧ t < 5/2 := by
  have H : dist t (3/2:ℝ)<1 := by
    by_contra h
    exact ht (by unfold honzikUnitCut; rw [honzikUnitBump.zero_of_le_dist (by exact le_of_not_gt h)]; simp)
  rw [Real.dist_eq,abs_lt] at H
  constructor <;> linarith [H.1,H.2]

def honzikUnitProductCut {n : ℕ} (η : DVec n) : ℂ :=
  ∏ i : Fin n,honzikUnitCut (η i)

lemma honzikUnitProductCut_smooth (n : ℕ) : ContDiff ℝ (↑(⊤:ℕ∞)) (honzikUnitProductCut (n:=n)) :=
  contDiff_prod (fun i hi=>honzikUnitCut_smooth.comp (show ContDiff ℝ (↑(⊤:ℕ∞)) (fun y : DVec n=>y i) from (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff))

lemma honzikUnitProductCut_one {n : ℕ} {η : DVec n} (hη : ∀ i,1 ≤ η i ∧ η i ≤ 2) :
    honzikUnitProductCut η=1 := by
  unfold honzikUnitProductCut
  exact Finset.prod_eq_one (fun i hi=>honzikUnitCut_one (hη i))

lemma honzikUnitProductCut_compact (n : ℕ) : HasCompactSupport (honzikUnitProductCut (n:=n)) := by
  apply HasCompactSupport.of_support_subset_isCompact (K:=closedBall (0:DVec n) (3*(n+1))) (isCompact_closedBall _ _)
  intro η hη
  have hN (i : Fin n) : honzikUnitCut (η i)≠0 := by
    intro h
    exact hη (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have H (i : Fin n) : (η i)^2 ≤ 9 := by
    obtain ⟨h1,h2⟩ := honzikUnitCut_support (hN i)
    nlinarith [mul_nonneg (show 0 ≤ η i by linarith) (show 0 ≤ 3-η i by linarith)]
  rw [mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq]
  have hS : ∑ i : Fin n,‖η i‖^2 ≤ 9*n := by
    calc
      _ = ∑ i : Fin n,(η i)^2 := by simp_rw [Real.norm_eq_abs,sq_abs]
      _ ≤ ∑ _i : Fin n,(9:ℝ) := Finset.sum_le_sum (fun i hi=>H i)
      _ = _ := by simp [mul_comm]
  apply (Real.sqrt_le_left (by positivity)).2
  nlinarith [show 0 ≤ (n:ℝ) by positivity]

/-- A single derivative seminorm controls every finite order of a fixed
smooth compact cutoff. -/
lemma honzikCut_bound {n : ℕ} {χ : DVec n→ℂ} (hχ : ContDiff ℝ (↑(⊤:ℕ∞)) χ)
    (hS : HasCompactSupport χ) (N : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ k ≤ N,∀ ξ,‖iteratedFDeriv ℝ k χ ξ‖ ≤ C := by
  let F := honzikCompactSchwartz χ hχ hS
  let C : ℝ := 1+∑ j ∈ Finset.range (N+1),SchwartzMap.seminorm ℝ 0 j F
  have h0 : 0 ≤ ∑ j ∈ Finset.range (N+1),SchwartzMap.seminorm ℝ 0 j F :=
    Finset.sum_nonneg (fun i hi=>apply_nonneg _ _)
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro k hk ξ
  have H := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ F k ξ
  have HS : SchwartzMap.seminorm ℝ 0 k F ≤ ∑ j ∈ Finset.range (N+1),SchwartzMap.seminorm ℝ 0 j F :=
    Finset.single_le_sum (fun _ _=>apply_nonneg _ _) (Finset.mem_range.mpr (by omega))
  exact H.trans (HS.trans (by dsimp [C]; linarith))

lemma honzikScalarCut_bound (N : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ k ≤ N,∀ t,‖iteratedFDeriv ℝ k honzikUnitCut t‖ ≤ C := by
  let F : 𝓢(ℝ,ℂ) := {
    toFun := honzikUnitCut
    smooth' := honzikUnitCut_smooth
    decay' := by
      intro k j
      have hCS := honzikUnitCut_compact.iteratedFDeriv (𝕜:=ℝ) j
      let G (x : ℝ) := ‖x‖^k*‖iteratedFDeriv ℝ j honzikUnitCut x‖
      have hG : Continuous G := (continuous_norm.pow k).mul
        ((honzikUnitCut_smooth.continuous_iteratedFDeriv (show (j:WithTop ℕ∞) ≤ (↑(⊤:ℕ∞)) by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).norm)
      obtain ⟨D,hD⟩ := hCS.isCompact.exists_bound_of_continuousOn hG.continuousOn
      refine ⟨max D 0,?_⟩
      intro x
      change G x ≤ max D 0
      by_cases hx : x ∈ tsupport (iteratedFDeriv ℝ j honzikUnitCut)
      · have H := hD x hx
        rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [G]; positivity)] at H
        exact H.trans (le_max_left _ _)
      · have h0 : iteratedFDeriv ℝ j honzikUnitCut x=0 :=
          not_not.mp (fun hc=>hx (subset_closure (show x ∈ Function.support (iteratedFDeriv ℝ j honzikUnitCut) from hc)))
        simp [G,h0] }
  let C : ℝ := 1+∑ j ∈ Finset.range (N+1),SchwartzMap.seminorm ℝ 0 j F
  have h0 : 0 ≤ ∑ j ∈ Finset.range (N+1),SchwartzMap.seminorm ℝ 0 j F :=
    Finset.sum_nonneg (fun i hi=>apply_nonneg _ _)
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro k hk x
  have H := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ F k x
  have HS : SchwartzMap.seminorm ℝ 0 k F ≤ ∑ j ∈ Finset.range (N+1),SchwartzMap.seminorm ℝ 0 j F :=
    Finset.single_le_sum (fun _ _=>apply_nonneg _ _) (Finset.mem_range.mpr (by omega))
  exact H.trans (HS.trans (by dsimp [C]; linarith))

def honzikScalarWindow (m : ℝ→ℂ) (t : ℝ) := honzikUnitCut t*m t

lemma honzikScalarWindow_zero {m : ℝ→ℂ} {t : ℝ} (ht : t ≤ 1/2) :
    honzikScalarWindow m t=0 := by
  unfold honzikScalarWindow
  have h0 : honzikUnitCut t=0 := by
    by_contra h
    exact (not_lt_of_ge ht) (honzikUnitCut_support h).1
  rw [h0,zero_mul]

lemma honzikScalarWindow_smooth {n : ℕ} {m : ℝ→ℂ} {A : ℝ}
    (hm : ActualMikhlinCondition n A m) : ContDiff ℝ n (honzikScalarWindow m) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases h : 0 < t
  · exact (honzikUnitCut_smooth.of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).contDiffAt.mul
      (hm.2.1.contDiffAt (Ioi_mem_nhds h))
  · apply (contDiffAt_const (c:=0)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (show t < 1/2 by linarith)] with x hx
    exact honzikScalarWindow_zero hx.le

/-- Scalar window with every derivative uniformly bounded by A, on the
entire real line. This uses Mikhlin only at positive s≥1/2. -/
lemma honzikScalarWindow_bounds (n : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ A m, ActualMikhlinCondition n A m →
      ∀ k ≤ n,∀ x,‖iteratedFDeriv ℝ k (honzikScalarWindow m) x‖ ≤ C*A := by
  obtain ⟨D,hD,hDB⟩ := honzikScalarCut_bound n
  let C := D*3^(n:ℕ)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro A m hm k hk x
  have hA := hm.2.2.2 0 (Nat.zero_le _) 1 (by norm_num)
  have hA0 : 0 ≤ A := by simpa using! (norm_nonneg (iteratedDeriv 0 m 1)).trans (by simpa using! hA)
  by_cases hx : 1/2 ≤ x
  · have h1 : 0 < x := by linarith
    have hh : ContDiffOn ℝ n honzikUnitCut (Ioi 0) :=
      (honzikUnitCut_smooth.of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).contDiffOn
    have H := norm_iteratedFDerivWithin_mul_le hh hm.2.1 isOpen_Ioi.uniqueDiffOn h1
      (show (k:WithTop ℕ∞) ≤ n by exact_mod_cast hk)
    have hmem : x ∈ Ioi (0:ℝ) := h1
    simp_rw [iteratedFDerivWithin_of_isOpen _ isOpen_Ioi hmem] at H
    unfold honzikScalarWindow
    refine H.trans ?_
    have hM (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j m x‖ ≤ 2^j*A := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have H := hm.2.2.2 j hj x h1.ne'
      rw [abs_of_pos h1] at H
      have hP := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hx j
      have hQ := mul_le_mul_of_nonneg_right hP (norm_nonneg (iteratedDeriv j m x))
      have ht := hQ.trans H
      rw [div_pow,one_pow] at ht
      rw [mul_comm (2^j:ℝ) A]
      apply (div_le_iff₀ (show 0 < (2:ℝ)^j by positivity)).1
      simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using! ht
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1),(k.choose i:ℝ)*D*(2^(k-i)*A) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hDB i (hi'.trans hk) x) (by positivity))
          (hM _ (by omega)) (norm_nonneg _) (by positivity)
      _ = D*A*∑ i ∈ Finset.range (k+1),(k.choose i:ℝ)*(1:ℝ)^i*2^(k-i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp
        ring
      _ = D*A*3^k := by
        rw [show (3:ℝ)=1+2 by norm_num,add_pow (1:ℝ) 2 k]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ ≤ C*A := by
        dsimp [C]
        have hK := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk
        calc
          _ ≤ D*A*3^n := mul_le_mul_of_nonneg_left hK (by positivity)
          _ = _ := by ring
  · have hE : honzikScalarWindow m =ᶠ[nhds x] (0:ℝ→ℂ) := by
      filter_upwards [Iio_mem_nhds (lt_of_not_ge hx)] with y hy
      exact honzikScalarWindow_zero hy.le
    have hO : x ∈ Iio (1/2:ℝ) := lt_of_not_ge hx
    have hEq : EqOn (honzikScalarWindow m) (0:ℝ→ℂ) (Iio (1/2:ℝ)) :=
      fun y hy=>honzikScalarWindow_zero (le_of_lt hy)
    have HH := iteratedFDerivWithin_congr (𝕜:=ℝ) hEq hO k
    rw [iteratedFDerivWithin_of_isOpen k isOpen_Iio hO,
      iteratedFDerivWithin_of_isOpen k isOpen_Iio hO] at HH
    rw [HH]
    by_cases hk0 : k=0
    · subst k; simp; positivity
    · change ‖iteratedFDeriv ℝ k (fun _ : ℝ=>(0:ℂ)) x‖ ≤ C*A
      rw [iteratedFDeriv_const_of_ne hk0]; simp; positivity

def honzikSimplexForm {n : ℕ} (a : Fin n→ℝ) : DVec n→L[ℝ]ℝ :=
  ∑ i : Fin n,a i•EuclideanSpace.proj i

lemma honzikSimplexForm_apply {n : ℕ} (a : Fin n→ℝ) (η : DVec n) :
    honzikSimplexForm a η=∑ i,a i*η i := by
  simp [honzikSimplexForm,sum_apply,smul_apply,smul_eq_mul]

lemma honzikCoordinate_norm_le {n : ℕ} (η : DVec n) (i : Fin n) : |η i| ≤ ‖η‖ := by
  have H := norm_inner_le_norm (𝕜:=ℝ) (EuclideanSpace.single i (1:ℝ)) η
  simpa [EuclideanSpace.inner_single_left,PiLp.norm_single,Real.norm_eq_abs] using! H

lemma honzikSimplexForm_norm_le {n : ℕ} (a : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) : ‖honzikSimplexForm a‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro η
  rw [one_mul,honzikSimplexForm_apply,Real.norm_eq_abs]
  calc
    _ ≤ ∑ i,|a i*η i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,a i*‖η‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (ha i)]
      exact mul_le_mul_of_nonneg_left (honzikCoordinate_norm_le η i) (ha i)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

lemma honzikSimplexForm_inUnit {n : ℕ} (a : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) {η : DVec n} (hη : ∀ i,1 ≤ η i ∧ η i ≤ 2) :
    1 ≤ honzikSimplexForm a η ∧ honzikSimplexForm a η ≤ 2 := by
  rw [honzikSimplexForm_apply]
  constructor
  · calc
      1 = ∑ i,a i*1 := by simpa using! hs.symm
      _ ≤ _ := Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (hη i).1 (ha i))
  · calc
      _ ≤ ∑ i,a i*2 := Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (hη i).2 (ha i))
      _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

/-- The localized normalized simplex symbol. Unlike the whole Marcinkiewicz
class the positive coefficient form has uniformly bounded FULL derivatives,
including repeated coordinate derivatives. -/
def honzikSimplexWindow {n : ℕ} (a : Fin n→ℝ) (m : ℝ→ℂ) (η : DVec n) : ℂ :=
  honzikUnitProductCut η*honzikScalarWindow m (honzikSimplexForm a η)

lemma honzikSimplexWindow_smooth {n : ℕ} (a : Fin n→ℝ) {m : ℝ→ℂ} {A : ℝ}
    (hm : ActualMikhlinCondition n A m) : ContDiff ℝ n (honzikSimplexWindow a m) :=
  ((honzikUnitProductCut_smooth n).of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).mul
    ((honzikScalarWindow_smooth hm).comp (honzikSimplexForm a).contDiff)

lemma honzikSimplexWindow_compact {n : ℕ} (a : Fin n→ℝ) (m : ℝ→ℂ) :
    HasCompactSupport (honzikSimplexWindow a m) :=
  (honzikUnitProductCut_compact n).mul_right

lemma honzikSimplexWindow_agrees {n : ℕ} (a : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) {m : ℝ→ℂ} {η : DVec n} (hη : ∀ i,1 ≤ η i ∧ η i ≤ 2) :
    honzikSimplexWindow a m η = m (honzikSimplexForm a η) := by
  unfold honzikSimplexWindow honzikScalarWindow
  rw [honzikUnitProductCut_one hη,honzikUnitCut_one (honzikSimplexForm_inUnit a ha hs hη),
    one_mul,one_mul]

lemma honzikSimplexWindow_deriv_bound (n : ℕ) :
    ∃ D : ℝ,0 < D ∧ ∀ (A : ℝ) (m : ℝ→ℂ) (hm : ActualMikhlinCondition n A m)
      (a : Fin n→ℝ) (ha : ∀ i,0 ≤ a i) (hs : ∑ i,a i=1)
      (k : ℕ),k ≤ n→∀ η,‖iteratedFDeriv ℝ k (honzikSimplexWindow a m) η‖ ≤ D*A := by
  obtain ⟨C,hC,hCB⟩ := honzikScalarWindow_bounds n
  obtain ⟨E,hE,hEB⟩ := honzikCut_bound (honzikUnitProductCut_smooth n) (honzikUnitProductCut_compact n) n
  let D := C*E*(2:ℝ)^n
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro A m hm a ha hs k hk η
  have hA : 0 ≤ A := by
    have H := hm.2.2.2 0 (Nat.zero_le _) 1 (by norm_num)
    have h : 0 ≤ |(1:ℝ)| ^ 0*‖iteratedDeriv 0 m 1‖ := by positivity
    exact h.trans H
  let L := honzikSimplexForm a
  have hL : ‖L‖ ≤ 1 := honzikSimplexForm_norm_le a ha hs
  have hcomp (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (honzikScalarWindow m ∘ L) η‖ ≤ C*A := by
    rw [L.iteratedFDeriv_comp_right (honzikScalarWindow_smooth hm) η (by exact_mod_cast hj)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    calc
      _ ≤ C*A*1 := mul_le_mul (hCB A m hm j hj _) (pow_le_one₀ (norm_nonneg _) hL) (by positivity) (by positivity)
      _ = _ := by ring
  have H := norm_iteratedFDeriv_mul_le
    ((honzikUnitProductCut_smooth n).of_le (show (n:WithTop ℕ∞) ≤ (↑(⊤:ℕ∞)) by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤)))
    ((honzikScalarWindow_smooth hm).comp L.contDiff) η
    (show (k:WithTop ℕ∞) ≤ n by exact_mod_cast hk)
  unfold honzikSimplexWindow
  refine H.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1),(k.choose i:ℝ)*E*(C*A) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hEB i (hi'.trans hk) η) (by positivity))
        (hcomp _ (by omega)) (norm_nonneg _) (by positivity)
    _ = E*(C*A)*∑ i ∈ Finset.range (k+1),(k.choose i:ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = E*(C*A)*2^k := by
      rw [show (2:ℝ)=1+1 by norm_num,add_pow (1:ℝ) 1 k]
      simp [mul_comm]
    _ ≤ D*A := by
      dsimp [D]
      have H := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
      nlinarith [mul_le_mul_of_nonneg_left H (show 0 ≤ E*(C*A) by positivity)]

lemma honzikMixedBasis_norm {n : ℕ} (S : Finset (Fin n)) (i : Fin S.card) :
    ‖honzikMixedBasis S i‖=1 := by
  unfold honzikMixedBasis
  rw [PiLp.norm_single,norm_one]

lemma honzikSimplexWindow_component_bound {n : ℕ} {D A : ℝ}
    {a : Fin n→ℝ} {m : ℝ→ℂ}
    (hDeriv : ∀ k ≤ n,∀ η,‖iteratedFDeriv ℝ k (honzikSimplexWindow a m) η‖ ≤ D*A)
    (S : Finset (Fin n)) (η : DVec n) :
    ‖(iteratedFDeriv ℝ S.card (honzikSimplexWindow a m) η) (honzikMixedBasis S)‖ ≤ D*A := by
  have H := (iteratedFDeriv ℝ S.card (honzikSimplexWindow a m) η).le_opNorm (honzikMixedBasis S)
  simp only [honzikMixedBasis_norm,Finset.prod_const_one,mul_one] at H
  exact H.trans (hDeriv S.card (by simpa using! S.card_le_univ) η)

lemma honzikSimplexWindow_component_integral {n : ℕ} {D A : ℝ} {a : Fin n→ℝ} {m : ℝ→ℂ}
    (hm : ActualMikhlinCondition n A m)
    (hDeriv : ∀ k ≤ n,∀ η,‖iteratedFDeriv ℝ k (honzikSimplexWindow a m) η‖ ≤ D*A)
    (S : Finset (Fin n)) :
    (∫ η,‖(iteratedFDeriv ℝ S.card (honzikSimplexWindow a m) η) (honzikMixedBasis S)‖^2) ≤
       (D*A)^2*(volume (tsupport (honzikUnitProductCut (n:=n)))).toReal := by
  let b := honzikSimplexWindow a m
  let K := tsupport (honzikUnitProductCut (n:=n))
  have hK := (honzikUnitProductCut_compact n).isCompact
  have hKs : MeasurableSet K := hK.measurableSet
  have hKfinite : volume K<⊤ := hK.measure_lt_top
  have hS : tsupport (iteratedFDeriv ℝ S.card b) ⊆ K :=
    (tsupport_iteratedFDeriv_subset S.card).trans tsupport_mul_subset_left
  have hC := honzikDerivativeComponent_continuous (honzikSimplexWindow_smooth a hm)
      (show S.card ≤ n by simpa using! S.card_le_univ) (honzikMixedBasis S)
  have hComp := honzikDerivativeComponent_support (honzikSimplexWindow_compact a m) (honzikMixedBasis S)
  have hInt : Integrable (fun η=>‖(iteratedFDeriv ℝ S.card b η) (honzikMixedBasis S)‖^2) :=
    (hC.memLp_of_hasCompactSupport (p:=2) hComp).integrable_norm_pow (by norm_num)
  have hInd : Integrable (K.indicator (fun _=>(D*A)^2)) := (integrableOn_const hKfinite.ne).integrable_indicator hKs
  calc
    _ ≤ ∫ η,K.indicator (fun _=>(D*A)^2) η := by
      apply integral_mono hInt hInd
      intro η
      by_cases hη : η ∈ K
      · rw [indicator_of_mem hη]
        exact pow_le_pow_left₀ (norm_nonneg _) (honzikSimplexWindow_component_bound hDeriv S η) _
      · rw [indicator_of_notMem hη]
        have h0 : iteratedFDeriv ℝ S.card b η=0 := not_not.mp
          (fun hc=>hη (hS (subset_closure (show η ∈ Function.support (iteratedFDeriv ℝ S.card b) from hc))))
        simp [b,h0]
    _ = _ := by rw [integral_indicator hKs,integral_const]; simp [K,measureReal_def,smul_eq_mul,mul_comm]

/-- Uniform normalized block kernel energy O_n(A²), for every simplex
coefficient vector, with no dependence on the number of family labels. -/
theorem honzikSimplexWindow_kernel_bound (n : ℕ) :
    ∃ B : ℝ,0 < B ∧ ∀ A m,ActualMikhlinCondition n A m →
      ∀ (a : Fin n→ℝ), (∀ i,0 ≤ a i) → (∑ i,a i=1) →
        (∫ y,honzikKernelWeight y*‖𝓕⁻ (honzikSimplexWindow a m) y‖^2) ≤ B*A^2 := by
  obtain ⟨D,hD,hDB⟩ := honzikSimplexWindow_deriv_bound n
  let V := (volume (tsupport (honzikUnitProductCut (n:=n)))).toReal
  let C := ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,((2*Real.pi)^(2*S.card))⁻¹
  let B := 1+C*D^2*V
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro A m hm a ha hs
  rw [(honzikKernelWeight_energy (honzikSimplexWindow_smooth a hm) (honzikSimplexWindow_compact a m)).2]
  calc
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
       ((2*Real.pi)^(2*S.card))⁻¹ * ((D*A)^2*V) :=
      Finset.sum_le_sum (fun S hS=>mul_le_mul_of_nonneg_left
        (honzikSimplexWindow_component_integral hm (hDB A m hm a ha hs) S) (by positivity))
    _ = C*((D*A)^2*V) := by unfold C; rw [Finset.sum_mul]
    _ ≤ B*A^2 := by dsimp [B]; nlinarith [sq_nonneg A]

def honzikUnitBox (n : ℕ) : Set (DVec n) := {ξ | ∀ i,1 ≤ ξ i ∧ ξ i < 2}

lemma honzikUnitBox_measurable (n : ℕ) : MeasurableSet (honzikUnitBox n) := by
  rw [show honzikUnitBox n=⋂ i : Fin n,{ξ : DVec n|1 ≤ ξ i ∧ ξ i < 2} by ext ξ; simp [honzikUnitBox]]
  exact MeasurableSet.iInter (fun i=> (measurableSet_le measurable_const (EuclideanSpace.proj i).continuous.measurable).inter
    (measurableSet_lt (EuclideanSpace.proj i).continuous.measurable measurable_const))

lemma honzikUnitBox_finite (n : ℕ) : volume (honzikUnitBox n) < ⊤ := by
  have H : honzikUnitBox n ⊆ closedBall (0:DVec n) (3*(n+1)) := by
    intro ξ hξ
    have hT (i : Fin n) : (ξ i)^2 ≤ 9 := by
      obtain ⟨h1,h2⟩ := hξ i
      nlinarith [mul_nonneg (show 0 ≤ ξ i by linarith) (show 0 ≤ 3-ξ i by linarith)]
    rw [mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq]
    have hS : ∑ i : Fin n,‖ξ i‖^2 ≤ 9*n := by
      calc
        _ = ∑ i : Fin n,(ξ i)^2 := by simp_rw [Real.norm_eq_abs,sq_abs]
        _ ≤ ∑ _i : Fin n,(9:ℝ) := Finset.sum_le_sum (fun i hi=>hT i)
        _ = _ := by simp [mul_comm]
    exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith [show 0 ≤ (n:ℝ) by positivity])
  exact (measure_mono H).trans_lt ((isCompact_closedBall _ _).measure_lt_top)

def honzikUnitBlockSymbol {n : ℕ} (a : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (A : ℝ) (m : ℝ→ℂ) (hm : ActualMikhlinCondition n A m) : ActualSymbol n where
  m := (honzikUnitBox n).indicator (fun ξ=>m (honzikSimplexForm a ξ))
  C := A
  measurable := (hm.1.comp (honzikSimplexForm a).continuous.measurable).indicator (honzikUnitBox_measurable n)
  bound ξ := by
    have h0 : 0 ≤ A := by
      have H := hm.2.2.2 0 (Nat.zero_le _) 1 (by norm_num)
      exact (norm_nonneg (m 1)).trans (by simpa using! H)
    by_cases hξ : ξ ∈ honzikUnitBox n
    · rw [indicator_of_mem hξ]
      have hT := honzikSimplexForm_inUnit a ha hs (fun i=>⟨(hξ i).1,(hξ i).2.le⟩)
      have H := hm.2.2.2 0 (Nat.zero_le _) (honzikSimplexForm a ξ) (by linarith [hT.1])
      simpa using! H
    · rw [indicator_of_notMem hξ,norm_zero]
      exact h0

lemma honzikMaxSq_iSup {I : Type*} [Fintype I] (hs : (Finset.univ : Finset I).Nonempty) (f : I→ℂ) :
    ENNReal.ofReal (honzikComplexMaxSq Finset.univ hs f) = (⨆ i,‖f i‖ₑ)^2 := by
  obtain ⟨i,hi,hMax⟩ := Finset.exists_mem_eq_sup' hs (fun i=>‖f i‖^2)
  change ENNReal.ofReal (Finset.univ.sup' hs (fun i=>‖f i‖^2))=_
  rw [hMax,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  have H : (⨆ j,‖f j‖ₑ)=‖f i‖ₑ := by
    apply le_antisymm _ (le_iSup (fun j=>‖f j‖ₑ) i)
    apply iSup_le
    intro j
    have hJ := Finset.le_sup' (fun j=>‖f j‖^2) (Finset.mem_univ j)
    rw [hMax] at hJ
    have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hJ
    exact (by simpa only [ofReal_norm] using! ENNReal.ofReal_le_ofReal h)
  rw [H]

/-- Actual normalized dyadic box spectral projection family. The proof uses
the compact C^n receiver and real indicator-restricted L¹∩L² input, rather
than assuming the frequency cutoff or a finite-dimensional proxy. -/
theorem honzikUnitBlock_family (n : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ {Q : Type} [Fintype Q] (a : Q→Fin n→ℝ)
      (ha : ∀ q i,0 ≤ a q i) (hs : ∀ q,∑ i,a q i=1) (A : ℝ) (m : Q→ℝ→ℂ)
      (hm : ∀ q,ActualMikhlinCondition n A (m q)) (u : ActualL2 n),
        (∫⁻ x : DVec n,(⨆ q : Q,‖actualFourierMultiplier (honzikUnitBlockSymbol (a q) (ha q) (hs q) A (m q) (hm q)) u x‖ₑ)^2) ≤
          ENNReal.ofReal (C*A^2)*ENNReal.ofReal ‖u‖^2 := by
  obtain ⟨B,hB,hBound⟩ := honzikSimplexWindow_kernel_bound n
  let C := B*Real.pi^n
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro Q inst a ha hs A m hm u
  by_cases hQ : Nonempty Q
  · let s : Finset Q := Finset.univ
    have hNE : s.Nonempty := Finset.univ_nonempty_iff.2 hQ
    let w := (honzikUnitBox n).indicator (fun ξ=>actualFourierL2 n u ξ)
    have hw2 : MemLp w 2 volume := (Lp.memLp (actualFourierL2 n u)).indicator (honzikUnitBox_measurable n).nullMeasurableSet
    have hw1 : Integrable w := by
      unfold w
      rw [integrable_indicator_iff (honzikUnitBox_measurable n)]
      change Integrable _ (volume.restrict (honzikUnitBox n))
      letI : IsFiniteMeasure (volume.restrict (honzikUnitBox n)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact honzikUnitBox_finite n⟩
      exact ((Lp.memLp (actualFourierL2 n u)).restrict _).integrable (by norm_num)
    let b (q : Q) := honzikSimplexWindow (a q) (m q)
    let T (q : Q) := honzikUnitBlockSymbol (a q) (ha q) (hs q) A (m q) (hm q)
    have hA : 0 ≤ A := (T hQ.some).C_nonneg
    have hE (q : Q) : (𝓕⁻ (fun ξ=>b q ξ*w ξ)) =ᵐ[volume] actualFourierMultiplier (T q) u := by
      have he (ξ : DVec n) : b q ξ*w ξ=(T q).m ξ*actualFourierL2 n u ξ := by
        by_cases hξ : ξ ∈ honzikUnitBox n
        · rw [show b q ξ=m q (honzikSimplexForm (a q) ξ) from honzikSimplexWindow_agrees
              (a q) (ha q) (hs q) (fun i=>⟨(hξ i).1,(hξ i).2.le⟩)]
          simp [w,T,honzikUnitBlockSymbol,hξ]
        · simp [w,T,honzikUnitBlockSymbol,hξ]
      have hI : Integrable (fun ξ=>b q ξ*w ξ) := by
        obtain ⟨D,hD,hDB⟩ := honzikSimplexWindow_deriv_bound n
        exact hw1.bdd_mul (c:=D*A)
          ((honzikSimplexWindow_smooth (a q) (hm q)).continuous.aestronglyMeasurable)
          (ae_of_all _ (fun ξ=>by simpa only [norm_iteratedFDeriv_zero] using! hDB A (m q) (hm q) (a q) (ha q) (hs q) 0 (Nat.zero_le _) ξ))
      have hL2 : MemLp (fun ξ=>b q ξ*w ξ) 2 volume := by simp_rw [he]; exact actualSymbol_mul_memLp (T q) (actualFourierL2 n u)
      have H := honzikInverse_ae hI hL2
      have hEq : hL2.toLp (fun ξ=>b q ξ*w ξ)=actualSymbolMul (T q) (actualFourierL2 n u) := by
        apply Lp.ext
        filter_upwards [hL2.coeFn_toLp,actualSymbolMul_ae (T q) (actualFourierL2 n u)] with ξ h1 h2
        rw [h1,h2,he]
      rw [hEq] at H
      exact H
    have H := honzikKernelFamily_bound s hNE b (fun q hq=>honzikSimplexWindow_smooth (a q) (hm q))
      (fun q hq=>honzikSimplexWindow_compact _ _) (B*A^2) (by positivity)
      (fun q hq=>hBound A (m q) (hm q) (a q) (ha q) (hs q)) hw1 hw2
    have hLeft : honzikFamilyEnergy s hNE (fun q=>𝓕⁻ (fun ξ=>b q ξ*w ξ)) =
        ∫⁻ x : DVec n,(⨆ q : Q,‖actualFourierMultiplier (T q) u x‖ₑ)^2 := by
      unfold honzikFamilyEnergy
      apply lintegral_congr_ae
      filter_upwards [ae_all_iff.mpr hE] with x hx
      simp_rw [hx]
      exact honzikMaxSq_iSup hNE _
    rw [hLeft] at H
    have hEnergy : (∫ ξ,‖w ξ‖^2) ≤ ‖u‖^2 := by
      have H := (actualL2_norm_sq_integral (actualFourierL2 n u))
      rw [(actualFourierL2 n).norm_map] at H
      rw [H]
      apply integral_mono (hw2.integrable_norm_pow (by norm_num : (2:ℕ)≠0))
        ((Lp.memLp (actualFourierL2 n u)).integrable_norm_pow (by norm_num : (2:ℕ)≠0))
      intro ξ
      by_cases hξ : ξ ∈ honzikUnitBox n <;> simp [w,hξ,sq_nonneg]
    rw [show B*A^2*Real.pi^n=C*A^2 by dsimp [C]; ring] at H
    refine H.trans ?_
    rw [← ENNReal.ofReal_pow (norm_nonneg u)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hEnergy) _
  · letI : IsEmpty Q := not_nonempty_iff.mp hQ
    simp

def honzikDiagonal {n : ℕ} (r : Fin n→ℝ) (hr : ∀ i,r i≠0) : ActualLinearChange n :=
  (EuclideanSpace.equiv (Fin n) ℝ).trans
    (((LinearEquiv.piCongrRight (fun i=>LinearEquiv.smulOfNeZero ℝ ℝ (r i) (hr i)) : (Fin n→ℝ)≃ₗ[ℝ](Fin n→ℝ)).toContinuousLinearEquiv).trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm)

lemma honzikDiagonal_apply {n : ℕ} (r : Fin n→ℝ) (hr : ∀ i,r i≠0)
    (ξ : DVec n) (i : Fin n) : honzikDiagonal r hr ξ i=r i*ξ i := rfl

def honzikScaledBox {n : ℕ} (r : Fin n→ℝ) (σ : ℝ) : Set (DVec n) :=
  {ξ | ∀ i,1 ≤ ξ i/(σ*r i) ∧ ξ i/(σ*r i) < 2}

lemma honzikScaledBox_preimage {n : ℕ} (r : Fin n→ℝ) (hr : ∀ i,0 < r i) {σ : ℝ} (hσ : σ≠0) :
    honzikScaledBox r σ =
      (honzikDiagonal (fun i=>(σ*r i)⁻¹) (fun i=>inv_ne_zero (mul_ne_zero hσ (hr i).ne'))) ⁻¹' honzikUnitBox n := by
  ext ξ
  simp only [honzikScaledBox,honzikUnitBox,mem_setOf_eq,mem_preimage,honzikDiagonal_apply,div_eq_mul_inv,mul_comm]

lemma honzikScaleMass_pos {n : ℕ} (a r : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (hr : ∀ i,0 < r i) : 0 < ∑ i,a i*r i := by
  have hN (i : Fin n) : 0 ≤ a i*r i := mul_nonneg (ha i) (hr i).le
  by_contra h
  have h0 : ∑ i,a i*r i=0 := le_antisymm (le_of_not_gt h) (Finset.sum_nonneg (fun i hi=>hN i))
  have H (i : Fin n) : a i=0 := by
    have h := Finset.single_le_sum (fun j hj=>hN j) (Finset.mem_univ i)
    rw [h0] at h
    exact (mul_eq_zero.mp (le_antisymm h (hN i))).resolve_right (hr i).ne'
  simp_rw [H] at hs
  simp at hs

def honzikScaledWeights {n : ℕ} (a r : Fin n→ℝ) (i : Fin n) : ℝ :=
  a i*r i/(∑ j,a j*r j)

lemma honzikScaledWeights_nonneg {n : ℕ} (a r : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (hr : ∀ i,0 < r i) (i : Fin n) : 0 ≤ honzikScaledWeights a r i :=
  div_nonneg (mul_nonneg (ha i) (hr i).le) (honzikScaleMass_pos a r ha hs hr).le

lemma honzikScaledWeights_sum {n : ℕ} (a r : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (hr : ∀ i,0 < r i) : ∑ i,honzikScaledWeights a r i=1 := by
  unfold honzikScaledWeights
  rw [← Finset.sum_div,div_self (honzikScaleMass_pos a r ha hs hr).ne']

lemma honzikScaledForm_equal {n : ℕ} (a r : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (hr : ∀ i,0 < r i) {σ : ℝ} (hσ : σ≠0) (ξ : DVec n) :
    (σ*(∑ j,a j*r j))*honzikSimplexForm (honzikScaledWeights a r)
      (honzikDiagonal (fun i=>(σ*r i)⁻¹) (fun i=>inv_ne_zero (mul_ne_zero hσ (hr i).ne')) ξ)=honzikSimplexForm a ξ := by
  simp_rw [honzikSimplexForm_apply,honzikScaledWeights,honzikDiagonal_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [hσ,(hr i).ne',(honzikScaleMass_pos a r ha hs hr).ne']
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

def honzikScaledBlockSymbol {n : ℕ} (a r : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (hr : ∀ i,0 < r i) (σ : ℝ) (hσ : σ≠0)
    (A : ℝ) (m : ℝ→ℂ) (hm : ActualMikhlinCondition n A m) : ActualSymbol n :=
  actualPulledSymbol
    (honzikDiagonal (fun i=>(σ*r i)⁻¹) (fun i=>inv_ne_zero (mul_ne_zero hσ (hr i).ne')))
    (honzikUnitBlockSymbol (honzikScaledWeights a r) (honzikScaledWeights_nonneg a r ha hs hr)
      (honzikScaledWeights_sum a r ha hs hr) A (fun t=>m ((σ*(∑ j,a j*r j))*t))
      (actualMikhlin_rescale hm (mul_ne_zero hσ (honzikScaleMass_pos a r ha hs hr).ne')))

lemma honzikScaledBlockSymbol_apply {n : ℕ} (a r : Fin n→ℝ) (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (hr : ∀ i,0 < r i) (σ : ℝ) (hσ : σ≠0)
    (A : ℝ) (m : ℝ→ℂ) (hm : ActualMikhlinCondition n A m) (ξ : DVec n) :
    (honzikScaledBlockSymbol a r ha hs hr σ hσ A m hm).m ξ =
      (honzikScaledBox r σ).indicator (fun ξ=>m (honzikSimplexForm a ξ)) ξ := by
  unfold honzikScaledBlockSymbol actualPulledSymbol honzikUnitBlockSymbol
  simp only
  rw [honzikScaledBox_preimage r hr hσ]
  by_cases H : honzikDiagonal (fun i=>(σ*r i)⁻¹) (fun i=>inv_ne_zero (mul_ne_zero hσ (hr i).ne')) ξ ∈ honzikUnitBox n
  · rw [indicator_of_mem H,indicator_of_mem (show ξ ∈ _ from H),honzikScaledForm_equal (a:=a) (r:=r) ha hs hr hσ ξ]
  · rw [indicator_of_notMem H,indicator_of_notMem (show ξ ∉ _ from H)]

/-- Uniform scaled-box L² family bound, actual anisotropic determinant and
negative scalar symbols handled by the established multiplier conjugacy. -/
theorem honzikScaledBlock_family (n : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ {Q : Type} [Fintype Q] (a : Q→Fin n→ℝ)
      (ha : ∀ q i,0 ≤ a q i) (hs : ∀ q,∑ i,a q i=1)
      (r : Fin n→ℝ) (hr : ∀ i,0 < r i) (σ : ℝ) (hσ : σ≠0)
      (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ q,ActualMikhlinCondition n A (m q)) (u : ActualL2 n),
        (∫⁻ x : DVec n,(⨆ q : Q,‖actualFourierMultiplier (honzikScaledBlockSymbol (a q) r (ha q) (hs q) hr σ hσ A (m q) (hm q)) u x‖ₑ)^2) ≤
          ENNReal.ofReal (C*A^2)*ENNReal.ofReal ‖u‖^2 := by
  obtain ⟨C,hC,hUnit⟩ := honzikUnitBlock_family n
  refine ⟨C,hC,?_⟩
  intro Q inst a ha hs r hr σ hσ A m hm u
  let D := honzikDiagonal (fun i=>(σ*r i)⁻¹) (fun i=>inv_ne_zero (mul_ne_zero hσ (hr i).ne'))
  let s (q : Q) := honzikUnitBlockSymbol (honzikScaledWeights (a q) r)
    (honzikScaledWeights_nonneg (a q) r (ha q) (hs q) hr) (honzikScaledWeights_sum (a q) r (ha q) (hs q) hr)
    A (fun t=>m q ((σ*(∑ j,a q j*r j))*t))
    (actualMikhlin_rescale (hm q) (mul_ne_zero hσ (honzikScaleMass_pos (a q) r (ha q) (hs q) hr).ne'))
  have hP (u : ActualL2 n) : (∫⁻ x,(⨆ q : Q,‖actualFourierMultiplier (s q) u x‖ₑ)^2) ≤ 
      ENNReal.ofReal (C*A^2)*(∫⁻ x,‖u x‖ₑ^2) := by
    rw [← actualL2_norm_sq_energy,ENNReal.ofReal_pow (norm_nonneg u)]
    exact hUnit (fun q=>honzikScaledWeights (a q) r)
      (fun q=>honzikScaledWeights_nonneg (a q) r (ha q) (hs q) hr)
      (fun q=>honzikScaledWeights_sum (a q) r (ha q) (hs q) hr)
      A _ (fun q=>actualMikhlin_rescale (hm q) (mul_ne_zero hσ (honzikScaleMass_pos (a q) r (ha q) (hs q) hr).ne')) u
  have H := actual_symbol_family_coordinate_bound D s _ hP u
  rw [← actualL2_norm_sq_energy,ENNReal.ofReal_pow (norm_nonneg u)] at H
  exact H

end
end R411


end

/-! ## R411.HonzikDecay -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

def honzikDecay (d : ℤ) : ℝ := (1/2:ℝ)^d.natAbs

lemma honzikDecay_pos (d : ℤ) : 0 < honzikDecay d := by unfold honzikDecay; positivity

lemma honzikDecay_nonneg (d : ℤ) : 0 ≤ honzikDecay d := (honzikDecay_pos d).le

lemma honzikDecay_neg (d : ℤ) : honzikDecay (-d)=honzikDecay d := by simp [honzikDecay]

lemma honzikDecay_nat (k : ℕ) : honzikDecay (k:ℤ)=(1/2:ℝ)^k := by simp [honzikDecay]

lemma honzikDecay_pos_zpow {d : ℤ} (hd : 0 ≤ d) :
    honzikDecay d=(2:ℝ)^(-d) := by
  rw [← Int.natAbs_of_nonneg hd,honzikDecay_nat,zpow_neg,zpow_natCast,div_pow,one_pow,one_div]

lemma honzikDecay_neg_zpow {d : ℤ} (hd : d ≤ 0) :
    honzikDecay d=(2:ℝ)^d := by
  rw [← honzikDecay_neg d,honzikDecay_pos_zpow (by omega),neg_neg]

/-- Every finite subset of the actual shifted integer dyadic lattice
has a universal row sum ≤4. No ad hoc finite-grid truncation assumption. -/
lemma honzikDecay_sum (s : Finset ℤ) : ∑ d ∈ s,honzikDecay d ≤ 4 := by
  let M := 1+∑ d ∈ s,d.natAbs
  let P := (Finset.range M).image (fun k : ℕ=>(k:ℤ))
  let N := (Finset.range M).image (fun k : ℕ=>-(k:ℤ))
  have hsub : s ⊆ P∪N := by
    intro d hd
    have hM : d.natAbs < M := by
      have H := Finset.single_le_sum (f:=Int.natAbs) (fun _ _=>Nat.zero_le _) hd
      omega
    have hmem := Finset.mem_range.mpr hM
    rcases Int.natAbs_eq d with h|h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hmem,h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hmem,h.symm⟩)
  have hP : ∑ d ∈ P,honzikDecay d ≤ 2 := by
    unfold P
    rw [Finset.sum_image (fun x hx y hy h=>by exact_mod_cast h)]
    simp_rw [honzikDecay_nat]
    exact sum_geometric_two_le M
  have hN : ∑ d ∈ N,honzikDecay d ≤ 2 := by
    unfold N
    rw [Finset.sum_image (fun x hx y hy h=>by exact_mod_cast neg_inj.mp h)]
    simp_rw [honzikDecay_neg,honzikDecay_nat]
    exact sum_geometric_two_le M
  have hU : (∑ d ∈ P∪N,honzikDecay d)+(∑ d ∈ P∩N,honzikDecay d)=(∑ d ∈ P,honzikDecay d)+(∑ d ∈ N,honzikDecay d) := Finset.sum_union_inter
  have hI : 0 ≤ ∑ d ∈ P∩N,honzikDecay d := Finset.sum_nonneg (fun _ _=>honzikDecay_nonneg _)
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=honzikDecay) hsub (fun _ _ _=>honzikDecay_nonneg _)
  linarith

lemma honzikDecay_sum_inj {J : Type*} (s : Finset J) (f : J→ℤ) (hf : Function.Injective f) :
    ∑ j ∈ s,honzikDecay (f j) ≤ 4 := by
  rw [← Finset.sum_image (fun x hx y hy h=>hf h)]
  exact honzikDecay_sum _

lemma honzikDecay_tsum (u : ℤ) :
    (∑' k : ℕ,ENNReal.ofReal (honzikDecay (u-(k:ℤ))) ) ≤ 4 := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _=>honzikDecay_nonneg _)]
  have H := honzikDecay_sum_inj s (fun k : ℕ=>u-(k:ℤ)) (by intro i j h; change u-(i:ℤ)=u-(j:ℤ) at h; omega)
  exact (ENNReal.ofReal_le_ofReal H).trans_eq (by norm_num)

lemma honzikDecay_prod_sum (n : ℕ) (J : Finset (Fin n→ℤ)) (p : Fin n→ℤ) :
    ∑ j ∈ J,(∏ i : Fin n,honzikDecay (j i+p i)) ≤ 4^n := by
  let S (i : Fin n) := J.image (fun j=>j i)
  have hsub : J ⊆ Fintype.piFinset S := by
    intro j hj
    exact Fintype.mem_piFinset.mpr (fun i=>Finset.mem_image.mpr ⟨j,hj,rfl⟩)
  have hF (j : Fin n→ℤ) : 0 ≤ ∏ i : Fin n,honzikDecay (j i+p i) := by
    exact Finset.prod_nonneg (fun _ _=>honzikDecay_nonneg _)
  calc
    _ ≤ ∑ j ∈ Fintype.piFinset S,∏ i : Fin n,honzikDecay (j i+p i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>hF _)
    _ = ∏ i : Fin n,∑ k ∈ S i,honzikDecay (k+p i) := (Finset.prod_univ_sum S (fun i k=>honzikDecay (k+p i))).symm
    _ ≤ ∏ _i : Fin n,(4:ℝ) := Finset.prod_le_prod₀
      (fun i hi=>Finset.sum_nonneg (fun _ _=>honzikDecay_nonneg _))
      (fun i hi=>honzikDecay_sum_inj (S i) (fun k=>k+p i) (by intro a b h; change a+p i=b+p i at h; omega))
    _ = _ := by simp

def honzikPhaseChoice (L : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  if k=0 then honzikAvgPhase L t else honzikDiffPhase (L/(2:ℝ)^k) t

lemma honzikPhaseChoice_continuous (L : ℝ) (k : ℕ) : Continuous (honzikPhaseChoice L k) := by
  unfold honzikPhaseChoice
  split_ifs
  · exact honzikAvgPhase_continuous L
  · exact honzikDiffPhase_continuous _

lemma honzikPhaseChoice_norm_le {L : ℝ} (hL : 0 < L) (k : ℕ) (t : ℝ) :
    ‖honzikPhaseChoice L k t‖≤1 := by
  unfold honzikPhaseChoice
  split_ifs
  · exact honzikAvgPhase_norm_le hL t
  · exact (honzikDiffPhase_norm_le (by positivity) t).trans (honzikAvgPhase_norm_le (by positivity) _)

/-- Sharp dyadic two-sided geometric decay (up to universal 2π factor)
on the entire actual frequency interval. The coarse average is only used at
a root chosen no finer than the lowest input frequency. -/
lemma honzikPhaseChoice_decay (M j : ℤ) (hM : 0 ≤ j+M) (k : ℕ) (t : ℝ)
    (ht : (2:ℝ)^j ≤ |t| ∧ |t| ≤ 2*(2:ℝ)^j) :
    ‖honzikPhaseChoice ((2:ℝ)^M) k t‖ ≤ (2*Real.pi)*honzikDecay (j+M-(k:ℤ)) := by
  let L := (2:ℝ)^M
  let r := (2:ℝ)^j
  let a := L/(2:ℝ)^k
  let d : ℤ := j+M-(k:ℤ)
  have ha : 0 < a := by dsimp [a,L]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have ht0 : t≠0 := by intro h; rw [h,abs_zero] at ht; linarith [ht.1]
  have hAR : a*r=(2:ℝ)^d := by
    dsimp [a,L,r,d]
    rw [← zpow_natCast]
    rw [← zpow_sub₀ (by norm_num),← zpow_add₀ (by norm_num)]
    congr 1
    ring
  have hAvg : ‖honzikAvgPhase a t‖ ≤ ((2:ℝ)^d)⁻¹ := by
    apply (honzikAvgPhase_decay ha ht0).trans
    rw [← hAR]
    apply inv_anti₀ (by positivity)
    have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    calc
      a*r ≤ a*|t| := mul_le_mul_of_nonneg_left ht.1 ha.le
      _ ≤ Real.pi*(a*|t|) := le_mul_of_one_le_left (by positivity) hπ
      _ = _ := by ring
  have hDiffSmall : ‖honzikDiffPhase a t‖ ≤ (2*Real.pi)*(2:ℝ)^d := by
    apply (honzikDiffPhase_small ha t).trans
    rw [← hAR]
    calc
      _ ≤ Real.pi*a*(2*r) := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = _ := by ring
  have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  unfold honzikPhaseChoice
  by_cases hk0 : k=0
  · have hD : 0 ≤ d := by simp [d,hk0,hM]
    rw [if_pos hk0]
    have hE : a=L := by simp [a,hk0]
    change ‖honzikAvgPhase L t‖ ≤ (2*Real.pi)*honzikDecay d
    rw [← hE,honzikDecay_pos_zpow hD,zpow_neg]
    exact hAvg.trans (le_mul_of_one_le_left (by positivity) hπ)
  · rw [if_neg hk0]
    change ‖honzikDiffPhase a t‖ ≤ (2*Real.pi)*honzikDecay d
    by_cases hd : 0 ≤ d
    · rw [honzikDecay_pos_zpow hd,zpow_neg]
      exact ((honzikDiffPhase_norm_le ha t).trans hAvg).trans (le_mul_of_one_le_left (by positivity) hπ)
    · rw [honzikDecay_neg_zpow (le_of_not_ge hd)]
      exact hDiffSmall

end
end R411

end

/-! ## R411.HonzikSpectral -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

/-- Positive extended sums may include the root and every successive child. -/
lemma honzikTsum_zero_succ (f : ℕ→ℝ≥0∞) : f 0+(∑' k,f (k+1))=∑' k,f k := by
  rw [ENNReal.tsum_eq_iSup_nat,ENNReal.add_iSup,ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1)]
  congr 1
  funext k
  rw [Finset.sum_range_succ']
  exact add_comm _ _

lemma honzikChoice_mul_integrable {n : ℕ} {w : DInput n} (hw : Integrable w)
    (v : DVec n) (L : ℝ) (hL : 0 < L) (k : ℕ) :
    Integrable (fun ξ=>honzikPhaseChoice L k (inner ℝ ξ v)*w ξ) :=
  hw.bdd_mul (c:=1) ((honzikPhaseChoice_continuous L k).comp (continuous_id.inner continuous_const)).aestronglyMeasurable
    (ae_of_all _ (fun ξ=>honzikPhaseChoice_norm_le hL k _))

def honzikChoiceOp {n : ℕ} (h : DVec n→ℂ) (v : DVec n) (L : ℝ) (k : ℕ) : DVec n→ℂ :=
  if k=0 then honzikSlideAvg h v L else honzikSlideDiff h v (L/(2:ℝ)^k)

lemma honzikChoiceOp_inverse {n : ℕ} {w : DInput n} (hw : Integrable w)
    (v : DVec n) (L : ℝ) (hL : 0 < L) (k : ℕ) :
    honzikChoiceOp (𝓕⁻ w) v L k=𝓕⁻ (fun ξ=>honzikPhaseChoice L k (inner ℝ ξ v)*w ξ) := by
  unfold honzikChoiceOp honzikPhaseChoice
  by_cases hk : k=0
  · simp_rw [if_pos hk]
    exact honzikSlideAvg_inverse hw v L hL
  · simp_rw [if_neg hk]
    exact honzikSlideDiff_inverse hw v _ (by positivity)

/-- Multiparameter physical receiver exactly equals the spectral product
Haar family energy over the full countable multiindex grid. Every term
is a true Fourier integral; the equality follows from actual Fubini
one-direction identities, including all coarse and fine choices. -/
theorem honzikProductEnergy_inverse {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (m : ℕ) (v : Fin m→DVec n) (L : Fin m→ℝ) (hL : ∀ i,0 < L i)
    (w : I→DInput n) (hw : ∀ i,Integrable (w i)) :
    honzikProductEnergy s hs (List.ofFn (fun i=>(v i,L i))) (fun i=>𝓕⁻ (w i)) =
      ∑' k : Fin m→ℕ,honzikFamilyEnergy s hs
       (fun q=>𝓕⁻ (fun ξ=>(∏ i : Fin m,honzikPhaseChoice (L i) (k i) (inner ℝ ξ (v i)))*w q ξ)) := by
  induction m generalizing w with
  | zero =>
    rw [show List.ofFn (fun i : Fin 0=>(v i,L i))=[] by rfl,honzikProductEnergy]
    simp
  | succ m IH =>
    rw [List.ofFn_succ,honzikProductEnergy]
    let H (k : ℕ) := honzikProductEnergy s hs (List.ofFn (fun i : Fin m=>(v i.succ,L i.succ)))
      (fun q=>honzikChoiceOp (𝓕⁻ (w q)) (v 0) (L 0) k)
    change _ = _
    have hE : H 0+(∑' k : ℕ,H (k+1))=
        (honzikProductEnergy s hs (List.ofFn (fun i : Fin m=>(v i.succ,L i.succ)))
          (fun q=>honzikSlideAvg (𝓕⁻ (w q)) (v 0) (L 0)))+
        ∑' k : ℕ,honzikProductEnergy s hs (List.ofFn (fun i : Fin m=>(v i.succ,L i.succ)))
          (fun q=>honzikSlideDiff (𝓕⁻ (w q)) (v 0) (L 0/(2:ℝ)^(k+1))) := by
      simp [H,honzikChoiceOp]
    rw [← hE,honzikTsum_zero_succ]
    have hH (k : ℕ) : H k=∑' z : Fin m→ℕ,honzikFamilyEnergy s hs
        (fun q=>𝓕⁻ (fun ξ=>(∏ i : Fin m,honzikPhaseChoice (L i.succ) (z i) (inner ℝ ξ (v i.succ)))*
          (honzikPhaseChoice (L 0) k (inner ℝ ξ (v 0))*w q ξ))) := by
      unfold H
      simp_rw [honzikChoiceOp_inverse (hw _) _ _ (hL 0)]
      exact IH (fun i=>v i.succ) (fun i=>L i.succ) (fun i=>hL i.succ) _
        (fun q=>honzikChoice_mul_integrable (hw q) _ _ (hL 0) k)
    simp_rw [hH]
    rw [← ENNReal.tsum_prod,← (Fin.consEquiv (fun _ : Fin (m+1)=>ℕ)).tsum_eq]
    apply congrArg tsum
    funext p
    obtain ⟨k,z⟩ := p
    apply congrArg (honzikFamilyEnergy s hs)
    funext q
    apply congrArg (fun g : DInput n => 𝓕⁻ g)
    funext ξ
    rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    ring

/-- Product of independent multiplicative dyadic clock budgets. -/
lemma honzikTsum_decay_product (n : ℕ) (u : Fin n→ℤ) :
    (∑' k : Fin n→ℕ,ENNReal.ofReal (∏ i : Fin n,honzikDecay (u i-(k i:ℤ)))) ≤ (4:ℝ≥0∞)^n := by
  induction n with
  | zero => simp
  | succ n IH =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1)=>ℕ)).tsum_eq]
    let F (k : ℕ) (z : Fin n→ℕ) := ENNReal.ofReal (honzikDecay (u 0-(k:ℤ))) *
      ENNReal.ofReal (∏ i : Fin n,honzikDecay (u i.succ-(z i:ℤ)))
    have hEq : (∑' c : ℕ × (Fin n→ℕ),ENNReal.ofReal (∏ i : Fin (n+1),
        honzikDecay (u i-(((Fin.consEquiv (fun _ : Fin (n+1)=>ℕ)) c i):ℤ)))) =
        ∑' c : ℕ × (Fin n→ℕ),F c.1 c.2 := by
      congr 1
      funext c
      rw [Fin.prod_univ_succ]
      simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
      simp only [Fin.cons_succ,ENNReal.ofReal_mul (honzikDecay_nonneg _)]
      rfl
    rw [hEq,ENNReal.tsum_prod (f:=F)]
    unfold F
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right,pow_succ,mul_comm ((4:ℝ≥0∞)^n)]
    exact mul_le_mul' (honzikDecay_tsum _) (IH (fun i=>u i.succ))

/-- Weighted finite Cauchy–Schwarz for a maximum over arbitrarily many
labels. It pays the true sum of spectral interaction weights, not their
cardinality. -/
lemma honzikWeighted_maxSq {I J : Type*} (s : Finset I) (hs : s.Nonempty)
    (t : Finset J) (p : J→ℝ) (hp : ∀ j ∈ t,0 < p j) (g : J→I→ℂ) :
    honzikComplexMaxSq s hs (fun i=>∑ j ∈ t,g j i) ≤
      (∑ j ∈ t,p j)*(∑ j ∈ t,honzikComplexMaxSq s hs (g j)/p j) := by
  apply Finset.sup'_le hs
  intro i hi
  have hT := norm_sum_le (s:=t) (f:=fun j=>g j i)
  have hS := pow_le_pow_left₀ (norm_nonneg _) hT 2
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq t (fun j=>Real.sqrt (p j)) (fun j=>‖g j i‖/Real.sqrt (p j))
  have hEq : (∑ j ∈ t,Real.sqrt (p j)*(‖g j i‖/Real.sqrt (p j)))=∑ j ∈ t,‖g j i‖ := by
    apply Finset.sum_congr rfl
    intro j hj
    field_simp [Real.sqrt_ne_zero'.mpr (hp j hj)]
  rw [hEq] at hCS
  have h1 : (∑ j ∈ t,(Real.sqrt (p j))^2)=∑ j ∈ t,p j := by
    exact Finset.sum_congr rfl (fun j hj=>Real.sq_sqrt (hp j hj).le)
  have h2 : (∑ j ∈ t,(‖g j i‖/Real.sqrt (p j))^2)=∑ j ∈ t,‖g j i‖^2/p j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [div_pow,Real.sq_sqrt (hp j hj).le]
  rw [h1,h2] at hCS
  exact hS.trans (hCS.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun j hj=>div_le_div_of_nonneg_right (Finset.le_sup' (fun q=>‖g j q‖^2) hi) (hp j hj).le))
    (Finset.sum_nonneg (fun j hj=>(hp j hj).le))))

/-- Integration of the weighted family max inequality. -/
lemma honzikWeighted_familyEnergy {n : ℕ} {I J : Type*} (s : Finset I) (hs : s.Nonempty)
    (t : Finset J) (p : J→ℝ) (hp : ∀ j ∈ t,0 < p j)
    (g : J→I→DVec n→ℂ) (hg : ∀ j ∈ t,∀ i,Continuous (g j i)) :
    honzikFamilyEnergy s hs (fun i x=>∑ j ∈ t,g j i x) ≤
      ENNReal.ofReal (∑ j ∈ t,p j)*(∑ j ∈ t,honzikFamilyEnergy s hs (g j)/ENNReal.ofReal (p j)) := by
  have hP (x : DVec n) := ENNReal.ofReal_le_ofReal (honzikWeighted_maxSq s hs t p hp (fun j i=>g j i x))
  have hN : 0 ≤ ∑ j ∈ t,p j := Finset.sum_nonneg (fun j hj=>(hp j hj).le)
  have hE (x : DVec n) :
      ENNReal.ofReal ((∑ j ∈ t,p j)*(∑ j ∈ t,honzikComplexMaxSq s hs (fun i=>g j i x)/p j)) =
      ENNReal.ofReal (∑ j ∈ t,p j)*(∑ j ∈ t,ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>g j i x))/ENNReal.ofReal (p j)) := by
    rw [ENNReal.ofReal_mul hN,ENNReal.ofReal_sum_of_nonneg (fun j hj=>div_nonneg (honzikComplexMaxSq_nonneg s hs _) (hp j hj).le)]
    congr 1
    exact Finset.sum_congr rfl (fun j hj=>ENNReal.ofReal_div_of_pos (hp j hj))
  have H := lintegral_mono (μ:=volume) (fun x=>(hP x).trans_eq (hE x))
  have hMeas (j : J) (hj : j ∈ t) :
      Measurable (fun x=>ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>g j i x))/ENNReal.ofReal (p j)) :=
    (honzikFamilyMax_measurable s hs (g j) (hg j hj)).div_const _
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ hMeas),lintegral_finsetSum _ hMeas] at H
  have hL (j : J) (hj : j ∈ t) :
      (∫⁻ x,ENNReal.ofReal (honzikComplexMaxSq s hs (fun i=>g j i x))/ENNReal.ofReal (p j)) =
      honzikFamilyEnergy s hs (g j)/ENNReal.ofReal (p j) := by
    simp_rw [div_eq_mul_inv]
    exact lintegral_mul_const _ (honzikFamilyMax_measurable s hs _ (hg j hj))
  exact H.trans_eq (by congr 1; exact Finset.sum_congr rfl hL)

lemma honzikBlockDensity_eq {n : ℕ} {a r : Fin n→ℝ} (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (hr : ∀ i,0 < r i) {σ : ℝ} (hσ : σ≠0) {A : ℝ}
    {m : ℝ→ℂ} (hm : ActualMikhlinCondition n A m)
    (w : DInput n) (hS : ∀ ξ ∉ honzikScaledBox r σ,w ξ=0) (ξ : DVec n) :
    m (honzikSimplexForm a ξ)*w ξ =
      (honzikScaledBlockSymbol a r ha hs hr σ hσ A m hm).m ξ*w ξ := by
  rw [honzikScaledBlockSymbol_apply]
  by_cases hξ : ξ ∈ honzikScaledBox r σ
  · rw [indicator_of_mem hξ]
  · rw [hS ξ hξ,mul_zero,mul_zero]

lemma honzikBlockDensity_integrable {n : ℕ} {a r : Fin n→ℝ} (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) (hr : ∀ i,0 < r i) {σ : ℝ} (hσ : σ≠0) {A : ℝ}
    {m : ℝ→ℂ} (hm : ActualMikhlinCondition n A m)
    (w : DInput n) (hw : Integrable w) (hS : ∀ ξ ∉ honzikScaledBox r σ,w ξ=0) :
    Integrable (fun ξ=>m (honzikSimplexForm a ξ)*w ξ) := by
  simp_rw [honzikBlockDensity_eq ha hs hr hσ hm w hS]
  let T := honzikScaledBlockSymbol a r ha hs hr σ hσ A m hm
  exact hw.bdd_mul (c:=A) T.measurable.aestronglyMeasurable (ae_of_all _ T.bound)

/-- Frequency input supported on a true signed anisotropic box. The local
family bound pays the actual box L² energy, with all coefficients and symbols
quantified. -/
theorem honzikScaledDensity_family (n : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ {Q : Type} [Fintype Q] (s : Finset Q) (hsQ : s=Finset.univ) (hne : s.Nonempty)
      (a : Q→Fin n→ℝ) (ha : ∀ q i,0 ≤ a q i) (hs : ∀ q,∑ i,a q i=1)
      (r : Fin n→ℝ) (hr : ∀ i,0 < r i) (σ : ℝ) (hσ : σ≠0)
      (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ q,ActualMikhlinCondition n A (m q))
      (w : DInput n) (hw : Integrable w) (hw2 : MemLp w 2 volume)
      (hS : ∀ ξ ∉ honzikScaledBox r σ,w ξ=0),
        honzikFamilyEnergy s hne (fun q=>𝓕⁻ (fun ξ=>m q (honzikSimplexForm (a q) ξ)*w ξ))
          ≤ ENNReal.ofReal (C*A^2)*ENNReal.ofReal (∫ ξ,‖w ξ‖^2) := by
  obtain ⟨C,hC,hBound⟩ := honzikScaledBlock_family n
  refine ⟨C,hC,?_⟩
  intro Q inst s hsQ hne a ha hs r hr σ hσ A m hm w hw hw2 hS
  let u := (actualFourierL2 n).symm (hw2.toLp w)
  let T (q : Q) := honzikScaledBlockSymbol (a q) r (ha q) (hs q) hr σ hσ A (m q) (hm q)
  have hE (q : Q) : (𝓕⁻ (fun ξ=>m q (honzikSimplexForm (a q) ξ)*w ξ))=ᵐ[volume] actualFourierMultiplier (T q) u := by
    have hI := honzikBlockDensity_integrable (ha q) (hs q) hr hσ (hm q) w hw hS
    have hL2 : MemLp (fun ξ=>m q (honzikSimplexForm (a q) ξ)*w ξ) 2 volume := by
      simp_rw [honzikBlockDensity_eq (ha q) (hs q) hr hσ (hm q) w hS]
      exact hw2.of_le_mul ((T q).measurable.aestronglyMeasurable.mul hw2.aestronglyMeasurable)
        (Eventually.of_forall (fun ξ=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((T q).bound ξ) (norm_nonneg _)))
    have H := honzikInverse_ae hI hL2
    have hEq : hL2.toLp _ = actualSymbolMul (T q) (actualFourierL2 n u) := by
      apply Lp.ext
      have hf : (actualFourierL2 n u : DVec n→ℂ)=ᵐ[volume] w := by
        unfold u
        rw [LinearIsometryEquiv.apply_symm_apply]
        exact hw2.coeFn_toLp
      filter_upwards [hL2.coeFn_toLp,actualSymbolMul_ae (T q) (actualFourierL2 n u),hf] with ξ h1 h2 h3
      rw [h1,h2,h3]
      exact honzikBlockDensity_eq (ha q) (hs q) hr hσ (hm q) w hS ξ
    rw [hEq] at H
    exact H
  have hLeft : honzikFamilyEnergy s hne (fun q=>𝓕⁻ (fun ξ=>m q (honzikSimplexForm (a q) ξ)*w ξ)) =
      ∫⁻ x : DVec n,(⨆ q : Q,‖actualFourierMultiplier (T q) u x‖ₑ)^2 := by
    unfold honzikFamilyEnergy
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.mpr hE] with x hx
    simp_rw [hx]
    subst s
    exact honzikMaxSq_iSup hne _
  rw [hLeft]
  have H := hBound a ha hs r hr σ hσ A m hm u
  have hU : ‖u‖^2=∫ ξ,‖w ξ‖^2 := by
    dsimp [u]
    rw [LinearIsometryEquiv.norm_map,actualL2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hw2.coeFn_toLp] with ξ hξ
    rw [hξ]
  rw [← ENNReal.ofReal_pow (norm_nonneg u),hU] at H
  exact H

def honzikGridScale {n : ℕ} (j : Fin n→ℤ) (i : Fin n) : ℝ := (2:ℝ)^(j i)

lemma honzikGridScale_pos {n : ℕ} (j : Fin n→ℤ) (i : Fin n) : 0 < honzikGridScale j i := by
  unfold honzikGridScale
  positivity

def honzikGridBox {n : ℕ} (j : Fin n→ℤ) (σ : ℝ) := honzikScaledBox (honzikGridScale j) σ

lemma honzikGridBox_abs {n : ℕ} {j : Fin n→ℤ} {σ : ℝ} (hσ : σ=1 ∨ σ=(-1)) {ξ : DVec n}
    (hξ : ξ ∈ honzikGridBox j σ) (i : Fin n) :
    (2:ℝ)^(j i) ≤ |ξ i| ∧ |ξ i|≤2*(2:ℝ)^(j i) := by
  have hP := honzikGridScale_pos j i
  have h := hξ i
  change 1≤ξ i/(σ*honzikGridScale j i) ∧ ξ i/(σ*honzikGridScale j i)<2 at h
  rcases hσ with rfl|rfl
  · simp only [one_mul] at h
    have h1 := (le_div_iff₀ hP).1 h.1
    have h2 := (div_lt_iff₀ hP).1 h.2
    rw [one_mul] at h1
    rw [abs_of_nonneg (by linarith)]
    exact ⟨h1,h2.le⟩
  · simp only [neg_one_mul,div_neg_eq_neg_div] at h
    have h1 : 1≤(-ξ i)/honzikGridScale j i := by rw [neg_div]; exact h.1
    have h2 : (-ξ i)/honzikGridScale j i<2 := by rw [neg_div]; exact h.2
    have H1 := (le_div_iff₀ hP).1 h1
    have H2 := (div_lt_iff₀ hP).1 h2
    rw [one_mul] at H1
    rw [abs_of_nonpos (by linarith)]
    exact ⟨H1,H2.le⟩

def honzikGridInteraction {n : ℕ} (M : ℤ) (j : Fin n→ℤ) (k : Fin n→ℕ) : ℝ :=
  ∏ i : Fin n,honzikDecay (j i+M-(k i:ℤ))

lemma honzikGridInteraction_pos {n : ℕ} (M : ℤ) (j : Fin n→ℤ) (k : Fin n→ℕ) :
    0 < honzikGridInteraction M j k := Finset.prod_pos (fun _ _=>honzikDecay_pos _)

def honzikGridPhase {n : ℕ} (M : ℤ) (k : Fin n→ℕ) (ξ : DVec n) : ℂ :=
  ∏ i : Fin n,honzikPhaseChoice ((2:ℝ)^M) (k i) (ξ i)

lemma honzikGridPhase_continuous {n : ℕ} (M : ℤ) (k : Fin n→ℕ) :
    Continuous (honzikGridPhase M k) := by
  unfold honzikGridPhase
  exact continuous_finsetProd _ (fun i hi=>(honzikPhaseChoice_continuous _ _).comp (EuclideanSpace.proj i).continuous)

lemma honzikGridPhase_norm_le {n : ℕ} (M : ℤ) (k : Fin n→ℕ) (ξ : DVec n) :
    ‖honzikGridPhase M k ξ‖ ≤ 1 := by
  unfold honzikGridPhase
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _=>norm_nonneg _) (fun _ _=>honzikPhaseChoice_norm_le (by positivity) _ _)

lemma honzikGridPhase_decay {n : ℕ} (M : ℤ) (j : Fin n→ℤ) (k : Fin n→ℕ)
    (hM : ∀ i,0 ≤ j i+M) {σ : ℝ} (hσ : σ=1 ∨ σ=(-1)) {ξ : DVec n} (hξ : ξ ∈ honzikGridBox j σ) :
    ‖honzikGridPhase M k ξ‖ ≤ (2*Real.pi)^n*honzikGridInteraction M j k := by
  unfold honzikGridPhase honzikGridInteraction
  rw [norm_prod]
  calc
    _ ≤ ∏ i : Fin n,(2*Real.pi)*honzikDecay (j i+M-(k i:ℤ)) :=
      Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i hi=>honzikPhaseChoice_decay M (j i) (hM i) (k i) _ (honzikGridBox_abs hσ hξ i))
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

lemma honzikGridPhase_mul_integrable {n : ℕ} {w : DInput n} (hw : Integrable w) (M : ℤ) (k : Fin n→ℕ) :
    Integrable (fun ξ=>honzikGridPhase M k ξ*w ξ) :=
  hw.bdd_mul (c:=1) (honzikGridPhase_continuous M k).aestronglyMeasurable (ae_of_all _ (honzikGridPhase_norm_le M k))

lemma honzikGridPhase_mul_memLp {n : ℕ} {w : DInput n} (hw : MemLp w 2 volume) (M : ℤ) (k : Fin n→ℕ) :
    MemLp (fun ξ=>honzikGridPhase M k ξ*w ξ) 2 volume :=
  hw.of_le_mul ((honzikGridPhase_continuous M k).aestronglyMeasurable.mul hw.aestronglyMeasurable)
    (Eventually.of_forall (fun ξ=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (honzikGridPhase_norm_le M k ξ) (norm_nonneg _)))

lemma honzikGridPhase_energy {n : ℕ} (M : ℤ) (j : Fin n→ℤ) (k : Fin n→ℕ)
    (hM : ∀ i,0 ≤ j i+M) {σ : ℝ} (hσ : σ=1 ∨ σ=(-1)) {w : DInput n} (hw : MemLp w 2 volume)
    (hS : ∀ ξ ∉ honzikGridBox j σ,w ξ=0) :
    (∫ ξ,‖honzikGridPhase M k ξ*w ξ‖^2) ≤
      ((2*Real.pi)^n*honzikGridInteraction M j k)^2*(∫ ξ,‖w ξ‖^2) := by
  rw [← integral_const_mul]
  apply integral_mono ((honzikGridPhase_mul_memLp hw M k).integrable_norm_pow (by norm_num : (2:ℕ)≠0))
    ((hw.integrable_norm_pow (by norm_num : (2:ℕ)≠0)).const_mul _)
  intro ξ
  dsimp only
  rw [norm_mul,mul_pow]
  by_cases hξ : ξ ∈ honzikGridBox j σ
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (honzikGridPhase_decay M j k hM hσ hξ) _) (sq_nonneg _)
  · simp [hS ξ hξ]

lemma honzikInverse_sum {n : ℕ} {J : Type*} (s : Finset J) (f : J→DInput n)
    (hf : ∀ j ∈ s,Integrable (f j)) (x : DVec n) :
    𝓕⁻ (fun ξ=>∑ j ∈ s,f j ξ) x=∑ j ∈ s,𝓕⁻ (f j) x := by
  simp only [Real.fourierInv_eq',smul_eq_mul,Finset.mul_sum]
  exact integral_finsetSum _ (fun j hj=>(hf j hj).bdd_mul (c:=1)
    ((honzikPhase_continuous.comp (continuous_id.inner continuous_const)).aestronglyMeasurable)
    (ae_of_all _ (fun ξ=>by change ‖honzikPhase _‖≤1; simp)))

lemma honzikTsum_finset_sum {J K : Type*} (s : Finset J) (f : J→K→ℝ≥0∞) :
    (∑' k,∑ j ∈ s,f j k)=∑ j ∈ s,∑' k,f j k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj IH =>
    simp_rw [Finset.sum_insert hj,ENNReal.tsum_add,IH]

/-- The full finite dyadic grid spectral energy estimate. The constant pays
only product Schur row/column sums and not the number of blocks. -/
theorem honzikFiniteGrid_energy (n : ℕ) :
    ∃ D : ℝ,0 < D ∧ ∀ {Q : Type} [Fintype Q] (s : Finset Q) (hsQ : s=Finset.univ) (hne : s.Nonempty)
      (a : Q→Fin n→ℝ) (ha : ∀ q i,0 ≤ a q i) (hs : ∀ q,∑ i,a q i=1)
      (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ q,ActualMikhlinCondition n A (m q))
      (J : Finset (Fin n→ℤ)) (M : ℤ) (hM : ∀ j ∈ J,∀ i,0 ≤ j i+M)
      (σ : ℝ) (hσ : σ=1 ∨ σ=(-1))
      (w : (Fin n→ℤ)→DInput n) (hw : ∀ j ∈ J,Integrable (w j))
      (hw2 : ∀ j ∈ J,MemLp (w j) 2 volume) (hS : ∀ j ∈ J,∀ ξ ∉ honzikGridBox j σ,w j ξ=0),
        (∑' k : Fin n→ℕ,honzikFamilyEnergy s hne (fun q=>𝓕⁻
          (fun ξ=>honzikGridPhase M k ξ*(∑ j ∈ J,m q (honzikSimplexForm (a q) ξ)*w j ξ)))) ≤
        ENNReal.ofReal (D*A^2)*(∑ j ∈ J,ENNReal.ofReal (∫ ξ,‖w j ξ‖^2)) := by
  obtain ⟨C,hC,hBound⟩ := honzikScaledDensity_family n
  let D := (4:ℝ)^n*(C*((2*Real.pi)^n)^2)*(4:ℝ)^n
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro Q inst s hsQ hne a ha hs A m hm J M hM σ hσ w hw hw2 hS
  have hσ0 : σ≠0 := by rcases hσ with rfl|rfl <;> norm_num
  let p (j : Fin n→ℤ) (k : Fin n→ℕ) := honzikGridInteraction M j k
  let E (j : Fin n→ℤ) := ENNReal.ofReal (∫ ξ,‖w j ξ‖^2)
  let G (j : Fin n→ℤ) (k : Fin n→ℕ) (q : Q) := 𝓕⁻
    (fun ξ=>m q (honzikSimplexForm (a q) ξ)*(honzikGridPhase M k ξ*w j ξ))
  let C0 : ℝ := C*A^2*((2*Real.pi)^n)^2
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  have hI (j : Fin n→ℤ) (hj : j ∈ J) (k : Fin n→ℕ) (q : Q) :
      Integrable (fun ξ=>m q (honzikSimplexForm (a q) ξ)*(honzikGridPhase M k ξ*w j ξ)) :=
    honzikBlockDensity_integrable (ha q) (hs q) (honzikGridScale_pos j) hσ0 (hm q) _
      (honzikGridPhase_mul_integrable (hw j hj) M k) (fun ξ hξ=>by change honzikGridPhase M k ξ*w j ξ=0; rw [hS j hj ξ hξ,mul_zero])
  have hG (j : Fin n→ℤ) (hj : j ∈ J) (k : Fin n→ℕ) :
      honzikFamilyEnergy s hne (G j k) ≤ ENNReal.ofReal C0*(ENNReal.ofReal (p j k))^2*E j := by
    have H := hBound s hsQ hne a ha hs (honzikGridScale j) (honzikGridScale_pos j) σ hσ0 A m hm
      (fun ξ=>honzikGridPhase M k ξ*w j ξ) (honzikGridPhase_mul_integrable (hw j hj) M k)
      (honzikGridPhase_mul_memLp (hw2 j hj) M k) (fun ξ hξ=>by change honzikGridPhase M k ξ*w j ξ=0; rw [hS j hj ξ hξ,mul_zero])
    have hE := honzikGridPhase_energy M j k (hM j hj) hσ (hw2 j hj) (hS j hj)
    refine H.trans ((mul_le_mul_right (ENNReal.ofReal_le_ofReal hE) _).trans_eq ?_)
    dsimp [C0,p,E]
    rw [ENNReal.ofReal_mul (sq_nonneg _),mul_pow,ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow (honzikGridInteraction_pos M j k).le,
      ENNReal.ofReal_mul (by positivity : 0 ≤ C*A^2)]
    ring
  have hK (k : Fin n→ℕ) :
      honzikFamilyEnergy s hne (fun q=>𝓕⁻ (fun ξ=>honzikGridPhase M k ξ*(∑ j ∈ J,m q (honzikSimplexForm (a q) ξ)*w j ξ))) ≤
        (4:ℝ≥0∞)^n*(ENNReal.ofReal C0)*(∑ j ∈ J,ENNReal.ofReal (p j k)*E j) := by
    have hEq (q : Q) (x : DVec n) :
        𝓕⁻ (fun ξ=>honzikGridPhase M k ξ*(∑ j ∈ J,m q (honzikSimplexForm (a q) ξ)*w j ξ)) x =
         ∑ j ∈ J,G j k q x := by
      rw [show (fun ξ=>honzikGridPhase M k ξ*(∑ j ∈ J,m q (honzikSimplexForm (a q) ξ)*w j ξ))=
          fun ξ=>∑ j ∈ J,m q (honzikSimplexForm (a q) ξ)*(honzikGridPhase M k ξ*w j ξ) by
        funext ξ
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring]
      exact honzikInverse_sum J _ (fun j hj=>hI j hj k q) x
    have hEqF : (fun q=>𝓕⁻ (fun ξ=>honzikGridPhase M k ξ*(∑ j ∈ J,m q (honzikSimplexForm (a q) ξ)*w j ξ)))=
        (fun q x=>∑ j ∈ J,G j k q x) := by funext q x; exact hEq q x
    rw [hEqF]
    have H := honzikWeighted_familyEnergy s hne J (fun j=>p j k) (fun j hj=>honzikGridInteraction_pos M j k)
      (fun j q=>G j k q) (fun j hj q=>honzikInverse_continuous (hI j hj k q))
    have hSum : ENNReal.ofReal (∑ j ∈ J,p j k) ≤ (4:ℝ≥0∞)^n := by
      have H := honzikDecay_prod_sum n J (fun i=>M-(k i:ℤ))
      have hE (j : Fin n→ℤ) : p j k=∏ i,honzikDecay (j i+(M-(k i:ℤ))) := by
        unfold p honzikGridInteraction
        apply Finset.prod_congr rfl
        intro i hi
        congr 1
        ring
      simp_rw [hE]
      refine (ENNReal.ofReal_le_ofReal H).trans_eq ?_
      rw [ENNReal.ofReal_pow (by norm_num),show ENNReal.ofReal (4:ℝ)=4 by norm_num]
    have hEach (j : Fin n→ℤ) (hj : j ∈ J) :
        honzikFamilyEnergy s hne (G j k)/ENNReal.ofReal (p j k) ≤
          ENNReal.ofReal C0*(ENNReal.ofReal (p j k)*E j) := by
      have hP0 := (ENNReal.ofReal_pos.mpr (honzikGridInteraction_pos M j k)).ne'
      refine (ENNReal.div_le_div_right (hG j hj k) _).trans_eq ?_
      rw [pow_two,show ENNReal.ofReal C0*(ENNReal.ofReal (p j k)*ENNReal.ofReal (p j k))*E j =
          (ENNReal.ofReal C0*(ENNReal.ofReal (p j k)*E j))*ENNReal.ofReal (p j k) by ring,
        ENNReal.mul_div_cancel_right hP0 ENNReal.ofReal_ne_top]
    refine H.trans ((mul_le_mul' hSum (Finset.sum_le_sum hEach)).trans_eq ?_)
    simp_rw [← Finset.mul_sum]
    ring
  refine (ENNReal.tsum_le_tsum hK).trans ?_
  simp_rw [ENNReal.tsum_mul_left,honzikTsum_finset_sum,ENNReal.tsum_mul_right]
  have hRow (j : Fin n→ℤ) : (∑' k : Fin n→ℕ,ENNReal.ofReal (p j k)) ≤ (4:ℝ≥0∞)^n :=
    honzikTsum_decay_product n (fun i=>j i+M)
  refine (mul_le_mul_right (Finset.sum_le_sum (fun j hj=>mul_le_mul_left (hRow j) (E j))) _).trans_eq ?_
  rw [← Finset.mul_sum,show (4:ℝ≥0∞)^n*ENNReal.ofReal C0*((4:ℝ≥0∞)^n*(∑ j ∈ J,E j)) =
    ((4:ℝ≥0∞)^n*ENNReal.ofReal C0*(4:ℝ≥0∞)^n)*(∑ j ∈ J,E j) by ring]
  congr 1
  dsimp [C0,D]
  simp only [← show ENNReal.ofReal (4:ℝ)=(4:ℝ≥0∞) by norm_num]
  rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 4),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma honzikGrid_root_exists {n : ℕ} (J : Finset (Fin n→ℤ)) :
    ∃ M : ℤ,∀ j ∈ J,∀ i,0 ≤ j i+M := by
  let M : ℕ := ∑ j ∈ J,∑ i : Fin n,(j i).natAbs
  refine ⟨(M:ℤ),?_⟩
  intro j hj i
  have hI : (j i).natAbs≤∑ l : Fin n,(j l).natAbs :=
    Finset.single_le_sum (f:=fun l=>(j l).natAbs) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  have hJ : ∑ l : Fin n,(j l).natAbs≤M :=
    Finset.single_le_sum (f:=fun g=>∑ l : Fin n,(g l).natAbs) (fun _ _=>Nat.zero_le _) hj
  have H := hI.trans hJ
  rcases Int.natAbs_eq (j i) with h|h <;> omega

lemma honzikGridPhase_coordinate {n : ℕ} (M : ℤ) (k : Fin n→ℕ) (ξ : DVec n) :
    (∏ i : Fin n,honzikPhaseChoice ((2:ℝ)^M) (k i) (inner ℝ ξ (EuclideanSpace.single i (1:ℝ)))) =
      honzikGridPhase M k ξ := by
  unfold honzikGridPhase
  simp [EuclideanSpace.inner_single_right]

/-- Full finite block family upper estimate, with the desired
(log N)^n squared cost. Actual root length exists for every finite set
of dyadic frequency blocks, including arbitrarily low or high blocks. -/
theorem honzikFiniteGrid_log (n : ℕ) :
    ∃ D : ℝ,0 < D ∧ ∀ {Q : Type} [Fintype Q] (s : Finset Q) (hsQ : s=Finset.univ) (hne : s.Nonempty)
      (a : Q→Fin n→ℝ) (ha : ∀ q i,0 ≤ a q i) (hs : ∀ q,∑ i,a q i=1)
      (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ q,ActualMikhlinCondition n A (m q))
      (J : Finset (Fin n→ℤ)) (σ : ℝ) (hσ : σ=1∨σ=(-1))
      (w : (Fin n→ℤ)→DInput n) (hw : ∀ j ∈ J,Integrable (w j))
      (hw2 : ∀ j ∈ J,MemLp (w j) 2 volume) (hS : ∀ j ∈ J,∀ ξ ∉ honzikGridBox j σ,w j ξ=0),
        honzikFamilyEnergy s hne (fun q=>𝓕⁻
          (fun ξ=>∑ j ∈ J,m q (honzikSimplexForm (a q) ξ)*w j ξ)) ≤
        ENNReal.ofReal (D*A^2*(Real.log (2+(s.card:ℝ)))^n)*
          (∑ j ∈ J,ENNReal.ofReal (∫ ξ,‖w j ξ‖^2)) := by
  obtain ⟨D,hD,hBound⟩ := honzikFiniteGrid_energy n
  let K := (24/Real.log 2 : ℝ)
  have hK : 0 < K := by dsimp [K]; have := Real.log_pos (show 1 < (2:ℝ) by norm_num); positivity
  refine ⟨D*K^n,by positivity,?_⟩
  intro Q inst s hsQ hne a ha hs A m hm J σ hσ w hw hw2 hS
  obtain ⟨M,hM⟩ := honzikGrid_root_exists J
  let W (q : Q) (ξ : DVec n) := ∑ j ∈ J,m q (honzikSimplexForm (a q) ξ)*w j ξ
  have hσ0 : σ≠0 := by rcases hσ with rfl|rfl <;> norm_num
  have hI (q : Q) : Integrable (W q) := integrable_finsetSum _
      (fun j hj=>honzikBlockDensity_integrable (ha q) (hs q) (honzikGridScale_pos j) hσ0 (hm q) _ (hw j hj) (hS j hj))
  let v : Fin n→DVec n := fun i=>EuclideanSpace.single i 1
  let L : Fin n→ℝ := fun _=>(2:ℝ)^M
  let ds := List.ofFn (fun i : Fin n=>(v i,L i))
  have hds : ∀ d ∈ ds,0 < d.2 := by
    intro d hd
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hd
    rw [← hi]
    exact zpow_pos (by norm_num : 0 < (2:ℝ)) _
  have HP := honzikProduct_logEnergy s hne ds hds (fun q=>𝓕⁻ (W q))
    (fun q=>honzikInverse_continuous (hI q))
  have HE := honzikProductEnergy_inverse s hne n v L (fun _=>by dsimp [L]; positivity) W hI
  have hEE : honzikProductEnergy s hne ds (fun q=>𝓕⁻ (W q)) =
      ∑' k : Fin n→ℕ,honzikFamilyEnergy s hne (fun q=>𝓕⁻ (fun ξ=>honzikGridPhase M k ξ*W q ξ)) := by
    rw [show ds=List.ofFn (fun i : Fin n=>(v i,L i)) by rfl,HE]
    simp_rw [show ∀ (k : Fin n→ℕ) (ξ : DVec n),
      (∏ i : Fin n,honzikPhaseChoice (L i) (k i) (inner ℝ ξ (v i)))=honzikGridPhase M k ξ from
        fun k ξ=>honzikGridPhase_coordinate M k ξ]
  rw [hEE,show ds.length=n by simp [ds]] at HP
  have HH := HP.trans (mul_le_mul_right (hBound s hsQ hne a ha hs A m hm J M hM σ hσ w hw hw2 hS) _)
  have hLog : 0 ≤ Real.log (2+(s.card:ℝ)) := Real.log_nonneg (by linarith [show 0 ≤ (s.card:ℝ) by positivity])
  refine HH.trans_eq ?_
  rw [← ENNReal.ofReal_pow (mul_nonneg hK.le hLog),← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow]
  ring

end
end R411


end

/-! ## R411.HonzikWholeSimplex -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

def honzikOrthant {n : ℕ} (σ : ℝ) : Set (DVec n) := {ξ | ∀ i,0 < ξ i/σ}

lemma honzikOrthant_measurable {n : ℕ} (σ : ℝ) : MeasurableSet (honzikOrthant (n:=n) σ) := by
  rw [show honzikOrthant (n:=n) σ=⋂ i : Fin n,{ξ : DVec n|0 < ξ i/σ} by ext ξ; simp [honzikOrthant]]
  exact MeasurableSet.iInter (fun i=>measurableSet_lt measurable_const ((EuclideanSpace.proj i).continuous.div_const _).measurable)

lemma honzikGridBox_iff {n : ℕ} {j : Fin n→ℤ} {σ : ℝ} (ξ : DVec n) :
    ξ ∈ honzikGridBox j σ ↔
      ξ ∈ honzikOrthant σ ∧ ∀ i,Int.log 2 (ξ i/σ)=j i := by
  constructor
  · intro h
    have hP (i : Fin n) : (2:ℝ)^(j i) ≤ ξ i/σ ∧ ξ i/σ < (2:ℝ)^(j i+1) := by
      have H := h i
      change 1 ≤ ξ i/(σ*honzikGridScale j i) ∧ ξ i/(σ*honzikGridScale j i) < 2 at H
      rw [← div_div] at H
      have h0 := honzikGridScale_pos j i
      have h1 := (le_div_iff₀ h0).1 H.1
      have h2 := (div_lt_iff₀ h0).1 H.2
      rw [one_mul] at h1
      rw [zpow_add₀ (by norm_num),zpow_one,mul_comm]
      exact ⟨h1,h2⟩
    have hO (i : Fin n) : 0 < ξ i/σ := (zpow_pos (by norm_num : (0:ℝ) < 2) _).trans_le (hP i).1
    refine ⟨hO,?_⟩
    intro i
    have H1 := (Int.zpow_le_iff_le_log (by norm_num : 1<(2:ℕ)) (hO i)).1 (hP i).1
    have H2 := (Int.lt_zpow_iff_log_lt (by norm_num : 1<(2:ℕ)) (hO i)).1 (hP i).2
    omega
  · rintro ⟨hO,hJ⟩ i
    have h1 := Int.zpow_log_le_self (by norm_num : 1<(2:ℕ)) (hO i)
    have h2 := Int.lt_zpow_succ_log_self (by norm_num : 1<(2:ℕ)) (ξ i/σ)
    rw [hJ i] at h1 h2
    change 1 ≤ ξ i/(σ*honzikGridScale j i) ∧ ξ i/(σ*honzikGridScale j i) < 2
    rw [← div_div]
    constructor
    · apply (le_div_iff₀ (honzikGridScale_pos j i)).2
      simpa [honzikGridScale] using! h1
    · apply (div_lt_iff₀ (honzikGridScale_pos j i)).2
      rw [zpow_add₀ (by norm_num),zpow_one,mul_comm] at h2
      exact h2

lemma honzikGridBox_unique {n : ℕ} {j j' : Fin n→ℤ} {σ : ℝ} {ξ : DVec n}
    (h1 : ξ ∈ honzikGridBox j σ) (h2 : ξ ∈ honzikGridBox j' σ) : j=j' := by
  funext i
  exact ((honzikGridBox_iff ξ).1 h1).2 i |>.symm.trans (((honzikGridBox_iff ξ).1 h2).2 i)

lemma honzikGridBox_measurable {n : ℕ} (j : Fin n→ℤ) {σ : ℝ} (hσ : σ≠0) :
    MeasurableSet (honzikGridBox j σ) := by
  unfold honzikGridBox
  rw [honzikScaledBox_preimage _ (honzikGridScale_pos j) hσ]
  exact (honzikUnitBox_measurable n).preimage (ContinuousLinearEquiv.continuous _).measurable

lemma honzikGridBox_finite {n : ℕ} (j : Fin n→ℤ) {σ : ℝ} (hσ : σ≠0) :
    volume (honzikGridBox j σ) < ⊤ := by
  unfold honzikGridBox
  rw [honzikScaledBox_preimage _ (honzikGridScale_pos j) hσ]
  let B := honzikDiagonal (fun i=>(σ*honzikGridScale j i)⁻¹)
    (fun i=>inv_ne_zero (mul_ne_zero hσ (honzikGridScale_pos j i).ne'))
  change volume (B⁻¹' honzikUnitBox n) < ⊤
  rw [← Measure.map_apply B.continuous.measurable (honzikUnitBox_measurable n),actualLinearChange_map]
  simp only [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (honzikUnitBox_finite n)

def honzikGridUnion {n : ℕ} (J : Finset (Fin n→ℤ)) (σ : ℝ) : Set (DVec n) :=
  {ξ | ∃ j ∈ J,ξ ∈ honzikGridBox j σ}

lemma honzikGridUnion_measurable {n : ℕ} (J : Finset (Fin n→ℤ)) {σ : ℝ} (hσ : σ≠0) :
    MeasurableSet (honzikGridUnion J σ) := by
  rw [show honzikGridUnion J σ=⋃ j : {j //j ∈ J},honzikGridBox j.val σ by ext ξ; simp [honzikGridUnion]]
  exact MeasurableSet.iUnion (fun j=>honzikGridBox_measurable j.val hσ)

lemma honzikGridUnion_subset_orthant {n : ℕ} (J : Finset (Fin n→ℤ)) (σ : ℝ) :
    honzikGridUnion J σ ⊆ honzikOrthant σ := by
  intro ξ h
  obtain ⟨j,hj,hξ⟩ := h
  exact ((honzikGridBox_iff ξ).1 hξ).1

def honzikGridCut (n N : ℕ) : Finset (Fin n→ℤ) :=
  Fintype.piFinset (fun _=>Finset.Icc (-(N:ℤ)) (N:ℤ))

lemma honzikGridCut_eventual {n : ℕ} (j : Fin n→ℤ) :
    ∀ᶠ N : ℕ in atTop,j ∈ honzikGridCut n N := by
  let M := ∑ i : Fin n,(j i).natAbs
  filter_upwards [eventually_ge_atTop M] with N hN
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  have hM : (j i).natAbs≤M := Finset.single_le_sum (f:=fun i=>(j i).natAbs) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  have H := hM.trans hN
  rcases Int.natAbs_eq (j i) with h|h <;> omega

lemma honzikGridUnion_eventual {n : ℕ} {σ : ℝ} {ξ : DVec n} (hξ : ξ ∈ honzikOrthant σ) :
    ∀ᶠ N : ℕ in atTop,ξ ∈ honzikGridUnion (honzikGridCut n N) σ := by
  let j (i : Fin n) := Int.log 2 (ξ i/σ)
  have hj : ξ ∈ honzikGridBox j σ := (honzikGridBox_iff ξ).2 ⟨hξ,fun _=>rfl⟩
  filter_upwards [honzikGridCut_eventual j] with N hN
  exact ⟨j,hN,hj⟩

lemma honzikGrid_indicator_sum {n : ℕ} (J : Finset (Fin n→ℤ)) (σ : ℝ)
    {Z : Type*} [AddCommMonoid Z] (f : DVec n→Z) (ξ : DVec n) :
    ∑ j ∈ J,(honzikGridBox j σ).indicator f ξ = (honzikGridUnion J σ).indicator f ξ := by
  by_cases h : ξ ∈ honzikGridUnion J σ
  · obtain ⟨j,hj,hξ⟩ := h
    rw [indicator_of_mem (show ξ ∈ honzikGridUnion J σ from ⟨j,hj,hξ⟩),Finset.sum_eq_single_of_mem j hj,indicator_of_mem hξ]
    intro j' hj' hneq
    exact indicator_of_notMem (fun h'=>hneq (honzikGridBox_unique h' hξ)) _
  · rw [indicator_of_notMem h]
    exact Finset.sum_eq_zero (fun j hj=>indicator_of_notMem (fun hξ=>h ⟨j,hj,hξ⟩) _)

lemma honzikGrid_density_integrable {n : ℕ} (j : Fin n→ℤ) {σ : ℝ} (hσ : σ≠0) (u : ActualL2 n) :
    Integrable ((honzikGridBox j σ).indicator (fun ξ=>actualFourierL2 n u ξ)) := by
  rw [integrable_indicator_iff (honzikGridBox_measurable j hσ)]
  letI : IsFiniteMeasure (volume.restrict (honzikGridBox j σ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact honzikGridBox_finite j hσ⟩
  exact ((Lp.memLp (actualFourierL2 n u)).restrict _).integrable (by norm_num)

lemma honzikGrid_density_sq_sum {n : ℕ} (J : Finset (Fin n→ℤ)) {σ : ℝ} (hσ : σ≠0) (u : ActualL2 n) :
    ∑ j ∈ J,ENNReal.ofReal (∫ ξ,‖(honzikGridBox j σ).indicator (fun ξ=>actualFourierL2 n u ξ) ξ‖^2) ≤
      ENNReal.ofReal (‖u‖^2) := by
  let F (ξ : DVec n) := ‖actualFourierL2 n u ξ‖^2
  have hF : Integrable F := (Lp.memLp (actualFourierL2 n u)).integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have hG (j : Fin n→ℤ) : (fun ξ=>‖(honzikGridBox j σ).indicator (fun ξ=>actualFourierL2 n u ξ) ξ‖^2)=
      (honzikGridBox j σ).indicator F := by
    funext ξ
    by_cases h : ξ ∈ honzikGridBox j σ <;> simp [indicator_apply,h,F]
  simp_rw [hG]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj=>integral_nonneg (fun ξ=>by
    by_cases h : ξ ∈ honzikGridBox j σ <;> simp [indicator_apply,h,F,sq_nonneg]))]
  apply ENNReal.ofReal_le_ofReal
  rw [← (actualFourierL2 n).norm_map,actualL2_norm_sq_integral,← integral_finsetSum _
    (fun j hj=>hF.indicator (honzikGridBox_measurable j hσ))]
  apply integral_mono (integrable_finsetSum _ (fun j hj=>hF.indicator (honzikGridBox_measurable j hσ))) hF
  intro ξ
  dsimp only
  rw [honzikGrid_indicator_sum]
  by_cases h : ξ ∈ honzikGridUnion J σ <;> simp [indicator_apply,h,F,sq_nonneg]

lemma honzikForm_orthant_nonzero {n : ℕ} {a : Fin n→ℝ} (ha : ∀ i,0 ≤ a i)
    (hs : ∑ i,a i=1) {σ : ℝ} (hσ : σ≠0) {ξ : DVec n} (hξ : ξ ∈ honzikOrthant σ) :
    honzikSimplexForm a ξ≠0 := by
  have H := honzikScaleMass_pos a (fun i=>ξ i/σ) ha hs hξ
  rw [show (∑ i,a i*(ξ i/σ))=honzikSimplexForm a ξ/σ by
    rw [honzikSimplexForm_apply,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    ring] at H
  intro h
  rw [h,zero_div] at H
  exact (lt_irrefl _ H)

def honzikRestrictedSymbol {n : ℕ} (R : Set (DVec n)) (hR : MeasurableSet R)
    (a : Fin n→ℝ) (ha : ∀ i,0 ≤ a i) (hs : ∑ i,a i=1)
    (σ : ℝ) (hσ : σ≠0) (hRO : R ⊆ honzikOrthant σ)
    (A : ℝ) (m : ℝ→ℂ) (hm : ActualMikhlinCondition n A m) : ActualSymbol n where
  m := R.indicator (fun ξ=>m (honzikSimplexForm a ξ))
  C := A
  measurable := (hm.1.comp (honzikSimplexForm a).continuous.measurable).indicator hR
  bound ξ := by
    have h0 : 0 ≤ A := by
      have H := hm.2.2.2 0 (Nat.zero_le _) 1 (by norm_num)
      exact (norm_nonneg (m 1)).trans (by simpa using! H)
    by_cases hξ : ξ ∈ R
    · rw [indicator_of_mem hξ]
      have H := hm.2.2.2 0 (Nat.zero_le _) (honzikSimplexForm a ξ) (honzikForm_orthant_nonzero ha hs hσ (hRO hξ))
      simpa using! H
    · rw [indicator_of_notMem hξ,norm_zero]
      exact h0

/-- The genuine all-L² single-orthant simplex multiplier estimate, with
log^{n/2} family-size dependence. This closes the paper-specific analytic
receiver without assuming the general Honzík theorem. -/
theorem honzikOrthantFamily (n : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ {Q : Type} [Fintype Q]
      (a : Q→Fin n→ℝ) (ha : ∀ q i,0 ≤ a q i) (hs : ∀ q,∑ i,a q i=1)
      (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ q,ActualMikhlinCondition n A (m q))
      (σ : ℝ) (hσ : σ=1 ∨ σ=(-1)) (u : ActualL2 n),
       let R := honzikOrthant (n:=n) σ
       let T (q : Q) := honzikRestrictedSymbol R (honzikOrthant_measurable σ) (a q) (ha q) (hs q)
         σ (show σ≠0 by rcases hσ with rfl|rfl <;> norm_num) (fun _ h=>h) A (m q) (hm q)
       actualOutputLp 2 (fun x=>⨆ q : Q,‖actualFourierMultiplier (T q) u x‖ₑ) ≤
        ENNReal.ofReal (C*A*(Real.log (2+(Fintype.card Q:ℝ)))^((n:ℝ)/2))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨D,hD,hBound⟩ := honzikFiniteGrid_log n
  refine ⟨Real.sqrt D,Real.sqrt_pos.2 hD,?_⟩
  intro Q inst a ha hs A m hm σ hσ u R T
  have hσ0 : σ≠0 := by rcases hσ with rfl|rfl <;> norm_num
  by_cases hQ : Nonempty Q
  · let s : Finset Q := Finset.univ
    have hNE : s.Nonempty := Finset.univ_nonempty_iff.2 hQ
    let J (N : ℕ) := honzikGridCut n N
    let w (j : Fin n→ℤ) := (honzikGridBox j σ).indicator (fun ξ=>actualFourierL2 n u ξ)
    let Tn (N : ℕ) (q : Q) := honzikRestrictedSymbol (honzikGridUnion (J N) σ)
      (honzikGridUnion_measurable (J N) hσ0) (a q) (ha q) (hs q) σ hσ0
      (honzikGridUnion_subset_orthant (J N) σ) A (m q) (hm q)
    have hA : 0 ≤ A := (T hQ.some).C_nonneg
    have hw (j : Fin n→ℤ) : Integrable (w j) := honzikGrid_density_integrable j hσ0 u
    have hw2 (j : Fin n→ℤ) : MemLp (w j) 2 volume :=
      (Lp.memLp (actualFourierL2 n u)).indicator (honzikGridBox_measurable j hσ0).nullMeasurableSet
    have hS (j : Fin n→ℤ) (ξ : DVec n) (hξ : ξ ∉ honzikGridBox j σ) : w j ξ=0 :=
      indicator_of_notMem hξ _
    have hEq (N : ℕ) (q : Q) (ξ : DVec n) :
        (∑ j ∈ J N,m q (honzikSimplexForm (a q) ξ)*w j ξ) =
          (Tn N q).m ξ*actualFourierL2 n u ξ := by
      rw [← Finset.mul_sum]
      unfold w
      rw [honzikGrid_indicator_sum]
      unfold Tn honzikRestrictedSymbol
      simp only
      by_cases hξ : ξ ∈ honzikGridUnion (J N) σ <;> simp [indicator_apply,hξ]
    have hInv (N : ℕ) (q : Q) :
        (𝓕⁻ (fun ξ=>∑ j ∈ J N,m q (honzikSimplexForm (a q) ξ)*w j ξ)) =ᵐ[volume]
          actualFourierMultiplier (Tn N q) u := by
      have hI : Integrable (fun ξ=>∑ j ∈ J N,m q (honzikSimplexForm (a q) ξ)*w j ξ) :=
        integrable_finsetSum _ (fun j hj=>honzikBlockDensity_integrable (ha q) (hs q)
          (honzikGridScale_pos j) hσ0 (hm q) (w j) (hw j) (hS j))
      have hL2 : MemLp (fun ξ=>∑ j ∈ J N,m q (honzikSimplexForm (a q) ξ)*w j ξ) 2 volume := by
        simp_rw [hEq]
        exact actualSymbol_mul_memLp (Tn N q) (actualFourierL2 n u)
      have H := honzikInverse_ae hI hL2
      have hEqL : hL2.toLp _ = actualSymbolMul (Tn N q) (actualFourierL2 n u) := by
        apply Lp.ext
        filter_upwards [hL2.coeFn_toLp,actualSymbolMul_ae (Tn N q) (actualFourierL2 n u)] with ξ h1 h2
        rw [h1,h2,hEq]
      rw [hEqL] at H
      exact H
    let C := Real.sqrt D*A*(Real.log (2+(Fintype.card Q:ℝ)))^((n:ℝ)/2)
    have hlog : 0 ≤ Real.log (2+(Fintype.card Q:ℝ)) := Real.log_nonneg (by linarith [show 0 ≤ (Fintype.card Q:ℝ) by positivity])
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hFinite (N : ℕ) : actualOutputLp 2 (actualFamilyMax (fun q=>actualFourierMultiplier (Tn N q) u))
        ≤ ENNReal.ofReal C*ENNReal.ofReal ‖u‖ := by
      have H := hBound s rfl hNE a ha hs A m hm (J N) σ hσ w (fun j hj=>hw j)
          (fun j hj=>hw2 j) (fun j hj=>hS j)
      have hL : honzikFamilyEnergy s hNE (fun q=>𝓕⁻ (fun ξ=>∑ j ∈ J N,m q (honzikSimplexForm (a q) ξ)*w j ξ)) =
          ∫⁻ x,(actualFamilyMax (fun q=>actualFourierMultiplier (Tn N q) u) x)^2 := by
        unfold honzikFamilyEnergy actualFamilyMax
        apply lintegral_congr_ae
        filter_upwards [ae_all_iff.mpr (hInv N)] with x hx
        simp_rw [hx]
        exact honzikMaxSq_iSup hNE _
      rw [hL,show (s.card:ℝ)=(Fintype.card Q:ℝ) by simp [s]] at H
      have HH := H.trans (mul_le_mul_right (honzikGrid_density_sq_sum (J N) hσ0 u) _)
      have hLogPow : ((Real.log (2+(Fintype.card Q:ℝ)))^((n:ℝ)/2))^2 =
          (Real.log (2+(Fintype.card Q:ℝ)))^n := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hlog,show (↑(2:ℕ):ℝ)=2 by norm_num,show (n:ℝ)/2*(2:ℝ)=n by ring,Real.rpow_natCast]
      have hCP : C^2=D*A^2*(Real.log (2+(Fintype.card Q:ℝ)))^n := by
        unfold C
        rw [mul_pow,mul_pow,Real.sq_sqrt hD.le,hLogPow]
      rw [← hCP,ENNReal.ofReal_pow hC,ENNReal.ofReal_pow (norm_nonneg u),← mul_pow] at HH
      have HT := ENNReal.rpow_le_rpow HH (show 0 ≤ (1/2:ℝ) by norm_num)
      rw [← ENNReal.rpow_natCast _ 2,← ENNReal.rpow_mul] at HT
      norm_num at HT
      simpa [actualOutputLp,ENNReal.rpow_ofNat] using! HT
    have hConv (q : Q) : Tendsto (fun N=>actualFourierMultiplier (Tn N q) u) atTop
        (nhds (actualFourierMultiplier (T q) u)) := by
      apply actualMultiplier_tendsto_of_symbols _ _ A hA (fun _=>le_rfl) le_rfl
      filter_upwards with ξ
      by_cases hξ : ξ ∈ R
      · have H := honzikGridUnion_eventual (show ξ ∈ honzikOrthant σ from hξ)
        exact tendsto_const_nhds.congr' (H.mono (fun N hN=>by
          dsimp [Tn,T,honzikRestrictedSymbol]
          rw [indicator_of_mem hN,indicator_of_mem hξ]))
      · have H (N : ℕ) : ξ ∉ honzikGridUnion (J N) σ :=
          fun h=>hξ (honzikGridUnion_subset_orthant (J N) σ h)
        exact tendsto_const_nhds.congr' (Eventually.of_forall (fun N=>by
          dsimp [Tn,T,honzikRestrictedSymbol]
          rw [indicator_of_notMem (H N),indicator_of_notMem hξ]))
    exact actualFamily_bound_closed (fun N q=>actualFourierMultiplier (Tn N q) u)
      (fun q=>actualFourierMultiplier (T q) u) hConv _ hFinite
  · letI : IsEmpty Q := not_nonempty_iff.mp hQ
    simp [actualOutputLp]

end
end R411


end

/-! ## R411.HonzikPaperAssembly -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma honzikSymbolSum {n : ℕ} (s p m : ActualSymbol n) (h : ∀ ξ,s.m ξ=p.m ξ+m.m ξ)
    (u : ActualL2 n) : actualFourierMultiplier s u=actualFourierMultiplier p u+actualFourierMultiplier m u := by
  apply (actualFourierL2 n).injective
  rw [map_add]
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae s u,actualFourierMultiplier_freq_ae p u,
    actualFourierMultiplier_freq_ae m u,Lp.coeFn_add (actualFourierL2 n (actualFourierMultiplier p u)) (actualFourierL2 n (actualFourierMultiplier m u))] with ξ hs hp hm ha
  rw [hs,ha,Pi.add_apply,hp,hm,h,add_mul]

theorem honzikBothOrthants (n : ℕ) (hn : 0<n) :
    ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q]
      (a : Q→Fin n→ℝ) (ha : ∀ q i,0≤a q i) (hs : ∀ q,∑ i,a q i=1)
      (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ q,ActualMikhlinCondition n A (m q))
      (u : ActualL2 n),
      actualOutputLp 2 (fun x=>⨆ q : Q,‖actualFourierMultiplier
        (actualMarcinkiewiczSymbol A (actualSimplexLocal (a q) (m q))
          (actualSimplexLocal_Marcinkiewicz (ha q) (hs q) (hm q))) u x‖ₑ)≤
        ENNReal.ofReal (C*A*(Real.log (2+(Fintype.card Q:ℝ)))^((n:ℝ)/2))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C,hC,hH⟩:=honzikOrthantFamily n
  refine ⟨2*C,by positivity,?_⟩
  intro Q inst a ha hs A m hm u
  let s (q : Q) := actualMarcinkiewiczSymbol A (actualSimplexLocal (a q) (m q))
      (actualSimplexLocal_Marcinkiewicz (ha q) (hs q) (hm q))
  let p (q : Q) := honzikRestrictedSymbol (honzikOrthant (n:=n) 1) (honzikOrthant_measurable 1)
      (a q) (ha q) (hs q) 1 (by norm_num) (fun _ h=>h) A (m q) (hm q)
  let t (q : Q) := honzikRestrictedSymbol (honzikOrthant (n:=n) (-1)) (honzikOrthant_measurable (-1))
      (a q) (ha q) (hs q) (-1) (by norm_num) (fun _ h=>h) A (m q) (hm q)
  have hSymbol (q : Q) (ξ : DVec n) : (s q).m ξ=(p q).m ξ+(t q).m ξ := by
    have hp : ξ ∈ honzikOrthant 1 ↔ (fun i=>ξ i) ∈ positiveOrthant n := by
      simp [honzikOrthant,positiveOrthant]
    have ht : ξ ∈ honzikOrthant (-1) ↔ (fun i=>ξ i) ∈ negativeOrthant n := by
      simp only [honzikOrthant,negativeOrthant,mem_setOf_eq]
      constructor <;> intro h i <;> have H := h i <;> rw [div_neg,div_one] at * <;> linarith
    have hForm : simplexForm (a q) (fun i=>ξ i)=honzikSimplexForm (a q) ξ := by
      rw [simplexForm_apply,honzikSimplexForm_apply]
    change actualSimplexLocal (a q) (m q) (fun i=>ξ i)=
          (honzikOrthant (n:=n) 1).indicator (fun ξ=>m q (honzikSimplexForm (a q) ξ)) ξ+
          (honzikOrthant (n:=n) (-1)).indicator (fun ξ=>m q (honzikSimplexForm (a q) ξ)) ξ
    unfold actualSimplexLocal
    rw [hForm]
    simp only [mem_union,← hp,← ht]
    by_cases h1 : ξ ∈ honzikOrthant 1
    · have h2 : ξ ∉ honzikOrthant (-1) := by
        intro h
        have H1 := (hp.mp h1) ⟨0,hn⟩
        have H2 := (ht.mp h) ⟨0,hn⟩
        exact (lt_asymm H1 H2)
      simp [h1,h2,indicator_of_mem,indicator_of_notMem]
    · by_cases h2 : ξ ∈ honzikOrthant (-1)
      · simp [h1,h2,indicator_of_mem,indicator_of_notMem]
      · simp [h1,h2,indicator_of_mem,indicator_of_notMem]
  let F (q : Q) := actualFourierMultiplier (s q) u
  let P (q : Q) := actualFourierMultiplier (p q) u
  let T (q : Q) := actualFourierMultiplier (t q) u
  have hEq (q : Q) : F q=P q+T q := honzikSymbolSum _ _ _ (hSymbol q) u
  have hB : ∀ᵐ x : DVec n ∂volume,actualFamilyMax F x≤actualFamilyMax P x+actualFamilyMax T x := by
    filter_upwards [ae_all_iff.mpr (fun q : Q=>Lp.coeFn_add (P q) (T q))] with x hx
    unfold actualFamilyMax
    apply iSup_le
    intro q
    rw [hEq q,hx q,Pi.add_apply]
    exact (enorm_add_le (P q x) (T q x)).trans (add_le_add
      (le_iSup (fun a : Q=>‖P a x‖ₑ) q) (le_iSup (fun a : Q=>‖T a x‖ₑ) q))
  have Hmono : actualOutputLp 2 (actualFamilyMax F)≤actualOutputLp 2 (actualFamilyMax P+actualFamilyMax T) := by
    unfold actualOutputLp
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply lintegral_mono_ae
    filter_upwards [hB] with x hx
    exact ENNReal.rpow_le_rpow hx (by norm_num)
  have Hadd : actualOutputLp 2 (actualFamilyMax P+actualFamilyMax T)≤actualOutputLp 2 (actualFamilyMax P)+actualOutputLp 2 (actualFamilyMax T) :=
    ENNReal.lintegral_Lp_add_le (actualFamilyMax_measurable P).aemeasurable (actualFamilyMax_measurable T).aemeasurable (by norm_num)
  have H1 := hH a ha hs A m hm 1 (Or.inl rfl) u
  have H2 := hH a ha hs A m hm (-1) (Or.inr rfl) u
  have H := Hmono.trans (Hadd.trans (add_le_add H1 H2))
  let K := C*A*(Real.log (2+(Fintype.card Q:ℝ)))^((n:ℝ)/2)
  change actualOutputLp 2 (actualFamilyMax F)≤_
  convert H using 1
  rw [show 2*C*A*(Real.log (2+(Fintype.card Q:ℝ)))^((n:ℝ)/2)=2*K by unfold K; ring,
     ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),ENNReal.ofReal_ofNat,two_mul,add_mul]

theorem actualSimplexLocalFamily_proved {d : ℕ} :
    ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q]
    (z : Fin (d+1)→DVec d) (hz : AffineIndependent ℝ z)
    (lam : Q→Fin (d+1)→ℝ) (hlam : ∀ a i,0≤lam a i) (hsum : ∀ a,∑ i,lam a i=1)
    (A : ℝ) (hA : 0≤A) (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition (d+1) A (m a))
    (u : ActualL2 (d+1)),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier
      (actualSimplexPullback z (lam a) (hlam a) (hsum a) A (m a) (hm a)) u x‖ₑ) ≤
      ENNReal.ofReal (C*A*(Real.log (2+(Fintype.card Q:ℝ)))^(((d+1:ℕ):ℝ)/2))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C,hC,hLocal⟩ := honzikBothOrthants (d+1) (Nat.succ_pos d)
  refine ⟨C,hC,?_⟩
  intro Q inst z hz lam hlam hsum A hA m hm u
  let f (a : Q) := actualSimplexLocal (lam a) (m a)
  have hM (a : Q) : ActualMarcinkiewiczCondition (d+1) A (f a) :=
    actualSimplexLocal_Marcinkiewicz (hlam a) (hsum a) (hm a)
  let s (a : Q) := actualMarcinkiewiczSymbol A (f a) (hM a)
  let B := actualSimplexCoordinates z hz
  have H := actual_symbol_family_coordinate_bound_L2 B s
    (C*A*(Real.log (2+(Fintype.card Q:ℝ)))^(((d+1:ℕ):ℝ)/2)) (by
      have hL : 0≤Real.log (2+(Fintype.card Q:ℝ)) := Real.log_nonneg (by linarith [show 0≤(Fintype.card Q:ℝ) by positivity])
      exact mul_nonneg (mul_nonneg hC.le hA) (Real.rpow_nonneg hL _))
    (hLocal lam hlam hsum A m hm) u
  have hEq (a : Q) : actualFourierMultiplier (actualSimplexPullback z (lam a) (hlam a) (hsum a) A (m a) (hm a)) u =
      actualFourierMultiplier (actualPulledSymbol B (s a)) u := by
    apply actualFourierMultiplier_congr
    intro ξ
    change actualSimplexLocal (lam a) (m a) (fun i=>actualChartEval ξ (z i)) =
      actualSimplexLocal (lam a) (m a) (fun i=>B ξ i)
    unfold B
    simp_rw [actualSimplexCoordinates_apply]
  simp_rw [hEq]
  exact H


theorem actualSimplexUnion_proved {d : ℕ} :
    ∃ C : ℝ,0<C ∧ ∀ {Q S : Type} [Fintype Q] [Fintype S]
    (group : Q→S) (z : S→Fin (d+1)→DVec d) (hz : ∀ s,AffineIndependent ℝ (z s))
    (lam : Q→Fin (d+1)→ℝ) (hlam : ∀ a i,0≤lam a i) (hsum : ∀ a,∑ i,lam a i=1)
    (A : ℝ) (hA : 0≤A) (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition (d+1) A (m a))
    (M : ℝ) (hM : (Fintype.card Q:ℝ)≤M) (u : ActualL2 (d+1)),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier
      (actualSimplexPullback (z (group a)) (lam a) (hlam a) (hsum a) A (m a) (hm a)) u x‖ₑ) ≤
      ENNReal.ofReal (Real.sqrt (Fintype.card S:ℝ)*C*A*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C,hC,hLocal⟩ := actualSimplexLocalFamily_proved (d:=d)
  refine ⟨C,hC,?_⟩
  intro Q S instQ instS group z hz lam hlam hsum A hA m hm M hM u
  let symbols (a : Q) := actualSimplexPullback (z (group a)) (lam a) (hlam a) (hsum a) A (m a) (hm a)
  let K := C*A*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2)
  have hM0 : 0≤M := (Nat.cast_nonneg _).trans hM
  have hLog : 0≤Real.log (2+M) := Real.log_nonneg (by linarith)
  have hK : 0≤K := mul_nonneg (mul_nonneg hC.le hA) (Real.rpow_nonneg hLog _)
  have HB (s : S) (v : ActualL2 (d+1)) :
      actualOutputLp 2 (fun x=>⨆ a : {a : Q //group a=s},‖actualFourierMultiplier (symbols a.val) v x‖ₑ)≤
        ENNReal.ofReal K*ENNReal.ofReal ‖v‖ := by
    have H := hLocal (z s) (hz s) (fun a : {a : Q //group a=s}=>lam a.val)
      (fun a=>hlam a.val) (fun a=>hsum a.val) A hA (fun a=>m a.val) (fun a=>hm a.val) v
    have hc0 : (Fintype.card {a : Q //group a=s}:ℝ)≤(Fintype.card Q:ℝ) := by
      exact_mod_cast Fintype.card_subtype_le (fun a : Q=>group a=s)
    have hc := hc0.trans hM
    have hlog' : Real.log (2+(Fintype.card {a : Q //group a=s}:ℝ))≤Real.log (2+M) :=
      Real.log_le_log (by positivity) (by linarith)
    have hp : (Real.log (2+(Fintype.card {a : Q //group a=s}:ℝ)))^(((d+1:ℕ):ℝ)/2)≤
        (Real.log (2+M))^(((d+1:ℕ):ℝ)/2) :=
      Real.rpow_le_rpow (Real.log_nonneg (by linarith [show 0≤(Fintype.card {a : Q //group a=s}:ℝ) by positivity])) hlog' (by positivity)
    have HE (a : {a : Q //group a=s}) :
      actualFourierMultiplier (symbols a.val) v =
        actualFourierMultiplier (actualSimplexPullback (z s) (lam a.val) (hlam a.val) (hsum a.val) A (m a.val) (hm a.val)) v := by
      apply actualFourierMultiplier_congr
      intro ξ
      unfold symbols
      simp [a.property]
    simp_rw [HE]
    exact H.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp (mul_nonneg hC.le hA))) _)
  have H := actualFamily_union_L2 group symbols K hK HB u
  convert H using 2
  unfold K
  ring


theorem actualMikhlin_chart_bounded_leaves_from_geometry {d b bcap S B : ℕ}
    (hd : 2≤d) (hb : 2≤b) (hcap : 0<bcap) (hS : 0<S) {Ccross : ℝ} (hC : 0<Ccross) :
    ∃ G : ℝ,0<G ∧
    ∀ {Q : Type} [Fintype Q] {I : ℕ→Type} [∀ j,Fintype (I j)]
    (q : ℝ) (J : ℕ) (hq : 1≤q) (hJ : (b:ℝ)^J≤q)
    (y : Q→DVec d)
    (C : ∀ j,I j→Set (DVec d)) (leaf : ∀ j,I j→Bool)
    (par : ∀ j,I (j+1)→I j) (path : Q→∀ j,I j),
    (∀ a j,par j (path a (j+1))=path a j) →
    (∀ a,leaf (J+1) (path a (J+1))=true) →
    ∀ (z : ∀ j,I (j+1)→Fin S→Fin (d+1)→DVec d),
    (∀ j i s,AffineIndependent ℝ (z j i s)) →
    (∀ j i s,leaf (j+1) i=false → ∀ l,z j i s l∈closure (interior (C (j+1) i))) →
    ∀ (tri : Q→ℕ→Fin S) (lam : Q→ℕ→Fin (d+1)→ℝ),
    (∀ a j i,0≤lam a j i) → (∀ a j,∑ i,lam a j i=1) →
    (∀ a j,leaf (j+1) (path a (j+1))=false →
      y a=∑ i,lam a j i • z j (path a (j+1)) (tri a j) i) →
    ∀ (L : ℕ→ℕ),
    (∀ j≤J,∀ ξ,(Finset.univ.filter fun i : I j=>
      ξ∈(if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i))).card≤L j) →
    (∀ j≤J,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤bcap) →
    (∀ j≤J,(L j:ℝ)≤1+Ccross*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))) →
    (∀ j≤J,∀ i : I (j+1),leaf (j+1) i=false→(Fintype.card {a : Q //path a (j+1)=i}:ℝ)≤2*q/(b:ℝ)^j) →
    (∀ j≤J,∀ i : I (j+1),leaf (j+1) i=true → Fintype.card {a : Q //path a (j+1)=i}≤B) →
    ∀ (A : ℝ), 0≤A → ∀ (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition (d+1) A (m a))
    (u : ActualL2 (d+1)),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier
      (actualMikhlinSymbol A (m a) (hm a) (actualChartDirection (y a))) u x‖ₑ)≤
      ENNReal.ofReal (G*A*q^(an (d+1)))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C₀,hC₀,hUnion⟩ := actualSimplexUnion_proved (d:=d)
  obtain ⟨D₀,hD₀,hCost₀⟩ := mikhlin_local_log_cost hd S hC₀
  let D := max D₀ (Real.sqrt (B:ℝ))
  have hD : 1≤D := hD₀.trans (le_max_left _ _)
  have hCost (M : ℝ) (hM : 1≤M) : Real.sqrt (S:ℝ)*C₀*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2)≤D*M^(γ d/2) :=
    (hCost₀ M hM).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _))
  obtain ⟨G,hG,hRec⟩ := actual_symbol_hierarchy_sharp_given_receivers hd hb hcap hC
  refine ⟨G*D,by positivity,?_⟩
  intro Q instQ I instI q J hq hJ y C leaf par path hpath hEnd z hz hVert tri lam hlam hsum hy L hcross hbranch hL hCard hLeafCard A hA m hm u
  let P (j : ℕ) (i : I j) := if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i)
  have hP (j : ℕ) (i : I j) : MeasurableSet (P j i) := by
    unfold P
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
    · exact (actualCrossMask_open (C j i)).measurableSet
  have hroot : ∀ i,P 0 i=univ := by intro i; simp [P]
  have hleaf : ∀ a,P (J+1) (path a (J+1))=∅ := by intro a; simp [P,hEnd a]
  let T (a : Q) := actualMikhlinSymbol A (m a) (hm a) (actualChartDirection (y a))
  let loc (a : Q) (j : ℕ) :=
    if j≤J then
      if leaf (j+1) (path a (j+1)) then T a
      else actualSimplexPullback (z j (path a (j+1)) (tri a j)) (lam a j) (hlam a j) (hsum a j) A (m a) (hm a)
    else zeroActualSymbol (d+1)
  have hloc (a : Q) (j : ℕ) (hj : j≤J) : ∀ᵐ ξ ∂(volume:Measure (DVec (d+1))), ξ∉P (j+1) (path a (j+1)) →
      (T a).m ξ=(loc a j).m ξ := by
    cases H : leaf (j+1) (path a (j+1))
    · have HH := actualMikhlin_simplex_off_cross (z j (path a (j+1)) (tri a j))
        (hVert j _ _ H) (lam a j) (hlam a j) (hsum a j) (y a) (hy a j H) A (m a) (hm a)
      simpa [P,T,loc,hj,H] using! HH
    · simp [loc,hj,H]
  let K (j : ℕ) := if j≤J then D*A*(2*q/(b:ℝ)^j)^(γ d/2) else 0
  have hK (j : ℕ) : 0≤K j := by
    unfold K
    split_ifs
    · have HM : 0≤2*q/(b:ℝ)^j := by positivity
      exact mul_nonneg (mul_nonneg (by linarith) hA) (Real.rpow_nonneg HM _)
    · rfl
  have hLocal (j : ℕ) (i : I (j+1)) (v : ActualL2 (d+1)) :
      actualOutputLp 2 (fun x=>⨆ a : {a : Q //path a (j+1)=i},‖actualFourierMultiplier (loc a.val j) v x‖ₑ)≤
        ENNReal.ofReal (K j)*ENNReal.ofReal ‖v‖ := by
    by_cases hj : j≤J
    · let M := 2*q/(b:ℝ)^j
      have hM : 1≤M := by
        unfold M
        rw [one_le_div (by positivity)]
        have HH := pow_le_pow_right₀ (show 1≤(b:ℝ) by exact_mod_cast (show 1≤b by omega)) hj
        linarith
      have hMP : 1≤M^(γ d/2) := Real.one_le_rpow hM (by linarith [(tree_exponents_order hd).1])
      cases H : leaf (j+1) i
      · have hLm := hUnion (fun a : {a : Q //path a (j+1)=i}=>tri a.val j) (z j i) (hz j i)
          (fun a=>lam a.val j) (fun a=>hlam a.val j) (fun a=>hsum a.val j) A hA
          (fun a=>m a.val) (fun a=>hm a.val) M (hCard j hj i H) v
        have he (a : {a : Q //path a (j+1)=i}) :
            actualFourierMultiplier (loc a.val j) v=actualFourierMultiplier
              (actualSimplexPullback (z j i (tri a.val j)) (lam a.val j) (hlam a.val j) (hsum a.val j) A (m a.val) (hm a.val)) v := by
          simp [loc,hj,a.property,H]
        simp_rw [he]
        refine hLm.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        have Hcost := mul_le_mul_of_nonneg_right (hCost M hM) hA
        simp only [Fintype.card_fin]
        unfold K
        rw [if_pos hj]
        change Real.sqrt (S:ℝ)*C₀*A*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2)≤D*A*M^(γ d/2)
        linarith [show Real.sqrt (S:ℝ)*C₀*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2)*A =
          Real.sqrt (S:ℝ)*C₀*A*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2) by ring,
          show D*M^(γ d/2)*A=D*A*M^(γ d/2) by ring]
      · have he (a : {a : Q //path a (j+1)=i}) : loc a.val j=T a.val := by simp [loc,hj,a.property,H]
        simp_rw [he]
        refine (actualSymbol_bounded_family_bound (hLeafCard j hj i H) (fun a : {a : Q //path a (j+1)=i}=>T a.val) A hA (fun _=>le_rfl) v).trans ?_
        apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        unfold K
        rw [if_pos hj]
        change Real.sqrt (B:ℝ)*A≤D*A*M^(γ d/2)
        exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hA).trans (le_mul_of_one_le_right (mul_nonneg (by linarith) hA) hMP)
    · simp only [loc,if_neg hj,K]
      rw [actualZero_family_bound]
      simp
  have hEnv (j : ℕ) (i : I (j+1)) : ∃ e : ActualL2 (d+1)→ActualRealL2 (d+1),
      (∀ h,‖e h‖≤K j*‖h‖) ∧
      ∀ a : {a : Q //path a (j+1)=i},∀ h,∀ᵐ x : DVec (d+1) ∂volume,
        ‖actualFourierMultiplier (loc a.val j) h x‖≤e h x :=
    actualFamilyEnvelope_of_bound (fun a : {a : Q //path a (j+1)=i}=>loc a.val j) (K j) (hK j) (hLocal j i)
  choose env hEnvNorm hEnvDom using hEnv
  have hDom (a : Q) (j : ℕ) (h : ActualL2 (d+1)) : ∀ᵐ x : DVec (d+1) ∂volume,
      ‖actualFourierMultiplier (loc a j) h x‖≤env j (path a (j+1)) h x :=
    hEnvDom j (path a (j+1)) ⟨a,rfl⟩ h
  have H := hRec q J hq hJ T loc P par hP hroot path hpath hleaf hloc L hcross hbranch hL
    env K (D*A) (mul_nonneg (by linarith) hA) hK
    (fun j hj=>by simp [K,hj]) (fun j _=>hEnvNorm j) hDom u
  change actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (T a) u x‖ₑ) ≤ _
  convert H using 2
  ring


theorem actualMikhlinChartUpper_of_geometry {d : ℕ} (hd : 2≤d)
    (hGeo : ActualMikhlinGeometricDensity d) :
    ActualMikhlinChartUpper d := by
  obtain ⟨b,bcap,S,B,Ccross,hb,hcap,hS,hC,hGeo'⟩ := hGeo
  obtain ⟨G,hG,hT⟩ := actualMikhlin_chart_bounded_leaves_from_geometry (B:=B) hd hb hcap hS hC
  apply actualMikhlinChartUpper_of_dense d G hG
  intro Q instQ q hq hc
  refine ⟨{z : Q→DVec d|Nonempty (ActualMikhlinTreeData d b bcap S B Ccross q Q z)},hGeo' q hq hc,?_⟩
  intro y hy A m hm u
  have D := Classical.choice hy
  letI := D.instI
  rcases isEmpty_or_nonempty Q with h|h
  · haveI := h
    simp [actualOutputLp]
  have hA : 0≤A := (actualMikhlinSymbol A (m (Classical.choice h)) (hm (Classical.choice h))
        (actualChartDirection (y (Classical.choice h)))).C_nonneg
  exact hT q D.J hq D.hJ y D.C D.leaf D.par D.path D.hpath D.hEnd
    D.z D.hz D.hVert D.tri D.lam D.hlam D.hsum D.hy D.L D.hcross D.hbranch D.hL D.hCard D.hLeafCard A hA m hm u


theorem paper_mikhlin_from_geometry
    (hGeo : ∀ d : ℕ,2≤d→ActualMikhlinGeometricDensity d) : PaperMikhlinTheorem :=
  ⟨actualMikhlin_global_upper_from_chart (fun d hd=>actualMikhlinChartUpper_of_geometry hd (hGeo d hd)),
    paper_mikhlin_lower⟩


/-- All exact main conclusions require only the named geometric tree existence
and density theorem. The analytic simplex multipliers are proved internally
with the genuine orthant frequency grids and multi-parameter Haar estimates;
no general Marcinkiewicz maximal theorem is assumed. -/
theorem paper_R411_main_from_one_ingredient
    (hGeom : ∀ d : ℕ,2≤d→ActualSmoothGeometricDensity d) :
    PaperR411MainTheorems := by
  obtain ⟨P⟩ := actualPositiveBandlimitedKernel_exists
  let hLine := paper_line_theorem_from_external_ingredients P facetRadialCutoff actualKatzPlanarBound_proved hGeom
    (fun d _ F=>actualFacetSwitchLocalTheorem_proved d F P) scalarHilbertWeakOne_proved
  exact ⟨hLine,paper_mikhlin_from_geometry
    (fun d hd=>actualMikhlinGeometricDensity_of_smooth (hGeom d hd)),
    paper_thin_from_actual_line hLine⟩

end
end R411

end

/-! ## R411.GeometryFacetConstruction -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1500000

def geometryPolytope {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) : Set (DVec d) :=
  {x | ∀ l,0≤c l+inner ℝ (a l) x}

def geometryFacetNormal {d : ℕ} (a : DVec d) (c : ℝ) : DVec (d+1) :=
  (WithLp.equiv 2 _).symm (Fin.cons c (fun j=>a j))

lemma geometryFacetNormal_ne_zero {d : ℕ} {a : DVec d} (ha : a≠0) (c : ℝ) :
    geometryFacetNormal a c≠0 := by
  intro H
  apply ha
  ext i
  have HH := congrArg (fun v : DVec (d+1)=>v i.succ) H
  change a i=(0:ℝ) at HH
  exact HH

lemma geometryFacetNormal_inner {d : ℕ} (a x : DVec d) (c : ℝ) :
    inner ℝ (geometryFacetNormal a c) (actualChartDirection x)=c+inner ℝ a x := by
  rw [← actualChartEval_eq_inner,EuclideanSpace.inner_eq_star_dotProduct]
  simp [actualChartEval,geometryFacetNormal,dotProduct,mul_comm]

lemma geometryPolytope_closed {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) :
    IsClosed (geometryPolytope a c) := by
  rw [show geometryPolytope a c=⋂ l : Fin F,{x | (0:ℝ)≤c l+inner ℝ (a l) x} by ext x; simp [geometryPolytope]]
  exact isClosed_iInter (fun l=>isClosed_le continuous_const (continuous_const.add (continuous_const.inner continuous_id)))

lemma geometryPolytope_strict_interior {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ)
    (x : DVec d) (hx : ∀ l,0<c l+inner ℝ (a l) x) :
    x∈interior (geometryPolytope a c) := by
  let U := ⋂ l : Fin F,{x : DVec d | 0<c l+inner ℝ (a l) x}
  have hU : IsOpen U := isOpen_iInter_of_finite (fun l=>isOpen_lt continuous_const (continuous_const.add (continuous_const.inner continuous_id)))
  have hSub : U⊆geometryPolytope a c := by
    intro y hy l
    exact ((mem_iInter.mp hy l) : 0<c l+inner ℝ (a l) y).le
  exact (interior_maximal hSub hU) (mem_iInter.mpr hx)

/-- True nearest affine-facet comparison and inner ball for a bounded or
unbounded convex polyhedral cell. The comparison point needs no clipping
or artificial normal and works for points on a facet (radius zero). -/
theorem geometryPolytope_facet {d F : ℕ} (hF : 0<F)
    (a : Fin F→DVec d) (ha : ∀ l,a l≠0) (c : Fin F→ℝ)
    (y : DVec d) (hy : y∈geometryPolytope a c) :
    ∃ s : ℝ,∃ z : DVec d,0≤ s ∧ ‖y-z‖=s ∧
       Metric.ball y s⊆interior (geometryPolytope a c) ∧
       ∃ l : Fin F,inner ℝ (geometryFacetNormal (a l) (c l)) (actualChartDirection z)=0 := by
  let f (l : Fin F) := (c l+inner ℝ (a l) y)/‖a l‖
  have hf (l : Fin F) : 0≤f l := div_nonneg (hy l) (norm_nonneg _)
  have hA (l : Fin F) : 0<‖a l‖ := norm_pos_iff.mpr (ha l)
  letI : Nonempty (Fin F) := ⟨⟨0,hF⟩⟩
  obtain ⟨l,_,hl⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hMin (i : Fin F) : f l≤f i := hl i (Finset.mem_univ i)
  let z := y-(f l/‖a l‖)•a l
  refine ⟨f l,z,hf l,?_,?_,l,?_⟩
  · change ‖y-(y-(f l/‖a l‖)•a l)‖=f l
    rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hf l) (norm_nonneg _))]
    exact div_mul_cancel₀ _ (hA l).ne'
  · intro x hx
    apply geometryPolytope_strict_interior
    intro i
    have hdist : ‖x-y‖<f l := mem_ball.mp hx
    have H := abs_real_inner_le_norm (a i) (x-y)
    have hI : -(‖a i‖*‖x-y‖) ≤ inner ℝ (a i) (x-y) := by
      linarith [(abs_le.mp H).1]
    have hF' : ‖a i‖*f l≤c i+inner ℝ (a i) y := by
      have HH := (le_div_iff₀ (hA i)).mp (hMin i)
      linarith
    have hM := mul_lt_mul_of_pos_left hdist (hA i)
    rw [inner_sub_right] at hI
    linarith
  · rw [geometryFacetNormal_inner]
    change c l+inner ℝ (a l) (y-(f l/‖a l‖)•a l)=0
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    have hn : ‖a l‖≠0 := (hA l).ne'
    have hEq : f l/‖a l‖*‖a l‖^2=c l+inner ℝ (a l) y := by
      dsimp [f]
      field_simp [hn] <;> ring_nf <;> simp
    linarith
end
end R411

end

/-! ## R411.GeometryPolyhedronReceiver -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma geometryPolytope_convex {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) :
    Convex ℝ (geometryPolytope a c) := by
  rw [convex_iff_add_mem]
  intro x hx y hy u v hu hv huv l
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have H1 := mul_nonneg hu (hx l)
  have H2 := mul_nonneg hv (hy l)
  have H3 := congrArg (fun t : ℝ=>t*c l) huv
  nlinarith

/-- The sole remaining tree geometry can be supplied by genuine convex
polyhedra, with an independently bounded number of children and fixed
facet counts, and finite simplex triangulations. All facet normal and
nearest-affine-plane comparisons are constructed rather than hypothesized. -/
structure ActualPolyhedronTreeData (d b bcap S B F : ℕ) (Ccross q : ℝ)
    (Q : Type) [Fintype Q] (y : Q→DVec d) where
  D : ActualMikhlinTreeData d b bcap S B Ccross q Q y
  A : ∀ j,D.I (j+1)→Fin F→DVec d
  c : ∀ j,D.I (j+1)→Fin F→ℝ
  hA : ∀ j i l,A j i l≠0
  hC : ∀ j i,D.leaf (j+1) i=false→D.C (j+1) i=geometryPolytope (A j i) (c j i)

theorem actualSmoothTree_of_polyhedron {d b bcap S B F : ℕ} {Ccross q : ℝ}
    {Q : Type} [Fintype Q] {y : Q→DVec d} (hS : 0<S) (hF : 0<F)
    (P : ActualPolyhedronTreeData d b bcap S B F Ccross q Q y) :
    Nonempty (ActualSmoothTreeGeometry d b bcap S B F Ccross q Q y) := by
  let D := P.D
  have hy (a : Q) (j : ℕ) (hl : D.leaf (j+1) (D.path a (j+1))=false) :
      y a∈closure (interior (D.C (j+1) (D.path a (j+1)))) := by
    let i := D.path a (j+1)
    have hConv : Convex ℝ (D.C (j+1) i) := by
      rw [P.hC j i hl]
      exact geometryPolytope_convex _ _
    rw [D.hy a j hl]
    exact hConv.interior.closure.sum_mem (fun l _=>D.hlam a j l) (D.hsum a j)
      (fun l _=>D.hVert j i (D.tri a j) hl l)
  have hGeom (a : Q) (j : ℕ) :
      ∃ s : ℝ,∃ z : DVec d,0≤ s ∧ ‖y a-z‖=s ∧
        (D.leaf (j+1) (D.path a (j+1))=false→Metric.ball (y a) s⊆interior (D.C (j+1) (D.path a (j+1)))) ∧
        (D.leaf (j+1) (D.path a (j+1))=false→∃ l : Fin F,
           inner ℝ (geometryFacetNormal (P.A j (D.path a (j+1)) l) (P.c j (D.path a (j+1)) l))
             (actualChartDirection z)=0) := by
    let i := D.path a (j+1)
    by_cases hl : D.leaf (j+1) i=false
    · have hC : D.C (j+1) i=geometryPolytope (P.A j i) (P.c j i) := P.hC j i hl
      have hY := hy a j hl
      change y a∈closure (interior (D.C (j+1) i)) at hY
      rw [hC] at hY
      have hY' : y a∈geometryPolytope (P.A j i) (P.c j i) :=
        (closure_minimal interior_subset (geometryPolytope_closed _ _)) hY
      obtain ⟨s,z,hs,hz,hB,hF'⟩ := geometryPolytope_facet hF (P.A j i) (P.hA j i) (P.c j i) (y a) hY'
      exact ⟨s,z,hs,hz,fun _=>by change Metric.ball (y a) s⊆interior (D.C (j+1) i); rw [hC]; exact hB,fun _=>hF'⟩
    · exact ⟨0,y a,le_rfl,by simp,fun h=>False.elim (hl h),fun h=>False.elim (hl h)⟩
  choose s z hS0 hDist hBall hFacet using hGeom
  let δ (a : Q) (j : ℕ) := min 1 (s a j)
  let w (j : ℕ) (i : D.I (j+1)) := D.z j i ⟨0,hS⟩ 0
  let normal (j : ℕ) (i : D.I (j+1)) (l : Fin F) :=
    geometryFacetNormal (P.A j i l) (P.c j i l)
  refine ⟨{
    D:=D
    δ:=δ
    s:=s
    w:=w
    z:=z
    normal:=normal
    hδ0:=fun a j=>le_min (by norm_num) (hS0 a j)
    hδ1:=fun a j=>min_le_left _ _
    hδs:=fun a j=>min_le_right _ _
    hball:=hBall
    hy:=hy
    hw:=fun j i h=>D.hVert j i ⟨0,hS⟩ h 0
    hdist:=fun a j=>by rw [hDist a j]
    hnormal:=fun j i l=>geometryFacetNormal_ne_zero (P.hA j i l) _
    hfacet:=hFacet }⟩

def ActualPolyhedronGeometricDensity (d : ℕ) : Prop :=
  ∃ (b bcap S B F : ℕ) (Ccross : ℝ),2≤b ∧ 0<bcap ∧ 0<S ∧ 0<F ∧ 0<Ccross ∧
    ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ y : Q→DVec d,(∀ a j,|y a j|≤1)→
      y∈closure {z : Q→DVec d|(∀ a j,|z a j|≤2) ∧
        Nonempty (ActualPolyhedronTreeData d b bcap S B F Ccross q Q z)}

theorem actualSmoothGeometricDensity_of_polyhedron {d : ℕ}
    (h : ActualPolyhedronGeometricDensity d) : ActualSmoothGeometricDensity d := by
  obtain ⟨b,bcap,S,B,F,Ccross,hb,hcap,hS,hF,hC,hG⟩:=h
  refine ⟨b,bcap,S,B,F,Ccross,hb,hcap,hC,?_⟩
  intro Q instQ q hq hc y hy
  apply closure_mono _ (hG q hq hc y hy)
  rintro z ⟨hz,⟨P⟩⟩
  exact ⟨hz,actualSmoothTree_of_polyhedron hS hF P⟩
end
end R411

end
