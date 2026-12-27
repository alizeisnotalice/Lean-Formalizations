module
public import R551.ActualTailNorm
public import R551.ActualFinitePlacement
public import Mathlib.Data.Nat.Pairing
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

def stageTest {d : ℕ} (a : ℕ→Space d) (j : ℕ) : Space d→ℂ :=
  fun t => (gaussianTest (a (Nat.unpair j).1) (a (Nat.unpair (Nat.unpair j).2).1) t : ℂ)

def repeatTest (i j n : ℕ) : ℕ := Nat.pair i (Nat.pair j n)

theorem repeatTest_tendsto (i j : ℕ) : Tendsto (repeatTest i j) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun n=>n) _ tendsto_id
  intro n
  unfold repeatTest
  have h1 := Nat.add_le_pair j n
  have h2 := Nat.add_le_pair i (Nat.pair j n)
  omega

theorem stageTest_repeat {d : ℕ} (a : ℕ→Space d) (i j n : ℕ) :
    stageTest a (repeatTest i j n) = fun t => (gaussianTest (a i) (a j) t:ℂ) := by
  unfold stageTest repeatTest
  rw [Nat.unpair_pair,Nat.unpair_pair]

theorem stageTest_memLp {d : ℕ} (a : ℕ→Space d) (j : ℕ) :
    MemLp (stageTest a j) 2 volume :=
  ((gaussianTest _ _).memLp 2 (by norm_num)).ofReal

theorem stageTest_bound {d : ℕ} (a : ℕ→Space d) (j : ℕ) :
    eL2 (stageTest a j) volume ≤ 2*eL2 (gaussianSchwartz d : Space d→ℝ) volume := by
  have hT (c : Space d) :
      eL2 (fun t=> (gaussianTranslate c t:ℂ)) volume=eL2 (gaussianSchwartz d : Space d→ℝ) volume := by
    calc
      _ = eL2 (gaussianTranslate c : Space d→ℝ) volume := by
        unfold eL2
        exact eLpNorm_congr_norm_ae (by fun_prop) (gaussianTranslate c).continuous.aestronglyMeasurable
          (ae_of_all _ (fun t=>Complex.norm_real _))
      _ = _ := by
        have he : (gaussianTranslate c : Space d→ℝ)=fun t=>gaussianSchwartz d (t-c) := by
          funext t
          rw [gaussianTranslate_apply,gaussianSchwartz_apply,realGaussian]
        rw [he,eL2_shift (gaussianSchwartz d).continuous.aestronglyMeasurable]
  unfold stageTest gaussianTest
  simp only [SchwartzMap.add_apply,Complex.ofReal_add]
  let u (t : Space d) := (gaussianTranslate (a (Nat.unpair j).1) t:ℂ)
  let v (t : Space d) := (gaussianTranslate (a (Nat.unpair (Nat.unpair j).2).1) t:ℂ)
  change eL2 (u+v) volume≤_
  calc _ ≤ eL2 u volume+eL2 v volume := eLpNorm_add_le (by norm_num)
    _ = _ := by dsimp [u,v]; rw [hT,hT,two_mul]

def baseGaussianNorm (d : ℕ) : ℝ := (eL2 (gaussianSchwartz d : Space d→ℝ) volume).toReal

theorem baseGaussianNorm_nonneg (d : ℕ) : 0≤baseGaussianNorm d := ENNReal.toReal_nonneg

theorem stageTest_budget {d : ℕ} (a : ℕ→Space d) (j : ℕ) :
    eL2 (stageTest a j) volume≤ENNReal.ofReal (2*baseGaussianNorm d) := by
  have hG := (gaussianSchwartz d).memLp 2 (by norm_num)
  have hfin : eL2 (gaussianSchwartz d : Space d→ℝ) volume≠⊤ := hG.eLpNorm_ne_top
  rw [baseGaussianNorm,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_toReal hfin]
  norm_num
  exact stageTest_bound a j

def stageAllowance (N : ℕ→ℕ) (C η : ℝ) : ℕ→ℝ
  | 0 => η
  | j+1 => min (stageAllowance N C η j/2)
      (stageAllowance N C η j / ((2*(1+N j)*(1+C))*(2*(j+1))))

def stageAmplitude (N : ℕ→ℕ) (C η : ℝ) (j : ℕ) : ℝ :=
  stageAllowance N C η j/(2*(1+N j)*(1+C))

theorem stageAllowance_pos (N : ℕ→ℕ) {C η : ℝ} (hC : 0≤C) (hη : 0<η) (j : ℕ) :
    0<stageAllowance N C η j := by
  induction j with
  | zero => exact hη
  | succ j ih =>
    rw [stageAllowance]
    exact lt_min (by positivity) (by positivity)

theorem stageAmplitude_pos (N : ℕ→ℕ) {C η : ℝ} (hC : 0≤C) (hη : 0<η) (j : ℕ) :
    0<stageAmplitude N C η j := by unfold stageAmplitude; positivity [stageAllowance_pos N hC hη j]

theorem stageAllowance_succ_half (N : ℕ→ℕ) (C η : ℝ) (j : ℕ) :
    stageAllowance N C η (j+1)≤stageAllowance N C η j/2 :=
  min_le_left _ _

theorem stageAllowance_succ_amp (N : ℕ→ℕ) (C η : ℝ) (j : ℕ) :
    stageAllowance N C η (j+1)≤stageAmplitude N C η j/(2*(j+1)) := by
  rw [stageAllowance,stageAmplitude]
  exact (min_le_right _ _).trans_eq (by rw [div_div])

theorem stageAllowance_geometric (N : ℕ→ℕ) (C η : ℝ) (j k : ℕ) :
    stageAllowance N C η (j+k)≤stageAllowance N C η j*(1/2:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,pow_succ]
    exact (stageAllowance_succ_half N C η _).trans (by linarith)

theorem stageAllowance_summable (N : ℕ→ℕ) {C η : ℝ} (hC : 0≤C) (hη : 0<η) (j : ℕ) :
    Summable (fun k => stageAllowance N C η (j+k)) ∧
    (∑' k,stageAllowance N C η (j+k))≤2*stageAllowance N C η j := by
  have hgeom := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1)).mul_left
    (stageAllowance N C η j)
  have h := Summable.of_nonneg_of_le (fun k=>(stageAllowance_pos N hC hη _).le)
    (stageAllowance_geometric N C η j) hgeom
  refine ⟨h,?_⟩
  calc _ ≤ ∑' k,stageAllowance N C η j*(1/2:ℝ)^k := h.tsum_le_tsum (stageAllowance_geometric N C η j) hgeom
    _ = _ := by rw [tsum_mul_left,tsum_geometric_two]; ring

theorem stageAmplitude_coefficient (N : ℕ→ℕ) {C η : ℝ} (hC : 0≤C) (hη : 0<η) (j : ℕ) :
    2*(N j:ℝ)*stageAmplitude N C η j≤stageAllowance N C η j := by
  let D := 2*(1+(N j:ℝ))*(1+C)
  have hD : 0<D := by dsimp [D]; positivity
  have ha := (stageAllowance_pos N hC hη j).le
  change 2*(N j:ℝ)*(stageAllowance N C η j/D)≤_
  rw [←mul_div_assoc,div_le_iff₀ hD]
  calc
    _ ≤ stageAllowance N C η j*D := by
      rw [mul_comm (2*(N j:ℝ))]
      exact mul_le_mul_of_nonneg_left (by dsimp [D]; nlinarith [mul_nonneg (Nat.cast_nonneg (N j)) hC]) ha

theorem stageAmplitude_L2budget (N : ℕ→ℕ) {C η : ℝ} (hC : 0≤C) (hη : 0<η) (j : ℕ) :
    (2*(N j:ℝ)*stageAmplitude N C η j)*C≤stageAllowance N C η j := by
  let D := 2*(1+(N j:ℝ))*(1+C)
  have hD : 0<D := by dsimp [D]; positivity
  have ha := (stageAllowance_pos N hC hη j).le
  change (2*(N j:ℝ)*(stageAllowance N C η j/D))*C≤_
  rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hD]
  calc
    _ = stageAllowance N C η j*(2*(N j:ℝ)*C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by dsimp [D]; nlinarith [mul_nonneg (Nat.cast_nonneg (N j)) hC]) ha

theorem allowance_tail (N : ℕ→ℕ) {C η : ℝ} (hC : 0≤C) (hη : 0<η) (j : ℕ) :
    (∑' k,stageAllowance N C η (j+1+k))≤stageAmplitude N C η j/(j+1) := by
  calc _ ≤ 2*stageAllowance N C η (j+1) := (stageAllowance_summable N hC hη _).2
    _ ≤ 2*(stageAmplitude N C η j/(2*(j+1))) := by gcongr; exact stageAllowance_succ_amp N C η j
    _ = _ := by field_simp

theorem stageRadius_exists (ε : ℕ→ℝ) (hε : ∀ n, 0<ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (j : ℕ) {a : ℝ} (ha : 0<a) :
    ∃ R : ℕ, j≤R ∧ ε R<1 ∧ ε R^(1/(j+1:ℝ))<a/(j+1) := by
  have hp : 0<(1/(j+1:ℝ)) := by positivity
  have h' : Tendsto (fun n=>ε n ^ (1/(j+1:ℝ))) atTop (𝓝 0) := by
    have ht := (Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto.comp hlim
    change Tendsto (fun n=>ε n^(1/(j+1:ℝ))) atTop (𝓝 ((0:ℝ)^(1/(j+1:ℝ)))) at ht
    rw [Real.zero_rpow hp.ne'] at ht
    exact ht
  obtain ⟨R,hR,h1,h2⟩ := ((eventually_ge_atTop j).and
    ((hlim.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))).and
      (h'.eventually (eventually_lt_nhds (by positivity : 0<a/(j+1)))))).exists
  exact ⟨R,hR,h1,h2⟩

end R551
