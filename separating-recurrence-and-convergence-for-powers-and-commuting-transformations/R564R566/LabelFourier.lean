module
public import R564R566.TableTensor
public import Mathlib
public import CslibFrontier.Probability.PMF.Expect
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset
namespace PTZ.R564R566

variable {A : Type*} [Fintype A] {p:ℕ} [Fact p.Prime]

def pmfExpectR (w : PMF A) (F : A→ℝ) : ℝ := ∑x,(w x).toReal*F x

def pmfExpectC (w : PMF A) (F : A→ℂ) : ℂ := ∑x,((w x).toReal:ℂ)*F x

theorem pmfExpectR_one (w : PMF A) : pmfExpectR w (fun _=>1)=1 := by
  simp only [pmfExpectR,mul_one]
  exact Cslib.Probability.PMF.sum_toReal w

theorem pmfExpectR_mono (w : PMF A) {F G : A→ℝ} (h:∀x,F x≤G x) : pmfExpectR w F≤pmfExpectR w G :=
  sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg)

theorem pmfExpectR_sum {I : Type*} (w : PMF A) (S : Finset I) (F : I→A→ℝ) :
    pmfExpectR w (fun x=>∑i∈S,F i x)=∑i∈S,pmfExpectR w (F i) := by
  unfold pmfExpectR; simp_rw [mul_sum]; exact sum_comm

theorem pmfExpectR_const (w : PMF A) (c : ℝ) : pmfExpectR w (fun _=>c)=c := by
  unfold pmfExpectR; rw [←sum_mul, Cslib.Probability.PMF.sum_toReal,one_mul]

theorem pmfExpectR_map {B : Type*} [Fintype B] (w : PMF A) (f : A→B) (F : B→ℝ) :
    pmfExpectR (w.map f) F=pmfExpectR w (F∘f) := Cslib.Probability.PMF.sum_map_mul _ _ _

def labelRestricted (w : PMF A) (ℓ : A→ZMod p) (b : ZMod p) (F : A→ℝ) : ℝ :=
  pmfExpectR w (fun x=>if ℓ x=b then F x else 0)

def labelBias (w : PMF A) (ℓ : A→ZMod p) (F : A→ℝ) (c : ZMod p) : ℂ :=
  pmfExpectC w (fun x=>ZMod.stdAddChar (c*ℓ x)*(F x:ℂ))

theorem label_inversion (w : PMF A) (ℓ : A→ZMod p) (b : ZMod p) (F : A→ℝ) :
    (p:ℂ)*(labelRestricted w ℓ b F:ℂ) = ∑ c,ZMod.stdAddChar (-(c*b))*labelBias w ℓ F c := by
  classical
  unfold labelBias pmfExpectC labelRestricted pmfExpectR
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  have h : (∑ c:ZMod p,ZMod.stdAddChar (c*(ℓ a-b))) = if ℓ a=b then (p:ℂ) else 0 := by
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
    simp [sub_eq_zero]
  calc
    _ = (p:ℂ)*((w a).toReal:ℂ)*(if ℓ a=b then (F a:ℂ) else 0) := by split_ifs <;> simp_all <;> ring
    _ = (∑ c:ZMod p,ZMod.stdAddChar (c*(ℓ a-b)))*((w a).toReal:ℂ)*(F a:ℂ) := by rw [h]; split_ifs <;> ring
    _ = _ := by
      simp_rw [sum_mul]
      apply sum_congr rfl; intro c hc
      rw [mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]; ring

theorem labelBias_zero (w : PMF A) (ℓ : A→ZMod p) (F : A→ℝ) :
    labelBias w ℓ F 0=(pmfExpectR w F:ℂ) := by
  simp only [labelBias,pmfExpectC,pmfExpectR,zero_mul,AddChar.map_zero_eq_one,one_mul,Complex.ofReal_sum,Complex.ofReal_mul]

theorem stdChar_norm (x : ZMod p) : ‖ZMod.stdAddChar x‖=1 := by
  simp [ZMod.stdAddChar_apply]

theorem label_condition_error (w : PMF A) (ℓ : A→ZMod p) (b : ZMod p) (F : A→ℝ)
    (ε : ℝ) (hε:0≤ε) (h : ∀ c:ZMod p,c≠0→‖labelBias w ℓ F c‖≤ε) :
    |labelRestricted w ℓ b F - (pmfExpectR w F)/(p:ℝ)|≤ε := by
  classical
  have hp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hI :=label_inversion w ℓ b F
  have hSum := Finset.sum_erase_add (s:=univ) (fun c=>ZMod.stdAddChar (-(c*b))*labelBias w ℓ F c) (mem_univ (0:ZMod p))
  rw [←hSum,zero_mul,neg_zero,AddChar.map_zero_eq_one,one_mul,labelBias_zero] at hI
  have hDiff : (p:ℂ)*((labelRestricted w ℓ b F:ℂ)-((pmfExpectR w F:ℂ)/(p:ℂ))) =
      ∑c∈(univ : Finset (ZMod p)).erase 0,ZMod.stdAddChar (-(c*b))*labelBias w ℓ F c := by
    have hp' : (p:ℂ)≠0 := by exact_mod_cast hp.ne'
    rw [mul_sub, ←mul_div_assoc, mul_div_cancel_left₀ _ hp']
    exact sub_eq_iff_eq_add.mpr hI
  have hn := congrArg norm hDiff
  rw [norm_mul,←Complex.ofReal_natCast,Complex.norm_real,Real.norm_of_nonneg hp.le] at hn
  norm_cast at hn
  have hnorm : ‖∑c∈(univ : Finset (ZMod p)).erase 0,ZMod.stdAddChar (-(c*b))*labelBias w ℓ F c‖≤(p:ℝ)*ε := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,stdChar_norm,one_mul]
    calc
      _ ≤ ∑c∈(univ : Finset (ZMod p)).erase 0,ε := sum_le_sum (fun c hc=>h c (mem_erase.mp hc).1)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; apply mul_le_mul_of_nonneg_right _ hε; exact_mod_cast ((card_erase_le (s:=(univ : Finset (ZMod p))) (a:=0)).trans (by simp))
  apply (le_of_mul_le_mul_left ?_ hp)
  simpa only [←Complex.ofReal_sub,←Complex.ofReal_div,←Complex.ofReal_natCast,Complex.norm_real,Real.norm_eq_abs] using hn.trans_le hnorm

end PTZ.R564R566
