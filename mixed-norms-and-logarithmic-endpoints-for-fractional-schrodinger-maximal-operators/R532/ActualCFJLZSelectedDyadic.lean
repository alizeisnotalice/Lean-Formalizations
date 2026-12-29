module
public import Mathlib.Analysis.Real.Pi.Bounds
public import R532.ActualCFJLZSurvivorPigeonhole
public import R532.ActualCFJLZDyadicPowerBudget
public import R532.ActualCFJLZAncestorCounts

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def BetaFrequencyTree.plusLeft (T:BetaFrequencyTree)(I:FrequencyNode):ℝ:=
  T.center I.1 I.2-6/T.scale I.1
def BetaFrequencyTree.plusRight (T:BetaFrequencyTree)(I:FrequencyNode):ℝ:=
  T.center I.1 I.2+6/T.scale I.1
def BetaFrequencyTree.intervalScore (T:BetaFrequencyTree)(φ:ℝ → ℝ)(h:ℝ → ℂ)(I:FrequencyNode)(z:Plane):ℝ:=
  actualIntervalSup φ h (T.plusLeft I) (T.plusRight I) z
theorem BetaFrequencyTree.plus_width (T:BetaFrequencyTree)(I:FrequencyNode):
    T.plusRight I-T.plusLeft I=12/T.scale I.1:=by unfold BetaFrequencyTree.plusLeft BetaFrequencyTree.plusRight;ring

theorem BetaFrequencyTree.plus_lt (T:BetaFrequencyTree)(I:FrequencyNode):T.plusLeft I<T.plusRight I:=by
  have H:=T.plus_width I
  linarith [div_pos (by norm_num:0<(12:ℝ)) (T.scale_pos I.1)]

theorem BetaFrequencyTree.intervalScore_measurable (T:BetaFrequencyTree)
    (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)(hLp:MemLp h 2 volume)
    (I:FrequencyNode):Measurable (T.intervalScore φ h I):=
  actualIntervalSup_measurable φ h hφ hh hLp (T.plus_lt I).le

theorem BetaFrequencyTree.intervalScore_upper (T:BetaFrequencyTree)
    (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)(hLp:MemLp h 2 volume)
    (hEn:(∫ξ,‖h ξ‖^2) ≤ 1)(I:FrequencyNode)(z:Plane):
    0 ≤ T.intervalScore φ h I z ∧ T.intervalScore φ h I z ≤ 12:=by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  have H:=actualIntervalSup_finite_bound φ h hφ hh hLp (by norm_num:0 ≤ (1:ℝ)) (by simpa using hEn) (T.plus_lt I).le z
  unfold BetaFrequencyTree.intervalScore actualIntervalSup
  have hp:0 ≤ 1/(2*Real.pi)*(T.plusRight I-T.plusLeft I)^(1/2:ℝ):=by positivity [Real.pi_pos,(T.plus_lt I).le]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq (ENNReal.toReal_ofReal hp)).trans (by
    rw [T.plus_width]
    have hW:12/T.scale I.1 ≤ 12:=div_le_self (by norm_num) (T.scale_one_le I.1)
    have hW0:0 ≤ 12/T.scale I.1:=by positivity [T.scale_pos I.1]
    have hroot: (12/T.scale I.1)^(1/2:ℝ) ≤ 12:=by
      apply (Real.rpow_le_rpow hW0 hW (by norm_num)).trans
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(12:ℝ)) (by norm_num: (1/2:ℝ)≤1)).trans_eq (Real.rpow_one _)
    have hd:1/(2*Real.pi) ≤ 1:=by rw [div_le_iff₀ (by positivity [Real.pi_pos])];linarith [Real.pi_gt_three]
    exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans (by simpa using hroot))

def BetaFrequencyTree.plusCell (T:BetaFrequencyTree)(I:FrequencyNode)(n k:ℕ):Set ℝ:=
  dyadicCell (T.plusLeft I) (T.plusRight I) n k
def BetaFrequencyTree.plusCellLo (T:BetaFrequencyTree)(I:FrequencyNode)(n k:ℕ):ℝ:=
  T.plusLeft I+(k:ℝ)*dyadicWidth (T.plusLeft I) (T.plusRight I) n
def BetaFrequencyTree.plusCellHi (T:BetaFrequencyTree)(I:FrequencyNode)(n k:ℕ):ℝ:=
  T.plusLeft I+((k:ℝ)+1)*dyadicWidth (T.plusLeft I) (T.plusRight I) n

theorem BetaFrequencyTree.plusCell_eq (T:BetaFrequencyTree)(I:FrequencyNode)(n k:ℕ):
    T.plusCell I n k=Ico (T.plusCellLo I n k) (T.plusCellHi I n k):=rfl

theorem BetaFrequencyTree.plusCell_width (T:BetaFrequencyTree)(I:FrequencyNode)(n k:ℕ):
    T.plusCellHi I n k-T.plusCellLo I n k=12/(T.scale I.1*(2:ℝ)^n):=by
  unfold BetaFrequencyTree.plusCellHi BetaFrequencyTree.plusCellLo
  rw [show T.plusLeft I+((k:ℝ)+1)*dyadicWidth (T.plusLeft I) (T.plusRight I) n-
    (T.plusLeft I+(k:ℝ)*dyadicWidth (T.plusLeft I) (T.plusRight I) n)=
      dyadicWidth (T.plusLeft I) (T.plusRight I) n by ring]
  unfold dyadicWidth
  rw [T.plus_width,div_div]

theorem BetaFrequencyTree.plusCell_endpoints (T:BetaFrequencyTree)(I:FrequencyNode)(n k:ℕ)(hk:k<2^n):
    T.plusLeft I ≤ T.plusCellLo I n k ∧ T.plusCellLo I n k<T.plusCellHi I n k∧
    T.plusCellHi I n k ≤ T.plusRight I:=by
  let w:=dyadicWidth (T.plusLeft I) (T.plusRight I) n
  have hw:0<w:=dyadicWidth_pos (T.plus_lt I) n
  have hEnd:(2:ℝ)^n*w=T.plusRight I-T.plusLeft I:=by
    unfold w dyadicWidth
    field_simp
  have hK:(k:ℝ)+1≤(2:ℝ)^n:=by exact_mod_cast (show k+1≤2^n by omega)
  unfold BetaFrequencyTree.plusCellLo BetaFrequencyTree.plusCellHi
  change T.plusLeft I ≤ T.plusLeft I+(k:ℝ)*w∧T.plusLeft I+(k:ℝ)*w<T.plusLeft I+((k:ℝ)+1)*w∧_
  refine ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hw.le],by linarith,?_⟩
  linarith only [hEnd,mul_le_mul_of_nonneg_right hK hw.le]

/-- Actual common measurable first dyadic choices and uniform lower
width/amplitude/growth budgets of (2.18), before picking the common
length. All frequency nodes share the same original phase and density. -/
theorem exists_selected_dyadic_codes (ε e:ℝ)(hε:0<ε)(hε2:ε<1/2)
    (hGap:20<100*(1/2-ε))(hGap':100*ε<e):
    ∃C:ℝ,0<C∧
      ∀ᶠK:ℝ in atTop,∀(T:BetaFrequencyTree)
      (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)(hLp:MemLp h 2 volume)
      (hEn:(∫ξ,‖h ξ‖^2) ≤ 1),
      ∃code:FrequencyNode → Plane → ℕ,(∀I,Measurable (code I))∧
      ∀I z,let n:=(Nat.unpair (code I z)).1
      let k:=(Nat.unpair (code I z)).2
      let p:=T.plusCellLo I n k
      let q:=T.plusCellHi I n k
      let P:=physicalIntervalAmplitude φ h z p q
      k<2^n∧
      ∀a₁:ℝ,K^(-20:ℝ) ≤ a₁ → a₁ ≤ T.intervalScore φ h I z →
      K^(-100:ℝ) ≤ q-p∧a₁*K^(-e) ≤ P∧
        (∀c d,p≤c →c≤d →d≤q →physicalIntervalAmplitude φ h z c d ≤ C*(d-c)^ε*P/(q-p)^ε) :=by
  let C:=2/(1-(1/2:ℝ)^ε)
  have hC:0<C:=div_pos (by norm_num) (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hε))
  have hB:0<1/(2*Real.pi):=by positivity [Real.pi_pos]
  have hevent:=dyadic_selected_power_budget ε e (C*12^ε) (1/(2*Real.pi)) hε
    (mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)) hB hGap hGap'
  refine ⟨C,hC,?_⟩
  filter_upwards [hevent,eventually_ge_atTop (1:ℝ)] with K hevent hK T φ h hφ hh hLp hEn
  have hChoice (I:FrequencyNode):=actualSup_dyadic_choice φ h hφ hh hLp (by norm_num:0 ≤ (1:ℝ))
    (by simpa using hEn) (T.plus_lt I) hε hε2
  choose code hM hProp using hChoice
  refine ⟨code,hM,?_⟩
  intro I z
  dsimp
  let n:=(Nat.unpair (code I z)).1
  let k:=(Nat.unpair (code I z)).2
  let w:=dyadicWidth (T.plusLeft I) (T.plusRight I) n
  let P:=physicalIntervalAmplitude φ h z (T.plusCellLo I n k) (T.plusCellHi I n k)
  have hw:0<w:=dyadicWidth_pos (T.plus_lt I) n
  have hww:T.plusCellHi I n k-T.plusCellLo I n k=w:=by
    unfold BetaFrequencyTree.plusCellHi BetaFrequencyTree.plusCellLo w;ring
  have hP:P=physicalDyadicAmplitude φ h (T.plusLeft I) (T.plusRight I) z n k:=rfl
  have H:=hProp I z
  dsimp at H
  refine ⟨H.1,?_⟩
  intro a₁ ha ha'
  have hW: T.plusRight I-T.plusLeft I ≤ 12:=by rw [T.plus_width];exact div_le_self (by norm_num) (T.scale_one_le I.1)
  have hUp:a₁ ≤ C*12^ε*P/w^ε:=by
    apply ha'.trans (H.2.1.trans _)
    change C*(T.plusRight I-T.plusLeft I)^ε*physicalDyadicAmplitude φ h _ _ z n k/w^ε ≤ _
    rw [←hP]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr (T.plus_lt I).le) hW hε.le) hC.le) (norm_nonneg _)) (by positivity)
  have he:=hevent w P a₁ hw (norm_nonneg _) ha hUp (by rw [hP];exact H.2.2.1)
  rw [hww]
  refine ⟨he.1,he.2,?_⟩
  intro c d hc hcd hd
  have hh':=T.plusCell_endpoints I n k H.1
  have HS:=H.2.2.2 c d (hh'.1.trans hc) hcd (hd.trans hh'.2.2)
  exact HS

end R532.CFJLZSelection
