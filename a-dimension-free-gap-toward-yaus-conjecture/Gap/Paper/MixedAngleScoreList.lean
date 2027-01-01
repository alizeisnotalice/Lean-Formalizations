module
public import Gap.Paper.MixedAngleScore
@[expose] public noncomputable section
namespace YauGap.Paper
open MeasureTheory Set Geometry Endpoint Moving Selection Heat Transport Comparison Filter
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff

/-- The M12 score estimate has a universal Gaussian exponent and one
shape constant before the geometry, weight, time, and fraction. -/
theorem lemma_8_4_score {c C : ℝ} (hc : 0 < c) (hcc : c ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (S : CommonPhysicalSources hn p pair s ι), 0 < s →
      ∀ {t : ℝ}, 0 < t → 2*t ≤ S.U →
      (C*Real.exp 2)*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1 →
      ∀ {h : ℝ}, 0 < h → h ≤ 1/2 → ∀ {x : Amb n}, ‖x‖ = Real.sqrt n →
      ∀ j : ℤ, x ∈ dyadicBand s S.scale j t →
      let σ := S.law.restrict (centralBand c C s S.scale t)
      (∫ r in h*t..2*h*t, ∫ y,normalHeatScore A r x y ∂σ) ≤
        K*(s/t)*h^(-(51/100 : ℝ))*Real.exp (-(Real.log 2)^2*(j:ℝ)^2/491520000) :=
  Recovery.actual_common_score_m12 hc hcc

/-- The original finite outer-list quantifiers: even the fractions can
be different in each row, because the bound is the actual uniform
supremum. The weights are arbitrary nonnegative numbers. -/
theorem lemma_8_4_outer_list {ι:Type*}(I:Finset ι)(m K:ι→ℝ)
    (hm:∀i∈I,0≤m i)(hK:∀i∈I,0≤K i)
    {s A₀ B:ℝ}(hs:0≤s)(hA:0≤A₀)
    (hBudget:(∑i∈I,m i*K i)≤B)
    (F:{i//i∈I}→{h:ℝ//h∈Ioc (0:ℝ) 1}→ℝ≥0∞)
    (hF:∀i,(⨆h,F i h)≤ENNReal.ofReal (A₀*s*K i.val)):
    (⨆ h : {i//i∈I}→{h:ℝ//h∈Ioc (0:ℝ) 1},∑i∈I.attach,ENNReal.ofReal (m i.val)*F i (h i))≤ENNReal.ofReal (A₀*s*B):=by
  apply iSup_le
  intro h
  calc
    _≤∑i∈I.attach,ENNReal.ofReal (m i.val)*ENNReal.ofReal (A₀*s*K i.val):=
      Finset.sum_le_sum fun i hi=>mul_le_mul' le_rfl ((le_iSup (F i) (h i)).trans (hF i))
    _=ENNReal.ofReal (A₀*s*(∑i∈I,m i*K i)):=by
      rw [Finset.sum_attach I (fun i=>ENNReal.ofReal (m i)*ENNReal.ofReal (A₀*s*K i))]
      calc
        _=∑i∈I,ENNReal.ofReal ((A₀*s)*(m i*K i)):=by
          apply Finset.sum_congr rfl
          intro i hi
          rw [←ENNReal.ofReal_mul (hm i hi)]
          congr 1
          ring
        _=_:=by rw [←ENNReal.ofReal_sum_of_nonneg (fun i hi=>mul_nonneg (mul_nonneg hA hs) (mul_nonneg (hm i hi) (hK i hi))),Finset.mul_sum]
    _≤_:=ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hBudget (mul_nonneg hA hs))
end YauGap.Paper
