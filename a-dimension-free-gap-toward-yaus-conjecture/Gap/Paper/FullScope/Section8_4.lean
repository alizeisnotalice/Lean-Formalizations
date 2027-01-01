module
public import Gap.Paper.MixedAngleScore
public import Gap.Paper.MixedAngleScoreList

@[expose] public noncomputable section

namespace YauGap.Paper
section
open YauGap.Recovery
open MeasureTheory Set Geometry Endpoint Moving Selection Heat Transport Comparison Filter Function
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff

/- Original numbered environment 8.4: common_mixed_angles; actual original source declaration YauGap.Paper.lemma_8_4_mixed. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_4_common_mixed_angles.{u}
    {c ci Ci C M₀ R : ℝ}(hc:0<c)(hci:c<ci)(hii:ci≤Ci)(hCi:Ci<C)
    (ha:4*c≤C/96)(hM₀:0≤M₀)(hR:0≤R)
    {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)
    (hF:∀z,|f z|≤1)(hSupp:∀z∉Icc ci Ci,f z=0)
    {Lf:ℝ}(hLf:0≤Lf)(hLd:∀z,|deriv f z|≤Lf) :
    ∃ (D : ℝ→ℝ→ℝ→ℝ) (A₀ : ℝ),0<A₀ ∧ (∀ε b M,0≤D ε b M) ∧
    ∀ {ι:Type u}{n:ℕ}(hn:0<n)(hn₂:2≤n){ρ:Amb n→ℝ}{A:Amb n→End n}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{s T:ℝ}
      (Q:CommonPhysicalSources hn p pair s ι)(B:Transport.Range Q c C T),
      (∀i∈Q.indices,Q.c i≤1) →
      (∀i∈Q.indices,(Q.component i).ε≤1) →
      (∀i∈Q.indices,0<(Q.component i).b) →
      (∀i∈Q.indices,weightedH2Value p (Q.component i).q≠0) →
      (∀i∈Q.indices,∀ᵐx∂weighted ρ,|weightedH2X p pair.1.continuous s (Q.component i).q x|≤(Q.component i).M) →
      ∀ y:ι→RoundDomain n,
      (∀i∈Q.indices,weightedH2Value p (Q.component i).q=weightedH2X p pair.1.continuous s (y i)) →
      ∀ K:ι→ℝ,
      (∀i∈Q.indices,‖weightedH2Value p (Q.component i).q‖^2≤K i) →
      (∀i∈Q.indices,(∫x,⟪A x (roundH2Gradient (Q.component i).u x),roundH2Gradient (Q.component i).u x⟫_ℝ∂weighted ρ)≤9*K i) →
      (∀i∈Q.indices,⟪weightedH2Value p (y i),weightedH2L p A pair.2.1.continuous (y i)⟫_ℝ+
        ⟪weightedH2Value p (Q.component i).q,weightedH2L p A pair.2.1.continuous (Q.component i).q⟫_ℝ≤K i) →
      (∀i∈Q.indices,s*‖roundH2Gradient (y i)‖^2≤K i) →
      T≤1 → 4*cutoffTime T≤Q.U → (2^57:ℝ)*Real.exp 1920000*T^30≤1 →
      C*(2^196:ℝ)*T^36≤1 → (10^9:ℝ)*9≤ -Real.log T → Real.log C≤3*(-Real.log T) →
      (∀ᵐx∂round n,Q.weight x≤M₀) →
      ∀ K₀≥0,
      let d i := D (Q.component i).ε (Q.component i).b (Q.component i).M
      (∑i∈Q.indices,Q.c i*(d i*K i))≤K₀ →
      (∑i∈Q.indices,Real.sqrt (Q.c i)*d i*Real.sqrt (K i))≤Real.sqrt K₀ →
      commonScaleGradientBudget B≤ENNReal.ofReal (R*K₀) →
      ∀ W:Amb n→ℝ,Charge W → W =ᵐ[weighted ρ] Q.weight → raw (ρ*W)=Q.law →
      (⨆ η : {η:ℝ//η∈Ioc (0:ℝ) 1},
        mixedTime T η.val (RoundNormal.angularI n hn ρ A) W W (commonScaleFactor Q (f^2))+
        mixedTime T η.val (RoundNormal.angularIHat n hn ρ A) W W (commonScaleFactor Q (f^2)))≤ENNReal.ofReal (A₀*s*K₀) := by
  first
  | exact YauGap.Paper.lemma_8_4_mixed
  | apply YauGap.Paper.lemma_8_4_mixed <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open MeasureTheory Set Geometry Endpoint Moving Selection Heat Transport Comparison Filter
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff

/- Original numbered environment 8.4: every_common_score_fraction; actual original source declaration YauGap.Paper.lemma_8_4_score. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_4_every_common_score_fraction {c C : ℝ} (hc : 0 < c) (hcc : c ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (S : CommonPhysicalSources hn p pair s ι), 0 < s →
      ∀ {t : ℝ}, 0 < t → 2*t ≤ S.U →
      (C*Real.exp 2)*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1 →
      ∀ {h : ℝ}, 0 < h → h ≤ 1/2 → ∀ {x : Amb n}, ‖x‖ = Real.sqrt n →
      ∀ j : ℤ, x ∈ dyadicBand s S.scale j t →
      let σ := S.law.restrict (centralBand c C s S.scale t)
      (∫ r in h*t..2*h*t, ∫ y,normalHeatScore A r x y ∂σ) ≤
        K*(s/t)*h^(-(51/100 : ℝ))*Real.exp (-(Real.log 2)^2*(j:ℝ)^2/491520000) := by
  first
  | exact YauGap.Paper.lemma_8_4_score
  | apply YauGap.Paper.lemma_8_4_score <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open MeasureTheory Set Geometry Endpoint Moving Selection Heat Transport Comparison Filter
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff

/- Original numbered environment 8.4: outer_list_score; actual original source declaration YauGap.Paper.lemma_8_4_outer_list. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_4_outer_list_score {ι:Type*}(I:Finset ι)(m K:ι→ℝ)
    (hm:∀i∈I,0≤m i)(hK:∀i∈I,0≤K i)
    {s A₀ B:ℝ}(hs:0≤s)(hA:0≤A₀)
    (hBudget:(∑i∈I,m i*K i)≤B)
    (F:{i//i∈I}→{h:ℝ//h∈Ioc (0:ℝ) 1}→ℝ≥0∞)
    (hF:∀i,(⨆h,F i h)≤ENNReal.ofReal (A₀*s*K i.val)):
    (⨆ h : {i//i∈I}→{h:ℝ//h∈Ioc (0:ℝ) 1},∑i∈I.attach,ENNReal.ofReal (m i.val)*F i (h i))≤ENNReal.ofReal (A₀*s*B) := by
  first
  | exact YauGap.Paper.lemma_8_4_outer_list
  | apply YauGap.Paper.lemma_8_4_outer_list <;> assumption
end
end YauGap.Paper

