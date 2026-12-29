module
public import R532.Gliding.CubicStageWeight

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset FourierTransform
open scoped Classical ENNReal Topology BigOperators ComplexConjugate FourierTransform SchwartzMap
noncomputable section

/-- Actual real Schwartz packet stage with fixed weighted-spectrum bump and inverse Bessel/log symbol.
    Angular frequency band [N/2,2N], and all constants before N and the finite stopping geometry. -/
theorem actual_cubic_packet_stage {α a γ κ B:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hB:1≤B):
    ∃C>0,∀ᶠ N:ℝ in atTop,∀{ι:Type*}(I:Finset ι)(X σ:ι→ℝ),
      let lam:=cubicPacketLambda α a N
      let r:=cubicPacketR α a N
      let v:=cubicPacketV α N
      let Y:=fun i=>X i+v*σ i
      let w:=actualLogWeight 0 γ κ N
      1≤w→(∀i ∈ I,a≤σ i ∧ σ i≤2*a)→(∀i ∈ I, |Y i| ≤B)→
      (∀i ∈ I,∀j ∈ I,i ≠ j → r≤ |Y i-Y j|)→
      (∀i ∈ I,∀j ∈ I,i≠j→σ i=σ j∨19*a*v≤ |Y i-Y j|)→
      (I.card:ℝ)*r≤2*B→
      ∃g:GlideSchwartz,glideReal g ∧
      let Z:=SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol (α/6) 0 γ κ) g
      (∀η, |2*Real.pi*η| ≤N/2∨2*N≤ |2*Real.pi*η|→(𝓕 Z) η=0) ∧
      (∀x:ℝ,‖Z x‖≤C/(w*(1+max 0 (|x| -B)))) ∧
      (∀x y:ℝ,‖Z x-Z y‖≤C*N*|x-y|) ∧
      (∀t t' x y:ℝ,‖glideObserve α t g x-glideObserve α t' g y‖≤C*N^2*(|t-t'|+|x-y|)) ∧
      (∀D≥0,∀x:ℝ,(∀i ∈ I,D≤ |x-Y i|)→‖Z x‖≤C/(w*(1+D/r))) ∧
      (∀i ∈ I,∀x:ℝ, |x| ≤B→ |x-X i| ≤r/2→
        ∃t:ℝ, |t-σ i| ≤cubicDelayConstant α*a/lam∧3/4*w⁻¹^2≤(glideObserve α t g x).re):=by
  obtain ⟨C,hC,hWeight⟩:=cubicWeightedFamily_bounds (γ:=γ) (κ:=κ) hα hα₁ ha
  let C':=C+16*B
  have hC':0<C':=by unfold C';linarith
  have hCC:C≤C':=by unfold C';linarith
  have hCB:16*B≤C':=by unfold C';linarith
  refine ⟨C',hC',?_⟩
  have ⟨hδ,hδ₁,_⟩:=cubicChosenBump_bounds hα
  filter_upwards [cubicFocused_sum (γ:=γ) (κ:=κ) hα hα₁ ha hB,
    cubicRawPositiveObserve_lip (γ:=γ) (κ:=κ) hα hα₁ ha hδ hδ₁,
    (cubicPacketLambda_tends hα ha).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ),(cubicPacketR_zero hα hα₁ ha).eventually (eventually_le_nhds (show (0:ℝ)<1 by norm_num))] with N hFocus hLip hlam hN hr₁
  intro ι I X σ
  dsimp only
  let lam:=cubicPacketLambda α a N
  let r:=cubicPacketR α a N
  let v:=cubicPacketV α N
  let Y:=fun i=>X i+v*σ i
  let w:=actualLogWeight 0 γ κ N
  have hN₀:0<N:=zero_lt_one.trans_le hN
  have hr:0<r:=(cubicPacketScales hα ha hN₀).2.2.1
  let g:=cubicRawFamily I X σ α a γ κ N (w⁻¹^2) hα ha hN₀ hlam
  let Z:=cubicWeightedFamily I X σ α a γ κ N (w⁻¹^2) hα ha hN₀ hlam
  intro hw hσ hY hSep hCross hCard
  have hw₀:0<w:=zero_lt_one.trans_le hw
  have hc₀:0≤w⁻¹^2:=sq_nonneg _
  have hc₁:w⁻¹^2≤1:=pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hw)
  refine ⟨g,cubicFamily_real _ _ _ _ _ _ _ _ _ hα ha hN₀ hlam,?_⟩
  try dsimp only
  rw [show SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol (α/6) 0 γ κ) g=Z from cubicFamily_weight I X σ α a γ κ N _ hα ha hN₀ hlam]
  have H:=hWeight N hN₀ hlam I X σ hσ hSep
  have hTail:∀D≥0,∀x:ℝ,(∀i ∈ I,D≤ |x-Y i|)→‖Z x‖≤C'/(w*(1+D/r)):=by
    intro D hD x hDist
    exact (H D hD x hDist).1.trans (div_le_div_of_nonneg_right hCC (by positivity))
  refine ⟨fun η hη=>cubicFamily_support I X σ α a γ κ N _ hα ha hN₀ hlam η hη,?_,?_,?_,hTail,?_⟩
  · intro x
    let D:=max 0 (|x| -B)
    have hD:0≤D:=le_max_left _ _
    have hDist:∀i∈I,D≤ |x-Y i|:=by
      intro i hi
      apply max_le (abs_nonneg _)
      have HH:|x| ≤ |x-Y i|+|Y i|:=by
        calc
          |x|=|x-Y i+Y i|:=by congr 1;ring
          _≤_:=abs_add_le (x-Y i) (Y i)
      linarith only [HH,hY i hi]
    have H':D≤D/r:=(le_div_iff₀ hr).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hr₁ hD])
    have hDen:w*(1+D)≤w*(1+D/r):=mul_le_mul_of_nonneg_left (add_le_add_right H' (1:ℝ)) hw₀.le
    have HH:0<w*(1+D):=by positivity
    exact (hTail D hD x hDist).trans (div_le_div_of_nonneg_left hC'.le HH hDen)
  · intro x y
    have hDer:∀z,‖deriv Z z‖≤C'*N:=by
      intro z
      have HH:‖deriv Z z‖≤C*N/w:=by simpa only [zero_div,add_zero,zero_add,mul_one] using (H 0 le_rfl z (fun _ _=>abs_nonneg _)).2
      exact HH.trans ((div_le_self (by positivity) hw).trans (mul_le_mul_of_nonneg_right hCC hN₀.le))
    have HH:‖Z x-Z y‖≤(C'*N)*|x-y|:=by
      simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (univ:Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (f:=Z) (C:=C'*N) (fun z _=>Z.differentiable z) (fun z _=>hDer z) (mem_univ y) (mem_univ x)
    exact HH
  · intro t t' x y
    let F:=fun i=>cubicRawPositiveObserve α (α/6) γ κ N lam (cubicPacketH α a N) (cubicChosenBump α) (X i) (σ i)
    have hE:∀i∈I,‖(F i t x+conj (F i (-t) x))-(F i t' y+conj (F i (-t') y))‖≤8*N*(|t-t'|+|x-y|):=by
      intro i hi
      have H₁:=hLip (X i) (σ i) t t' x y
      have H₂:=hLip (X i) (σ i) (-t) (-t') x y
      have HE: |-t- -t'|=|t-t'|:=by rw [show -t- -t'=-(t-t') by ring,abs_neg]
      rw [HE] at H₂
      calc
        _=‖(F i t x-F i t' y)+conj (F i (-t) x-F i (-t') y)‖:=by rw [map_sub];congr 1;ring
        _≤_:= (norm_add_le _ _).trans (by rw [Complex.norm_conj];linarith only [H₁,H₂])
    have hCard':(I.card:ℝ)≤2*B*N:=by
      have hR:1≤r*N:=by unfold r cubicPacketR;rw [div_mul_cancel₀ _ hN₀.ne'];exact one_le_pow₀ hlam
      calc
        _≤(I.card:ℝ)*(r*N):=by exact le_mul_of_one_le_right (by positivity) hR
        _≤_:=by nlinarith only [mul_le_mul_of_nonneg_right hCard hN₀.le]
    rw [show glideObserve α t g x=(w⁻¹^2:ℝ)*(∑i∈I,(F i t x+conj (F i (-t) x))) from cubicFamily_observe I X σ α a γ κ N _ hα ha hN₀ hlam t x,
      show glideObserve α t' g y=(w⁻¹^2:ℝ)*(∑i∈I,(F i t' y+conj (F i (-t') y))) from cubicFamily_observe I X σ α a γ κ N _ hα ha hN₀ hlam t' y,
      ← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc₀,← Finset.sum_sub_distrib]
    calc
      _≤‖∑i∈I,((F i t x+conj (F i (-t) x))-(F i t' y+conj (F i (-t') y)))‖:=mul_le_of_le_one_left (norm_nonneg _) hc₁
      _≤∑i∈I,‖(F i t x+conj (F i (-t) x))-(F i t' y+conj (F i (-t') y))‖:=norm_sum_le _ _
      _≤∑i∈I,8*N*(|t-t'|+|x-y|):=Finset.sum_le_sum hE
      _=(I.card:ℝ)*(8*N*(|t-t'|+|x-y|)):=by simp [nsmul_eq_mul]
      _≤(2*B*N)*(8*N*(|t-t'|+|x-y|)):=mul_le_mul_of_nonneg_right hCard' (by positivity)
      _=(16*B)*N^2*(|t-t'|+|x-y|):=by ring
      _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB (by positivity)) (by positivity)
  · intro i hi x hx hx'
    obtain ⟨t,ht,hGood⟩:=hFocus I X σ hσ hY hSep hCross i hi x hx hx'
    refine ⟨t,ht,?_⟩
    rw [cubicFamily_observe I X σ α a γ κ N _ hα ha hN₀ hlam t x]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact (mul_le_mul_of_nonneg_left hGood hc₀).trans_eq' (by ring)

end
end R532
