module
public import R532.Gliding.CubicStageAlgebra

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators SchwartzMap
noncomputable section

theorem cubicWeightedFamily_bounds {α a γ κ:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a):
    ∃C>0,∀(N:ℝ)(hN:0<N)(hlam:1≤cubicPacketLambda α a N),∀{ι:Type*}(I:Finset ι)(X σ:ι→ℝ),
      let r:=cubicPacketR α a N
      let Y:=fun i=>X i+cubicPacketV α N*σ i
      let w:=actualLogWeight 0 γ κ N
      let G:=cubicWeightedFamily I X σ α a γ κ N (w⁻¹^2) hα ha hN hlam
      (∀ i ∈ I,a≤σ i ∧ σ i≤2*a)→
      (∀i ∈ I,∀j ∈ I,i ≠ j → r ≤ |Y i-Y j|)→
      ∀D≥0,∀x:ℝ,(∀i ∈ I,D≤ |x-Y i|)→
      ‖G x‖≤C/(w*(1+D/r))∧‖deriv G x‖≤C*N/(w*(1+D/r)):=by
  obtain ⟨hδ,hδ₁,_⟩:=cubicChosenBump_bounds hα
  obtain ⟨C,hC,hBound⟩:=cubicWeighted_decay (γ:=γ) (κ:=κ) hα hα₁ ha hδ hδ₁
  refine ⟨4*C,by positivity,?_⟩
  intro N hN hlam ι I X σ
  dsimp only
  let r:=cubicPacketR α a N
  let Y:=fun i=>X i+cubicPacketV α N*σ i
  let w:=actualLogWeight 0 γ κ N
  let F:=fun i=>cubicWeightedPacket α (α/6) γ κ N (cubicPacketLambda α a N) (cubicPacketH α a N)
    (cubicChosenBump α) (X i) (σ i) hN hlam (cubicPacketScales hα ha hN).2.1 hδ
  let G:=cubicWeightedFamily I X σ α a γ κ N (w⁻¹^2) hα ha hN hlam
  intro hσ hSep D hD x hDist
  have hw:0<w:=actualLogWeight_pos _ _ _ _
  have hr:0<r:=(cubicPacketScales hα ha hN).2.2.1
  have hG:G x=((w⁻¹^2:ℝ):ℂ)*(∑i∈I,F i x):=by
    unfold G cubicWeightedFamily F
    simp only [SchwartzMap.smul_apply,SchwartzMap.sum_apply,smul_eq_mul]
  have hDer:deriv G x=((w⁻¹^2:ℝ):ℂ)*(∑i∈I,deriv (F i) x):=by
    have hEq:(G:ℝ→ℂ)=fun x=>((w⁻¹^2:ℝ):ℂ)*(∑i∈I,F i x):=by
      funext y
      unfold G cubicWeightedFamily F
      simp only [SchwartzMap.smul_apply,SchwartzMap.sum_apply,smul_eq_mul]
    rw [hEq]
    have H:HasDerivAt (fun y=>∑i∈I,F i y) (∑i∈I,deriv (F i) x) x:=
      HasDerivAt.fun_sum (fun i hi=>(F i).differentiable.differentiableAt.hasDerivAt)
    exact (H.const_mul _).deriv
  have hPt:∀i∈I,‖F i x‖≤C*w*((1+|x-Y i| /r)^2)⁻¹ ∧ ‖deriv (F i) x‖≤C*w*N*((1+|x-Y i| /r)^2)⁻¹:=by
    intro i hi
    have H:=hBound N hN hlam (X i) (σ i) (hσ i hi).1 (hσ i hi).2 x
    dsimp only at H
    have HE:cubicPacketDistance α a N (X i) (σ i) 0 x= |x-Y i| /r:=by
      unfold cubicPacketDistance Y r
      rw [mul_zero,add_zero]
    rw [HE] at H
    simpa only [F,w,div_eq_mul_inv] using H
  have hS:=cubicSeparated_square_tail I Y hr hD hSep hDist
  have hS₀:0<1+D/r:=by positivity
  have hCw:0≤C*w:=by positivity
  have hCwN:0≤C*w*N:=by positivity
  constructor
  · rw [hG,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _≤w⁻¹^2*(∑i∈I,‖F i x‖):=mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _)
      _≤w⁻¹^2*(∑i∈I,C*w*((1+|x-Y i| /r)^2)⁻¹):=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i hi=>(hPt i hi).1)) (sq_nonneg _)
      _=w⁻¹^2*(C*w*(∑i∈I,((1+|x-Y i| /r)^2)⁻¹)):=by congr 1;rw [Finset.mul_sum]
      _≤w⁻¹^2*(C*w*(4/(1+D/r))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hCw) (sq_nonneg _)
      _=_:=by
        change _=4*C/(w*(1+D/r))
        field_simp [hw.ne',hS₀.ne'] <;> ring
  · rw [hDer,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _≤w⁻¹^2*(∑i∈I,‖deriv (F i) x‖):=mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _)
      _≤w⁻¹^2*(∑i∈I,C*w*N*((1+|x-Y i| /r)^2)⁻¹):=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i hi=>(hPt i hi).2)) (sq_nonneg _)
      _=w⁻¹^2*(C*w*N*(∑i∈I,((1+|x-Y i| /r)^2)⁻¹)):=by congr 1;rw [Finset.mul_sum]
      _≤w⁻¹^2*(C*w*N*(4/(1+D/r))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hCwN) (sq_nonneg _)
      _=_:=by
        change _=4*C*N/(w*(1+D/r))
        field_simp [hw.ne',hS₀.ne'] <;> ring

end
end R532
