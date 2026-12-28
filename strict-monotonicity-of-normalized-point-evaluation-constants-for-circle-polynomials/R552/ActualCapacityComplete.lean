module
public import R552.ActualCapacityCutDisjoint
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem capacityCut_vertical_mono {n:ℕ}(p:StrictExponent)(i:CapacityCutIndex n)(x:ℝ):
    StrictMonoOn (fun y:ℝ=>(capacityCutPhysical p i ((x:ℂ)+(y:ℂ)*Complex.I)).im) (Ioi 0) :=by
  have hD (y:ℝ)(hy:y∈Ioi (0:ℝ)):HasDerivAt (fun y:ℝ=>(capacityCutPhysical p i ((x:ℂ)+(y:ℂ)*Complex.I)).im)
      (deriv (uniformToothMap (capacityCutQ p i)) ((x:ℂ)+(y:ℂ)*Complex.I)).re y:=by
    have hz:(x:ℂ)+(y:ℂ)*Complex.I∈upperHalfPlane:=by simpa [upperHalfPlane,Complex.add_im,Complex.mul_im] using hy
    have h:HasDerivAt (uniformToothMap (capacityCutQ p i)) (deriv (uniformToothMap (capacityCutQ p i)) ((x:ℂ)+(y:ℂ)*Complex.I)) ((x:ℂ)+(y:ℂ)*Complex.I):=
      (uniformToothMap_derivative (capacityCutQ_gt_one p i) hz).differentiableAt.hasDerivAt
    exact actual_complex_vertical_derivative (h.add_const (capacityCutShift p i:ℂ))
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ)) (fun y hy=>(hD y hy).continuousAt.continuousWithinAt)
  intro y hy
  rw [interior_Ioi] at hy
  rw [(hD y hy).deriv]
  apply uniformToothMap_deriv_re_pos (capacityCutQ_gt_one p i)
  simpa [upperHalfPlane,Complex.add_im,Complex.mul_im] using hy

/-- Genuine original cut-domain capacity comparison: all analytic maps are
literal actual extremal/uniform inverse compositions and all physical cuts are
true disjoint up to planar Lebesgue null sets. -/
theorem actual_tooth_capacity_bound {n:ℕ}(hn:0<n)(p:StrictExponent)(hp:(p:ℝ)≤2):
    toothPeriod n p*actualToothD n p≤(n:ℝ)*(Real.pi*p)*uniformD (p:ℝ)+(2*Real.pi)*uniformD 2:=by
  let I:=CapacityCutIndex n
  let s (i:I):ℝ:=uniformSlope (capacityCutQ p i)
  let Dk (i:I):ℝ:=uniformD (capacityCutQ p i)
  let D:=actualToothD n p
  have hs (i:I):0<s i:=uniformSlope_pos (capacityCutQ_gt_one p i)
  have H:=actual_capacity_cut_limit (I:=I) capacityCutA capacityCutB s Dk D
      (fun i=>(capacityCutA_lt_B i).le) (fun i=>(hs i).le)
  have hcBudget:(∑i:I,(capacityCutB i-capacityCutA i)*s i)*D≤∑i:I,(capacityCutB i-capacityCutA i)*s i*Dk i:=by
    apply H
    intro eps he
    choose c hc hBot using fun i:I=>capacityCut_bottom hn p hp i he
    choose Y hY hUniform using fun i:I=>uniformToothMap_height_uniform (capacityCutQ_gt_one p i) (show 0<eps/4 by positivity)
    obtain ⟨HI,hInv⟩:=actualCapacityInverse_height hn p (show 0<eps/4 by positivity)
    obtain ⟨HU,hUpper⟩:=actualCapacityInverse_upper hn p he
    obtain ⟨K,hK⟩:= (Set.finite_range (fun i:I=>s i*(max (c i) (Y i)+1)-Dk i+eps/4)).bddAbove
    let h:=max (max (HI+eps) HU) (max K (-D))
    have hhI:HI+eps≤h:=(le_max_left _ _).trans (le_max_left _ _)
    have hhU:HU≤h:=(le_max_right _ _).trans (le_max_left _ _)
    have hhK:K≤h:=(le_max_left _ _).trans (le_max_right _ _)
    have hhD:-D≤h:=(le_max_right _ _).trans (le_max_right _ _)
    let d (i:I):ℝ:=(h+Dk i-eps/4)/s i
    have hsd (i:I):s i*d i=h+Dk i-eps/4:=by
      dsimp[d]; field_simp [(hs i).ne']
    have hdy (i:I):max (c i) (Y i)+1≤d i:=by
      have hk: s i*(max (c i) (Y i)+1)-Dk i+eps/4≤K:=hK ⟨i,rfl⟩
      apply (le_div_iff₀ (hs i)).mpr
      linarith [hhK]
    have hcd (i:I):c i≤d i:=by linarith [hdy i,le_max_left (c i) (Y i)]
    have hdY (i:I):Y i≤d i:=by linarith [hdy i,le_max_right (c i) (Y i)]
    have hTop (i:I)(x:ℝ):h-eps/2<(capacityCutPhysical p i ((x:ℂ)+(d i:ℂ)*Complex.I)).im∧
        (capacityCutPhysical p i ((x:ℂ)+(d i:ℂ)*Complex.I)).im<h:=by
      have hz:(((x:ℂ)+(d i:ℂ)*Complex.I)).im=d i:=by simp [Complex.add_im,Complex.mul_im]
      have H':=abs_lt.mp (hUniform i ((x:ℂ)+(d i:ℂ)*Complex.I) (by rw [hz]; exact hdY i))
      rw [hz] at H'
      change - (eps/4)<(uniformToothMap (capacityCutQ p i) ((x:ℂ)+(d i:ℂ)*Complex.I)).im-s i*d i+Dk i ∧
        (uniformToothMap (capacityCutQ p i) ((x:ℂ)+(d i:ℂ)*Complex.I)).im-s i*d i+Dk i<eps/4 at H'
      rw [hsd] at H'
      simp only [capacityCutPhysical,Complex.add_im,Complex.ofReal_im,add_zero]
      constructor <;> linarith [H'.1,H'.2]
    let g (i:I):=capacityCutMap hn p i
    let g' (i:I):ℂ→ℂ:=deriv (g i)
    have hM (i:I)(z:ℂ)(hz:z∈complexRectangle (capacityCutA i) (capacityCutB i) (c i) (d i)):
        AnalyticAt ℂ (g i) z:=capacityCutMap_analyticAt hn p hp i ((hc i).1.trans_le hz.2.1) hz.1
    have hInj (i:I):InjOn (g i) (complexRectangle (capacityCutA i) (capacityCutB i) (c i) (d i)) := by
      apply (capacityCutMap_injOn hn p hp i).mono
      intro z hz
      exact ⟨(hc i).1.trans_le hz.2.1,hz.1⟩
    refine ⟨h,c,d,g,g',hcd,fun i z hz=>(hM i z hz).differentiableAt.hasDerivAt,
      fun i z hz=>(hM i z hz).deriv.continuousAt.continuousWithinAt,
      hInj,?_,?_,
      capacityCut_images_aedisjoint hn p hp c d (fun i=>(hc i).1),?_,by linarith⟩
    · intro i x hx
      let z:ℂ:=(x:ℂ)+(d i:ℂ)*Complex.I
      have hzi:z∈upperHalfPlane:=by simpa [z,upperHalfPlane,Complex.add_im,Complex.mul_im] using (hY i).trans_le (hdY i)
      have hzr:z.re∈Icc (capacityCutA i) (capacityCutB i):=by simpa [z,Complex.add_re,Complex.mul_re] using hx
      have hdom:=capacityCutPhysical_domain p hp i hzi hzr
      have hR:=capacityCut_physical_range p i hzi hzr
      have hB:=capacityCut_left_right_bounds p i
      have htop:=hTop i x
      have HH:=abs_lt.mp (hInv _ hdom (hB.1.trans hR.1) (hR.2.trans hB.2.2) (by change HI≤(capacityCutPhysical p i z).im; linarith [htop.1,hhI]))
      change -(eps/4)<(g i z).im-(capacityCutPhysical p i z).im-D ∧ _ at HH
      have hG:=hBot i x hx
      change h+D-2*eps≤(g i z).im-(g i ((x:ℂ)+(c i:ℂ)*Complex.I)).im
      change (g i ((x:ℂ)+(c i:ℂ)*Complex.I)).im<eps at hG
      dsimp [z] at HH
      linarith [HH.1,htop.1]
    · intro i
      nlinarith [hsd i,mul_pos (hs i) (hc i).1]
    · intro i w hw
      rcases hw with ⟨z,hz,rfl⟩
      have hzH:z∈upperHalfPlane:=(hc i).1.trans_le hz.2.1
      have hR:=capacityCut_physical_range p i hzH hz.1
      have hB:=capacityCut_left_right_bounds p i
      have hG:=capacityCutMap_range hn p hp i hzH hz.1
      have hzEq:(z.re:ℂ)+(z.im:ℂ)*Complex.I=z:=by apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
      have hMono:=(capacityCut_vertical_mono p i z.re).monotoneOn hzH ((hY i).trans_le (hdY i)) hz.2.2
      rw [hzEq] at hMono
      have hTop':=(hMono.trans (hTop i z.re).2.le)
      have hU:=hUpper h hhU (capacityCutPhysical p i z) (capacityCutPhysical_domain p hp i hzH hz.1)
        (hB.1.trans hR.1) (hR.2.trans hB.2.2) hTop'
      change (g i z).im≤h+D+eps at hU
      change (g i z).re∈Icc 0 (∑ i:I,(capacityCutB i-capacityCutA i)*s i) ∧ (g i z).im∈Icc 0 (h+D+eps)
      rw [capacityCut_total p]
      exact ⟨⟨hG.1,hG.2.1⟩,⟨hG.2.2.le,hU⟩⟩
  rw [capacityCut_total p] at hcBudget
  have hSum:(∑i:I,(capacityCutB i-capacityCutA i)*s i*Dk i)=(n:ℝ)*(Real.pi*p)*uniformD (p:ℝ)+(2*Real.pi)*uniformD 2:=by
    rw [Fintype.sum_sum_type]
    simp only [s,Dk,capacityCutA,capacityCutB,capacityCutQ,uniformSlope]
    have he (k:Fin n):(Real.pi+(k.val+1:ℝ)*(2*Real.pi)-(Real.pi+(k.val:ℝ)*(2*Real.pi)))*((p:ℝ)/2)*uniformD (p:ℝ)=Real.pi*p*uniformD (p:ℝ):=by ring
    simp_rw [he]
    rw [Fintype.sum_bool]
    simp [Fintype.card_fin]
    ring
  rw [hSum] at hcBudget
  exact hcBudget

end R552
