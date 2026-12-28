module
public import R552.ActualCapacityInverseHeight
public import R552.ActualCapacityCutBudget
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def capacityCutMap {n:ℕ} (hn:0<n) (p:StrictExponent) (i:CapacityCutIndex n) (z:ℂ):ℂ:=
  actualCapacityInverse n hn p (capacityCutPhysical p i z)

theorem capacityCutMap_analyticAt {n:ℕ} (hn:0<n) (p:StrictExponent) (hp:(p:ℝ)≤2) (i:CapacityCutIndex n)
    {z:ℂ}(hz:z∈upperHalfPlane)(hx:z.re∈Icc (capacityCutA i) (capacityCutB i)) : AnalyticAt ℂ (capacityCutMap hn p i) z:=by
  have hq:=capacityCutQ_gt_one p i
  have hw:=capacityCutPhysical_domain p hp i hz hx
  have hA := actualToothInverse_analytic hn p (capacityCutPhysical p i z) hw
  have hF : AnalyticAt ℂ (capacityCutPhysical p i) z := by
    unfold capacityCutPhysical
    exact (actual_uniformMap_analytic hq z hz).add analyticAt_const
  have hG : AnalyticAt ℂ (fun z=>actualToothInverse n hn p (capacityCutPhysical p i z)) z :=
    AnalyticAt.comp (f:=capacityCutPhysical p i) (g:=actualToothInverse n hn p) hA hF
  exact analyticAt_const.mul hG

theorem capacityCutMap_injOn {n:ℕ} (hn:0<n) (p:StrictExponent) (hp:(p:ℝ)≤2) (i:CapacityCutIndex n) :
    InjOn (capacityCutMap hn p i) {z:ℂ|z∈upperHalfPlane ∧ z.re∈Icc (capacityCutA i) (capacityCutB i)}:=by
  intro z hz w hw he
  have hzD:=capacityCutPhysical_domain p hp i hz.1 hz.2
  have hwD:=capacityCutPhysical_domain p hp i hw.1 hw.2
  have hmul: (toothSlope n p:ℂ)≠0:=by exact_mod_cast (toothSlope_pos n p).ne'
  have he':actualToothInverse n hn p (capacityCutPhysical p i z)=actualToothInverse n hn p (capacityCutPhysical p i w):=
    mul_left_cancel₀ hmul he
  have hh:=congrArg (actualToothMap n p) he'
  rw [(actualToothInverse_right hn p hzD).2,(actualToothInverse_right hn p hwD).2] at hh
  exact uniformToothMap_injOn (capacityCutQ_gt_one p i) hz.1 hw.1 (add_right_cancel hh)

theorem capacityCutMap_range {n:ℕ} (hn:0<n) (p:StrictExponent) (hp:(p:ℝ)≤2) (i:CapacityCutIndex n)
    {z:ℂ}(hz:z∈upperHalfPlane)(hx:z.re∈Icc (capacityCutA i) (capacityCutB i)) :
    0≤(capacityCutMap hn p i z).re ∧ (capacityCutMap hn p i z).re≤toothPeriod n p ∧ 0<(capacityCutMap hn p i z).im :=by
  have hR:=capacityCut_physical_range p i hz hx
  have hB:=capacityCut_left_right_bounds p i
  exact actualCapacityInverse_range hn p (capacityCutPhysical_domain p hp i hz hx) (hB.1.trans hR.1) (hR.2.trans hB.2.2)

theorem capacityCutPhysical_strict_range {n:ℕ}(p:StrictExponent)(i:CapacityCutIndex n){z:ℂ}
    (hz:z∈upperHalfPlane)(hx:z.re∈Ioo (capacityCutA i) (capacityCutB i)) :
    capacityCutL p i<(capacityCutPhysical p i z).re ∧ (capacityCutPhysical p i z).re<capacityCutR p i :=by
  let f(t:ℝ):=(capacityCutPhysical p i ((t:ℂ)+(z.im:ℂ)*Complex.I)).re
  have hm:StrictMono f:=(uniformToothMap_horizontal_strictMono (capacityCutQ_gt_one p i) hz).add_const _
  have hEnds:=capacityCut_physical_endpoint p i hz
  have he:(z.re:ℂ)+(z.im:ℂ)*Complex.I=z:=by apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  have hl:=hm hx.1
  have hr:=hm hx.2
  unfold f at hl hr
  rw [he,hEnds.1] at hl
  rw [he,hEnds.2] at hr
  exact ⟨hl,hr⟩

theorem capacityCut_no_interior_overlap {n:ℕ}(p:StrictExponent) {i j:CapacityCutIndex n}(hij:i≠j){x:ℝ}
    (hi:x∈Ioo (capacityCutL p i) (capacityCutR p i))(hj:x∈Icc (capacityCutL p j) (capacityCutR p j)):False:=by
  have hp:0<(p:ℝ):=by linarith[p.2]
  have hU:0<uniformPeriod (p:ℝ):=by unfold uniformPeriod; positivity
  rcases i with k|k <;> rcases j with l|l
  · have hkl:k≠l:=fun h=>hij (congrArg Sum.inl h)
    have H: k.val+1≤l.val ∨ l.val+1≤k.val:=by
      have hh:k.val≠l.val:=fun h=>hkl (Fin.ext h);omega
    simp only [capacityCutL,capacityCutR,mem_Ioo,mem_Icc] at hi hj
    rcases H with H|H
    · have hm:(k.val:ℝ)+1≤l.val:=by exact_mod_cast H
      linarith [mul_le_mul_of_nonneg_right hm hU.le]
    · have hm:(l.val:ℝ)+1≤k.val:=by exact_mod_cast H
      linarith [mul_le_mul_of_nonneg_right hm hU.le]
  · cases l
    · simp only [capacityCutL,capacityCutR,mem_Ioo,mem_Icc] at hi hj
      linarith [show 0≤(k.val:ℝ)*uniformPeriod (p:ℝ) by positivity]
    · simp only [capacityCutL,capacityCutR,mem_Ioo,mem_Icc] at hi hj
      have ht:(k.val:ℝ)+1≤n:=by exact_mod_cast k.isLt
      rw [actual_toothPeriod_eq] at hj
      unfold uniformPeriod at *
      nlinarith [mul_le_mul_of_nonneg_right ht (show 0≤Real.pi*(p:ℝ) by positivity)]
  · cases k
    · simp only [capacityCutL,capacityCutR,mem_Ioo,mem_Icc] at hi hj
      linarith [show 0≤(l.val:ℝ)*uniformPeriod (p:ℝ) by positivity]
    · simp only [capacityCutL,capacityCutR,mem_Ioo,mem_Icc] at hi hj
      have ht:(l.val:ℝ)+1≤n:=by exact_mod_cast l.isLt
      rw [actual_toothPeriod_eq] at hi
      unfold uniformPeriod at *
      nlinarith [mul_le_mul_of_nonneg_right ht (show 0≤Real.pi*(p:ℝ) by positivity)]
  · cases k <;> cases l
    all_goals first | exact hij rfl | skip
    all_goals simp only [capacityCutL,capacityCutR,mem_Ioo,mem_Icc] at hi hj
    all_goals have hT:2*Real.pi≤toothPeriod n p:=by rw[actual_toothPeriod_eq];nlinarith[show 0≤Real.pi*(n:ℝ)*p by positivity]
    all_goals linarith

end R552
