module
public import R532.ActualABCPairLaw

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory Metric
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1600000

def abcBand (G:Set (ℂ × ℂ))(u r:ℝ):Set (ℂ × ℂ):=
  G∩{p | |(p.2.re-p.1.re)-u*(p.2.im-p.1.im)|≤2*r}

theorem abcBand_measurable {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(u r:ℝ):
    MeasurableSet (abcBand G u r):=by
  apply hG.inter
  apply measurableSet_le _ measurable_const
  fun_prop

/-- Exact robust transfer from the true center ratio to the actual
smeared quadruple. The error is ≤3d/8 ≤3r/8, so the retained pair lies
in the actual width-2r strip through its first point. -/
theorem abcPairRect_band {d r u:ℝ}(hd:0<d)(hdr:d≤r)(hr1:r≤1)
    (X Y:Finset ℤ)
    (hX:∀x∈X,d*(x:ℝ)∈Icc (0:ℝ) 1)
    (hY:∀y∈Y,d*(y:ℝ)∈Icc (1:ℝ) 2)
    (q:ABCQuad)(hq:q∈(Y×ˢY)×ˢ(X×ˢX))
    (hSlope:|abcQuadSlope d q-u|≤r)(p:ℂ × ℂ)(hp:p∈abcPairRect d q):
    |(p.2.re-p.1.re)-u*(p.2.im-p.1.im)|≤2*r:=by
  obtain ⟨hc,hb⟩:=Finset.mem_product.mp hq
  have hc1:=hY _ (Finset.mem_product.mp hc).1
  have hc2:=hY _ (Finset.mem_product.mp hc).2
  have hslope1:|abcQuadSlope d q|≤1:=(abcQuad_bounds X Y hX hY q hq).1
  have hU:|u|≤2:=by
    have H:=abs_sub_le u (abcQuadSlope d q) 0
    simp only [sub_zero,abs_sub_comm u] at H
    linarith only [H,hslope1,hSlope,hr1]
  let dx:=d*(q.2.2:ℝ)/4-d*(q.2.1:ℝ)/4
  let dy:=-(d*(q.1.2:ℝ)/4)-d*(q.1.1:ℝ)/4
  have hDy:|dy|≤1:=abs_le.mpr ⟨by dsimp[dy];linarith [hc1.2,hc2.2],by dsimp[dy];linarith [hc1.1,hc2.1]⟩
  have hden:d*(q.1.1:ℝ)+d*(q.1.2:ℝ)≠0:=by linarith [hc1.1,hc2.1]
  have hRel:dx=abcQuadSlope d q*dy:=by
    dsimp[abcQuadSlope,dx,dy]
    let D:=d*(q.1.1:ℝ)+d*(q.1.2:ℝ)
    have hD:D≠0:=hden
    have he:-(d*(q.1.2:ℝ)/4)-d*(q.1.1:ℝ)/4=-(D/4):=by dsimp [D];ring
    rw[he]
    change _ = (-(d*(q.2.2:ℝ)-d*(q.2.1:ℝ))/D)*(-(D/4))
    field_simp [hD]
  have hCenter:|dx-u*dy|≤r:=by
    rw [hRel,←sub_mul,abs_mul]
    exact (mul_le_mul hSlope hDy (abs_nonneg _) (hd.trans_le hdr).le).trans_eq (mul_one _)
  have hpx:|p.1.re-d*(q.2.1:ℝ)/4|≤d/16:=abs_le.mpr
    ⟨by linarith [hp.1.1.1],by linarith [hp.1.1.2]⟩
  have hpy:|p.1.im-d*(q.1.1:ℝ)/4|≤d/16:=abs_le.mpr
    ⟨by linarith [hp.1.2.1],by linarith [hp.1.2.2]⟩
  have hqx:|p.2.re-d*(q.2.2:ℝ)/4|≤d/16:=abs_le.mpr
    ⟨by linarith [hp.2.1.1],by linarith [hp.2.1.2]⟩
  have hqy:|p.2.im-(-(d*(q.1.2:ℝ)/4))|≤d/16:=abs_le.mpr
    ⟨by linarith [hp.2.2.1],by linarith [hp.2.2.2]⟩
  have hErrX:|(p.2.re-p.1.re)-dx|≤d/8:=by
    rw [show (p.2.re-p.1.re)-dx=(p.2.re-d*(q.2.2:ℝ)/4)-(p.1.re-d*(q.2.1:ℝ)/4) by dsimp[dx];ring]
    have H:=abs_sub_le (p.2.re-d*(q.2.2:ℝ)/4) 0 (p.1.re-d*(q.2.1:ℝ)/4)
    simp only [sub_zero,zero_sub,abs_neg] at H
    linarith only [H,hpx,hqx]
  have hErrY:|(p.2.im-p.1.im)-dy|≤d/8:=by
    rw [show (p.2.im-p.1.im)-dy=(p.2.im-(-(d*(q.1.2:ℝ)/4)))-(p.1.im-d*(q.1.1:ℝ)/4) by dsimp[dy];ring]
    have H:=abs_sub_le (p.2.im-(-(d*(q.1.2:ℝ)/4))) 0 (p.1.im-d*(q.1.1:ℝ)/4)
    simp only [sub_zero,zero_sub,abs_neg] at H
    linarith only [H,hpy,hqy]
  have hUE:|u*((p.2.im-p.1.im)-dy)|≤d/4:=by
    rw [abs_mul]
    exact (mul_le_mul hU hErrY (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  rw [show (p.2.re-p.1.re)-u*(p.2.im-p.1.im)=(dx-u*dy)+(((p.2.re-p.1.re)-dx)-u*((p.2.im-p.1.im)-dy)) by ring]
  have hTriangle:=abs_add_le (dx-u*dy) (((p.2.re-p.1.re)-dx)-u*((p.2.im-p.1.im)-dy))
  have hTriangle':|((p.2.re-p.1.re)-dx)-u*((p.2.im-p.1.im)-dy)|≤d/8+d/4:=by
    have H:=abs_sub_le ((p.2.re-p.1.re)-dx) 0 (u*((p.2.im-p.1.im)-dy))
    simp only [sub_zero,zero_sub,abs_neg] at H
    linarith only [H,hErrX,hUE]
  linarith only [hTriangle,hTriangle',hCenter,hdr,hd]

/-- The residual band is contained in a genuine Euclidean tube through
the first point, with the nonzero direction (u,1). -/
theorem abcBand_section_tube (G:Set (ℂ × ℂ))(u r:ℝ)(x:ℂ):
    (Prod.mk x)⁻¹'abcBand G u r⊆oswSection G (oswPhysicalTube x (⟨u,1⟩:ℂ) (2*r)) x:=by
  intro y hy
  refine ⟨hy.1,⟨y.im-x.im,?_⟩⟩
  have hEq:y-(x+((y.im-x.im:ℝ):ℂ)*(⟨u,1⟩:ℂ))=(⟨(y.re-x.re)-u*(y.im-x.im),0⟩:ℂ):=by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  rw [hEq,Complex.norm_def,Complex.normSq_apply]
  simp only [←pow_two,zero_pow (by norm_num : (2:ℕ)≠0),add_zero,Real.sqrt_sq_eq_abs]
  exact hy.2

end
end R532.OS29
