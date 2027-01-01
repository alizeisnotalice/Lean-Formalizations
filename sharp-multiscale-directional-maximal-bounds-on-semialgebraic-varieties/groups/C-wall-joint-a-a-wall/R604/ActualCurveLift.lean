module
public import R604.ActualCurveLogMass

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal
noncomputable section

/-- Actual integral transfer with arbitrary nonnegative measurable target
weight, retaining the exact same Haar factor and chosen kernel ball. -/
theorem split_lintegral_weight {n k:ℕ} {L:Ambient n→ₗ[ℝ] Ambient k}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k)) {c:ℝ≥0∞}
    (he:∀x,(e x).2=L x)
    (hc:volume.map e=c • ((Measure.addHaar:Measure (LinearMap.ker L)).prod volume))
    {S:Set (LinearMap.ker L)} {T:Set (Ambient k)} (hS:MeasurableSet S) (hT:MeasurableSet T)
    {w:Ambient k→ℝ≥0∞} (hw:Measurable w):
    (∫⁻x in e ⁻¹' (S×ˢT),w (L x) ∂volume)=
      c*((Measure.addHaar:Measure (LinearMap.ker L)) S)*(∫⁻y in T,w y ∂volume):=by
  have hMe:Measurable e:=e.toContinuousLinearEquiv.continuous.measurable
  let u:LinearMap.ker L→ℝ≥0∞:=S.indicator (fun _=>1)
  let v:Ambient k→ℝ≥0∞:=T.indicator w
  let H:(LinearMap.ker L)×Ambient k→ℝ≥0∞:=fun z=>u z.1*v z.2
  have hu:Measurable u:=measurable_const.indicator hS
  have hv:Measurable v:=hw.indicator hT
  have hH:Measurable H:=(hu.comp measurable_fst).mul (hv.comp measurable_snd)
  rw [←lintegral_indicator ((hS.prod hT).preimage hMe)]
  have hEq:(e ⁻¹' (S×ˢT)).indicator (fun x=>w (L x))=H ∘ e:=by
    funext x
    by_cases h1:(e x).1∈S <;> by_cases h2:(e x).2∈T
    · rw [indicator_of_mem (show x∈e ⁻¹' (S×ˢT) from ⟨h1,h2⟩)]
      change w (L x)=u (e x).1*v (e x).2
      unfold u v; rw [indicator_of_mem h1,indicator_of_mem h2,one_mul,he]
    · rw [indicator_of_notMem (fun (h:x∈e ⁻¹' (S×ˢT))=>h2 h.2)]
      simp [H,u,v,h1,h2]
    · rw [indicator_of_notMem (fun (h:x∈e ⁻¹' (S×ˢT))=>h1 h.1)]
      simp [H,u,v,h1]
    · rw [indicator_of_notMem (fun (h:x∈e ⁻¹' (S×ˢT))=>h1 h.1)]
      simp [H,u,v,h1]
  rw [hEq]
  change (∫⁻x,H (e x) ∂volume)=_
  rw [←lintegral_map hH hMe,hc,lintegral_smul_measure,lintegral_prod_mul hu.aemeasurable hv.aemeasurable]
  unfold u v
  rw [lintegral_indicator hS,lintegral_indicator hT,lintegral_const,Measure.restrict_apply_univ,mul_assoc,smul_eq_mul,one_mul,mul_assoc]

def liftedCurveInput {n:ℕ} {L:Ambient n→ₗ[ℝ] Ambient 2}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient 2)) (R m:ℝ) (x:Ambient n):ℂ:=by
  classical
  exact if (e x).1∈ball 0 (2*R) then curveInput m (L x) else 0

theorem liftedCurveInput_measurable {n:ℕ} {L:Ambient n→ₗ[ℝ] Ambient 2}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient 2)) (R m:ℝ):
    Measurable (liftedCurveInput e R m):=by
  classical
  unfold liftedCurveInput
  exact ((curveInput_measurable m).comp L.continuous_of_finiteDimensional.measurable).ite
    (measurableSet_ball.preimage (measurable_fst.comp e.toContinuousLinearEquiv.continuous.measurable)) measurable_const

theorem liftedCurveInput_mass {n:ℕ} {L:Ambient n→ₗ[ℝ] Ambient 2}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient 2)) {c:ℝ≥0∞}
    (he:∀x,(e x).2=L x)
    (hc:volume.map e=c • ((Measure.addHaar:Measure (LinearMap.ker L)).prod volume))
    (R:ℝ) {m:ℝ} (hm:1<m):
    (∫⁻x,ENNReal.ofReal (‖liftedCurveInput e R m x‖^2) ∂volume)=
      c*((Measure.addHaar:Measure (LinearMap.ker L)) (ball 0 (2*R)))*ENNReal.ofReal (4*Real.log m):=by
  classical
  let A:=e ⁻¹' (ball 0 (2*R)×ˢ(univ:Set (Ambient 2)))
  have hA:MeasurableSet A:=(measurableSet_ball.prod MeasurableSet.univ).preimage e.toContinuousLinearEquiv.continuous.measurable
  have hEq:(fun x=>ENNReal.ofReal (‖liftedCurveInput e R m x‖^2))=
      A.indicator (fun x=>ENNReal.ofReal (‖curveInput m (L x)‖^2)):=by
    funext x
    by_cases hx:(e x).1∈ball 0 (2*R)
    · rw [liftedCurveInput,if_pos hx,indicator_of_mem (show x∈A from ⟨hx,mem_univ _⟩)]
    · rw [liftedCurveInput,if_neg hx,indicator_of_notMem (fun (h:x∈A)=>hx h.1)]
      norm_num
  rw [hEq,lintegral_indicator hA]
  unfold A
  rw [split_lintegral_weight e he hc measurableSet_ball MeasurableSet.univ
      (w:=fun y=>ENNReal.ofReal (‖curveInput m y‖^2)) (ENNReal.measurable_ofReal.comp ((curveInput_measurable m).norm.pow_const 2)),
    Measure.restrict_univ,curveInput_lintegral hm]

theorem liftedCurveInput_shift {n m:ℕ} {L:Ambient n→ₗ[ℝ] Ambient 2}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient 2)) (he:∀x,(e x).2=L x)
    {R:ℝ} (hR:0<R) (hm:1<(m:ℝ)) (q:Fin 1→Fin m) (x v:Ambient n)
    (hs:0<L x 0) (hs1:L x 0<1) (hV:L v=gridDirection q)
    (hx:‖(e x).1‖<R) (hv:‖(e v).1‖≤R) (t:ℝ):
    liftedCurveInput e R m (x-t • v)=curveInput m (L x-t • gridDirection q):=by
  classical
  by_cases ht:|t|≤1
  · have hKer:‖(e (x-t • v)).1‖<2*R:=by
      rw [map_sub,map_smul]
      change ‖(e x).1-t • (e v).1‖<2*R
      have H:=norm_sub_le (e x).1 (t • (e v).1)
      rw [norm_smul,Real.norm_eq_abs] at H
      have H': |t| *‖(e v).1‖≤R:=(mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans (by simpa using hv)
      linarith
    unfold liftedCurveInput
    rw [if_pos (by simpa [Metric.mem_ball,dist_zero_right] using hKer),map_sub,map_smul,hV]
  · have hZero:curveInput m (L x-t • gridDirection q)=0:=by
      have hOut:t≤ -1∨1≤t:=by
        by_contra! H
        exact ht (abs_le.mpr ⟨H.1.le,H.2.le⟩)
      have hZ:=curveV_zero_off q (L x) t (hOut.elim (fun H=>Or.inr (by linarith)) (fun H=>Or.inl (by linarith [inv_nonneg.mpr (show (0:ℝ)≤m by positivity)])))
      unfold curveInput curveV at *
      rw [hZ,Complex.ofReal_zero]
    unfold liftedCurveInput
    rw [L.map_sub,L.map_smul,hV,hZero,ite_self]

theorem liftedCurveInput_operators {n m:ℕ} {L:Ambient n→ₗ[ℝ] Ambient 2}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient 2)) (he:∀x,(e x).2=L x)
    {R:ℝ} (hR:0<R) (hm:1<(m:ℝ)) (q:Fin 1→Fin m) (x v:Ambient n)
    (hs:0<L x 0) (hs1:L x 0<1) (hV:L v=gridDirection q)
    (hx:‖(e x).1‖<R) (hv:‖(e v).1‖≤R):
    lineAverage v (L x 0) (liftedCurveInput e R m) x=
      lineAverage (gridDirection q) (L x 0) (curveInput m) (L x) ∧
    lineHilbertTruncation v (L x 0/4) (liftedCurveInput e R m) x=
      lineHilbertTruncation (gridDirection q) (L x 0/4) (curveInput m) (L x) :=by
  have H:=liftedCurveInput_shift e he hR hm q x v hs hs1 hV hx hv
  constructor
  · unfold lineAverage; simp_rw [H]
  · unfold lineHilbertTruncation; simp_rw [H]

end
end R604
