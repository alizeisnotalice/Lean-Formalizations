module
public import R604.ActualSection11SharpLower

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal Topology
noncomputable section

def liftedGeneralInput {n k:ℕ}{L:Ambient n→ₗ[ℝ] Ambient k}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k))(R:ℝ)
    (g:Ambient k→ℂ)(x:Ambient n):ℂ:=by
  classical
  exact if (e x).1∈ball 0 R then g (L x) else 0

theorem liftedGeneralInput_measurable {n k:ℕ}{L:Ambient n→ₗ[ℝ] Ambient k}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k))(R:ℝ)
    {g:Ambient k→ℂ}(hg:Measurable g):
    Measurable (liftedGeneralInput e R g):=by
  classical
  unfold liftedGeneralInput
  exact (hg.comp L.continuous_of_finiteDimensional.measurable).ite
    (measurableSet_ball.preimage (measurable_fst.comp e.toContinuousLinearEquiv.continuous.measurable)) measurable_const

theorem liftedGeneralInput_mass {n k:ℕ}{L:Ambient n→ₗ[ℝ] Ambient k}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k)) {c:ℝ≥0∞}
    (he:∀x,(e x).2=L x)
    (hc:volume.map e=c • ((Measure.addHaar:Measure (LinearMap.ker L)).prod volume))
    (R:ℝ){g:Ambient k→ℂ}(hg:Measurable g){p:ℝ}(hp:0<p):
    (∫⁻x,ENNReal.ofReal (‖liftedGeneralInput e R g x‖^p) ∂volume)=
      c*((Measure.addHaar:Measure (LinearMap.ker L)) (ball 0 R))*
      (∫⁻y,ENNReal.ofReal (‖g y‖^p) ∂volume):=by
  classical
  let A:=e ⁻¹' (ball 0 R×ˢ(univ:Set (Ambient k)))
  have hA:MeasurableSet A:=(measurableSet_ball.prod MeasurableSet.univ).preimage e.toContinuousLinearEquiv.continuous.measurable
  have hEq:(fun x=>ENNReal.ofReal (‖liftedGeneralInput e R g x‖^p))=
      A.indicator (fun x=>ENNReal.ofReal (‖g (L x)‖^p)):=by
    funext x
    by_cases hx:(e x).1∈ball 0 R
    · rw [liftedGeneralInput,if_pos hx,indicator_of_mem (show x∈A from ⟨hx,mem_univ _⟩)]
    · rw [liftedGeneralInput,if_neg hx,indicator_of_notMem (fun (h:x∈A)=>hx h.1)]
      simp [Real.zero_rpow hp.ne']
  rw [hEq,lintegral_indicator hA]
  unfold A
  rw [split_lintegral_weight e he hc measurableSet_ball MeasurableSet.univ
      (w:=fun y=>ENNReal.ofReal (‖g y‖^p)) (ENNReal.measurable_ofReal.comp (hg.norm.pow_const p)),
    Measure.restrict_univ]

theorem liftedGeneralInput_shift {n k:ℕ}{L:Ambient n→ₗ[ℝ] Ambient k}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k))
    {R A:ℝ}(g:Ambient k→ℂ)(x v:Ambient n)(t:ℝ)
    (hx:‖(e x).1‖<R-A)(ht:|t| *‖(e v).1‖≤A):
    liftedGeneralInput e R g (x-t • v)=g (L x-t • L v):=by
  classical
  have hKer:‖(e (x-t • v)).1‖<R:=by
    rw [map_sub,map_smul]
    change ‖(e x).1-t • (e v).1‖<R
    have H:=norm_sub_le (e x).1 (t • (e v).1)
    rw [norm_smul,Real.norm_eq_abs] at H
    linarith
  unfold liftedGeneralInput
  rw [if_pos (by simpa [Metric.mem_ball,dist_zero_right] using hKer),map_sub,map_smul]

theorem liftedGeneralInput_zero_shift {n k:ℕ}{L:Ambient n→ₗ[ℝ] Ambient k}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k))
    (R:ℝ)(g:Ambient k→ℂ)(x v:Ambient n)(t:ℝ)
    (hg:g (L x-t • L v)=0):
    liftedGeneralInput e R g (x-t • v)=g (L x-t • L v):=by
  classical
  unfold liftedGeneralInput
  rw [L.map_sub,L.map_smul,hg,ite_self]

theorem liftedGeneralInput_average {n k:ℕ}{L:Ambient n→ₗ[ℝ] Ambient k}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k))
    {R A r:ℝ}(hr:0<r)(g:Ambient k→ℂ)(x v:Ambient n)
    (hx:‖(e x).1‖<R-A)(hv:r*‖(e v).1‖≤A):
    lineAverage v r (liftedGeneralInput e R g) x=lineAverage (L v) r g (L x):=by
  unfold lineAverage
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have hT:|t|≤r:=by
    rw [uIcc_of_le (by linarith: -r≤r)] at ht
    exact abs_le.mpr ht
  change ‖liftedGeneralInput e R g (x-t • v)‖=‖g (L x-t • L v)‖
  rw [liftedGeneralInput_shift e g x v t hx ((mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans hv)]

theorem liftedGeneralInput_hilbert {n k:ℕ}{L:Ambient n→ₗ[ℝ] Ambient k}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k))
    {R A B K T:ℝ}(g:Ambient k→ℂ)(x v:Ambient n)
    (hx:‖(e x).1‖<R-A)(hX:‖L x‖≤K)
    (hSupport:∀y:Ambient k,B<‖y‖→g y=0)
    (hv:T*‖(e v).1‖≤A)(hT:B+K≤T*‖L v‖)(hV:L v≠0)(ε:ℝ):
    lineHilbertTruncation v ε (liftedGeneralInput e R g) x=
      lineHilbertTruncation (L v) ε g (L x):=by
  have hPos:0<‖L v‖:=norm_pos_iff.mpr hV
  have hEq:∀t:ℝ,liftedGeneralInput e R g (x-t • v)=g (L x-t • L v):=by
    intro t
    by_cases h:|t|≤T
    · exact liftedGeneralInput_shift e g x v t hx
        ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans hv)
    · apply liftedGeneralInput_zero_shift
      apply hSupport
      have H:=norm_sub_le (t • L v) (L x)
      have H':‖t • L v‖≤‖L x-t • L v‖+‖L x‖:=by
        have HH:=norm_sub_le (t • L v) (L x)
        have U:=norm_add_le (L x-t • L v) (-L x)
        have eq:(L x-t • L v)+(-L x)=-(t • L v):=by abel
        rw [eq,norm_neg,norm_neg] at U
        exact U
      rw [norm_smul,Real.norm_eq_abs] at H'
      have hLT:=mul_lt_mul_of_pos_right (lt_of_not_ge h) hPos
      linarith
  unfold lineHilbertTruncation
  simp_rw [hEq]

end
end R604
