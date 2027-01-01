module
public import R604.ActualHilbertFubini

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem line_unit_hilbert_strong_two (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    (f:Ambient (n+1)→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤) :
    AEMeasurable (lineHilbertMaximal {u} f) volume ∧
    (∫⁻x,(lineHilbertMaximal {u} f x)^2 ∂volume)≤24576*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume) := by
  let g:=hf.mk f
  have hg:Measurable g:=hf.stronglyMeasurable_mk.measurable
  have heq:f =ᵐ[volume] g:=hf.ae_eq_mk
  have hi:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)=∫⁻x,ENNReal.ofReal (‖g x‖^2) ∂volume:=by
    apply lintegral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
  have H:=line_unit_hilbert_strong_two_measurable n hu g hg (hi ▸ hFin)
  have hM:=line_unit_hilbert_ae_eq n hu heq
  refine ⟨H.1.congr hM.symm,?_⟩
  have hI:(∫⁻x,(lineHilbertMaximal {u} f x)^2 ∂volume)=∫⁻x,(lineHilbertMaximal {u} g x)^2 ∂volume:=by
    apply lintegral_congr_ae
    filter_upwards [hM] with x hx
    rw [hx]
  rw [hI,hi]
  exact H.2

theorem line_unit_hilbert_weak_one (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    (f:Ambient (n+1)→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)≠⊤)
    {t:ℝ} (ht:0<t) :
    ENNReal.ofReal t*volume {x|ENNReal.ofReal (4*t)<lineHilbertMaximal {u} f x} ≤ 100000*(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume) := by
  let g:=hf.mk f
  have hg:Measurable g:=hf.stronglyMeasurable_mk.measurable
  have heq:f =ᵐ[volume] g:=hf.ae_eq_mk
  have hi:(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)=∫⁻x,ENNReal.ofReal ‖g x‖ ∂volume:=by
    apply lintegral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
  have hM:=line_unit_hilbert_ae_eq n hu heq
  have hSets:{x|ENNReal.ofReal (4*t)<lineHilbertMaximal {u} f x} =ᵐ[volume] {x|ENNReal.ofReal (4*t)<lineHilbertMaximal {u} g x}:=by
    apply Filter.eventuallyEqSet_iff.mpr
    filter_upwards [hM] with x hx
    simp only [mem_setOf_eq,hx]
  rw [measure_congr hSets,hi]
  exact line_unit_hilbert_weak_one_measurable n hu g hg (hi ▸ hFin) ht

theorem lineHilbert_singleton_strong_two (n:ℕ) (v:Ambient (n+1)) (hv:v≠0)
    (f:Ambient (n+1)→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤) :
    AEMeasurable (lineHilbertMaximal {v} f) volume ∧
    (∫⁻x,(lineHilbertMaximal {v} f x)^2 ∂volume)≤24576*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume) := by
  let u:Ambient (n+1):=‖v‖⁻¹ • v
  have hN:0<‖v‖:=norm_pos_iff.mpr hv
  have hu:‖u‖=1:=by
    dsimp [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN),inv_mul_cancel₀ hN.ne']
  have he:(fun x=>lineHilbertMaximal {u} f x)=lineHilbertMaximal {v} f:=by
    funext x
    exact lineHilbertMaximal_singleton_smul v ‖v‖⁻¹ (inv_ne_zero hN.ne') f x
  rw [←he]
  exact line_unit_hilbert_strong_two n hu f hf hFin

theorem lineHilbert_singleton_weak_one (n:ℕ) (v:Ambient (n+1)) (hv:v≠0)
    (f:Ambient (n+1)→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)≠⊤) {t:ℝ} (ht:0<t) :
    ENNReal.ofReal t*volume {x|ENNReal.ofReal (4*t)<lineHilbertMaximal {v} f x}≤
      100000*(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume) := by
  let u:Ambient (n+1):=‖v‖⁻¹ • v
  have hN:0<‖v‖:=norm_pos_iff.mpr hv
  have hu:‖u‖=1:=by
    dsimp [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN),inv_mul_cancel₀ hN.ne']
  have he:(fun x=>lineHilbertMaximal {u} f x)=lineHilbertMaximal {v} f:=by
    funext x
    exact lineHilbertMaximal_singleton_smul v ‖v‖⁻¹ (inv_ne_zero hN.ne') f x
  simp_rw [←he]
  exact line_unit_hilbert_weak_one n hu f hf hFin ht

theorem lineHilbertMaximal_eq_biSup {n:ℕ} (V:Finset (Ambient n)) (f:Ambient n→ℂ) (x:Ambient n):
    lineHilbertMaximal V f x=⨆v∈V,lineHilbertMaximal {v} f x := by
  unfold lineHilbertMaximal
  simp only [Finset.mem_singleton,iSup_iSup_eq_left]
theorem lineHilbert_finite_strong_two (n:ℕ) (V:Finset (Ambient (n+1))) (hV:∀v∈V,v≠0)
    (f:Ambient (n+1)→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤) :
    AEMeasurable (lineHilbertMaximal V f) volume ∧
    (∫⁻x,(lineHilbertMaximal V f x)^2 ∂volume)≤(V.card:ℝ≥0∞)*24576*
      (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume) := by
  have h:=fun (v:Ambient (n+1)) (hv:v∈V)=>lineHilbert_singleton_strong_two n v (hV v hv) f hf hFin
  constructor
  · have hV:lineHilbertMaximal V f = fun x=>⨆v∈V,lineHilbertMaximal {v} f x:=funext (lineHilbertMaximal_eq_biSup V f)
    rw [hV]
    exact AEMeasurable.biSup (V:Set (Ambient (n+1))) V.finite_toSet.countable (fun v hv=>(h v hv).1)
  · have hPt:∀x,(lineHilbertMaximal V f x)^2 ≤ ∑v∈V,(lineHilbertMaximal {v} f x)^2 := by
      intro x
      have hM:lineHilbertMaximal V f x ≤ (∑v∈V,(lineHilbertMaximal {v} f x)^2)^(1/2:ℝ) := by
        rw [lineHilbertMaximal_eq_biSup]
        refine iSup_le fun v=>iSup_le fun hv=>?_
        have hv' := Finset.single_le_sum (f:=fun v=>(lineHilbertMaximal {v} f x)^2)
          (fun _ _=>zero_le) hv
        have hR:=ENNReal.rpow_le_rpow hv' (by norm_num:0≤(1/2:ℝ))
        rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul] at hR
        simpa using hR
      have HH:=ENNReal.rpow_le_rpow hM (by norm_num:0≤(2:ℝ))
      rw [←ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one] at HH
      simpa using HH
    apply (lintegral_mono hPt).trans
    rw [lintegral_finsetSum' V (fun v hv=>(h v hv).1.pow_const 2)]
    calc _ ≤ ∑v∈V,24576*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume):=
            Finset.sum_le_sum fun v hv=>(h v hv).2
         _ = _:=by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]


theorem lineHilbert_finite_weak_one (n:ℕ) (V:Finset (Ambient (n+1))) (hV:∀v∈V,v≠0)
    (f:Ambient (n+1)→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)≠⊤) {t:ℝ} (ht:0<t) :
    ENNReal.ofReal t*volume {x|ENNReal.ofReal (4*t)<lineHilbertMaximal V f x}≤
      (V.card:ℝ≥0∞)*100000*(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume) := by
  have hSet:{x|ENNReal.ofReal (4*t)<lineHilbertMaximal V f x}=
      ⋃v∈V,{x|ENNReal.ofReal (4*t)<lineHilbertMaximal {v} f x}:=by
    ext x
    simp only [mem_setOf_eq,mem_iUnion]
    rw [lineHilbertMaximal_eq_biSup V f x]
    simp only [lt_iSup_iff]
  rw [hSet]
  apply (mul_le_mul' le_rfl (measure_biUnion_finset_le V _)).trans
  rw [Finset.mul_sum]
  calc _≤∑v∈V,100000*(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume):=
        Finset.sum_le_sum fun v hv=>lineHilbert_singleton_weak_one n v (hV v hv) f hf hFin ht
       _=_:=by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]

end
end R604
