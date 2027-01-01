module
public import R604.ActualLineAE

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section

theorem lineMaximal_zero_singleton {n:ℕ} (f:Ambient n→ℂ) (x:Ambient n) :
    lineMaximal {0} f x=ENNReal.ofReal ‖f x‖ := by
  unfold lineMaximal
  simp only [Finset.mem_singleton,iSup_iSup_eq_left]
  apply le_antisymm
  · exact iSup_le fun r=>iSup_le fun hr=>by rw [lineAverage_zero r hr]
  · exact le_iSup_of_le 1 (le_iSup_of_le zero_lt_one (by rw [lineAverage_zero 1 zero_lt_one]))

theorem line_singleton_strong_two (n:ℕ) (v:Ambient (n+1))
    (f:Ambient (n+1)→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤) :
    AEMeasurable (lineMaximal {v} f) volume ∧
    (∫⁻x,(lineMaximal {v} f x)^2 ∂volume)≤24*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume) := by
  by_cases hz:v=0
  · subst v
    have hZ:lineMaximal {0} f = fun x=>ENNReal.ofReal ‖f x‖ := funext (lineMaximal_zero_singleton f)
    rw [hZ]
    simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)]
    exact ⟨hf.norm.aemeasurable.ennreal_ofReal,by
      calc _ = 1*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume):=(one_mul _).symm
           _ ≤ _:=mul_le_mul' (by norm_num) le_rfl⟩
  · let u:Ambient (n+1):=‖v‖⁻¹ • v
    have hN:0<‖v‖:=norm_pos_iff.mpr hz
    have hu:‖u‖=1:=by
      dsimp [u]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN),inv_mul_cancel₀ hN.ne']
    have he:(fun x=>lineMaximal {u} f x)=lineMaximal {v} f:=by
      funext x
      exact lineMaximal_singleton_smul v ‖v‖⁻¹ (inv_ne_zero hN.ne') f x
    rw [←he]
    exact line_unit_strong_two n hu f hf hFin

theorem line_singleton_weak_one (n:ℕ) (v:Ambient (n+1))
    (f:Ambient (n+1)→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)≠⊤) {c:ℝ≥0∞} (hc:0<c) (hct:c≠⊤) :
    volume {x|c<lineMaximal {v} f x}≤3*(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)/c := by
  by_cases hz:v=0
  · subst v
    simp_rw [lineMaximal_zero_singleton]
    have H:=mul_meas_ge_le_lintegral₀ (μ:=volume) hf.norm.aemeasurable.ennreal_ofReal c
    have hSub:{x|c<ENNReal.ofReal ‖f x‖}⊆{x|c≤ENNReal.ofReal ‖f x‖}:=by
      intro x hx
      change c≤ENNReal.ofReal ‖f x‖
      exact le_of_lt hx
    apply (measure_mono hSub).trans
    apply (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hct)).mpr
    calc _ ≤ (∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume):=by
              rw [mul_comm]
              exact H
         _ ≤ _:=by
           calc _ =1*(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume):=(one_mul _).symm
                _ ≤ _:=mul_le_mul' (by norm_num) le_rfl
  · let u:Ambient (n+1):=‖v‖⁻¹ • v
    have hN:0<‖v‖:=norm_pos_iff.mpr hz
    have hu:‖u‖=1:=by
      dsimp [u]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN),inv_mul_cancel₀ hN.ne']
    have he:(fun x=>lineMaximal {u} f x)=lineMaximal {v} f:=by
      funext x
      exact lineMaximal_singleton_smul v ‖v‖⁻¹ (inv_ne_zero hN.ne') f x
    simp_rw [←he]
    exact line_unit_weak_one n hu f hf hFin hc hct

theorem lineMaximal_eq_biSup {n:ℕ} (V:Finset (Ambient n)) (f:Ambient n→ℂ) (x:Ambient n):
    lineMaximal V f x=⨆v∈V,lineMaximal {v} f x := by
  unfold lineMaximal
  simp only [Finset.mem_singleton,iSup_iSup_eq_left]

theorem line_finite_strong_two (n:ℕ) (V:Finset (Ambient (n+1)))
    (f:Ambient (n+1)→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤) :
    AEMeasurable (lineMaximal V f) volume ∧
    (∫⁻x,(lineMaximal V f x)^2 ∂volume)≤(V.card:ℝ≥0∞)*24*
      (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume) := by
  have h:=fun v=>line_singleton_strong_two n v f hf hFin
  constructor
  · have hV:lineMaximal V f = fun x=>⨆v∈V,lineMaximal {v} f x:=funext (lineMaximal_eq_biSup V f)
    rw [hV]
    exact AEMeasurable.biSup (V:Set (Ambient (n+1))) V.finite_toSet.countable (fun v _=>(h v).1)
  · have hPt:∀x,(lineMaximal V f x)^2 ≤ ∑v∈V,(lineMaximal {v} f x)^2 := by
      intro x
      have hM:lineMaximal V f x ≤ (∑v∈V,(lineMaximal {v} f x)^2)^(1/2:ℝ) := by
        rw [lineMaximal_eq_biSup]
        refine iSup_le fun v=>iSup_le fun hv=>?_
        have hv' := Finset.single_le_sum (f:=fun v=>(lineMaximal {v} f x)^2)
          (fun _ _=>zero_le) hv
        have hR:=ENNReal.rpow_le_rpow hv' (by norm_num:0≤(1/2:ℝ))
        rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul] at hR
        simpa using hR
      have HH:=ENNReal.rpow_le_rpow hM (by norm_num:0≤(2:ℝ))
      rw [←ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one] at HH
      simpa using HH
    apply (lintegral_mono hPt).trans
    rw [lintegral_finsetSum' V (fun v _=>(h v).1.pow_const 2)]
    calc _ ≤ ∑v∈V,24*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume):=
            Finset.sum_le_sum fun v _=>(h v).2
         _ = _:=by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]

theorem line_finite_weak_one (n:ℕ) (V:Finset (Ambient (n+1)))
    (f:Ambient (n+1)→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)≠⊤) {c:ℝ≥0∞} (hc:0<c) (hct:c≠⊤) :
    volume {x|c<lineMaximal V f x}≤(V.card:ℝ≥0∞)*3*
      (∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)/c := by
  have hSet:{x|c<lineMaximal V f x}=⋃v∈V,{x|c<lineMaximal {v} f x}:=by
    ext x
    simp only [mem_setOf_eq,mem_iUnion]
    rw [lineMaximal_eq_biSup V f x]
    simp only [lt_iSup_iff]
  rw [hSet]
  apply (measure_biUnion_finset_le V _).trans
  calc _ ≤ ∑v∈V,3*(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)/c :=
        Finset.sum_le_sum fun v _=>line_singleton_weak_one n v f hf hFin hc hct
       _ = _:=by rw [Finset.sum_const,nsmul_eq_mul];simp only [div_eq_mul_inv,mul_assoc]

end
end R604
