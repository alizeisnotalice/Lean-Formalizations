module
public import R604.ActualPlaneAE

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section

theorem planeMaximal_eq_biSup {n d:ℕ} (V:Finset (PlaneMatrix n)) (f:Ambient n→ℂ) (x:Ambient n):
    planeMaximal d V f x=⨆v∈V,planeMaximal d {v} f x := by
  unfold planeMaximal
  simp only [Finset.mem_singleton,iSup_iSup_eq_left]

theorem plane_finite_strong_two {n d:ℕ} (hd:0<d) (V:Finset (PlaneMatrix n)) (hV:∀P∈V,IsPlaneProjection d P)
    (f:Ambient n→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤) :
    AEMeasurable (planeMaximal d V f) volume ∧
    (∫⁻x,(planeMaximal d V f x)^2 ∂volume)≤(V.card:ℝ≥0∞)*((HL.unitVolume d)^2*(8*3^d))*
      (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume) := by
  have h:=fun v hv=>plane_singleton_strong_two hd v (hV v hv) f hf hFin
  constructor
  · have hV:planeMaximal d V f = fun x=>⨆v∈V,planeMaximal d {v} f x:=funext (planeMaximal_eq_biSup V f)
    rw [hV]
    exact AEMeasurable.biSup (V:Set (PlaneMatrix n)) V.finite_toSet.countable (fun v hv=>(h v hv).1)
  · have hPt:∀x,(planeMaximal d V f x)^2 ≤ ∑v∈V,(planeMaximal d {v} f x)^2 := by
      intro x
      have hM:planeMaximal d V f x ≤ (∑v∈V,(planeMaximal d {v} f x)^2)^(1/2:ℝ) := by
        rw [planeMaximal_eq_biSup]
        refine iSup_le fun v=>iSup_le fun hv=>?_
        have hv' := Finset.single_le_sum (f:=fun v=>(planeMaximal d {v} f x)^2)
          (fun _ _=>zero_le) hv
        have hR:=ENNReal.rpow_le_rpow hv' (by norm_num:0≤(1/2:ℝ))
        rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul] at hR
        simpa using hR
      have HH:=ENNReal.rpow_le_rpow hM (by norm_num:0≤(2:ℝ))
      rw [←ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one] at HH
      simpa using HH
    apply (lintegral_mono hPt).trans
    rw [lintegral_finsetSum' V (fun v hv=>(h v hv).1.pow_const 2)]
    calc _ ≤ ∑v∈V,((HL.unitVolume d)^2*(8*3^d))*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume):=
            Finset.sum_le_sum fun v hv=>(h v hv).2
         _ = _:=by rw [Finset.sum_const,nsmul_eq_mul];ac_rfl

theorem plane_finite_weak_one {n d:ℕ} (hd:0<d) (V:Finset (PlaneMatrix n)) (hV:∀P∈V,IsPlaneProjection d P)
    (f:Ambient n→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)≠⊤) {c:ℝ≥0∞} (hc:0<c) (hct:c≠⊤) :
    volume {x|c<planeMaximal d V f x}≤(V.card:ℝ≥0∞)*(HL.unitVolume d*(3:ℝ≥0∞)^d)*
      (∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)/c := by
  have hSet:{x|c<planeMaximal d V f x}=⋃v∈V,{x|c<planeMaximal d {v} f x}:=by
    ext x
    simp only [mem_setOf_eq,mem_iUnion]
    rw [planeMaximal_eq_biSup V f x]
    simp only [lt_iSup_iff]
  rw [hSet]
  apply (measure_biUnion_finset_le V _).trans
  calc _ ≤ ∑v∈V,(HL.unitVolume d*(3:ℝ≥0∞)^d)*(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)/c :=
        Finset.sum_le_sum fun v hv=>plane_singleton_weak_one hd v (hV v hv) f hf hFin hc hct
       _ = _:=by rw [Finset.sum_const,nsmul_eq_mul];simp only [div_eq_mul_inv,mul_assoc]

end
end R604
