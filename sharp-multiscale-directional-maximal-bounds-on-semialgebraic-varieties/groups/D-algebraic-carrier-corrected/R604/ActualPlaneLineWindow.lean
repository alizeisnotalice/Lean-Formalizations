module
public import R604.ActualPlaneBallDilation

@[expose] public section
namespace R604
open Set MeasureTheory MeasureTheory.Measure Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1500000

def planeUnitWindow:Set (Ambient 1):={u|u 0∈Icc (1:ℝ) 2}

theorem planeUnitWindow_measurable:MeasurableSet planeUnitWindow:=
  measurableSet_Icc.preimage (by fun_prop)

theorem planeUnitWindow_volume:(volume:Measure (Ambient 1)) planeUnitWindow=1:=by
  let e:=MeasurableEquiv.toLp 2 (Fin 1→ℝ)
  have hp:=PiLp.volume_preserving_toLp (Fin 1)
  rw [←hp.measure_preimage planeUnitWindow_measurable.nullMeasurableSet]
  change volume (e ⁻¹' planeUnitWindow)=_
  have hPre:e ⁻¹' planeUnitWindow=Set.pi univ (fun _:Fin 1=>Icc (1:ℝ) 2):=by
    ext t
    change t 0∈Icc (1:ℝ) 2↔_
    simp only [Set.mem_pi,Set.mem_univ,true_implies]
    exact ⟨fun h i=>by fin_cases i;exact h,fun h=>h 0⟩
  rw [hPre]
  change (Measure.pi fun _:Fin 1=>(volume:Measure ℝ)) (Set.pi univ (fun _:Fin 1=>Icc (1:ℝ) 2))=_
  rw [Measure.pi_pi]
  norm_num [Real.volume_Icc]

def planeLineRatMax {n:ℕ}(v:Ambient n)(f:Ambient n→ℂ)(x:Ambient n):ℝ≥0∞:=
  ⨆q:Fin 1→ℚ,⨆(_:∀i,0<q i),groupRadiusAvg (fun _:Fin 1=>v) (fun i=>(q i:ℝ)) f x

theorem actual_plane_line_window_majorant {n:ℕ}(v:Ambient n){R:ℝ}(hR:0<R)
    (f:Ambient n→ℂ)(hf:Measurable f)(x:Ambient n):
    (∫⁻u in planeUnitWindow,ENNReal.ofReal ‖f (x-(R*u 0) • v)‖)≤4*planeLineRatMax v f x:=by
  let G:Ambient 1→ℝ≥0∞:=fun u=>ENNReal.ofReal ‖f (x-(R*u 0) • v)‖
  have hG:Measurable G:=((hf.comp (by fun_prop)).norm).ennreal_ofReal
  have hSub:planeUnitWindow⊆groupRadiusBox (fun _:Fin 1=>2):=by
    intro u hu i
    fin_cases i
    change u 0∈Icc (-2:ℝ) 2
    exact ⟨by linarith [hu.1],hu.2⟩
  apply (lintegral_mono_set (f:=G) hSub).trans
  let q:Fin 1→ℝ:=fun _=>2*R
  let hq:∀i,0<q i:=fun _=>by dsimp [q];positivity
  let g:Ambient 1→ℝ≥0∞:=fun t=>ENNReal.ofReal (groupShiftNorm (fun _:Fin 1=>v) f x t)
  have hg:Measurable g:=(groupShiftNorm_measurable _ hf x).ennreal_ofReal
  have H2:=groupDilation_lintegral (fun _:Fin 1=>2) (fun _=>by norm_num) hG
  have HR:=groupDilation_lintegral q hq hg
  have hEq:∀t:Ambient 1,G (groupDilation (fun _:Fin 1=>2) (fun _=>by norm_num) t)=g (groupDilation q hq t):=by
    intro t
    simp [G,g,groupShiftNorm,groupDilation_eval,q]
    congr 2
    ring
  simp_rw [hEq] at H2
  rw [HR] at H2
  have hTwo:(2:ℝ≥0∞)^1/groupRadiusVolume (fun _:Fin 1=>2)=1/2:=by
    rw [groupRadiusVolume_const 2 (by norm_num)]
    norm_num
    rw [show (4:ℝ≥0∞)=2*2 by norm_num,div_eq_mul_inv,ENNReal.mul_inv (Or.inl (by norm_num:(2:ℝ≥0∞)≠0)) (Or.inl (by norm_num:(2:ℝ≥0∞)≠⊤)),←mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  rw [hTwo] at H2
  have H4:(∫⁻t in groupRadiusBox (fun _:Fin 1=>2),G t)=4*groupRadiusAvg (fun _:Fin 1=>v) q f x:=by
    unfold groupRadiusAvg
    change _=4*((∫⁻t in groupRadiusBox q,g t)/groupRadiusVolume q)
    let I:ℝ≥0∞:=∫⁻t in groupRadiusBox q,g t
    let K:ℝ≥0∞:=∫⁻t in groupRadiusBox (fun _:Fin 1=>2),G t
    change K=4*(I/groupRadiusVolume q)
    calc
      K=2*(1/2*K):=by
        rw [one_div,←mul_assoc,ENNReal.mul_inv_cancel (by norm_num:(2:ℝ≥0∞)≠0) (by norm_num),one_mul]
      _=2*((2:ℝ≥0∞)^1/groupRadiusVolume q*I):=congrArg (fun z:ℝ≥0∞=>2*z) H2.symm
      _=4*(I/groupRadiusVolume q):=by
        rw [pow_one,show (4:ℝ≥0∞)=2*2 by norm_num,div_eq_mul_inv,div_eq_mul_inv]
        ac_rfl
  rw [H4]
  apply mul_le_mul' le_rfl
  unfold planeLineRatMax
  rw [←groupRadiusAvg_allRadii_rat]
  exact le_iSup_of_le q (le_iSup_of_le hq le_rfl)

end
end R604
