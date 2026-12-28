module
public import R564R566.ConvergenceCompleteGroups
public import R564R566.ConvergenceDivergence
public import R564R566.DivergentResidue
@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace PTZ.R564R566

universe convU
variable {Ω:Type convU} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ] 
variable (V:ProbabilityAction ℤ Ω μ) {k:ℕ} (a:Fin k → ℤ) (f:Fin k → Ω → ℂ)
variable (hf:∀ i,Measurable (f i)) (B:ℝ) (hB:0<B) (hb:∀ i x,‖f i x‖≤B)

def residueInput (i:Fin k) (x:Ω) : ComplexDisk :=
  normalizeInput f B hB hb i (V.shift (a i) x)

include hf in
theorem residueInput_measurable (i:Fin k) : Measurable (residueInput μ V a f B hB hb i) :=
  (normalizeInput_measurable f B hB hb hf i).comp (V.preserving _).measurable

theorem residuePowerPoint (n:ℕ) (x:Ω) :
    powerPoint V a f ((3*n+1:ℕ):ℤ) x =
      (B:ℂ)^k * powerPoint V (fun i=>3*a i) (fun i y=>(residueInput μ V a f B hB hb i y:ℂ)) (n:ℤ) x := by
  unfold powerPoint
  calc
    _ = ∏i:Fin k,(B:ℂ)*(residueInput μ V a f B hB hb i (V.shift ((3*a i)*(n:ℤ)) x):ℂ) := by
      apply prod_congr rfl
      intro i hi
      rw [residueInput,←V.shift_add]
      have h : a i*((3*n+1:ℕ):ℤ)=a i+3*a i*(n:ℤ) := by push_cast;ring
      rw [h]
      change _=(B:ℂ)*(_/(B:ℂ))
      field_simp
    _ = _ := by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

variable {F:ℕ → ℕ} (G:ConvergenceGeometry.{convU} F)

def residueCesaroLp (N:ℕ) : ParameterL2 μ :=
  (B:ℂ)^k • ((N:ℝ)⁻¹ • ∑n∈range N,boundedPowerVector μ V (residueInput μ V a f B hB hb)
    (residueInput_measurable μ V a f hf B hB hb) (fun i=>3*a i) (geomSequence G n:ℤ))

theorem residueCesaroLp_coe (N:ℕ) :
    residueCesaroLp μ V a f hf B hB hb G N =ᵐ[μ]
      fun x=>(∑n∈range N,powerPoint V a f ((3*geomSequence G n+1:ℕ):ℤ) x)/(N:ℂ) := by
  let v := boundedPowerVector μ V (residueInput μ V a f B hB hb)
    (residueInput_measurable μ V a f hf B hB hb) (fun i=>3*a i)
  let W:= ∑n∈range N,v (geomSequence G n:ℤ)
  let s:ℝ := (N:ℝ)⁻¹
  let c:ℂ := (B:ℂ)^k
  have h1 := Lp.coeFn_smul c (s • W)
  have h2 := Lp.coeFn_smul s W
  have h3 := Lp.coeFn_finsetSum (f:=fun n=>v (geomSequence G n:ℤ)) (range N)
  have h4 := ae_all_iff.mpr (fun n:ℕ=>boundedPowerVector_coe μ V (residueInput μ V a f B hB hb)
    (residueInput_measurable μ V a f hf B hB hb) (fun i=>3*a i) (geomSequence G n:ℤ))
  filter_upwards [h1,h2,h3,h4] with x hx1 hx2 hx3 hx4
  change (c • (s • W)) x=_
  rw [hx1]
  change c • (s • W) x=_
  rw [hx2]
  change c • (s • W x)=_
  rw [Complex.real_smul,smul_eq_mul,←mul_assoc]
  rw [show W x=(∑n∈range N,fun y=>v (geomSequence G n:ℤ) y) x from hx3,Finset.sum_apply]
  simp_rw [residuePowerPoint μ V a f B hB hb]
  have hEq : (∑n∈range N,v (geomSequence G n:ℤ) x)=
      ∑n∈range N,powerPoint V (fun i=>3*a i) (fun i y=>(residueInput μ V a f B hB hb i y:ℂ))
        (geomSequence G n:ℤ) x := sum_congr rfl (fun n hn=>hx4 n)
  rw [hEq,←mul_sum]
  dsimp [s,c]
  push_cast
  ring

include hf B hB hb in
theorem residueCesaro_converges :
    ∃ g:ParameterL2 μ,Tendsto
      (fun N:ℕ=>Real.sqrt (∫x,‖(∑n∈range N,powerPoint V a f ((3*geomSequence G n+1:ℕ):ℤ) x)/(N:ℂ)-g x‖^2 ∂μ))
        atTop (𝓝 0) := by
  obtain ⟨g,hg⟩:=geomCesaroLp_converges G μ V (residueInput μ V a f B hB hb)
    (residueInput_measurable μ V a f hf B hB hb) (fun i=>3*a i)
  let L:ParameterL2 μ := (B:ℂ)^k • g
  have hL : Tendsto (residueCesaroLp μ V a f hf B hB hb G) atTop (𝓝 L) := by
    exact hg.const_smul ((B:ℂ)^k)
  refine ⟨L,?_⟩
  have hN := (hL.sub (tendsto_const_nhds (x:=L))).norm
  rw [sub_self,norm_zero] at hN
  convert hN using 1
  funext N
  let U:=residueCesaroLp μ V a f hf B hB hb G N
  have hI : (∫x,‖(∑n∈range N,powerPoint V a f ((3*geomSequence G n+1:ℕ):ℤ) x)/(N:ℂ)-L x‖^2 ∂μ)=
      ∫x,‖(U-L) x‖^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub U L,residueCesaroLp_coe μ V a f hf B hB hb G N] with x hx hU
    rw [hx]
    change _=‖U x-L x‖^2
    rw [hU]
  rw [hI,←parameterL2_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem manuscript_convergence_separation (F:ℕ → ℕ) :
    ∃ r:ℕ → ℕ,StrictMono r ∧ F 1 < r 0 ∧ (∀ j,F (j+1) < r (j+1)-r j) ∧
      (∀ j,r j % 3=1) ∧
      (∀ {Ω:Type convU} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
        (V:ProbabilityAction ℤ Ω μ) (k:ℕ) (a:Fin k → ℤ) (f:Fin k → Ω → ℂ)
        (_hf:∀ i,Measurable (f i)) (B:ℝ) (_hB:0<B) (_hb:∀ i x,‖f i x‖≤B),
        ∃ g:ParameterL2 μ,Tendsto
          (fun N:ℕ=>Real.sqrt (∫x,‖(∑j∈range N,powerPoint V a f (r j:ℤ) x)/(N:ℂ)-g x‖^2 ∂μ))
          atTop (𝓝 0)) ∧
      (∃ η:ProbabilityMeasure EventSymbolSpace,
        (∀ h,MeasurePreserving (planeShift h) (η:Measure EventSymbolSpace) η) ∧ JointErgodic η ∧
        0 < (η:Measure EventSymbolSpace).real originEvent ∧ ¬∃ L:ℝ,Tendsto (actualCornerAverage r η) atTop (𝓝 L)) := by
  let G:=Classical.choice (convergenceGeometry_exists.{convU} F)
  let r:=fun j=>3*geomSequence G j+1
  refine ⟨r,?_,?_,?_,?_,?_,?_⟩
  · intro i j hij
    have h:=geomSequence_strict G hij
    dsimp [r];omega
  · have h:=geomSequence_first G
    dsimp [r];omega
  · intro j
    have h:=geomSequence_gap G j (j+1) (by omega)
    dsimp [r];omega
  · intro j
    dsimp [r];omega
  · intro Ω _ μ _ V k a f hf B hB hb
    exact residueCesaro_converges μ V a f hf B hB hb G
  · exact exists_ergodic_divergent_residue G.ν G.invariant (geomSequence G) (geomSequence_divergence G)

end PTZ.R564R566
