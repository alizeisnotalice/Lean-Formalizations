module
public import R587.ActualCornerNormalizedSeries
public import R587.ActualPaperFiniteCornerLaw
@[expose] public section
noncomputable section
namespace R587
open Set Complex MeasureTheory
open scoped CStarAlgebra ComplexOrder ContinuousFunctionalCalculus
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def cornerWaveOperator (a:A)(σ δ α β t:ℝ):A:=
  cfc (fun z:ℂ=>cornerWaveFunction σ δ α β t z.re) a

theorem cornerWaveOperator_square {a:A}(ha:IsSelfAdjoint a){σ δ:ℝ}
    (hσ:0≤σ)(hσ1:σ≤1)(hδ:0<δ)(hδ1:δ≤1)(α β t:ℝ):
    cornerWaveOperator a σ δ α β t*star (cornerWaveOperator a σ δ α β t)=
      cfc (fun x:ℝ=>‖cornerWaveFunction σ δ α β t x‖^2) a:=by
  let f:=cornerWaveFunction σ δ α β t
  have hf:Continuous f:=cornerWaveFunction_continuous hσ hσ1 hδ hδ1 α β t
  have hF:Continuous (fun z:ℂ=>f z.re):=hf.comp Complex.continuous_re
  unfold cornerWaveOperator
  change cfc (fun z:ℂ=>f z.re) a*star (cfc (fun z:ℂ=>f z.re) a)=_
  rw [←cfc_star,←cfc_mul (fun z:ℂ=>f z.re) (fun z:ℂ=>star (f z.re)) a hF.continuousOn hF.star.continuousOn,cfc_real_eq_complex _ ha]
  congr 1
  funext z
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem cornerWaveOperator_variance {a:A}(ha:IsSelfAdjoint a){σ δ:ℝ}
    (hσ:0≤σ)(hσ1:σ≤1)(hδ:0<δ)(hδ1:δ≤1)(α β t:ℝ):
    (cornerWaveOperator a σ δ α β t*star (cornerWaveOperator a σ δ α β t)-1)^2=
      cfc (fun x:ℝ=>(‖cornerWaveFunction σ δ α β t x‖^2-1)^2) a:=by
  rw [cornerWaveOperator_square ha hσ hσ1 hδ hδ1]
  have hf:Continuous (fun x=>‖cornerWaveFunction σ δ α β t x‖^2):=
    (cornerWaveFunction_continuous hσ hσ1 hδ hδ1 α β t).norm.pow 2
  rw [←cfc_const_one ℝ a,←cfc_sub _ _ _ hf.continuousOn continuous_const.continuousOn,
    ←cfc_pow (fun x:ℝ=>‖cornerWaveFunction σ δ α β t x‖^2-1) 2 a ((hf.sub continuous_const).continuousOn) ha]

theorem cornerWaveOperator_trace_variance (τ:ComplexTracialState A){a:A}(ha:IsSelfAdjoint a){σ δ:ℝ}
    (hσ:0≤σ)(hσ1:σ≤1)(hδ:0<δ)(hδ1:δ≤1)
    (hLaw:∀f:ℝ→ℝ,Continuous f→τ.realTrace (cfc f a)=∫θ,f (Real.cos θ) ∂cornerAngleMeasure σ)
    (α β t:ℝ):
    τ.realTrace ((cornerWaveOperator a σ δ α β t*star (cornerWaveOperator a σ δ α β t)-1)^2)=
      cornerWaveVariance σ δ α β t:=by
  rw [cornerWaveOperator_variance ha hσ hσ1 hδ hδ1,hLaw (fun x:ℝ=>(‖cornerWaveFunction σ δ α β t x‖^2-1)^2) (((cornerWaveFunction_continuous hσ hσ1 hδ hδ1 α β t).norm.pow 2 |>.sub continuous_const).pow 2)]
  simp_rw [cornerWaveFunction_cos]
  rfl

theorem cornerWaveOperator_mem_elemental {a:A}(ha:IsSelfAdjoint a){σ δ:ℝ}
    (hσ:0≤σ)(hσ1:σ≤1)(hδ:0<δ)(hδ1:δ≤1)(α β t:ℝ):
    cornerWaveOperator a σ δ α β t∈StarAlgebra.elemental ℂ a:=by
  unfold cornerWaveOperator
  rw [cfc_apply (fun z:ℂ=>cornerWaveFunction σ δ α β t z.re) a ha.isStarNormal ((cornerWaveFunction_continuous hσ hσ1 hδ hδ1 α β t).comp Complex.continuous_re).continuousOn]
  exact cfcHom_mem_elemental ha.isStarNormal _

end R587
