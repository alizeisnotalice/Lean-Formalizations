module
public import R587.ActualToeplitzContinuous
@[expose] public section
noncomputable section
namespace R587
open Set Filter
open scoped CStarAlgebra ComplexOrder Topology NNReal
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem freeMoment_continuousOn (τ:ComplexTracialState A){a:ℝ}(ha:0<a):
    ContinuousOn (fun D:A=>freeMoment τ.realTrace D a) {D|0≤D}:=by
  let b:ℝ≥0:=⟨a,ha.le⟩
  have hb:∀D:A,0≤D→D^b=cfc (fun t:ℝ=>t^a) D:=by
    intro D hD
    rw [CFC.nnrpow_eq_cfcₙ_real D b hD]
    change cfcₙ (fun t:ℝ=>t^a) D = _
    exact cfcₙ_eq_cfc (a:=D) (Real.continuous_rpow_const ha.le).continuousOn (Real.zero_rpow ha.ne')
  have H:ContinuousOn (fun D:A=>(τ.complexTrace (D^b)).re) {D|0≤D}:=
    (Complex.continuous_re.comp τ.complexTrace.continuous).comp_continuousOn (CFC.continuousOn_nnrpow b)
  apply H.congr
  intro D hD
  dsimp only
  rw [hb D hD,τ.re_eq]
  rfl

theorem freeMoment_square_continuous (τ:ComplexTracialState A){a:ℝ}(ha:0<a):
    Continuous (fun X:A=>freeMoment τ.realTrace (star X*X) a):=
  (freeMoment_continuousOn τ ha).comp_continuous (continuous_star.mul continuous_id) (fun X=>star_mul_self_nonneg X)

theorem freeTracialNorm_continuous (τ:ComplexTracialState A){p:ℝ}(hp:0<p):
    Continuous (fun X:A=>freeTracialNorm τ.realTrace X p):=
  (Real.continuous_rpow_const (by positivity:0≤1/p)).comp (freeMoment_square_continuous τ (by positivity:0<p/2))

theorem freeMoment_smul_positive (τ:RealTracialState A){D:A}(hD:0≤D){a c:ℝ}(ha:0<a)(hc:0≤c):
    freeMoment τ (c•D) a=c^a*freeMoment τ D a:=by
  unfold freeMoment
  rw [←cfc_comp_const_mul c (fun t:ℝ=>t^a) D (Real.continuous_rpow_const ha.le).continuousOn hD.isSelfAdjoint]
  have H:cfc (fun t:ℝ=>(c*t)^a) D=cfc (fun t:ℝ=>c^a*t^a) D:=by
    apply cfc_congr
    intro t ht
    exact Real.mul_rpow hc (spectrum_nonneg_of_nonneg hD ht)
  rw [H,cfc_const_mul _ _ D (Real.continuous_rpow_const ha.le).continuousOn,τ.map_smul]

theorem freeMoment_square_smul (τ:RealTracialState A)(X:A){p c:ℝ}(hp:0<p)(hc:0≤c):
    freeMoment τ (star (c•X)*(c•X)) (p/2)=c^p*freeMoment τ (star X*X) (p/2):=by
  rw [star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul,←pow_two]
  rw [freeMoment_smul_positive τ (star_mul_self_nonneg X) (by positivity:0<p/2) (sq_nonneg c),
    ←Real.rpow_natCast,←Real.rpow_mul hc,show ((2:ℕ):ℝ)*(p/2)=p by push_cast;ring]

end R587
