module
public import R532.ActualAnnularLocalBroadMass
public import R532.ActualCFJLZPhysicalScaling

@[expose] public section
namespace R532.AnnularGraph
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal
noncomputable section
variable {E:Set ℝ}

/-- The full uniform graph condition retained under repeated parabolic
scaling, not merely a bound on the old coefficient b. -/
def phaseCompatible (G:AnnularGraph E)(φ:ℝ→ℝ):Prop:=
  |G.a|≤1∧∀ξ∈phaseDomain,|G.b-G.a*deriv φ ξ|≤G.W

def rescaledSet (E:Set ℝ)(S:ℝ):Set ℝ:={u|S^2*u∈E}

theorem rescaledSet_measurable (E:Set ℝ)(hE:MeasurableSet E)(S:ℝ):MeasurableSet (rescaledSet E S):=
  (measurable_const.mul measurable_id) hE

/-- Exact graph reparametrization w'=w/S²: the output carries the
true scaled physical measure. -/
def parabolicScale (G:AnnularGraph E)(φ:ℝ→ℝ)(ν S:ℝ)(hS:8≤S)(hν:|ν|≤2)
    (hComp:G.phaseCompatible φ)(hR:1≤G.R/S^2):AnnularGraph (rescaledSet E S) where
  X:=fun u=>(G.X (S^2*u)+G.T (S^2*u)*deriv φ ν)/S
  T:=fun u=>G.T (S^2*u)/S^2
  a:=G.a/S
  b:=G.b-G.a*deriv φ ν
  W:=G.W
  R:=G.R/S^2
  hX:=((G.hX.comp (measurable_const.mul measurable_id)).add ((G.hT.comp (measurable_const.mul measurable_id)).mul_const _)).div_const _
  hT:=(G.hT.comp (measurable_const.mul measurable_id)).div_const _
  hW:=G.hW
  ha:=by
    have hS0:0<S:=by linarith
    rw[abs_div,abs_of_pos hS0]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans (hComp.1.trans G.hW)
  hb:=hComp.2 ν (abs_lt.mp (hν.trans_lt (by norm_num)))
  hR:=hR
  hTime:=by
    intro u hu
    change |G.T (S^2*u)/S^2|≤G.R/S^2
    rw[abs_div,abs_of_nonneg (sq_nonneg S)]
    exact div_le_div_of_nonneg_right (G.hTime _ hu) (sq_nonneg _)
  hGraph:=by
    intro u hu
    have hS0:0<S:=by linarith
    have H:=G.hGraph (S^2*u) hu
    calc
      u=(G.a*G.X (S^2*u)+G.b*G.T (S^2*u))/S^2:=by rw[←H];field_simp
      _=G.a/S*((G.X (S^2*u)+G.T (S^2*u)*deriv φ ν)/S)+
          (G.b-G.a*deriv φ ν)*(G.T (S^2*u)/S^2):=by field_simp [hS0.ne'];ring

theorem parabolicScale_compatible (G:AnnularGraph E)(C:ℕ→ℝ)(c:ℝ)(φ:ℝ→ℝ)
    (hφ:ActualCFJLZPhaseClass C c φ)(ν S:ℝ)(hS:8≤S)(hν:|ν|≤2)
    (hComp:G.phaseCompatible φ)(hR:1≤G.R/S^2):
    (G.parabolicScale φ ν S hS hν hComp hR).phaseCompatible (scaledPhaseReal φ ν S):=by
  have hS0:0<S:=by linarith
  constructor
  · change |G.a/S|≤1
    rw[abs_div,abs_of_pos hS0]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hComp.1
  · intro ξ hξ
    have hx:|ξ|<3:=abs_lt.mpr hξ
    have hIn:ν+ξ/S∈phaseDomain:=abs_lt.mp ((scaled_phase_inside_original hS hν hx).trans (by norm_num))
    change |G.b-G.a*deriv φ ν-G.a/S*deriv (scaledPhaseReal φ ν S) ξ|≤G.W
    rw[scaled_phase_first_exact hφ.smooth hS hν hx]
    have he:G.b-G.a*deriv φ ν-G.a/S*(S*(deriv φ (ν+ξ/S)-deriv φ ν))=
      G.b-G.a*deriv φ (ν+ξ/S):=by field_simp [hS0.ne'];ring
    rw[he]
    exact hComp.2 _ hIn

theorem rescaledSet_mass (E:Set ℝ)(hE:MeasurableSet E)(S:ℝ)(hS:0<S):
    volume (rescaledSet E S)=ENNReal.ofReal ((S^2)⁻¹)*volume E:=by
  have hS2:0<S^2:=pow_pos hS 2
  have he:rescaledSet E S=(fun u:ℝ=>S^2*u)⁻¹'E:=rfl
  rw[he]
  have H:=Measure.map_apply (μ:=volume) (f:=fun u:ℝ=>S^2*u) (measurable_const.mul measurable_id) hE
  rw[←H,Real.map_volume_mul_left hS2.ne']
  simp [abs_of_pos hS2,Measure.smul_apply]
end
end R532.AnnularGraph
