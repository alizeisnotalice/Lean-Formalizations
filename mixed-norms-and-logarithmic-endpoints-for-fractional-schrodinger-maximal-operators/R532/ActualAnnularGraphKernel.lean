module
public import R532.ActualAnnularPhaseKernel
public import R532.ActualRowIntegral
public import R532.ActualAnnularSchur

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped ENNReal NNReal Interval Topology
noncomputable section

/-- Literal graph parameter w, not an abstract square-growth condition. -/
structure AnnularGraph (E:Set ℝ) where
  X : ℝ→ℝ
  T : ℝ→ℝ
  a : ℝ
  b : ℝ
  W : ℝ
  R : ℝ
  hX : Measurable X
  hT : Measurable T
  hW : 1≤W
  ha : |a|≤W
  hb : |b|≤W
  hR : 1≤R
  hTime : ∀w∈E,|T w|≤R
  hGraph : ∀w∈E,w=a*X w+b*T w

namespace AnnularGraph
variable {E:Set ℝ}
def distance (G:AnnularGraph E)(u v:ℝ):ℝ:=|G.X u-G.X v|+|G.T u-G.T v|
theorem distance_nonneg (G:AnnularGraph E)(u v:ℝ):0≤G.distance u v:=add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem parameter_distance (G:AnnularGraph E)(u v:ℝ)(hu:u∈E)(hv:v∈E):
    |u-v|≤G.W*G.distance u v:=by
  have he:u-v=G.a*(G.X u-G.X v)+G.b*(G.T u-G.T v):=by
    calc
      _=(G.a*G.X u+G.b*G.T u)-(G.a*G.X v+G.b*G.T v):=congrArg₂ (·-·) (G.hGraph u hu) (G.hGraph v hv)
      _=_:=by ring
  calc
    _=|G.a*(G.X u-G.X v)+G.b*(G.T u-G.T v)|:=congrArg abs he
    _≤|G.a*(G.X u-G.X v)|+|G.b*(G.T u-G.T v)|:=abs_add_le _ _
    _≤G.W*|G.X u-G.X v|+G.W*|G.T u-G.T v|:=by
      rw[abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right G.ha (abs_nonneg _))
        (mul_le_mul_of_nonneg_right G.hb (abs_nonneg _))
    _=_:=by unfold distance;ring

/-- True physical graph mass growth for every square (including small
squares), via injection into the parameter interval. -/
theorem closedSquare_preimage_mass (G:AnnularGraph E)(x t ℓ:ℝ)(hℓ:0≤ℓ):
    volume {w:ℝ|w∈E∧|G.X w-x|≤ℓ/2∧|G.T w-t|≤ℓ/2}≤ENNReal.ofReal (G.W*ℓ*2):=by
  have hs:{w:ℝ|w∈E∧|G.X w-x|≤ℓ/2∧|G.T w-t|≤ℓ/2}⊆
      Icc (G.a*x+G.b*t-G.W*ℓ) (G.a*x+G.b*t+G.W*ℓ):=by
    intro w hw
    have H:|w-(G.a*x+G.b*t)|≤G.W*ℓ:=by
      have he:w-(G.a*x+G.b*t)=G.a*(G.X w-x)+G.b*(G.T w-t):=by
        calc
          _=(G.a*G.X w+G.b*G.T w)-(G.a*x+G.b*t):=congrArg (fun y=>y-(G.a*x+G.b*t)) (G.hGraph w hw.1)
          _=_:=by ring
      rw[he]
      refine (abs_add_le _ _).trans ?_
      rw[abs_mul,abs_mul]
      have hW:0≤G.W:=by linarith[G.hW]
      have H1:=mul_le_mul G.ha hw.2.1 (abs_nonneg _) hW
      have H2:=mul_le_mul G.hb hw.2.2 (abs_nonneg _) hW
      linarith only [H1,H2]
    exact abs_le.mp H |>.imp (fun H=>by linarith) (fun H=>by linarith)
  refine (measure_mono hs).trans_eq ?_
  rw[Real.volume_Icc]
  congr 1;ring

theorem distance_envelope (G:AnnularGraph E)(u v:ℝ)(hu:u∈E)(hv:v∈E)(hne:u≠v):
    (Real.sqrt (1+G.distance u v))⁻¹≤Real.sqrt G.W*actualPowerRow u v:=by
  have hW:0<G.W:=by linarith[G.hW]
  have hD:=G.distance_nonneg u v
  have huV:0< |v-u|:=abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hP:=G.parameter_distance u v hu hv
  rw[abs_sub_comm] at hP
  have hS:Real.sqrt |v-u|≤Real.sqrt G.W*Real.sqrt (1+G.distance u v):=by
    rw[←Real.sqrt_mul hW.le]
    exact Real.sqrt_le_sqrt (hP.trans (mul_le_mul_of_nonneg_left (by linarith) hW.le))
  unfold actualPowerRow
  -- Explicit reciprocal comparison.
  rw[←one_div,←div_eq_mul_inv]
  exact (div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr huV)).mpr (by simpa only [one_mul] using hS)

end AnnularGraph
end
end R532
