module
public import R532.ActualAnnularBilinearRows

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped ENNReal NNReal Interval
noncomputable section

namespace AnnularGraph
variable {E:Set ℝ}
theorem distance_pos (G:AnnularGraph E)(u v:ℝ)(hu:u∈E)(hv:v∈E)(hne:u≠v):0<G.distance u v:=by
  have H:=G.parameter_distance u v hu hv
  have hW:0<G.W:=by linarith[G.hW]
  have H':0< |u-v|:=abs_pos.mpr (sub_ne_zero.mpr hne)
  exact pos_of_mul_pos_right (H'.trans_le H) hW.le

theorem distance_bilinear_envelope (G:AnnularGraph E)(r u v:ℝ)(hr:0≤r)
    (hu:u∈E)(hv:v∈E)(hne:u≠v):
    min (r/Real.sqrt (G.distance u v)) (1/(G.distance u v*Real.sqrt (G.distance u v)))≤
      (Real.sqrt G.W)^3*annularBilinearRow r u v:=by
  let D:=G.distance u v
  let W:=G.W
  let X:=|v-u|
  have hD:0<D:=G.distance_pos u v hu hv hne
  have hW:1≤W:=G.hW
  have hw:0<W:=by linarith
  have hX:0<X:=abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hP:X≤W*D:=by
    dsimp[X,W,D]
    rw[abs_sub_comm]
    exact G.parameter_distance u v hu hv
  have hS:Real.sqrt X≤Real.sqrt W*Real.sqrt D:=by
    rw[←Real.sqrt_mul hw.le]
    exact Real.sqrt_le_sqrt hP
  have hI:(Real.sqrt D)⁻¹≤Real.sqrt W*(Real.sqrt X)⁻¹:=by
    rw[←one_div,←div_eq_mul_inv]
    exact (div_le_div_iff₀ (Real.sqrt_pos.mpr hD) (Real.sqrt_pos.mpr hX)).mpr (by simpa only [one_mul] using hS)
  have hDsq:D=(Real.sqrt D)^2:=(Real.sq_sqrt hD.le).symm
  have hW1:1≤Real.sqrt W:=by simpa using Real.sqrt_le_sqrt hW
  have hW3:Real.sqrt W≤(Real.sqrt W)^3:=by nlinarith [sq_nonneg (Real.sqrt W-1),mul_nonneg (Real.sqrt_nonneg W) (sq_nonneg (Real.sqrt W-1))]
  unfold annularBilinearRow actualPowerRow
  change min (r/Real.sqrt D) (1/(D*Real.sqrt D))≤(Real.sqrt W)^3*min (r*(Real.sqrt X)⁻¹) (((Real.sqrt X)⁻¹)^3)
  rw[mul_min_of_nonneg _ _ (pow_nonneg (Real.sqrt_nonneg _) _)]
  apply le_min
  · refine (min_le_left _ _).trans ?_
    calc
      _=r*(Real.sqrt D)⁻¹:=by ring
      _≤r*(Real.sqrt W*(Real.sqrt X)⁻¹):=mul_le_mul_of_nonneg_left hI hr
      _=Real.sqrt W*(r*(Real.sqrt X)⁻¹):=by ring
      _≤_:=mul_le_mul_of_nonneg_right hW3 (mul_nonneg hr (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  · refine (min_le_right _ _).trans ?_
    calc
      _=((Real.sqrt D)⁻¹)^3:=by
        calc
          _=1/((Real.sqrt D)^2*Real.sqrt D):=congrArg (fun x:ℝ=>1/(x*Real.sqrt D)) hDsq
          _=_:=by rw[one_div,mul_inv,←inv_pow];ring
      _≤(Real.sqrt W*(Real.sqrt X)⁻¹)^3:=pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hI _
      _=_:=by ring

end AnnularGraph
end
end R532
