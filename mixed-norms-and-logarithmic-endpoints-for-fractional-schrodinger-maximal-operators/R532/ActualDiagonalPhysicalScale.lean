module
public import R532.ActualDiagonalPhysicalGoodEnergy
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology ContDiff InnerProductSpace
noncomputable section

theorem diagonalPhysical_scale {α:ℝ}(hα:0≤α)(hα1:α<1)(j:ℕ):
    let N:ℝ:=2^j
    let l:ℝ:=((2:ℝ)^(diagonalSpatialDepth α j))⁻¹
    1≤N^(1-α)*l∧N^(1-α)*l≤2:=by
  dsimp only
  let m:=diagonalSpatialDepth α j
  have hF: (m:ℝ)≤(1-α)*j:=Nat.floor_le (mul_nonneg (sub_nonneg.mpr hα1.le) (Nat.cast_nonneg _))
  have hU:(1-α)*j<(m:ℝ)+1:=Nat.lt_floor_add_one _
  have hE: ((2:ℝ)^j)^(1-α)*((2:ℝ)^m)⁻¹=(2:ℝ)^((1-α)*j-m):=by
    rw[←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_natCast,
      ←Real.rpow_neg (by norm_num:0≤(2:ℝ)),←Real.rpow_add (by norm_num:0<(2:ℝ))]
    congr 1
    ring
  change 1≤((2:ℝ)^j)^(1-α)*((2:ℝ)^m)⁻¹∧_≤2
  rw[hE]
  exact ⟨Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hF),
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by linarith only[hU] : (1-α)*j-m≤1)).trans_eq (Real.rpow_one 2)⟩

theorem diagonalPhysical_scale_time {α:ℝ}(hα:0≤α)(hα1:α<1)(j d:ℕ)(hd:(d:ℝ)≤α*j):
    1≤(2:ℝ)^j*((2:ℝ)^(diagonalSpatialDepth α j))⁻¹*((2:ℝ)^d)⁻¹:=by
  let m:=diagonalSpatialDepth α j
  have hF: (m:ℝ)≤(1-α)*j:=Nat.floor_le (mul_nonneg (sub_nonneg.mpr hα1.le) (Nat.cast_nonneg _))
  change 1≤(2:ℝ)^j*((2:ℝ)^m)⁻¹*((2:ℝ)^d)⁻¹
  simp_rw[←Real.rpow_natCast]
  rw[←Real.rpow_neg (by norm_num:0≤(2:ℝ)),←Real.rpow_add (by norm_num:0<(2:ℝ)),
    ←Real.rpow_neg (by norm_num:0≤(2:ℝ)),←Real.rpow_add (by norm_num:0<(2:ℝ))]
  exact Real.one_le_rpow (by norm_num) (by linarith)

end
end R532
