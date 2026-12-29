module
public import R532.CFJLZ36.InterpolationScale

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

def freqN (j:ℕ):ℝ:=(2:ℝ)^j
def timeR (α:ℝ)(h j:ℕ):ℝ:=(2:ℝ)^((j:ℝ)*α-(h:ℝ))
def spatialR (α:ℝ)(h j:ℕ):ℝ:=timeR α h j/freqN j

theorem freqN_ge_one (j:ℕ):1≤freqN j:=one_le_pow₀ (by norm_num)
theorem timeR_pos (α:ℝ)(h j:ℕ):0<timeR α h j:=Real.rpow_pos_of_pos (by norm_num) _
theorem timeR_ge_one {α:ℝ}{h j:ℕ}(hj:(h:ℝ)≤(j:ℝ)*α):1≤timeR α h j:=
  Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hj)
theorem spatialR_pos (α:ℝ)(h j:ℕ):0<spatialR α h j:=div_pos (timeR_pos _ _ _) (zero_lt_one.trans_le (freqN_ge_one _))

theorem spatialR_eq (α:ℝ)(h j:ℕ):spatialR α h j=(2:ℝ)^((j:ℝ)*(α-1)-(h:ℝ)):=by
  unfold spatialR timeR freqN
  rw [←Real.rpow_natCast,←Real.rpow_sub (by norm_num:0<(2:ℝ))]
  congr 1;ring

theorem spatialR_antitone {α:ℝ}(hα:α<1)(h:ℕ):Antitone (spatialR α h):=by
  intro i j hij
  rw [spatialR_eq,spatialR_eq]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have H: (i:ℝ)≤(j:ℝ):=by exact_mod_cast hij
  nlinarith only [mul_nonneg (sub_nonneg.mpr H) (sub_nonneg.mpr hα.le)]

theorem timeR_inv_sq_sum {α:ℝ}(hα:0<α):
    ∃C>0,∀h:ℕ,∀I:Finset ℕ,(∀j∈I,(h:ℝ)≤(j:ℝ)*α)→
      (∑j∈I,(timeR α h j)⁻¹^2)≤C:=by
  let r:ℝ:=2^(-2*α)
  have hr:0<r:=Real.rpow_pos_of_pos (by norm_num) _
  have hr1:r<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨1/(1-r),one_div_pos.mpr (sub_pos.mpr hr1),?_⟩
  intro h I hI
  let u:=fun j=>(timeR α h j)⁻¹^2
  have hEq (j:ℕ):u j=2^(-2*((j:ℝ)*α-(h:ℝ))):=by
    dsimp [u,timeR]
    rw [←Real.rpow_neg (by norm_num:0≤(2:ℝ)),←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
    congr 1;ring
  have hStep:∀i j,i∈I→j∈I→i≤j→u j≤r^(j-i)*u i:=by
    intro i j hi hj hij
    rw [hEq,hEq,show r^(j-i)=(2:ℝ)^(-2*α*((j-i:ℕ):ℝ)) by dsimp[r];rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))],
      ←Real.rpow_add (by norm_num:0<(2:ℝ)),Nat.cast_sub hij]
    apply le_of_eq
    congr 1;ring
  have hSmall:∀i∈I,u i≤1:=by
    intro i hi
    rw [hEq]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith [hI i hi])
  exact (decreasing_geometric_tail (fun _=>sq_nonneg _) hr hr1 (by norm_num) I hStep hSmall).trans_eq (by ring)

theorem timeR_scale (α:ℝ)(h j:ℕ):timeR α h j=(freqN j)^α*(2:ℝ)^(-(h:ℝ)):=by
  unfold timeR freqN
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_add (by norm_num:0<(2:ℝ))]
  congr 1

theorem timeR_sqrt_factor (α σ:ℝ)(h j:ℕ):
    (freqN j)^(-σ)*Real.sqrt (timeR α h j)=
      (2:ℝ)^(-(h:ℝ)/2)*(2:ℝ)^((j:ℝ)*(α/2-σ)):=by
  unfold freqN timeR
  rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_add (by norm_num:0<(2:ℝ)),←Real.rpow_add (by norm_num:0<(2:ℝ))]
  congr 1;ring

def timeCell (T:ℝ→ℝ)(h:ℕ):Set ℝ:={y|(2:ℝ)^(-(h:ℝ)-1)< |T y| ∧ |T y| ≤(2:ℝ)^(-(h:ℝ))}

theorem timeCell_measurable {T:ℝ→ℝ}(hT:Measurable T)(h:ℕ):MeasurableSet (timeCell T h):=
    (measurableSet_lt measurable_const hT.abs).inter (measurableSet_le hT.abs measurable_const)

theorem timeCell_scaled {T:ℝ→ℝ}{h j:ℕ}{α y:ℝ}(hy:y∈timeCell T h):
    timeR α h j/2≤(freqN j)^α*|T y| ∧ (freqN j)^α*|T y| ≤timeR α h j:=by
  rw [timeR_scale]
  have hN:0<(freqN j)^α:=Real.rpow_pos_of_pos (zero_lt_one.trans_le (freqN_ge_one j)) _
  have he:(2:ℝ)^(-(h:ℝ)-1)=2^(-(h:ℝ))/2:=by rw [Real.rpow_sub (by norm_num:0<(2:ℝ)),Real.rpow_one]
  exact ⟨(by rw [mul_div_assoc,←he];exact mul_le_mul_of_nonneg_left hy.1.le hN.le),
    mul_le_mul_of_nonneg_left hy.2 hN.le⟩

end
end R532.CFJLZ36
