module
public import R532.ActualCFJLZSupDyadicBridge

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

/-- Literal preimage Π_J of the rescaled square of radius r. -/
def projectionBox (v S r:ℝ)(z:Plane):Set Plane :=
  {w| |w.2-z.2| ≤ S^2*r ∧ |w.1-z.1+v*(w.2-z.2)| ≤ S*r}

def projectionMap (v S:ℝ)(z:Plane):Plane:=((z.1+v*z.2)/S,z.2/S^2)

def projectionInverse (v S:ℝ)(z:Plane):Plane:=(S*z.1-v*S^2*z.2,S^2*z.2)

theorem projectionMap_measurable (v S:ℝ):Measurable (projectionMap v S):=
  ((measurable_fst.add (measurable_const.mul measurable_snd)).div_const _).prodMk
    (measurable_snd.div_const _)

theorem projectionInverse_measurable (v S:ℝ):Measurable (projectionInverse v S):=
  ((measurable_const.mul measurable_fst).sub (measurable_const.mul measurable_snd)).prodMk
    (measurable_const.mul measurable_snd)

theorem projectionMap_inverse (v:ℝ){S:ℝ}(hS:0<S)(z:Plane):
    projectionMap v S (projectionInverse v S z)=z ∧
      projectionInverse v S (projectionMap v S z)=z:=by
  constructor <;> ext <;> simp [projectionMap,projectionInverse,hS.ne'] <;> field_simp [hS.ne'] <;> ring

theorem projectionBox_measurable (v S r:ℝ)(z:Plane):MeasurableSet (projectionBox v S r z) :=
  (measurableSet_le ((measurable_snd.sub measurable_const).norm) measurable_const).inter
    (measurableSet_le (((measurable_fst.sub measurable_const).add
      (measurable_const.mul (measurable_snd.sub measurable_const))).norm) measurable_const)

theorem projectionBox_preimage (v:ℝ){S r:ℝ}(hS:0<S)(z:Plane):
    projectionBox v S r z=
      projectionMap v S ⁻¹' (Icc ((projectionMap v S z).1-r) ((projectionMap v S z).1+r) ×ˢ
        Icc ((projectionMap v S z).2-r) ((projectionMap v S z).2+r)) :=by
  ext w
  change (|w.2-z.2| ≤ S^2*r ∧ |w.1-z.1+v*(w.2-z.2)| ≤ S*r) ↔
    ((z.1+v*z.2)/S-r ≤ (w.1+v*w.2)/S ∧ (w.1+v*w.2)/S ≤ (z.1+v*z.2)/S+r) ∧
    (z.2/S^2-r ≤ w.2/S^2 ∧ w.2/S^2 ≤ z.2/S^2+r)
  have h1:(w.1+v*w.2)/S-(z.1+v*z.2)/S=(w.1-z.1+v*(w.2-z.2))/S:=by ring
  have h2:w.2/S^2-z.2/S^2=(w.2-z.2)/S^2:=by ring
  constructor
  · rintro ⟨ht,hx⟩
    have ht':|w.2/S^2-z.2/S^2| ≤ r:=by
      rw [h2,abs_div,abs_of_pos (sq_pos_of_pos hS),div_le_iff₀ (sq_pos_of_pos hS)]
      simpa [mul_comm] using ht
    have hx':|(w.1+v*w.2)/S-(z.1+v*z.2)/S| ≤ r:=by
      rw [h1,abs_div,abs_of_pos hS,div_le_iff₀ hS]
      simpa [mul_comm] using hx
    have H1:=abs_le.mp hx'
    have H2:=abs_le.mp ht'
    exact ⟨⟨by linarith only [H1.1],by linarith only [H1.2]⟩,
      ⟨by linarith only [H2.1],by linarith only [H2.2]⟩⟩
  · rintro ⟨hx,ht⟩
    have ht':|w.2/S^2-z.2/S^2| ≤ r:=abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hx':|(w.1+v*w.2)/S-(z.1+v*z.2)/S| ≤ r:=abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    rw [h2,abs_div,abs_of_pos (sq_pos_of_pos hS),div_le_iff₀ (sq_pos_of_pos hS)] at ht'
    rw [h1,abs_div,abs_of_pos hS,div_le_iff₀ hS] at hx'
    exact ⟨by simpa [mul_comm] using ht',by simpa [mul_comm] using hx'⟩

theorem projectionBox_monotone (v:ℝ){S r t:ℝ}(hS:0 ≤ S)(hr:r ≤ t)(z:Plane):
    projectionBox v S r z⊆projectionBox v S t z:=by
  intro w hw
  exact ⟨hw.1.trans (mul_le_mul_of_nonneg_left hr (sq_nonneg S)),hw.2.trans (mul_le_mul_of_nonneg_left hr hS)⟩

/-- The floor label n gives a true bound on the same shear coordinate,
not a Euclidean surrogate. -/
theorem projectionBox_shear_strip (v:ℝ){S r:ℝ}(hS:0<S)(hr:0<r)(z w:Plane)
    (hw:w∈projectionBox v S r z):
    |w.1+v*w.2-(axisKey 0 (S*r) (z.1+v*z.2):ℝ)*(S*r)| ≤ 2*S*r :=by
  have hW:0<S*r:=mul_pos hS hr
  have hz: z.1+v*z.2∈Ico ((axisKey 0 (S*r) (z.1+v*z.2):ℝ)*(S*r))
      ((axisKey 0 (S*r) (z.1+v*z.2):ℝ)*(S*r)+S*r) :=by
    simpa using (axisKey_eq_iff hW 0 (z.1+v*z.2) (axisKey 0 (S*r) (z.1+v*z.2))).mp rfl
  have H:=abs_le.mp hw.2
  exact abs_le.mpr ⟨by nlinarith only [H.1,hz.1,hW,show w.1-z.1+v*(w.2-z.2)=w.1+v*w.2-(z.1+v*z.2) by ring],
    by nlinarith only [H.2,hz.2,show w.1-z.1+v*(w.2-z.2)=w.1+v*w.2-(z.1+v*z.2) by ring]⟩

theorem projectionBox_coordinate_bound (v:ℝ){S r V:ℝ}(hS:1 ≤ S)(hr:0 ≤ r)(hV:|v| ≤ V)
    (z w:Plane)(hw:w∈projectionBox v S r z):
    |w.1-z.1| ≤ (1+V)*(S^2*r) ∧ |w.2-z.2| ≤ S^2*r :=by
  have hT:0 ≤ S^2*r:=mul_nonneg (sq_nonneg S) hr
  have hV0:0 ≤ V:=(abs_nonneg v).trans hV
  have hS0:0 ≤ S:=by linarith
  have hSr:S*r ≤ S^2*r:=mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (S-1),hS] : S ≤ S^2) hr
  refine ⟨?_,hw.1⟩
  calc
    _=|(w.1-z.1+v*(w.2-z.2))-v*(w.2-z.2)|:=by ring_nf
    _ ≤ |w.1-z.1+v*(w.2-z.2)|+|v*(w.2-z.2)|:=abs_sub _ _
    _ ≤ S*r+V*(S^2*r):=add_le_add hw.2 (by
      rw [abs_mul]
      exact mul_le_mul hV hw.1 (abs_nonneg _) hV0)
    _ ≤ _:=by nlinarith only [hSr]

end R532.CFJLZSelection
