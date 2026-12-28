module
public import R545.ActualFoldLine

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

def foldVector {d:ℕ}(x:EVec d):EVec d:=
  WithLp.toLp 2 (fun i=>foldLine (x i))

def unitCube {d:ℕ}:Set (EVec d):={x|∀i,x i∈Icc (0:ℝ) 1}

theorem foldVector_range {d:ℕ}(x:EVec d):foldVector x∈unitCube:=fun i=>foldLine_range (x i)
theorem foldVector_identity {d:ℕ}{x:EVec d}(hx:x∈unitCube):foldVector x=x:=by
  ext i;exact foldLine_identity (hx i)

theorem foldVector_lipschitz (d:ℕ):LipschitzWith 1 (foldVector (d:=d)):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw[EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  have h:=foldLine_lipschitz.dist_le_mul (x i) (y i)
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at h
  simpa[foldVector,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

def foldCell {d:ℕ}(k:Fin d → ℤ) (a:Fin d → Bool):Set (EVec d):=
  {x|∀i,x i∈foldHalfCell (k i) (a i)}

theorem foldCell_measurable {d:ℕ}(k:Fin d → ℤ) (a:Fin d → Bool):MeasurableSet (foldCell k a):=by
  rw[show foldCell k a=(⋂i:Fin d,{x:EVec d|x i∈foldHalfCell (k i) (a i)}) from by ext x;simp[foldCell]]
  exact MeasurableSet.iInter (fun i=>(by fun_prop : Measurable (fun x:EVec d=>x i)) (foldHalfCell_measurable _ _))

theorem foldCell_cover {d:ℕ}(x:EVec d):∃k:Fin d → ℤ,∃a:Fin d → Bool,x∈foldCell k a:=by
  choose k a h using (fun i:Fin d=>foldHalfCell_cover (x i))
  exact ⟨k,a,h⟩

def foldSign (a:Bool):ℝ:=if a then -1 else 1
def foldShift (k:ℤ) (a:Bool):ℝ:=if a then 2*(k:ℝ)+2 else -2*(k:ℝ)

theorem foldSign_sq (a:Bool):foldSign a^2=1:=by cases a <;> norm_num[foldSign]

def foldReflect {d:ℕ}(a:Fin d → Bool) (x:EVec d):EVec d:=
  WithLp.toLp 2 (fun i=>foldSign (a i)*x i)
def foldTranslation {d:ℕ}(k:Fin d → ℤ) (a:Fin d → Bool):EVec d:=
  WithLp.toLp 2 (fun i=>foldShift (k i) (a i))

def foldAffine {d:ℕ}(k:Fin d → ℤ) (a:Fin d → Bool) (x:EVec d):EVec d:=
  foldReflect a x+foldTranslation k a
def foldInverse {d:ℕ}(k:Fin d → ℤ) (a:Fin d → Bool) (y:EVec d):EVec d:=
  foldReflect a (y-foldTranslation k a)

theorem foldReflect_norm {d:ℕ}(a:Fin d → Bool) (x:EVec d):‖foldReflect a x‖=‖x‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw[EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  change (foldSign (a i)*x i)^2=(x i)^2
  rw[mul_pow,foldSign_sq,one_mul]

theorem foldAffine_eq {d:ℕ}(k:Fin d → ℤ) (a:Fin d → Bool){x:EVec d}(hx:x∈foldCell k a):
    foldVector x=foldAffine k a x:=by
  ext i
  have h:=foldBranch_eq (k i) (a i) (hx i)
  change foldLine (x i)=foldSign (a i)*x i+foldShift (k i) (a i)
  rw[h]
  cases ha:a i <;> simp[foldBranch,foldSign,foldShift,ha] <;> ring

theorem foldAffine_inverse {d:ℕ}(k:Fin d → ℤ) (a:Fin d → Bool) (x:EVec d):
    foldAffine k a (foldInverse k a x)=x:=by
  ext i;change foldSign (a i)*(foldSign (a i)*(x i-foldShift (k i) (a i)))+foldShift (k i) (a i)=x i
  rw[←mul_assoc,←pow_two,foldSign_sq,one_mul];ring

theorem foldInverse_affine {d:ℕ}(k:Fin d → ℤ) (a:Fin d → Bool) (x:EVec d):
    foldInverse k a (foldAffine k a x)=x:=by
  ext i
  change foldSign (a i)*(foldSign (a i)*x i+foldShift (k i) (a i)-foldShift (k i) (a i))=x i
  rw[add_sub_cancel_right,←mul_assoc,←pow_two,foldSign_sq,one_mul]

theorem foldAffine_dist {d:ℕ}(k:Fin d → ℤ) (a:Fin d → Bool) (x y:EVec d):
    dist (foldAffine k a x) (foldAffine k a y)=dist x y:=by
  have h:foldAffine k a x-foldAffine k a y=foldReflect a (x-y):=by
    ext i;change foldSign (a i)*x i+foldShift (k i) (a i)-
      (foldSign (a i)*y i+foldShift (k i) (a i))=foldSign (a i)*(x i-y i)
    ring
  rw[dist_eq_norm,dist_eq_norm,h,foldReflect_norm]

theorem foldAffine_inner {d:ℕ}(k:Fin d → ℤ) (a:Fin d → Bool) (x e:EVec d):
    ⟪e,foldAffine k a x⟫=⟪foldReflect a e,x⟫+⟪e,foldTranslation k a⟫:=by
  unfold foldAffine
  rw[inner_add_right]
  congr 1
  rw[EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  simp only[dotProduct,star_trivial]
  apply Finset.sum_congr rfl
  intro i _
  change foldSign (a i)*x i*e i=x i*(foldSign (a i)*e i)
  ring

theorem foldInverse_separated {d:ℕ}(a:Fin d → Bool) (k j:Fin d → ℤ) (hkj:k≠j) (x:EVec d):
    2 ≤ dist (foldInverse k a x) (foldInverse j a x):=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hkj
  have hcoord:=PiLp.norm_apply_le (foldInverse k a x-foldInverse j a x) i
  have hEq':((foldInverse k a x-foldInverse j a x):EVec d) i=2*((k i:ℝ)-(j i:ℝ)):=by
    change foldSign (a i)*(x i-foldShift (k i) (a i))-foldSign (a i)*(x i-foldShift (j i) (a i))=_
    cases ha:a i <;> simp [foldSign,foldShift,ha] <;> ring
  have hEq:|((foldInverse k a x-foldInverse j a x):EVec d) i|=2*|(k i:ℝ)-(j i:ℝ)|:=by rw[hEq',abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  have hpos:1 ≤ |(k i:ℝ)-(j i:ℝ)|:=by
    rw[←Int.cast_sub,←Int.cast_abs]
    have hpos:(0:ℤ) < |k i-j i|:=abs_pos.mpr (sub_ne_zero.mpr hi)
    exact_mod_cast (show (1:ℤ) ≤ |k i-j i| by omega)
  rw[dist_eq_norm]
  have hh:|((foldInverse k a x-foldInverse j a x):EVec d) i| ≤ ‖foldInverse k a x-foldInverse j a x‖:=by
    simpa[Real.norm_eq_abs] using hcoord
  rw[hEq] at hh
  exact (show (2:ℝ) ≤ 2*|(k i:ℝ)-(j i:ℝ)| by linarith).trans hh

end
end R545.Actual
