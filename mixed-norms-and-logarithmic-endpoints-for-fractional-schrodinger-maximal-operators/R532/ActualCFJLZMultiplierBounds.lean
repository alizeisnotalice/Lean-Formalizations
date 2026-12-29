module
public import R532.ActualCFJLZMultiplierDerivatives

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem treePartitionMultiplier_derivative (T:BetaFrequencyTree)(I:FrequencyNode)(hI:T.validNode I)(j:ℕ):
    iteratedDeriv j (treePartitionMultiplier T I) =
      fun x=>T.H^j*(iteratedDeriv j Real.smoothTransition (T.H*(x-T.left I.1 I.2)+1)-
        iteratedDeriv j Real.smoothTransition (T.H*(x-T.right I.1 I.2)+1)):=by
  rw [treePartitionMultiplier_interval T I hI]
  let f:=fun x=>Real.smoothTransition (T.H*(x-T.left I.1 I.2)+1)
  let g:=fun x=>Real.smoothTransition (T.H*(x-T.right I.1 I.2)+1)
  have hSmooth (a:ℝ):ContDiff ℝ j (fun x:ℝ=>Real.smoothTransition (T.H*(x-a)+1)):=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const)
  funext x
  change iteratedDeriv j (f-g) x=_
  rw [iteratedDeriv_sub (hSmooth _).contDiffAt (hSmooth _).contDiffAt]
  rw [smoothTransition_affine_derivative,smoothTransition_affine_derivative]
  dsimp
  ring

theorem treePartitionMultiplier_positive_derivative_support (T:BetaFrequencyTree)(I:FrequencyNode)
    (hI:T.validNode I)(j:ℕ)(hj:0<j):
    Function.support (iteratedDeriv j (treePartitionMultiplier T I))⊆
      Icc (T.left I.1 I.2-1/T.H) (T.left I.1 I.2)∪
        Icc (T.right I.1 I.2-1/T.H) (T.right I.1 I.2):=by
  intro x hx
  by_contra! h
  have hh:(x∉Icc (T.left I.1 I.2-1/T.H) (T.left I.1 I.2))∧
    (x∉Icc (T.right I.1 I.2-1/T.H) (T.right I.1 I.2)):=by simpa only [Set.mem_union,not_or] using h
  have h₁:iteratedDeriv j (fun x=>Real.smoothTransition (T.H*(x-T.left I.1 I.2)+1)) x=0:=by
    by_contra! h
    exact hh.1 (smoothTransition_affine_derivative_support j hj T.H_pos _ h)
  have h₂:iteratedDeriv j (fun x=>Real.smoothTransition (T.H*(x-T.right I.1 I.2)+1)) x=0:=by
    by_contra! h
    exact hh.2 (smoothTransition_affine_derivative_support j hj T.H_pos _ h)
  apply hx
  rw [treePartitionMultiplier_derivative T I hI]
  rw [smoothTransition_affine_derivative] at h₁ h₂
  dsimp at h₁ h₂ ⊢
  have hH:0<T.H^j:=pow_pos T.H_pos _
  rw [mul_eq_zero.mp h₁ |>.resolve_left hH.ne',mul_eq_zero.mp h₂ |>.resolve_left hH.ne',sub_self,mul_zero]

/-- Uniform original H^j multiplier sup and L1 next-derivative bound.
The variation permits no factor H from the length of the tree interval. -/
theorem treePartitionMultiplier_uniform_derivatives (j:ℕ):
    ∃C:ℝ,0<C∧∀(T:BetaFrequencyTree)(I:FrequencyNode),T.validNode I → 
      (∀x,|iteratedDeriv j (treePartitionMultiplier T I) x| ≤ C*T.H^j)∧
      Integrable (iteratedDeriv (j+1) (treePartitionMultiplier T I)) ∧
      (∫x,|iteratedDeriv (j+1) (treePartitionMultiplier T I) x|) ≤ C*T.H^j:=by
  obtain ⟨A,hA,hAj⟩:=smoothTransition_iterated_bound j
  obtain ⟨B,hB,hBj⟩:=smoothTransition_iterated_bound (j+1)
  let C:=2*(max A B)
  have hCa:2*A ≤ C:=mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have hCb:2*B ≤ C:=mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  refine ⟨C,by linarith,?_⟩
  intro T I hI
  constructor
  · intro x
    rw [treePartitionMultiplier_derivative T I hI]
    dsimp
    rw [abs_mul,abs_of_nonneg (pow_nonneg T.H_pos.le _)]
    calc
      _ ≤ T.H^j*(2*A):=mul_le_mul_of_nonneg_left (by
        have H:=abs_sub_le (iteratedDeriv j Real.smoothTransition (T.H*(x-T.left I.1 I.2)+1))
          0 (iteratedDeriv j Real.smoothTransition (T.H*(x-T.right I.1 I.2)+1))
        rw [sub_zero,zero_sub,abs_neg] at H
        linarith only [H,hAj (T.H*(x-T.left I.1 I.2)+1),hAj (T.H*(x-T.right I.1 I.2)+1)]) (pow_nonneg T.H_pos.le _)
      _ ≤ C*T.H^j:=by simpa [mul_comm] using mul_le_mul_of_nonneg_left hCa (pow_nonneg T.H_pos.le j)
  · let f:=iteratedDeriv (j+1) (fun x=>Real.smoothTransition (T.H*(x-T.left I.1 I.2)+1))
    let g:=iteratedDeriv (j+1) (fun x=>Real.smoothTransition (T.H*(x-T.right I.1 I.2)+1))
    have h₁:=smoothTransition_affine_derivative_L1 j T.H_pos (T.left I.1 I.2) B (by linarith) hBj
    have h₂:=smoothTransition_affine_derivative_L1 j T.H_pos (T.right I.1 I.2) B (by linarith) hBj
    have he:iteratedDeriv (j+1) (treePartitionMultiplier T I) =fun x=>f x-g x:=by
      rw [treePartitionMultiplier_derivative T I hI]
      unfold f g
      rw [smoothTransition_affine_derivative,smoothTransition_affine_derivative]
      funext x
      dsimp
      ring
    rw [he]
    refine ⟨h₁.1.sub h₂.1,?_⟩
    have Hbound:∀x,|f x-g x| ≤ |f x|+|g x|:=by
      intro x
      simpa using abs_sub_le (f x) 0 (g x)
    calc
      _ ≤ ∫x,|f x|+|g x|:=integral_mono_of_nonneg (ae_of_all _ fun x=>abs_nonneg _) (h₁.1.norm.add h₂.1.norm) (ae_of_all _ Hbound)
      _=(∫x,|f x|)+(∫x,|g x|):=integral_add h₁.1.norm h₂.1.norm
      _ ≤ B*T.H^j+B*T.H^j:=add_le_add h₁.2 h₂.2
      _ ≤ C*T.H^j:=by nlinarith only [mul_le_mul_of_nonneg_right hCb (pow_nonneg T.H_pos.le j)]

end R532.CFJLZSelection
