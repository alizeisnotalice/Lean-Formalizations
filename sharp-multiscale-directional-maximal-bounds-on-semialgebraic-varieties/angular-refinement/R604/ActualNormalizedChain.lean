module
public import R604.ActualChainOverlap

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section

/-- Genuine local analytic derivative chain hypotheses. Distinguished
pivot vanishing, independence, dimension bound and weight mass are
consequences, not baked into this data. The global semialgebraic
preparation is a separate theorem and is not assumed here. -/
structure FiberChainData (n:ℕ) (a c:ℝ) where
  b:ℕ
  X:ℕ→ℝ→Ambient n
  w:ℕ→ℝ→ℝ
  pivot:ℕ→Fin n
  sign:ℕ→ℝ
  sign_unit:∀j≤b,|sign j|=1
  pivot_value:∀j≤b,∀t∈Ioo a c,X j t (pivot j)=sign j
  coordinate_bound:∀j≤b,∀t∈Ioo a c,∀i:Fin n,|X j t i|≤1
  weight_pos:∀j<b,∀t∈Ioo a c,0<w j t
  weight_cont:∀j<b,ContinuousOn (w j) (Ioo a c)
  deriv_eq:∀j<b,∀t∈Ioo a c,HasDerivAt (X j) (w j t • X (j+1) t) t
  last_constant:∃V:Ambient n,∀t∈Ioo a c,X b t=V

theorem flatCoordinate_inner {n:ℕ} (i:Fin n) (x:Ambient n):
    ⟪flatCoordinate i,x⟫_ℝ=x i:=by
  rw [PiLp.inner_apply]
  simp [flatCoordinate,Real.inner_apply,mul_ite,ite_mul,Finset.sum_ite_eq']

theorem chain_coordinate_derivative {n:ℕ} {X:ℝ→Ambient n} {V:Ambient n} {t:ℝ}
    (hD:HasDerivAt X V t) (i:Fin n):HasDerivAt (fun t=>X t i) (V i) t:=by
  have H:=(hasDerivAt_const t (flatCoordinate i)).inner (𝕜:=ℝ) hD
  simpa only [flatCoordinate_inner,inner_zero_left,add_zero] using H

theorem chain_coordinate_zero_of_constant {n:ℕ} {a c:ℝ} {X Y:ℝ→Ambient n}
    {w:ℝ→ℝ} {i:Fin n} {d:ℝ}
    (hC:∀t∈Ioo a c,X t i=d)
    (hD:∀t∈Ioo a c,HasDerivAt X (w t • Y t) t)
    (hw:∀t∈Ioo a c,0<w t) (t:ℝ) (ht:t∈Ioo a c):
    Y t i=0:=by
  have H:=chain_coordinate_derivative (hD t ht) i
  change HasDerivAt (fun s=>X s i) (w t*Y t i) t at H
  have hEq:(fun s=>d)=ᶠ[𝓝 t] fun s=>X s i:=by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (hC s hs).symm
  have H0:HasDerivAt (fun s=>X s i) 0 t:=(hasDerivAt_const t d).congr_of_eventuallyEq hEq.symm
  exact (mul_eq_zero.mp (H.unique H0)).resolve_left (hw t ht).ne'

theorem FiberChainData.later_zero {n:ℕ} {a c:ℝ} (D:FiberChainData n a c)
    (j k:ℕ) (hjk:j<k) (hk:k≤D.b):
    ∀t∈Ioo a c,D.X k t (D.pivot j)=0:=by
  induction k with
  | zero=>omega
  | succ k ih=>
    have hk':k<D.b:=by omega
    by_cases hEq:k=j
    · subst k
      exact chain_coordinate_zero_of_constant (D.pivot_value j (by omega))
        (D.deriv_eq j (by omega)) (D.weight_pos j (by omega))
    · have hjk':j<k:=by omega
      exact chain_coordinate_zero_of_constant (ih hjk' (by omega))
        (D.deriv_eq k hk') (D.weight_pos k hk')

theorem FiberChainData.pivot_injective {n:ℕ} {a c:ℝ} (D:FiberChainData n a c)
    (hac:a<c):Function.Injective (fun j:Fin (D.b+1)=>D.pivot j.val):=by
  intro j k h
  change D.pivot j.val=D.pivot k.val at h
  apply Fin.ext
  by_contra hn
  let t:ℝ:=(a+c)/2
  have ht:t∈Ioo a c:=⟨by dsimp [t];linarith,by dsimp [t];linarith⟩
  rcases lt_or_gt_of_ne hn with H|H
  · have Hz:=D.later_zero j.val k.val H (by omega) t ht
    rw [h,D.pivot_value k.val (by omega) t ht] at Hz
    have hS:=D.sign_unit k.val (by omega)
    rw [Hz,abs_zero] at hS
    norm_num at hS
  · have Hz:=D.later_zero k.val j.val H (by omega) t ht
    rw [←h,D.pivot_value j.val (by omega) t ht] at Hz
    have hS:=D.sign_unit j.val (by omega)
    rw [Hz,abs_zero] at hS
    norm_num at hS

theorem FiberChainData.length_lt_dim {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (hac:a<c):
    D.b<n:=by
  have H:=Fintype.card_le_of_injective _ (D.pivot_injective hac)
  simpa only [Fintype.card_fin,Nat.succ_le_iff] using H

theorem FiberChainData.norm_le {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (j:ℕ) (hj:j≤D.b)
    (t:ℝ) (ht:t∈Ioo a c):‖D.X j t‖≤Real.sqrt n:=by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Real.sq_sqrt (by positivity)]
  calc _≤∑i:Fin n,(1:ℝ)^2:=Finset.sum_le_sum fun i _=>
        (sq_le_sq).mpr (by simpa using D.coordinate_bound j hj t ht i)
       _=_:=by simp

theorem FiberChainData.independent_columns {n:ℕ} {a c:ℝ} (D:FiberChainData n a c)
    (t:ℝ) (ht:t∈Ioo a c) (α:Fin (D.b+1)→ℝ)
    (hSum:∑j:Fin (D.b+1),α j • D.X j.val t=0):∀j,α j=0:=by
  classical
  by_contra! H
  obtain ⟨j,hj⟩:=H
  let J:Finset (Fin (D.b+1)):=Finset.univ.filter (fun i=>α i≠0)
  have hJ:J.Nonempty:=⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let i:=J.min' hJ
  have hi:i∈J:=J.min'_mem hJ
  have hi0:α i≠0:=(Finset.mem_filter.mp hi).2
  have hSum':∑j:Fin (D.b+1),α j*D.X j.val t (D.pivot i.val)=0:=by
    have H:=congrArg (fun x:Ambient n=>x (D.pivot i.val)) hSum
    simpa [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply] using H
  have hSingle:(∑j:Fin (D.b+1),α j*D.X j.val t (D.pivot i.val))=α i*D.sign i.val:=by
    rw [Finset.sum_eq_single i]
    · rw [D.pivot_value i.val (by omega) t ht]
    · intro j hj hji
      rcases lt_or_gt_of_ne hji with hjL|hjR
      · have Hα:α j=0:=by
          by_contra Hα
          exact not_le_of_gt hjL (J.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Hα⟩))
        rw [Hα,zero_mul]
      · rw [D.later_zero i.val j.val hjR (by omega) t ht,mul_zero]
    · simp
  rw [hSingle] at hSum'
  have hSign:D.sign i.val≠0:=by
    intro Hz
    have H:=D.sign_unit i.val (by omega)
    rw [Hz,abs_zero] at H;norm_num at H
  exact hi0 ((mul_eq_zero.mp hSum').resolve_right hSign)

end
end R604
