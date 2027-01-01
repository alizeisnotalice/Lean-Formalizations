module
public import R604.ActualMarkerScalarPoints

@[expose] public section
namespace R604
open Set MeasureTheory Metric
noncomputable section

def markerGlobalConstant (M:ℝ):ℕ→ℝ
  | 0 => M
  | j+1 => M+4*markerGlobalConstant M j

theorem markerGlobalConstant_nonneg {M:ℝ} (hM:0≤M) (j:ℕ):0≤markerGlobalConstant M j:=by
  induction j with
  |zero=>exact hM
  |succ j ih=>rw [markerGlobalConstant];positivity

theorem markerGlobalConstant_mono {M:ℝ} (hM:0≤M):Monotone (markerGlobalConstant M):=by
  apply monotone_nat_of_le_succ
  intro j
  rw [markerGlobalConstant]
  linarith [markerGlobalConstant_nonneg hM j]

theorem scalar_MVT_abs_difference {f f':ℝ→ℝ}
    (hC:ContinuousOn f (Icc (-1:ℝ) 1))
    (hD:∀t∈Ioo (-1:ℝ) 1,HasDerivAt f (f' t) t)
    {K:ℝ} (hK:0≤K) (hB:∀t∈Ioo (-1:ℝ) 1,|f' t|≤K)
    {x y:ℝ} (hx:x∈Icc (-1:ℝ) 1) (hy:y∈Icc (-1:ℝ) 1):
    |f x-f y|≤K*|x-y|:=by
  have hOrdered:∀{u v:ℝ},u∈Icc (-1:ℝ) 1→v∈Icc (-1:ℝ) 1→u<v→
      |f v-f u|≤K*(v-u):=by
    intro u v hu hv huv
    obtain ⟨z,hz,h⟩:=exists_hasDerivAt_eq_slope f f' huv (hC.mono (Icc_subset_Icc hu.1 hv.2))
      (fun t ht=>hD t (Ioo_subset_Ioo hu.1 hv.2 ht))
    have h' :=congrArg abs h
    rw [abs_div,abs_of_pos (sub_pos.mpr huv)] at h'
    have H:=hB z (Ioo_subset_Ioo hu.1 hv.2 hz)
    rw [h'] at H
    exact (div_le_iff₀ (sub_pos.mpr huv)).mp H
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm,abs_of_neg (sub_neg.mpr h),neg_sub]
    exact hOrdered hx hy h
  · subst y
    simp
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact hOrdered hy hx h

/-- The exact scalar-chain estimate on the normalized full
interval. The weights are genuinely between 1/2 and 2, and only
one half interval is assumed to bound the original order-zero
scalar function. No higher-order bound is an input. -/
theorem marker_scalar_full_bounds (b:ℕ):
    ∃C:ℝ,0<C∧∀(f w:ℕ→ℝ→ℝ),
      (∀j≤b,ContinuousOn (f j) (Icc (-1:ℝ) 1))→
      (∀j<b,∀x∈Ioo (-1:ℝ) 1,HasDerivAt (f j) (w j x*f (j+1) x) x)→
      (∀j<b,∀x∈Ioo (-1:ℝ) 1,1/2≤w j x∧w j x≤2)→
      (∀x∈Icc (-1:ℝ) 1,f b x=f b 0)→
      ∀A:ℝ,0≤A→((∀x∈Icc (-1:ℝ) 0,|f 0 x|≤A)∨(∀x∈Icc (0:ℝ) 1,|f 0 x|≤A))→
      ∀j≤b,∀x∈Icc (-1:ℝ) 1,|f j x|≤C*A:=by
  let M:ℝ:=∑j∈Finset.range (b+1),markerPointConstant j
  have hM:0<M:=by
    have h:markerPointConstant 0≤M:=Finset.single_le_sum (fun i _=>(markerPointConstant_pos i).le) (Finset.mem_range.mpr (by omega))
    exact (markerPointConstant_pos 0).trans_le h
  let G:=markerGlobalConstant M
  have hG:0<G b:=hM.trans_le (markerGlobalConstant_mono hM.le (Nat.zero_le b))
  refine ⟨G b,hG,fun f w hC hD hW hLast A hA hHalf j hj x hx=>?_⟩
  have hPoints:∀j≤b,∃x∈Icc (-1:ℝ) 1,|f j x|≤M*A:=by
    intro j hj
    have hConst:markerPointConstant j≤M:=Finset.single_le_sum (fun i _=>(markerPointConstant_pos i).le)
      (Finset.mem_range.mpr (by omega))
    rcases hHalf with hL|hR
    · have hSub:Icc (-1:ℝ) 0⊆Icc (-1:ℝ) 1:=Icc_subset_Icc le_rfl (by norm_num)
      obtain ⟨x,hx,hxB⟩:=marker_scalar_bounded_points b f w hC hD (fun j hj x hx=>(hW j hj x hx).1)
        hA hSub hL j hj (-1) 0 (by norm_num) (by rfl)
      refine ⟨x,hSub hx,?_⟩
      exact (by simpa using hxB:|f j x|≤markerPointConstant j*A).trans (mul_le_mul_of_nonneg_right hConst hA)
    · have hSub:Icc (0:ℝ) 1⊆Icc (-1:ℝ) 1:=Icc_subset_Icc (by norm_num) le_rfl
      obtain ⟨x,hx,hxB⟩:=marker_scalar_bounded_points b f w hC hD (fun j hj x hx=>(hW j hj x hx).1)
        hA hSub hR j hj 0 1 (by norm_num) (by rfl)
      refine ⟨x,hSub hx,?_⟩
      exact (by simpa using hxB:|f j x|≤markerPointConstant j*A).trans (mul_le_mul_of_nonneg_right hConst hA)
  have hAll:∀d j:ℕ,j+d=b→∀x∈Icc (-1:ℝ) 1,|f j x|≤G d*A:=by
    intro d
    induction d with
    |zero=>
      intro j hj x hx
      have hj':j=b:=by omega
      subst j
      obtain ⟨z,hz,hzB⟩:=hPoints b le_rfl
      rw [hLast x hx,←hLast z hz]
      exact hzB
    |succ d ih=>
      intro j hj x hx
      obtain ⟨z,hz,hzB⟩:=hPoints j (by omega)
      have hDer:∀u∈Ioo (-1:ℝ) 1,|w j u*f (j+1) u|≤2*(G d*A):=by
        intro u hu
        rw [abs_mul,abs_of_nonneg (by linarith [(hW j (by omega) u hu).1])]
        exact mul_le_mul ((hW j (by omega) u hu).2) (ih (j+1) (by omega) u (Ioo_subset_Icc_self hu))
          (abs_nonneg _) (by norm_num)
      have hB:=scalar_MVT_abs_difference (hC j (by omega)) (hD j (by omega)) (by positivity [markerGlobalConstant_nonneg hM.le d]) hDer hx hz
      have hd:|x-z|≤2:=abs_le.mpr ⟨by linarith [hx.1,hz.2],by linarith [hx.2,hz.1]⟩
      calc
        |f j x|≤|f j x-f j z|+|f j z|:=by simpa only [sub_add_cancel] using abs_add_le (f j x-f j z) (f j z)
        _≤(2*(G d*A))*|x-z|+M*A:=add_le_add hB hzB
        _≤(2*(G d*A))*2+M*A:=add_le_add (mul_le_mul_of_nonneg_left hd (by positivity [markerGlobalConstant_nonneg hM.le d])) le_rfl
        _=G (d+1)*A:=by dsimp [G];rw [markerGlobalConstant];ring
  exact (hAll (b-j) j (by omega) x hx).trans (mul_le_mul_of_nonneg_right
    (markerGlobalConstant_mono hM.le (by omega)) hA)

end
end R604
