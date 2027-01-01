module
public import R604.ActualMarkerWeightComparison

@[expose] public section
namespace R604
open Set MeasureTheory Metric
open scoped InnerProductSpace
noncomputable section

def markerScale {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (t Δ:ℝ) (j:ℕ):ℝ:=
  Δ^j*∏i∈Finset.range j,D.w i t

theorem markerScale_zero {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (t Δ:ℝ):
    markerScale D t Δ 0=1:=by simp [markerScale]

theorem markerScale_succ {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (t Δ:ℝ) (j:ℕ):
    markerScale D t Δ (j+1)=markerScale D t Δ j*Δ*D.w j t:=by
  rw [markerScale,pow_succ,Finset.prod_range_succ,markerScale]
  ring

theorem markerScale_pos {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) {t Δ:ℝ}
    (ht:t∈Ioo a c) (hΔ:0<Δ) (j:ℕ) (hj:j≤D.b):
    0<markerScale D t Δ j:=by
  unfold markerScale
  exact mul_pos (pow_pos hΔ _) (Finset.prod_pos (fun i hi=>D.weight_pos i (by have H:=Finset.mem_range.mp hi;omega) t ht))

theorem marker_scaled_position {t Δ:ℝ} (hΔ:0<Δ) {x:ℝ} (hx:x∈Icc (-1:ℝ) 1):
    t+Δ*x∈Icc (t-Δ) (t+Δ):=by
  have H:=mul_le_mul_of_nonneg_left hx.1 hΔ.le
  have H':=mul_le_mul_of_nonneg_left hx.2 hΔ.le
  exact ⟨by linarith,by linarith⟩

theorem marker_half_closed {F:ℝ→ℝ} (hC:Continuous F) {t Δ ρ:ℝ} (hΔ:0<Δ) (hρ:Δ≤ρ)
    (hMono:MonotoneOn (fun s=>|F s|) (Ioo (t-ρ) (t+ρ))∨
      AntitoneOn (fun s=>|F s|) (Ioo (t-ρ) (t+ρ))):
    (∀x∈Icc (-1:ℝ) 0, |F (t+Δ*x)|≤|F t|)∨
      (∀x∈Icc (0:ℝ) 1, |F (t+Δ*x)|≤|F t|):=by
  have ht:t∈Ioo (t-ρ) (t+ρ):=⟨by linarith,by linarith⟩
  let S:Set ℝ:={x | |F (t+Δ*x)|≤|F t|}
  have hS:IsClosed S:=isClosed_le (hC.comp (by fun_prop)).abs continuous_const
  rcases hMono with h|h
  · apply Or.inl
    have hSub:Ioo (-1:ℝ) 0⊆S:=by
      intro x hx
      have H:=mul_lt_mul_of_pos_left hx.1 hΔ
      have H':=mul_lt_mul_of_pos_left hx.2 hΔ
      exact h ⟨by linarith,by linarith⟩ ht (by linarith)
    have hCl:=closure_minimal hSub hS
    rw [closure_Ioo (by norm_num:(-1:ℝ)≠0)] at hCl
    exact fun x hx=>hCl hx
  · apply Or.inr
    have hSub:Ioo (0:ℝ) 1⊆S:=by
      intro x hx
      have H:=mul_lt_mul_of_pos_left hx.1 hΔ
      have H':=mul_lt_mul_of_pos_left hx.2 hΔ
      exact h ht ⟨by linarith,by linarith⟩ (by linarith)
    have hCl:=closure_minimal hSub hS
    rw [closure_Ioo (by norm_num:(0:ℝ)≠1)] at hCl
    exact fun x hx=>hCl hx

/-- The literal T_j |h_j| bound of the marker lemma on the full
near interval, proved by actual rescaling and the quantitative
mean value theorem. Only the original weight relative estimates
and monotonicity of the order-zero scalar are inputs. -/
theorem actual_marker_scalarbounds (n b:ℕ):
    ∃C:ℝ,0<C∧∀{a c:ℝ}(D:FiberChainData n a c) (hac:a<c) (hb:D.b=b)
      {t Δ ρ K:ℝ} (ht:t∈Ioo a c) (hK:1≤K) (hΔ:0<Δ) (hρ:Δ≤ρ)
      (hSmall:Δ≤markerDistance a c t/(20*K))
      (dw:ℕ→ℝ→ℝ)
      (hwDer:∀j<D.b,∀x∈Ioo a c,HasDerivAt (D.w j) (dw j x) x)
      (hRel:∀j<D.b,∀x∈Ioo a c,|dw j x/D.w j x|≤K/markerDistance a c x)
      (ξ:Ambient n)
      (hMono:MonotoneOn (fun s=>|⟪ξ,chainExtended D 0 s⟫_ℝ|) (Ioo (t-ρ) (t+ρ))∨
        AntitoneOn (fun s=>|⟪ξ,chainExtended D 0 s⟫_ℝ|) (Ioo (t-ρ) (t+ρ))),
      ∀j≤D.b,∀z∈Icc (t-Δ) (t+Δ),markerScale D t Δ j*|⟪ξ,chainExtended D j z⟫_ℝ|≤C*|⟪ξ,chainExtended D 0 t⟫_ℝ|:=by
  obtain ⟨C,hC,H⟩:=marker_scalar_full_bounds b
  refine ⟨C,hC,fun D hac hb t Δ ρ K ht hK hΔ hρ hSmall dw hwDer hRel ξ hMono j hj z hz=>?_⟩
  let f:=fun j:ℕ=>fun x:ℝ=>markerScale D t Δ j*⟪ξ,chainExtended D j (t+Δ*x)⟫_ℝ
  let w:=fun j:ℕ=>fun x:ℝ=>D.w j (t+Δ*x)/D.w j t
  have hNear:=marker_near_interval ht hK hΔ hSmall
  have hFC:∀j≤b,ContinuousOn (f j) (Icc (-1:ℝ) 1):=by
    intro j hj
    exact (show Continuous (f j) by dsimp [f]; exact continuous_const.mul (continuous_const.inner ((chainExtended_continuous D hac j).comp (by fun_prop)))).continuousOn
  have hFD:∀j<b,∀x∈Ioo (-1:ℝ) 1,HasDerivAt (f j) (w j x*f (j+1) x) x:=by
    intro j hj x hx
    have hx':= (hNear (t+Δ*x) (marker_scaled_position hΔ (Ioo_subset_Icc_self hx))).1
    have HD:= (hasDerivAt_const (t+Δ*x) ξ).inner (𝕜:=ℝ) (chainExtended_derivative D hac j (by omega) hx')
    have H0:HasDerivAt (chainExtended D j) (D.w j (t+Δ*x) • chainExtended D (j+1) (t+Δ*x)) (t+Δ*x):=
      chainExtended_derivative D hac j (by omega) hx'
    have h1:HasDerivAt (fun y=>⟪ξ,chainExtended D j y⟫_ℝ) (D.w j (t+Δ*x)*⟪ξ,chainExtended D (j+1) (t+Δ*x)⟫_ℝ) (t+Δ*x):=by
      simpa only [inner_zero_left,zero_add,add_zero,real_inner_smul_right] using HD
    have h2:HasDerivAt (fun y:ℝ=>t+Δ*y) Δ x:=by
      simpa using ((hasDerivAt_id x).const_mul Δ).const_add t
    have h3:HasDerivAt (f j) (markerScale D t Δ j*((D.w j (t+Δ*x)*⟪ξ,chainExtended D (j+1) (t+Δ*x)⟫_ℝ)*Δ)) x:=
      (h1.comp x h2).const_mul _
    convert h3 using 1
    dsimp [w,f]
    rw [markerScale_succ]
    field_simp [(D.weight_pos j (by omega) t ht).ne']
    <;> ring
  have hWD:∀j<b,∀x∈Ioo (-1:ℝ) 1,1/2≤w j x∧w j x≤2:=by
    intro j hj x hx
    have H:=marker_weight_comparability ht hK hΔ hSmall (D.w j) (dw j) (D.weight_pos j (by omega))
      (hwDer j (by omega)) (hRel j (by omega)) _ (marker_scaled_position hΔ (Ioo_subset_Icc_self hx))
    have hp:=D.weight_pos j (by omega) t ht
    exact ⟨(le_div_iff₀ hp).mpr (by linarith [H.1]),(div_le_iff₀ hp).mpr H.2⟩
  have hLast:∀x∈Icc (-1:ℝ) 1,f b x=f b 0:=by
    intro x hx
    obtain ⟨V,hV⟩:=chainExtended_last D
    dsimp [f]
    simp only [←hb,hV]
  have hHalf:=marker_half_closed (continuous_const.inner (chainExtended_continuous D hac 0)) hΔ hρ hMono
  have hHalf':(∀x∈Icc (-1:ℝ) 0,|f 0 x|≤|⟪ξ,chainExtended D 0 t⟫_ℝ|)∨
    (∀x∈Icc (0:ℝ) 1,|f 0 x|≤|⟪ξ,chainExtended D 0 t⟫_ℝ|):=by
    simpa [f,markerScale_zero] using hHalf
  let x:ℝ:=(z-t)/Δ
  have hx:x∈Icc (-1:ℝ) 1:=⟨(le_div_iff₀ hΔ).mpr (by linarith [hz.1]),(div_le_iff₀ hΔ).mpr (by linarith [hz.2])⟩
  have hxEq:t+Δ*x=z:=by dsimp [x];field_simp;ring
  have h:=H f w hFC hFD hWD hLast _ (abs_nonneg _) hHalf' j (by omega) x hx
  dsimp [f] at h
  rwa [hxEq,abs_mul,abs_of_pos (markerScale_pos D ht hΔ j hj)] at h

end
end R604
