module
public import R604.ActualInverseTranslation

@[expose] public section
namespace R604
open Set MeasureTheory Metric
open scoped InnerProductSpace
noncomputable section

/-- True scalar estimate at the original boundary distance in the
far-marker branch, with the explicit polynomial loss (20K)^b. -/
theorem actual_marker_far_scalar (n b:ℕ):
    ∃C:ℝ,0<C∧∀{a c:ℝ}(D:FiberChainData n a c) (hac:a<c) (hb:D.b=b)
      {t ρ K:ℝ} (ht:t∈Ioo a c) (hK:1≤K)
      (hFar:markerDistance a c t/(20*K)<ρ)
      (dw:ℕ→ℝ→ℝ)
      (hwDer:∀j<D.b,∀x∈Ioo a c,HasDerivAt (D.w j) (dw j x) x)
      (hRel:∀j<D.b,∀x∈Ioo a c,|dw j x/D.w j x|≤K/markerDistance a c x)
      (ξ:Ambient n)
      (hMono:MonotoneOn (fun s=>|⟪ξ,chainExtended D 0 s⟫_ℝ|) (Ioo (t-ρ) (t+ρ))∨
        AntitoneOn (fun s=>|⟪ξ,chainExtended D 0 s⟫_ℝ|) (Ioo (t-ρ) (t+ρ))),
      ∀j≤D.b,markerScale D t (markerDistance a c t) j*|⟪ξ,chainExtended D j t⟫_ℝ|≤
        (20*K)^b*C*|⟪ξ,chainExtended D 0 t⟫_ℝ|:=by
  obtain ⟨C,hC,H⟩:=actual_marker_scalarbounds n b
  refine ⟨C,hC,fun {a c} D hac hb t ρ K ht hK hFar dw hwDer hRel ξ hMono j hj=>?_⟩
  let Δ:=markerDistance a c t/(20*K)
  have hd:=markerDistance_pos ht
  have hKp:0<K:=by linarith
  have hΔ:0<Δ:=div_pos hd (by positivity)
  have hScalar:=H D hac hb ht hK hΔ hFar.le le_rfl dw hwDer hRel ξ hMono j hj t ⟨by linarith,by linarith⟩
  have hScale:markerScale D t (markerDistance a c t) j=(20*K)^j*markerScale D t Δ j:=by
    rw [markerScale,markerScale]
    dsimp [Δ]
    rw [div_pow]
    field_simp
    <;> ring
  rw [hScale,mul_assoc]
  have H0:1≤20*K:=by linarith
  have H1:(20*K)^j≤(20*K)^b:=pow_le_pow_right₀ H0 (by omega)
  exact (mul_le_mul H1 hScalar (by positivity [markerScale_pos D ht hΔ j hj]) (by positivity)).trans_eq (by ring)

/-- A fixed-basis relative derivative translation step: after
subtracting constants in the integrated coefficients, the old
basis vectors remain controlled with S_j, independently of the
frequency, and the new one is controlled by the residual identity. -/
theorem actual_marker_far_algebra_step {n p:ℕ} {S T M K A w:ℝ} (hS:0≤S) (hM:0≤M)
    (hK:0≤K) (hA:0≤A) (hw:0≤w) (hT:T=S*w)
    (U:Fin p→Ambient n) (a g c:Fin p→ℝ) (V X ξ:Ambient n)
    (hExp:X=V+∑i:Fin p,g i • U i)
    (hRel:∀i,|g i-c i|≤K*w*|a i|)
    (hHigher:∀i,T*|a i*⟪ξ,U i⟫_ℝ|≤M*A)
    (hScalar:S*|⟪ξ,X⟫_ℝ|≤M*A):
    X=(V+∑i:Fin p,c i • U i)+∑i:Fin p,(g i-c i) • U i ∧
    (∀i,S*|(g i-c i)*⟪ξ,U i⟫_ℝ|≤K*M*A)∧
    S*|⟪ξ,V+∑i:Fin p,c i • U i⟫_ℝ|≤(1+(p:ℝ)*K)*M*A:=by
  have hE:X=(V+∑i:Fin p,c i • U i)+∑i:Fin p,(g i-c i) • U i:=by
    simp only [sub_smul,Finset.sum_sub_distrib]
    rw [hExp]
    abel
  have hOld:∀i,S*|(g i-c i)*⟪ξ,U i⟫_ℝ|≤K*M*A:=by
    intro i
    rw [abs_mul]
    calc
      _≤S*(K*w*|a i| * |⟪ξ,U i⟫_ℝ|):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hRel i) (abs_nonneg _)) hS
      _=K*(T*|a i*⟪ξ,U i⟫_ℝ|):=by rw [hT,abs_mul];ring
      _≤_:= (mul_le_mul_of_nonneg_left (hHigher i) hK).trans_eq (by ring)
  refine ⟨hE,hOld,?_⟩
  have hInner:⟪ξ,V+∑i:Fin p,c i • U i⟫_ℝ=⟪ξ,X⟫_ℝ-∑i:Fin p,(g i-c i)*⟪ξ,U i⟫_ℝ:=by
    have H:=congrArg (fun x:Ambient n=>⟪ξ,x⟫_ℝ) hE
    simp only [inner_add_right,inner_sum,real_inner_smul_right] at H ⊢
    linarith
  rw [hInner]
  calc
    _≤S*(|⟪ξ,X⟫_ℝ|+|∑i:Fin p,(g i-c i)*⟪ξ,U i⟫_ℝ|):=
      mul_le_mul_of_nonneg_left (by have H:=abs_sub_le ⟪ξ,X⟫_ℝ (0:ℝ) (∑i:Fin p,(g i-c i)*⟪ξ,U i⟫_ℝ);simpa using H) hS
    _≤S*(|⟪ξ,X⟫_ℝ|+∑i:Fin p,|(g i-c i)*⟪ξ,U i⟫_ℝ|):=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)) hS
    _=S*|⟪ξ,X⟫_ℝ|+∑i:Fin p,S*|(g i-c i)*⟪ξ,U i⟫_ℝ|:=by rw [mul_add,Finset.mul_sum]
    _≤M*A+∑i:Fin p,K*M*A:=add_le_add hScalar (Finset.sum_le_sum (fun i _=>hOld i))
    _=_:=by simp [nsmul_eq_mul];ring

end
end R604
