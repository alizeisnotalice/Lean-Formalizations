module
public import R604.ActualMarkerScaledChain

@[expose] public section
namespace R604
open Set MeasureTheory Metric
open scoped InnerProductSpace
noncomputable section

theorem marker_near_coefficient_scaled {n:ℕ} {a c:ℝ} (D:FiberChainData n a c)
    {t Δ K e:ℝ} (ht:t∈Ioo a c) (hK:1≤K) (hΔ:0<Δ)
    (hSmall:Δ≤markerDistance a c t/(20*K)) (he:e∈Icc (t-Δ) (t+Δ))
    (dw:ℕ→ℝ→ℝ)
    (hwDer:∀j<D.b,∀x∈Ioo a c,HasDerivAt (D.w j) (dw j x) x)
    (hRel:∀j<D.b,∀x∈Ioo a c,|dw j x/D.w j x|≤K/markerDistance a c x):
    ∀d j:ℕ,j+d≤D.b→∀s∈Icc (t-Δ) (t+Δ),
      markerScale D t Δ j*|chainCoefficient D (fun _=>e) d j s|≤
        (4:ℝ)^d*markerScale D t Δ (j+d):=by
  have hNear:=marker_near_interval ht hK hΔ hSmall
  intro d
  induction d with
  |zero=>intro j hj s hs;simp [chainCoefficient]
  |succ d ih=>
    intro j hj s hs
    have hjb:j<D.b:=by omega
    let S:=markerScale D t Δ j
    let S':=markerScale D t Δ (j+1)
    let B:ℝ:=(2/Δ)*4^d*markerScale D t Δ (j+1+d)
    have hS:0<S:=markerScale_pos D ht hΔ j (by omega)
    have hS':0<S':=markerScale_pos D ht hΔ (j+1) (by omega)
    have hB:0≤B:=by dsimp [B];positivity [markerScale_pos D ht hΔ (j+1+d) (by omega)]
    have hBd:∀x∈uIoc e s,‖S*(chainWeightZero D j x*chainCoefficient D (fun _=>e) d (j+1) x)‖≤B:=by
      intro x hx
      have hx':x∈Icc (t-Δ) (t+Δ):=uIcc_subset_Icc he hs (uIoc_subset_uIcc hx)
      have hx'' :=(hNear x hx').1
      have hW:=marker_weight_comparability ht hK hΔ hSmall (D.w j) (dw j) (D.weight_pos j hjb)
        (hwDer j hjb) (hRel j hjb) x hx'
      have hCoeff:=ih (j+1) (by omega) x hx'
      rw [chainWeightZero,indicator_of_mem hx'',Real.norm_eq_abs,abs_mul,abs_of_pos hS,abs_mul,
        abs_of_pos (D.weight_pos j hjb x hx'')]
      calc
        _≤S*((2*D.w j t)*|chainCoefficient D (fun _=>e) d (j+1) x|):=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW.2 (abs_nonneg _)) hS.le
        _=(2/Δ)*(S'*|chainCoefficient D (fun _=>e) d (j+1) x|):=by
          dsimp [S,S']
          rw [markerScale_succ]
          field_simp
          <;> ring
        _≤B:=by simpa [B,S',mul_assoc] using mul_le_mul_of_nonneg_left hCoeff (by positivity:0≤2/Δ)
    have hI:=intervalIntegral.norm_integral_le_of_norm_le_const hBd
    rw [intervalIntegral.integral_const_mul,Real.norm_eq_abs,abs_mul,abs_of_pos hS] at hI
    have hDist:|s-e|≤2*Δ:=abs_le.mpr ⟨by linarith [hs.1,he.2],by linarith [hs.2,he.1]⟩
    rw [chainCoefficient]
    change S*|∫x in e..s,chainWeightZero D j x*chainCoefficient D (fun _=>e) d (j+1) x|≤_
    calc
      _≤B*|s-e|:=hI
      _≤B*(2*Δ):=mul_le_mul_of_nonneg_left hDist hB
      _=(4:ℝ)^(d+1)*markerScale D t Δ (j+(d+1)):=by
        dsimp [B]
        rw [show j+1+d=j+(d+1) by omega,pow_succ]
        field_simp
        <;> ring

theorem marker_near_coefficient_bound {n:ℕ} {a c:ℝ} (D:FiberChainData n a c)
    {t Δ K e:ℝ} (ht:t∈Ioo a c) (hK:1≤K) (hΔ:0<Δ)
    (hSmall:Δ≤markerDistance a c t/(20*K)) (he:e∈Icc (t-Δ) (t+Δ))
    (dw:ℕ→ℝ→ℝ)
    (hwDer:∀j<D.b,∀x∈Ioo a c,HasDerivAt (D.w j) (dw j x) x)
    (hRel:∀j<D.b,∀x∈Ioo a c,|dw j x/D.w j x|≤K/markerDistance a c x):
    ∀j≤D.b,|chainCoefficient D (fun _=>e) j 0 t|≤(4:ℝ)^j*markerScale D t Δ j:=by
  intro j hj
  simpa [markerScale_zero] using marker_near_coefficient_scaled D ht hK hΔ hSmall he dw hwDer hRel j 0 (by omega)
    t ⟨by linarith,by linarith⟩

/-- Complete near-marker branch of Lemma 6.1 with the actual
fixed endpoint basis. The coefficients are the existing literal
oriented integral coefficients, independent of the frequency. -/
theorem actual_marker_near (n b:ℕ):
    ∃C:ℝ,0<C∧∀{a c:ℝ}(D:FiberChainData n a c) (hac:a<c) (hb:D.b=b)
      {t e K:ℝ} (ht:t∈Ioo a c) (hK:1≤K) (hρ:0 < |e-t|)
      (hSmall:|e-t|≤markerDistance a c t/(20*K))
      (dw:ℕ→ℝ→ℝ)
      (hwDer:∀j<D.b,∀x∈Ioo a c,HasDerivAt (D.w j) (dw j x) x)
      (hRel:∀j<D.b,∀x∈Ioo a c,|dw j x/D.w j x|≤K/markerDistance a c x),
      chainExtended D 0 t=∑j∈Finset.range (D.b+1),chainCoefficient D (fun _=>e) j 0 t • chainExtended D j e ∧
      ∀ξ:Ambient n,
      (MonotoneOn (fun s=>|⟪ξ,chainExtended D 0 s⟫_ℝ|) (Ioo (t-|e-t|) (t+|e-t|))∨
        AntitoneOn (fun s=>|⟪ξ,chainExtended D 0 s⟫_ℝ|) (Ioo (t-|e-t|) (t+|e-t|)))→
      ∀j≤D.b,|chainCoefficient D (fun _=>e) j 0 t*⟪ξ,chainExtended D j e⟫_ℝ|≤C*|⟪ξ,chainExtended D 0 t⟫_ℝ|:=by
  obtain ⟨C,hC,H⟩:=actual_marker_scalarbounds n b
  refine ⟨4^b*C,by positivity,fun D hac hb t e K ht hK hρ hSmall dw hwDer hRel=>?_⟩
  constructor
  · simpa using chainEndpoint_expansion D hac (fun _=>e) D.b 0 (by omega) t
  · intro ξ hMono j hj
    have he:e∈Icc (t-|e-t|) (t+|e-t|):=by
      exact ⟨by linarith [neg_abs_le (e-t)],by linarith [le_abs_self (e-t)]⟩
    have hCoeff:=marker_near_coefficient_bound D ht hK hρ hSmall he dw hwDer hRel j hj
    have hScalar:=H D hac hb ht hK hρ le_rfl hSmall dw hwDer hRel ξ hMono j hj e he
    rw [abs_mul]
    calc
      _≤((4:ℝ)^j*markerScale D t |e-t| j)*|⟪ξ,chainExtended D j e⟫_ℝ|:=mul_le_mul_of_nonneg_right hCoeff (abs_nonneg _)
      _=4^j*(markerScale D t |e-t| j*|⟪ξ,chainExtended D j e⟫_ℝ|):=by ring
      _≤4^b*(C*|⟪ξ,chainExtended D 0 t⟫_ℝ|):=mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) hScalar (by positivity [markerScale_pos D ht hρ j hj]) (by positivity)
      _=_:=by ring

end
end R604
