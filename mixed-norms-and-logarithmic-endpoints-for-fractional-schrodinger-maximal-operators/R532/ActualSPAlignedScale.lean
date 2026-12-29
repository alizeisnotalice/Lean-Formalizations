module
public import R532.ActualSPScaleNC
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spSlopeNC (δ ε κ:ℝ)(C:Finset ℝ):Prop:=
  ∀r≥δ,∀x∈C,((C.filter (fun y=>|x-y|  ≤  r)).card:ℝ) ≤ δ^(-ε)*r^κ*C.card

theorem spPowDelta_scale {T N:ℕ}(hT:2  ≤  T):
    spPowDelta (T*N) ≤ spPowDelta N/(2:ℝ)^(T*N/2):=by
  unfold spPowDelta
  apply (le_div_iff₀ (by positivity)).2
  have hTN:N+T*N/2 ≤ T*N:=by
    have H:=Nat.mul_le_mul_right N hT
    omega
  have H0: (2:ℝ)^N*(2:ℝ)^(T*N/2)  ≤  (2:ℝ)^(T*N):=by
    rw [←pow_add]
    exact pow_le_pow_right₀ (by norm_num) hTN
  rw [inv_mul_eq_div,←one_div]
  have hP : (0:ℝ)  <  (2:ℝ)^(T*N):=by positivity
  have hQ : (0:ℝ)  <  (2:ℝ)^N:=by positivity
  apply (div_le_div_iff₀ hP hQ).2
  simpa only [one_mul,mul_comm] using H0

theorem spCeil_exp {x:ℝ}(hx:0 ≤ x):
    (2:ℝ)^x  ≤  (2:ℝ)^⌈x⌉₊ ∧ (⌈x⌉₊:ℝ) ≤ x+1:=by
  refine ⟨?_,(Nat.ceil_lt_add_one hx).le⟩
  rw [←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil x)

theorem spAlignedScale_fixed {σ κ:ℝ}(hσ0:0 ≤ σ)(hκ:0 < κ)(P:SPParameters σ κ)
    {ε:ℝ}(hε:0 < ε)(hεT:ε*P.T ≤ κ/4)(hεQ:ε*(2*(P.Q:ℝ)) ≤ κ/2)
    (hεD:ε*P.T*(2:ℝ)^P.T ≤ 1/2)(hεN:ε*P.T ≤ 1/8)
    {N:ℕ}(hN:5 ≤ N)(hNQ:2*P.Q ≤ N)(hND:2*2^P.T ≤ N)(hN8:8 ≤ N)
    {A:Finset ℕ}{C:Finset ℝ}(hA:A.Nonempty)(hC:C.Nonempty)
    (hABox:A⊆Finset.range ((2^P.T)^N))(hCBox:∀c∈C,c∈Icc (0:ℝ) 1)
    (hSize:(A.card:ℝ) ≤ (2:ℝ)^(σ*(P.T:ℝ)*N))
    (hDub:((A+A).card:ℝ) ≤ (2:ℝ)^(ε*(P.T:ℝ)*N)*A.card)
    (hNCA:spDiscreteNC (spPowDelta (P.T*N)) ε κ A)
    (hNCC:spSlopeNC (spPowDelta (P.T*N)) ε κ C):
    ∃c∈C,(2:ℝ)^(ε*(P.T:ℝ)*N)*(A.card:ℝ)  < 
      spN (spPowDelta (P.T*N)) (spPhysicalGrid (spPowDelta (P.T*N)) A +
        spDil c (spPhysicalGrid (spPowDelta (P.T*N)) A)):=by
  let H:=⌈σ*(P.T:ℝ)*N⌉₊
  let D:=⌈ε*(P.T:ℝ)*N⌉₊
  let Q:=P.Q
  let E:=N/(2*Q)+1
  let δ:=spPowDelta (P.T*N)
  let b:=spPowDelta N
  have hNpos:0 < N:=by omega
  obtain ⟨hHpow,hHceil⟩:=spCeil_exp (show 0 ≤ σ*(P.T:ℝ)*N by positivity)
  obtain ⟨hDpow,hDceil⟩:=spCeil_exp (show 0 ≤ ε*(P.T:ℝ)*N by positivity)
  change (2:ℝ)^(σ*(P.T:ℝ)*N) ≤ (2:ℝ)^H at hHpow
  change (H:ℝ) ≤ σ*(P.T:ℝ)*N+1 at hHceil
  change (2:ℝ)^(ε*(P.T:ℝ)*N) ≤ (2:ℝ)^D at hDpow
  change (D:ℝ) ≤ ε*(P.T:ℝ)*N+1 at hDceil
  have hSize' : A.card ≤ 2^H:=by exact_mod_cast hSize.trans hHpow
  have hDub' : (A+A).card ≤ 2^D*A.card:=by
    exact_mod_cast hDub.trans (mul_le_mul_of_nonneg_right hDpow (by positivity:(0:ℝ) ≤ A.card))
  have hQ : 0 < Q:=by have :=P.hP;have :=P.hQ;dsimp[Q];omega
  have he1: Q*E ≤ N:=by
    have h:=Nat.div_mul_le_self N (2*Q)
    dsimp[E]
    nlinarith only [h,hNQ]
  have he2:N ≤ 2*Q*E:=by
    have h:=Nat.mod_add_div N (2*Q)
    have h':=Nat.mod_lt N (show 0 < 2*Q by positivity)
    dsimp[E]
    nlinarith only [h,h']
  have hNCA':spAncestorNC P.T N P.C E A:=
    spAncestorNC_from_physical hκ hε.le P.hNC hQ hεQ he2 hNCA
  have hDsmall:4*D ≤ N:=by
    have H0:=mul_le_mul_of_nonneg_right hεN (show 0 ≤ (N:ℝ) by positivity)
    have hN':(8:ℝ) ≤ N:=by exact_mod_cast hN8
    exact_mod_cast (show (4:ℝ)*D ≤ N by nlinarith only [hDceil,H0,hN'])
  have hDmass:(D:ℝ)*(2:ℝ)^P.T ≤ N:=by
    have H0:=mul_le_mul_of_nonneg_right hDceil (show 0 ≤ (2:ℝ)^P.T by positivity)
    have H1:=mul_le_mul_of_nonneg_right hεD (show 0 ≤ (N:ℝ) by positivity)
    have hN':(2:ℝ)*2^P.T ≤ N:=by exact_mod_cast hND
    nlinarith only [H0,H1,hN']
  have hDensity:P.P*(H+D*2^P.T+P.L*N) ≤ (P.P-1)*(P.T-P.K)*N:=by
    have hN':(1:ℝ) ≤ N:=by exact_mod_cast hNpos
    have Hp:0 ≤ (P.P:ℝ):=by positivity
    have HD : (H:ℝ)+(D:ℝ)*(2:ℝ)^P.T+(P.L:ℝ)*N ≤ (σ*(P.T:ℝ)+P.L+2)*N:=by nlinarith only [hDmass,hHceil,hN']
    have HD' := mul_le_mul_of_nonneg_left HD Hp
    have hh := mul_le_mul_of_nonneg_right P.hDensity.le (show (0:ℝ) ≤ N by positivity)
    exact_mod_cast (show (P.P:ℝ)*((H:ℝ)+D*(2:ℝ)^P.T+(P.L:ℝ)*N) ≤ (↑(P.P-1):ℝ)*(↑(P.T-P.K):ℝ)*N by nlinarith only [HD',hh])
  have hδ:0 < δ:=spPowDelta_pos _
  have hδb:δ ≤ b:=spPowDelta_mono (by have H:=Nat.mul_le_mul_right N P.hT;omega)
  have hb1:b < 1:=spPowDelta_lt_one hNpos
  have hLocal:∀r∈Icc δ b,∀x∈C,((C.filter (fun y=>|x-y| ≤ r)).card:ℝ) ≤ r^(κ/2)*C.card:=by
    intro r hr x hx
    apply (hNCC r hr.1 x hx).trans
    exact mul_le_mul_of_nonneg_right (spSlopeNC_scale hκ (by linarith only [hεT,hκ]) (hδ.trans_le hr.1) hr.2) (by positivity)
  obtain ⟨c,hc,hGain⟩:=spRankOne_actual (by have:=P.hT;omega) hN P.hK P.hP P.hB P.hJ P.hL P.hBigK P.hBigT P.hBigB P.hQ P.hC
    he1 hA hABox hDub' hSize' P.hLoss hDensity hNCA' hC hCBox hδ hδb hb1 (show 0 < κ/2 by positivity)
    (by convert P.hSlope using 1 <;> ring) (spPowDelta_scale P.hT) (by rfl) hDsmall hLocal
  exact ⟨c,hc,(mul_le_mul_of_nonneg_right hDpow (show 0 ≤ (A.card:ℝ) by positivity)).trans_lt hGain⟩

theorem spAlignedScale_actual {σ κ:ℝ}(hσ0:0 ≤ σ)(hσ:σ < 1)(hκ:0 < κ):
    ∃ T:ℕ,0 < T∧∃ε:ℝ,0 < ε∧∃N₀:ℕ,∀ N≥N₀,
      ∀ A:Finset ℕ,∀ C:Finset ℝ,A.Nonempty→C.Nonempty→
      A⊆Finset.range ((2^T)^N)→(∀c∈C,c∈Icc (0:ℝ) 1)→
      (A.card:ℝ) ≤ (2:ℝ)^(σ*(T:ℝ)*N)→
      ((A+A).card:ℝ) ≤ (2:ℝ)^(ε*(T:ℝ)*N)*A.card→
      spDiscreteNC (spPowDelta (T*N)) ε κ A→
      spSlopeNC (spPowDelta (T*N)) ε κ C→
      ∃c∈C,(2:ℝ)^(ε*(T:ℝ)*N)*(A.card:ℝ)  < 
      spN (spPowDelta (T*N)) (spPhysicalGrid (spPowDelta (T*N)) A +
        spDil c (spPhysicalGrid (spPowDelta (T*N)) A)):=by
  obtain ⟨P⟩:=spParameters_actual hσ hκ
  have hT : (0:ℝ) < P.T:=by exact_mod_cast (show 0 < P.T by have:=P.hT;omega)
  have hQ : (0:ℝ) < P.Q:=by exact_mod_cast (show 0 < P.Q by have:=P.hQ;have:=P.hP;omega)
  let ε:=min (κ/(4*(P.T:ℝ))) (min (κ/(4*(P.Q:ℝ))) (min (1/(2*(P.T:ℝ)*(2:ℝ)^P.T)) (1/(8*(P.T:ℝ)))))
  have hε:0 < ε:=by dsimp[ε];positivity
  have hεT:ε*P.T ≤ κ/4:=by
    have H:ε ≤ κ/(4*(P.T:ℝ)):=min_le_left _ _
    have H':= (le_div_iff₀ (by positivity:0 < 4*(P.T:ℝ))).1 H
    linarith
  have hεQ:ε*(2*(P.Q:ℝ)) ≤ κ/2:=by
    have H:ε ≤ κ/(4*(P.Q:ℝ)):=(min_le_right _ _).trans (min_le_left _ _)
    have H':= (le_div_iff₀ (by positivity:0 < 4*(P.Q:ℝ))).1 H
    linarith
  have hεD:ε*P.T*(2:ℝ)^P.T ≤ 1/2:=by
    have H:ε ≤ 1/(2*(P.T:ℝ)*(2:ℝ)^P.T):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have H':= (le_div_iff₀ (by positivity:0 < 2*(P.T:ℝ)*(2:ℝ)^P.T)).1 H
    linarith
  have hεN:ε*P.T ≤ 1/8:=by
    have H:ε ≤ 1/(8*(P.T:ℝ)):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have H':= (le_div_iff₀ (by positivity:0 < 8*(P.T:ℝ))).1 H
    linarith
  refine ⟨P.T,(by have:=P.hT;omega),ε,hε,8+2*P.Q+2*2^P.T,?_⟩
  intro N hN A C hA hC hABox hCBox hSize hDub hNCA hNCC
  exact spAlignedScale_fixed hσ0 hκ P hε hεT hεQ hεD hεN (by omega) (by omega) (by omega)
    (by omega) hA hC hABox hCBox hSize hDub hNCA hNCC

end
end R532
