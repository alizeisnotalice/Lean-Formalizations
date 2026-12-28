module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace R545.Actual
open Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Choose a genuinely finite block of M chirps at spacing N=M^s.
The error tends to zero while the number of peaks beats any prescribed
smaller radius power, with no integer approximation in the spacing. -/
theorem actual_fejer_scale_choice {β β' γ δ K:ℝ}
    (hβ:0<β)(hβ1:β<1)(hβ':0<β')(hβlt:β'<β)
    (hγ:0<γ)(hδ:0<δ)(hGap:β*(1+δ)<γ)(hK:0≤K)
    {Nmin E T:ℝ}(hNmin:1≤Nmin)(hE:0<E)(hT:0<T):
    ∃M:ℕ,4≤M ∧ ∃N:ℝ,Nmin≤N ∧ K*N^(-γ)*((2:ℝ)*M)^(1+δ-γ)≤E ∧
      T*(2*N*(M:ℝ))^β'≤M:=by
  let s:ℝ:=(1-β)/β
  have hs:0<s:=div_pos (sub_pos.mpr hβ1) hβ
  let e:ℝ:=1+δ-γ-s*γ
  have he:e<0:=by
    dsimp[e,s]
    apply (mul_lt_mul_iff_left₀ hβ).mp
    field_simp[hβ.ne'] <;> nlinarith
  let u:ℝ:=1-(s+1)*β'
  have hu:0<u:=by
    dsimp[u,s]
    apply (mul_lt_mul_iff_left₀ hβ).mp
    field_simp[hβ.ne'] <;> nlinarith
  have hNs:Tendsto (fun M:ℕ=>(M:ℝ)^s) atTop atTop:=
    (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  have hEzero:Tendsto (fun M:ℕ=>K*2^(1+δ-γ)*(M:ℝ)^e) atTop (𝓝 0):=by
    have hh: Tendsto (fun M:ℕ=>(M:ℝ)^e) atTop (𝓝 0):=
      by simpa only[neg_neg,Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr he)).comp tendsto_natCast_atTop_atTop
    simpa only[mul_zero] using tendsto_const_nhds.mul hh
  have hUg:Tendsto (fun M:ℕ=>(M:ℝ)^u) atTop atTop:=
    (tendsto_rpow_atTop hu).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM,hN,hErr,hRatio⟩:∃M:ℕ,4≤M ∧ Nmin≤(M:ℝ)^s ∧
      K*2^(1+δ-γ)*(M:ℝ)^e≤E ∧ T*2^β'≤(M:ℝ)^u:=by
    have H:∀ᶠM:ℕ in atTop,4≤M ∧ Nmin≤(M:ℝ)^s ∧
        K*2^(1+δ-γ)*(M:ℝ)^e≤E ∧ T*2^β'≤(M:ℝ)^u:=by
      filter_upwards[eventually_ge_atTop 4,(tendsto_atTop.mp hNs) Nmin,
        (hEzero.eventually (ge_mem_nhds hE)),(tendsto_atTop.mp hUg) (T*2^β')] with M h1 h2 h3 h4
      exact ⟨h1,h2,h3,h4⟩
    exact H.exists
  let N:ℝ:=(M:ℝ)^s
  have hMp:0<(M:ℝ):=by exact_mod_cast (show 0<M by omega)
  have hNp:0<N:=Real.rpow_pos_of_pos hMp _
  refine ⟨M,hM,N,hN,?_,?_⟩
  · dsimp[N]
    rw[←Real.rpow_mul hMp.le,Real.mul_rpow (by norm_num) hMp.le]
    have hE':=(show (M:ℝ)^(s*(-γ))*(M:ℝ)^(1+δ-γ)=(M:ℝ)^e from by
      rw[←Real.rpow_add hMp];congr 1;dsimp[e];ring)
    calc
      _ = K*2^(1+δ-γ)*((M:ℝ)^(s*(-γ))*(M:ℝ)^(1+δ-γ)):=by ring
      _ ≤ _:=by rw[hE'];exact hErr
  · have hRatio':T*2^β'*(M:ℝ)^((s+1)*β')≤(M:ℝ)^u*(M:ℝ)^((s+1)*β'):=
      mul_le_mul_of_nonneg_right hRatio (by positivity)
    rw[←Real.rpow_add hMp,show u+(s+1)*β'=1 by dsimp[u];ring,Real.rpow_one] at hRatio'
    calc
      T*(2*N*(M:ℝ))^β'=T*2^β'*(M:ℝ)^((s+1)*β'):=by
        dsimp[N]
        have hProd:(M:ℝ)^s*(M:ℝ)=(M:ℝ)^(s+1):=by
          rw[Real.rpow_add hMp,Real.rpow_one]
        rw[show 2*(M:ℝ)^s*M=2*((M:ℝ)^s*M) by ring,hProd,
          Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul hMp.le,mul_assoc]
      _≤_:=hRatio'

end
end R545.Actual
