module

public import Gap.Selection.IntrinsicSpectralProjection
public import Gap.Moving.IntrinsicMarkov
public import Gap.Endpoint.SelectedResponseBudgets

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem intrinsic_graph_L_mean_zero (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hPair : SmoothPair ρ A) [IsFiniteMeasure (weighted ρ)] (u : RoundDomain n) :
    lpMean (weighted ρ) (weightedH2L p A hPair.2.1.continuous u) = 0 := by
  let τ := weighted ρ
  let V := weightedH2Value p
  let L := weightedH2L p A hPair.2.1.continuous
  let o := smoothRoundH2 (round n) (round_support n) (fun _ => (1:ℝ)) contDiff_const
  have hV : V o = lpOne τ := by
    apply Lp.ext
    exact (weightedH2Value_smooth_ae p (f := fun _ => (1:ℝ)) contDiff_const).trans (lpOne_ae τ).symm
  have hL : L o = 0 := weightedH2L_constant p hPair 1
  change ⟪lpOne τ,L u⟫_ℝ = 0
  rw [← hV]
  calc
    _ = ⟪L u,V o⟫_ℝ := real_inner_comm _ _
    _ = ⟪L o,V u⟫_ℝ := weighted_graph_L_symm hn hPair p u o
    _ = _ := by rw [hL,inner_zero_left]

theorem intrinsic_eigenvalue_or_orthogonal (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hPair : SmoothPair ρ A) [IsFiniteMeasure (weighted ρ)] (u : RoundDomain n)
    (hMean : lpMean (weighted ρ) (weightedH2Value p u) = 0)
    (i : (intrinsicCompact hn p hPair).SpectralIndex) :
    1/2 ≤ i.1⁻¹-1 ∨ (intrinsicCompact hn p hPair).spectralBasis.repr (weightedH2Value p u) i = 0 := by
  let τ := weighted ρ
  let V := weightedH2Value p
  let L := weightedH2L p A hPair.2.1.continuous
  let b := (intrinsicCompact hn p hPair).spectralBasis
  let l := i.1⁻¹-1
  obtain ⟨v,hv,hLv⟩ := intrinsicGraphEigenvector hn p hPair i
  have hM := intrinsic_graph_L_mean_zero hn p hPair v
  change L v = l • b i at hLv
  change V v = b i at hv
  change lpMean τ (L v) = 0 at hM
  have hB : ‖b i‖ = 1 := b.orthonormal.1 i
  by_cases hl : l = 0
  · right
    have hLz : L v = 0 := by rw [hLv,hl,zero_smul]
    have hC := weighted_graph_half hn hPair p v
    change _ ≤ ⟪L v,V v⟫_ℝ at hC
    rw [hLz,inner_zero_left] at hC
    have hCent : weightedCenteredValue p v = 0 := by
      apply norm_eq_zero.mp
      nlinarith only [hC,sq_nonneg ‖weightedCenteredValue p v‖]
    rw [weightedCenteredValue_apply] at hCent
    change V v - (lpMean τ (V v)) • lpOne τ = 0 at hCent
    have he : b i = (lpMean τ (V v)) • lpOne τ := by rw [← hv]; exact sub_eq_zero.mp hCent
    change b.repr (V u) i = 0
    rw [b.repr_apply_apply,he,real_inner_smul_left]
    change lpMean τ (V v) * lpMean τ (V u) = 0
    rw [hMean,mul_zero]
  · left
    rw [hLv,map_smul,smul_eq_mul] at hM
    have hMean' : lpMean τ (V v) = 0 := hv ▸ ((mul_eq_zero.mp hM).resolve_left hl)
    have h := weighted_graph_half_centered hn hPair p v hMean'
    change ‖V v‖^2/2 ≤ ⟪L v,V v⟫_ℝ at h
    rw [hLv,hv,real_inner_smul_left,real_inner_self_eq_norm_sq,hB,one_pow,mul_one] at h
    exact h

/-- The actual spectral projection is close in weighted L² at the
half-endpoint, with the dimension-free coefficient ten coming from the
fixed one-tenth spectral separation. -/
theorem intrinsic_projection_defect_le (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hPair : SmoothPair ρ A) [IsFiniteMeasure (weighted ρ)] (u : RoundDomain n)
    (hMean : lpMean (weighted ρ) (weightedH2Value p u) = 0) :
    let T := intrinsicCompact hn p hPair
    let x := weightedH2Value p u
    ‖x-lowIntrinsicProjection T x‖^2 ≤
      10*(⟪weightedH2L p A hPair.2.1.continuous u,x⟫_ℝ-‖x‖^2/2) := by
  classical
  let T := intrinsicCompact hn p hPair
  let b := T.spectralBasis
  let x := weightedH2Value p u
  let y := weightedH2L p A hPair.2.1.continuous u
  let o := x-lowIntrinsicProjection T x
  let a (i : T.SpectralIndex) := b.repr x i
  let d (i : T.SpectralIndex) := (i.1⁻¹-1-1/2)* (a i)^2
  have hq (i : T.SpectralIndex) : b.repr y i = (i.1⁻¹-1)*a i :=
    intrinsicL_repr hn p hPair u i
  have hHas : HasSum d (⟪y,x⟫_ℝ-‖x‖^2/2) := by
    have h := (b.hasSum_inner_mul_inner y x).sub ((b.hasSum_inner_mul_inner x x).mul_left (1/2))
    have he : (fun i : T.SpectralIndex =>
        ⟪y,b i⟫_ℝ*⟪b i,x⟫_ℝ-(1/2)* (⟪x,b i⟫_ℝ*⟪b i,x⟫_ℝ)) = d := by
      funext i
      have he : ⟪y,b i⟫_ℝ = (i.1⁻¹-1)*a i :=
        (real_inner_comm _ _).trans ((b.repr_apply_apply y i).symm.trans (hq i))
      have he' : ⟪x,b i⟫_ℝ = a i := (real_inner_comm _ _).trans (b.repr_apply_apply x i).symm
      rw [he,he',show ⟪b i,x⟫_ℝ = a i from (b.repr_apply_apply x i).symm]
      unfold d
      ring
    rw [he,real_inner_self_eq_norm_sq] at h
    convert h using 1
    ring
  have hErr : HasSum (fun i : T.SpectralIndex => (b.repr o i)^2) (‖o‖^2) := by
    have h := b.hasSum_inner_mul_inner o o
    have he : (fun i : T.SpectralIndex => ⟪o,b i⟫_ℝ * ⟪b i,o⟫_ℝ) =
        fun i => (b.repr o i)^2 := by
      funext i
      have h : ⟪o,b i⟫_ℝ = ⟪b i,o⟫_ℝ := real_inner_comm _ _
      rw [h,b.repr_apply_apply,pow_two]
    rw [he,real_inner_self_eq_norm_sq] at h
    exact h
  have hD (i : T.SpectralIndex) : 0 ≤ d i := by
    rcases intrinsic_eigenvalue_or_orthogonal hn p hPair u hMean i with hi | hi
    · exact mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg _)
    · change a i = 0 at hi
      simp [d,hi]
  change ‖o‖^2 ≤ 10*(⟪y,x⟫_ℝ-‖x‖^2/2)
  rw [← hErr.tsum_eq,← (hHas.mul_left (10:ℝ)).tsum_eq]
  apply hErr.summable.tsum_le_tsum _ (hHas.mul_left (10:ℝ)).summable
  intro i
  have hRepr : b.repr o i = a i - (if i ∈ lowIntrinsicModes T then a i else 0) := by
    unfold o
    rw [map_sub,lp.coeFn_sub,Pi.sub_apply,lowIntrinsicProjection_repr]
  rw [hRepr]
  by_cases hi : i ∈ lowIntrinsicModes T
  · rw [if_pos hi,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (by norm_num) (hD i)
  · rw [if_neg hi,sub_zero]
    have h := lt_of_not_ge ((mem_lowIntrinsicModes i).not.mp hi)
    have hF : (1:ℝ) ≤ 10*(i.1⁻¹-1-1/2) := by linarith only [h]
    calc
      (a i)^2 = 1*(a i)^2 := by ring
      _ ≤ (10*(i.1⁻¹-1-1/2))*(a i)^2 := mul_le_mul_of_nonneg_right hF (sq_nonneg _)
      _ = 10*d i := by unfold d; ring

end YauGap.Selection
