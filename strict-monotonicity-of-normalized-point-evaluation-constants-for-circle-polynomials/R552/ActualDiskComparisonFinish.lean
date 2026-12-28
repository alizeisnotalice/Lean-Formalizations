module
public import R552.ActualCircleExtremal
public import R552.ActualContactMonotonicity
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology

def radialComparisonFunction (n : ℕ) (p r : ℝ) : ℝ :=
  (1-(1-r^2)*pointEvaluation n p (r:ℂ))*r^(-(n:ℝ)*p-2)

theorem radialComparisonFunction_continuousOn (n : ℕ) {p : ℝ} (hp : 0<p) :
    ContinuousOn (radialComparisonFunction n p) (Ioi 0) := by
  have he : Continuous (fun r : ℝ => pointEvaluation n p (r:ℂ)) :=
    (pointEvaluation_continuous n).comp ((continuous_const : Continuous (fun _ : ℝ => (⟨p,hp⟩ : PositiveExponent))).prodMk Complex.continuous_ofReal)
  unfold radialComparisonFunction
  exact (continuous_const.sub ((continuous_const.sub (continuous_id.pow 2)).mul he)).continuousOn.mul
    (continuousOn_id.rpow_const (fun r hr => Or.inl (ne_of_gt hr)))

theorem radialComparisonFunction_limit_one (n : ℕ) {p : ℝ} (hp : 0<p) :
    Tendsto (radialComparisonFunction n p) (𝓝[<] (1:ℝ)) (𝓝 1) := by
  have hcont : ContinuousAt (radialComparisonFunction n p) 1 :=
    (radialComparisonFunction_continuousOn n hp).continuousAt (Ioi_mem_nhds zero_lt_one)
  have he : radialComparisonFunction n p 1=1 := by simp [radialComparisonFunction]
  have hh:=hcont.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[<] (1:ℝ)≤𝓝 1)
  simpa only [he] using hh

theorem radialComparisonFunction_strict_upper_receiver {n : ℕ} {p : ℝ} (hp : 0<p)
    (ha : StrictAntiOn (radialComparisonFunction n p) (Ioo 0 1)) {r : ℝ} (hr0 : 0<r) (hr1 : r<1) :
    (1-r^2)*pointEvaluation n p (r:ℂ)<1-r^((n:ℝ)*p+2) := by
  let s := (r+1)/2
  have hs : s∈Ioo (0:ℝ) 1 := ⟨by dsimp [s]; linarith,by dsimp [s]; linarith⟩
  have hrs : r<s := by dsimp [s]; linarith
  have he : ∀ᶠ t in 𝓝[<] (1:ℝ),t∈Ioo s 1 := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs.2),eventually_mem_nhdsWithin] with t hst ht1
    exact ⟨hst,ht1⟩
  have hlim : 1≤radialComparisonFunction n p s := by
    apply le_of_tendsto (radialComparisonFunction_limit_one n hp)
    filter_upwards [he] with t ht
    exact (ha hs ⟨hs.1.trans ht.1,ht.2⟩ ht.1).le
  have h1 := hlim.trans_lt (ha ⟨hr0,hr1⟩ hs hrs)
  unfold radialComparisonFunction at h1
  rw [show -(n:ℝ)*p-2=-((n:ℝ)*p+2) by ring,Real.rpow_neg hr0.le] at h1
  rw [←div_eq_mul_inv,lt_div_iff₀ (Real.rpow_pos_of_pos hr0 _),one_mul] at h1
  linarith

theorem radialComparisonFunction_strict_lower_receiver {n : ℕ} {p : ℝ} (hp : 0<p)
    (ha : StrictMonoOn (radialComparisonFunction n p) (Ioo 0 1)) {r : ℝ} (hr0 : 0<r) (hr1 : r<1) :
    1-r^((n:ℝ)*p+2)<(1-r^2)*pointEvaluation n p (r:ℂ) := by
  let s := (r+1)/2
  have hs : s∈Ioo (0:ℝ) 1 := ⟨by dsimp [s]; linarith,by dsimp [s]; linarith⟩
  have hrs : r<s := by dsimp [s]; linarith
  have he : ∀ᶠ t in 𝓝[<] (1:ℝ),t∈Ioo s 1 := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs.2),eventually_mem_nhdsWithin] with t hst ht1
    exact ⟨hst,ht1⟩
  have hlim : radialComparisonFunction n p s≤1 := by
    apply ge_of_tendsto (radialComparisonFunction_limit_one n hp)
    filter_upwards [he] with t ht
    exact (ha hs ⟨hs.1.trans ht.1,ht.2⟩ ht.1).le
  have h1 := (ha ⟨hr0,hr1⟩ hs hrs).trans_le hlim
  unfold radialComparisonFunction at h1
  rw [show -(n:ℝ)*p-2=-((n:ℝ)*p+2) by ring,Real.rpow_neg hr0.le] at h1
  rw [←div_eq_mul_inv,div_lt_iff₀ (Real.rpow_pos_of_pos hr0 _),one_mul] at h1
  linarith

end R552
