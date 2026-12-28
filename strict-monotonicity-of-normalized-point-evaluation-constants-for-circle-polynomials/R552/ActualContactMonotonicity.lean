module
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology

theorem lower_contact_right_step {H G : ℝ→ℝ} {x y D : ℝ}
    (hxy : x<y) (hDer : HasDerivAt G D x) (hD : D<0)
    (he : H x=G x) (hle : ∀ t∈Icc x y,H t≤G t) :
    ∃ t∈Ioo x y,H t<H x := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp hDer).mono_left
    (nhdsWithin_mono x (show Ioi x⊆({x}:Set ℝ)ᶜ from fun t ht => by simpa using ne_of_gt ht))
  have hev : ∀ᶠ t in 𝓝[>] x,slope G x t<0 := ht (Iio_mem_nhds hD)
  have heq : ∀ᶠ t in 𝓝[>] x,t∈Ioo x y := by
    filter_upwards [eventually_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hxy)] with t ht hty
    exact ⟨ht,hty⟩
  haveI : NeBot (𝓝[>] x) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨t,hsl,hty⟩ := (hev.and heq).exists
  refine ⟨t,hty,(hle t ⟨hty.1.le,hty.2.le⟩).trans_lt ?_⟩
  rw [he]
  rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hty.1)] at hsl
  linarith

theorem lower_contact_left_step {H G : ℝ→ℝ} {x y D : ℝ}
    (hxy : x<y) (hDer : HasDerivAt G D y) (hD : 0<D)
    (he : H y=G y) (hle : ∀ t∈Icc x y,H t≤G t) :
    ∃ t∈Ioo x y,H t<H y := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp hDer).mono_left
    (nhdsWithin_mono y (show Iio y⊆({y}:Set ℝ)ᶜ from fun t ht => by simpa using ne_of_lt ht))
  have hev : ∀ᶠ t in 𝓝[<] y,0<slope G y t := ht (Ioi_mem_nhds hD)
  have heq : ∀ᶠ t in 𝓝[<] y,t∈Ioo x y := by
    filter_upwards [eventually_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds hxy)] with t ht htx
    exact ⟨htx,ht⟩
  haveI : NeBot (𝓝[<] y) := nhdsWithin_Iio_neBot le_rfl
  obtain ⟨t,hsl,hty⟩ := (hev.and heq).exists
  refine ⟨t,hty,(hle t ⟨hty.1.le,hty.2.le⟩).trans_lt ?_⟩
  rw [he]
  rw [slope_def_field,lt_div_iff_of_neg (sub_neg.mpr hty.2)] at hsl
  linarith

theorem strictAntiOn_of_right_contact {a b : ℝ} {H : ℝ→ℝ}
    (hH : ContinuousOn H (Ioo a b))
    (hcontact : ∀ x∈Ioo a b,∃ (G : ℝ→ℝ) (D : ℝ),D<0 ∧
      HasDerivAt G D x ∧ H x=G x ∧ ∀ t∈Ioo a b,H t≤G t) :
    StrictAntiOn H (Ioo a b) := by
  intro x hx y hy hxy
  have hs : Icc x y⊆Ioo a b := fun t ht => ⟨hx.1.trans_le ht.1,ht.2.trans_lt hy.2⟩
  obtain ⟨G,D,hD,hDer,he,hle⟩ := hcontact x hx
  obtain ⟨z,hz,hzx⟩ := lower_contact_right_step hxy hDer hD he (fun t ht => hle t (hs ht))
  by_contra! h
  obtain ⟨c,hc,hmc⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hxy.le) (hH.mono hs)
  have hcy : c<y := by
    by_contra! hcy
    have heq : c=y := le_antisymm hc.2 hcy
    have hh : H c≤H z := hmc (show z∈Icc x y from ⟨hz.1.le,hz.2.le⟩)
    rw [heq] at hh
    linarith
  obtain ⟨G',D',hD',hDer',he',hle'⟩ := hcontact c (hs hc)
  obtain ⟨t,ht,hlt⟩ := lower_contact_right_step hcy hDer' hD' he'
    (fun t ht => hle' t (hs ⟨hc.1.trans ht.1,ht.2⟩))
  exact (not_lt_of_ge (hmc ⟨hc.1.trans ht.1.le,ht.2.le⟩)) hlt

theorem strictMonoOn_of_left_contact {a b : ℝ} {H : ℝ→ℝ}
    (hH : ContinuousOn H (Ioo a b))
    (hcontact : ∀ x∈Ioo a b,∃ (G : ℝ→ℝ) (D : ℝ),0<D ∧
      HasDerivAt G D x ∧ H x=G x ∧ ∀ t∈Ioo a b,H t≤G t) :
    StrictMonoOn H (Ioo a b) := by
  intro x hx y hy hxy
  have hs : Icc x y⊆Ioo a b := fun t ht => ⟨hx.1.trans_le ht.1,ht.2.trans_lt hy.2⟩
  obtain ⟨G,D,hD,hDer,he,hle⟩ := hcontact y hy
  obtain ⟨z,hz,hzy⟩ := lower_contact_left_step hxy hDer hD he (fun t ht => hle t (hs ht))
  by_contra! h
  obtain ⟨c,hc,hmc⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hxy.le) (hH.mono hs)
  have hxc : x<c := by
    by_contra! hxc
    have heq : c=x := le_antisymm hxc hc.1
    have hh : H c≤H z := hmc (show z∈Icc x y from ⟨hz.1.le,hz.2.le⟩)
    rw [heq] at hh
    linarith
  obtain ⟨G',D',hD',hDer',he',hle'⟩ := hcontact c (hs hc)
  obtain ⟨t,ht,hlt⟩ := lower_contact_left_step hxc hDer' hD' he'
    (fun t ht => hle' t (hs ⟨ht.1,ht.2.trans hc.2⟩))
  exact (not_lt_of_ge (hmc ⟨ht.1.le,ht.2.le.trans hc.2⟩)) hlt

end R552
