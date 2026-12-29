module
public import R532.ActualWWGridInductionInterface
public import R532.OS29.BranchPad

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Exact coordinate-preserving pad: absolute point KT increases
only by the fixed factor 4, independent of the number of padded
levels, because the actual new fine denominator is also smaller. -/
theorem ww_actual_pad_KT {n a:ℕ}{t K:ℝ}(ht:0 ≤ t)(ht2:t ≤ 2)(hK:0 ≤ K)
    (P:Finset GridPoint)(hKT:wwPointKT (delta n) t K P):
    wwPointKT (delta (n+a)) t (4*K) (P.image (padLabel a)):=by
  intro p r hr
  let F:=(P.image (padLabel a)).filter (fun q=>gridDist (delta (n+a)) p q ≤ r)
  let q:=2*max (delta n) r
  by_cases hF:F.Nonempty
  · obtain ⟨z,hz⟩:=hF
    obtain ⟨hzP,hzDist⟩:=Finset.mem_filter.mp hz
    obtain ⟨z₀,hz₀,hzeq⟩:=Finset.mem_image.mp hzP
    have hsub:F⊆(P.filter (fun v=>gridDist (delta n) z₀ v ≤ q)).image (padLabel a):=by
      intro v hv
      obtain ⟨hvP,hvDist⟩:=Finset.mem_filter.mp hv
      obtain ⟨v₀,hv₀,rfl⟩:=Finset.mem_image.mp hvP
      refine Finset.mem_image.mpr ⟨v₀,Finset.mem_filter.mpr ⟨hv₀,?_⟩,rfl⟩
      rw[←padLabel_dist n a,hzeq]
      have HH:=gridDist_triangle (delta (n+a)) z p (padLabel a v₀)
      rw[gridDist_symm _ z p] at HH
      exact HH.trans (by dsimp[q];linarith [le_max_right (delta n) r])
    have hq:delta n ≤ q:=by dsimp[q];linarith [le_max_left (delta n) r,delta_pos n]
    have hQR:q/delta n ≤ 2*(r/delta (n+a)):=by
      have H:=pad_radius_bound (n:=n) (d:=a) (w:=a) le_rfl hr
      apply (div_le_iff₀ (delta_pos n)).mpr
      have he:r/delta (n+a)*delta n=(2:ℝ)^a*r:=by
        rw[delta_add]
        have HA:=delta_mul_pow a
        field_simp [(delta_pos n).ne',(delta_pos a).ne']
        rw[mul_assoc,HA,mul_one]
      rw[mul_assoc,he]
      exact mul_le_mul_of_nonneg_left H (by norm_num)
    have hPow:(q/delta n)^t ≤ 4*(r/delta (n+a))^t:=by
      have H:=Real.rpow_le_rpow (div_nonneg ((delta_pos _).le.trans hq) (delta_pos _).le) hQR ht
      rw[Real.mul_rpow (by norm_num) (div_nonneg ((delta_pos _).le.trans hr) (delta_pos _).le)] at H
      exact H.trans (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ) ≤ 2) ht2).trans_eq (by norm_num)) (Real.rpow_nonneg (div_nonneg ((delta_pos _).le.trans hr) (delta_pos _).le) _))
    calc
      _ ≤ ((P.filter (fun v=>gridDist (delta n) z₀ v ≤ q)).card:ℝ):=by exact_mod_cast (Finset.card_le_card hsub).trans_eq (padLabel_card a _)
      _ ≤ K*(q/delta n)^t:=hKT z₀ q hq
      _ ≤ _:= (mul_le_mul_of_nonneg_left hPow hK).trans_eq (by ring)
  · change (F.card:ℝ) ≤ _
    rw[Finset.not_nonempty_iff_eq_empty.mp hF,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hK) (Real.rpow_nonneg (div_nonneg ((delta_pos _).le.trans hr) (delta_pos _).le) _)

theorem ww_actual_pad_gamma {n a:ℕ}{β Γ:ℝ}(hβ:0 ≤ β)(hΓ:0 ≤ Γ)
    (V:Finset TubeLabel)(hV:wwRowKT (delta n) β Γ V):
    wwRowKT (delta (n+a)) β Γ (V.image (padLabel a)):=by
  intro x r hr
  let q:=max (delta n) r
  have hsub:(V.image (padLabel a)).filter (fun z=>|gridX (delta (n+a)) z-x| ≤ r)⊆
      (V.filter (fun z=>|gridX (delta n) z-x| ≤ q)).image (padLabel a):=by
    intro v hv
    obtain ⟨hV',hX⟩:=Finset.mem_filter.mp hv
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hV'
    rw[padLabel_x] at hX
    exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hT,hX.trans (le_max_right _ _)⟩,rfl⟩
  have hq:delta n ≤ q:=le_max_left _ _
  have hQR:q/delta n ≤ r/delta (n+a):=by
    have H:=pad_radius_bound (n:=n) (d:=a) (w:=a) le_rfl hr
    apply (div_le_iff₀ (delta_pos n)).mpr
    have he:r/delta (n+a)*delta n=(2:ℝ)^a*r:=by
      rw[delta_add]
      have HA:=delta_mul_pow a
      field_simp [(delta_pos n).ne',(delta_pos a).ne']
      rw[mul_assoc,HA,mul_one]
    rw[he]
    exact H
  calc
    _ ≤ ((V.filter (fun z=>|gridX (delta n) z-x| ≤ q)).card:ℝ):=by exact_mod_cast (Finset.card_le_card hsub).trans_eq (padLabel_card a _)
    _ ≤ Γ*(q/delta n)^β:=hV x q hq
    _ ≤ _:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg ((delta_pos _).le.trans hq) (delta_pos _).le) hQR hβ) hΓ

theorem ww_actual_pad_relative {n a:ℕ}{ρ β B:ℝ}(V:Finset TubeLabel)(hV:wwRowCoarse ρ (delta n) β B V):
    wwRowCoarse ρ (delta (n+a)) β B (V.image (padLabel a)):=by
  intro x r hr
  have hsub:(V.image (padLabel a)).filter (fun z=>|gridX (delta (n+a)) z-x| ≤ r)⊆
      (V.filter (fun z=>|gridX (delta n) z-x| ≤ r)).image (padLabel a):=by
    intro v hv
    obtain ⟨hV',hX⟩:=Finset.mem_filter.mp hv
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hV'
    rw[padLabel_x] at hX
    exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hT,hX⟩,rfl⟩
  rw[padLabel_card]
  exact (by exact_mod_cast (Finset.card_le_card hsub).trans_eq (padLabel_card a _) : _ ≤ _).trans (hV x r hr)

theorem ww_actual_pad_config {n a M:ℕ}{C K Γ t β ρ β₀ B:ℝ}(hC:1 ≤ C)(hK:0 ≤ K)(hΓ:0 ≤ Γ)
    (ht:0 ≤ t)(ht2:t ≤ 2)(hβ:0 ≤ β)
    (D:NiceConfig n 0 1 C M)
    (hKT:wwPointKT (delta n) t K D.P)
    (hRow:∀p∈D.P,wwRowKT (delta n) β Γ (D.rows p))
    (hCoarse:∀p∈D.P,wwRowCoarse ρ (delta n) β₀ B (D.rows p)):
    ∃E:NiceConfig (n+a) 0 1 (C*(2:ℝ)^a) M,
      E.P.card=D.P.card∧E.U.card=D.U.card ∧
      wwPointKT (delta (n+a)) t (4*K) E.P ∧
      (∀p∈E.P,wwRowKT (delta (n+a)) β Γ (E.rows p))∧
      ∀p∈E.P,wwRowCoarse ρ (delta (n+a)) β₀ B (E.rows p):=by
  let E₀:=D.padDepth (d:=a) (w:=a) le_rfl (by norm_num) (by norm_num) (by norm_num) (zero_le_one.trans hC)
  let E:NiceConfig (n+a) 0 1 (C*(2:ℝ)^a) M:=
    {P:=E₀.P,U:=E₀.U,rows:=E₀.rows,P_pos:=E₀.P_pos,P_box:=E₀.P_box,row_card:=E₀.row_card,row_sub:=E₀.row_sub,row_inc:=E₀.row_inc,
     row_nc:=by intro p hp x r hr;simp only [Real.rpow_zero,mul_one,one_mul];exact_mod_cast Finset.card_filter_le _ _}
  refine ⟨E,padLabel_card _ _,padLabel_card _ _,ww_actual_pad_KT ht ht2 hK D.P hKT,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    have he:coarseLabel a (padLabel a q)=q:=by unfold coarseLabel padLabel;simp[Int.mul_ediv_cancel _ (gridBase_pos a).ne']
    change wwRowKT (delta (n+a)) β Γ ((D.rows (coarseLabel a (padLabel a q))).image (padLabel a))
    rw[he];exact ww_actual_pad_gamma hβ hΓ (D.rows q) (hRow q hq)
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    have he:coarseLabel a (padLabel a q)=q:=by unfold coarseLabel padLabel;simp[Int.mul_ediv_cancel _ (gridBase_pos a).ne']
    change wwRowCoarse ρ (delta (n+a)) β₀ B ((D.rows (coarseLabel a (padLabel a q))).image (padLabel a))
    rw[he];exact ww_actual_pad_relative (D.rows q) (hCoarse q hq)

end
end R532.OS29
