module
public import R532.ActualWWSparsePairRatio

@[expose] public section
namespace R532
open Set Finset Filter MeasureTheory Metric
open scoped Classical Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 5500000

/-- True sparse-row physical shading inequality in a bounded dual line
chart. The row labels are occupied actual half-open cells; the original
disks are contained in the actual measured set. The pair condition
comes from two-ends at the coarse separation scale. -/
theorem ww_actual_sparse_shading_area {δ d V κ α ε K u:ℝ}
    (hδ:0 < δ)(hδ1:δ ≤ 1)(hd:0 < d)(hd2:d < 2)(hV:0 ≤ V)
    (hκ:0 < κ)(hα:κ ≤ α)(hε:2*α ≤ ε)(hK:0 < K)(hu:0 < u)(hSmall:u ≤ δ^(-2*α))
    (P:Finset (ℝ×ℝ))(hBox:(↑P:Set (ℝ×ℝ))⊆Set.Icc (0:ℝ) 1 ×ˢ Set.Icc 0 1)
    (hCount:∀q:ℝ×ℝ,∀r:ℝ,δ ≤ r → r ≤ 1 → ((P.filter (fun z=> z∈cfjlzEuclideanBall q r)).card:ℝ) ≤ K*(r/δ)^d)
    (L:ℝ×ℝ → Finset (ℤ×ℤ))(w:ℝ×ℝ → (ℤ×ℤ) → ℂ)
    (hU:∀z∈P,u ≤ (L z).card)
    (hVb:∀z∈P,∀a∈L z,|δ*a.1| ≤ V)
    (hCell:∀z∈P,∀a∈L z,wwPlaneCell δ a (w z a))
    (hLine:∀z∈P,∀a∈L z,(w z a).im=z.1-z.2*(w z a).re)
    (E:Set ℂ)(hE:(volume:Measure ℂ) E≠⊤)
    (hDisk:∀z∈P,∀a∈L z,ball (w z a) δ⊆E)
    (hPair:∀z∈P,∀a∈L z,(((L z).filter (fun b=> |δ*a.1-δ*b.1| ≤ δ^κ/2)).card:ℝ) ≤ ((L z).card:ℝ)/2):
    (Real.pi*35/(18*K*Real.sqrt (2450*(20+8*V)^d)))*δ^(2+ε+d/2)*u^(3/2:ℝ)*(P.card:ℝ) ≤ 
       (volume:Measure ℂ).real E:=by
  let v:=fun a:ℤ×ℤ=> δ*(a.1:ℝ)
  let b:=fun a:ℤ×ℤ=> δ*(a.2:ℝ)
  have hInc:∀z∈P,∀a∈L z,|z.1-z.2*v a-b a| ≤ 2*δ:=by
    intro z hz a ha
    have hZ:=hBox hz
    have hC:=hCell z hz a ha
    have hL:=hLine z hz a ha
    have hR:0 ≤ (w z a).re-v a:=by dsimp[v];linarith [hC.1]
    have hR':(w z a).re-v a ≤ δ:=by dsimp[v];linarith [hC.2.1]
    have hI:0 ≤ (w z a).im-b a:=by dsimp[b];linarith [hC.2.2.1]
    have hI':(w z a).im-b a ≤ δ:=by dsimp[b];linarith [hC.2.2.2]
    have he:z.1-z.2*v a-b a=((w z a).im-b a)+z.2*((w z a).re-v a):=by rw [hL];ring
    rw [he,abs_of_nonneg (add_nonneg hI (mul_nonneg hZ.2.1 hR))]
    have H:=mul_le_mul hZ.2.2 hR' hR (by norm_num : (0:ℝ) ≤ 1)
    linarith only [hI',H]
  have hRatio:=ww_actual_sparse_pair_ratio hδ hδ1 hd hd2 (by norm_num : (1:ℝ) ≤ 2) hV hκ hα hε hK hu hSmall
    P hBox hCount L v b hU hVb hInc hPair
  let U:=P.biUnion L
  let W:=fun a:(ℤ×ℤ)=> if ha:a∈U then w (Finset.mem_biUnion.mp ha).choose a else 0
  have hW:∀a∈U,wwPlaneCell δ a (W a):=by
    intro a ha
    dsimp[W]
    rw [dif_pos ha]
    exact hCell _ (Finset.mem_biUnion.mp ha).choose_spec.1 a (Finset.mem_biUnion.mp ha).choose_spec.2
  have hWD:∀a∈U,ball (W a) δ⊆E:=by
    intro a ha
    dsimp[W]
    rw [dif_pos ha]
    exact hDisk _ (Finset.mem_biUnion.mp ha).choose_spec.1 a (Finset.mem_biUnion.mp ha).choose_spec.2
  have hArea:=ww_actual_grid_area_lower hδ U W hW E hE hWD
  change _ ≤ 2*(U.card:ℝ) at hRatio
  have H:=mul_le_mul_of_nonneg_left hRatio (by positivity : 0 ≤ Real.pi*δ^2/18)
  have hRight:Real.pi*δ^2/18*(2*(U.card:ℝ))=Real.pi*δ^2*(U.card:ℝ)/9:=by ring
  rw [hRight] at H
  calc
    _=Real.pi*δ^2/18*((35/(K*Real.sqrt (2450*(20+8*V)^d)))*δ^(ε+d/2)*u^(3/2:ℝ)*(P.card:ℝ)):=by
      rw [show 2+ε+d/2=2+(ε+d/2) by ring,Real.rpow_add hδ,Real.rpow_two]
      ring
    _ ≤ _:=H.trans hArea

end
end R532
