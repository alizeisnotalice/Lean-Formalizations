module
public import R532.ActualWWUniformProjectedRows
public import R532.ActualRWNiceUniformAllC

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Actual local inverse image weighted slope count. The fixed local
tube chart does not depend on the point within the row. A true
uniform fiber count thus converts fine slope density to relative
coarse slope density with only the logarithmic retention loss. -/
theorem ww_actual_local_project_row_NC (n m:ℕ)(q:GridPoint){s A:ℝ}
    (hs:0 ≤ s)(hs1:s ≤ 1)(hA:0 ≤ A)
    (V S:Finset TubeLabel)(hS:S⊆V){M μ k:ℕ}(hM:V.card=M)(hμ:0 < μ)
    (hNC:slopeNC (delta (n+m)) s A V)
    (hk:(S.image (localTube n m q)).card=k)
    (hFiber:∀z∈S.image (localTube n m q),(S.filter (fun t=>localTube n m q t=z)).card=μ)
    (hRetention:M ≤ 2*(Nat.log 2 M+1)*μ*k):
    slopeNC (delta m) s (4*A*(Nat.log 2 M+1)) (S.image (localTube n m q)):=by
  let d:=delta m
  let f:=localTube n m q
  let U:=S.image f
  have hμ0:0 < (μ:ℝ):=by exact_mod_cast hμ
  intro a r hr
  let W:=U.filter (fun t=>|gridX d t-a| ≤ r)
  let X:=S.filter (fun T=>f T∈W)
  have hImage:X.image f=W:=by
    ext z
    constructor
    · intro hz;obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hz;exact (Finset.mem_filter.mp hT).2
    · intro hz
      obtain ⟨T,hT,hEq⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hz).1
      exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hT,by rw [hEq];exact hz⟩,hEq⟩
  have hXF:∀z∈W,X.filter (fun t=>f t=z)=S.filter (fun t=>f t=z):=by
    intro z hz
    ext t
    simp only [X,Finset.mem_filter]
    constructor
    · exact fun h=>⟨h.1.1,h.2⟩
    · intro h;exact ⟨⟨h.1,h.2.symm ▸ hz⟩,h.2⟩
  have hX:X.card=W.card*μ:=by
    rw [Finset.card_eq_sum_card_image f X,hImage]
    exact Finset.sum_const_nat (fun z hz=>by simpa only [hXF z hz] using hFiber z (Finset.mem_filter.mp hz).1)
  let Y:=V.filter (fun t=>|gridX (delta (n+m)) t-a| ≤ 2*r)
  have hXY:X⊆Y:=by
    intro T hT
    obtain ⟨hTS,hTW⟩:=Finset.mem_filter.mp hT
    have hR:= (Finset.mem_filter.mp hTW).2
    have hD:=localTube_slope_round n m q T
    have hAbs:|gridX (delta (n+m)) T-gridX d (f T)| ≤ d:=by
      rw [abs_of_nonneg hD.1];exact hD.2.le
    exact Finset.mem_filter.mpr ⟨hS hTS,(abs_sub_le _ (gridX d (f T)) a).trans (by linarith)⟩
  have hr0:0 < r:=(delta_pos m).trans_le hr
  have h2:(2:ℝ)^s ≤ 2:=by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hs1
  have hCount:(W.card:ℝ)*μ ≤ (Y.card:ℝ):=by rw [←Nat.cast_mul,←hX];exact_mod_cast Finset.card_le_card hXY
  have hr2:delta (n+m) ≤ 2*r:= (delta_add_le_right n m).trans (by linarith)
  have H:=hNC a (2*r) hr2
  change (Y.card:ℝ) ≤ A*(2*r)^s*V.card at H
  rw [Real.mul_rpow (by norm_num) hr0.le,hM] at H
  have hRet:(M:ℝ) ≤ 2*((Nat.log 2 M:ℝ)+1)*(μ:ℝ)*(k:ℝ):=by exact_mod_cast hRetention
  change (W.card:ℝ) ≤ 4*A*((Nat.log 2 M:ℝ)+1)*r^s*U.card
  apply (mul_le_mul_iff_of_pos_right hμ0).1
  rw [hk]
  calc
    _ ≤ A*(2^s*r^s)*M:=hCount.trans H
    _ ≤ A*(2*r^s)*(2*((Nat.log 2 M:ℝ)+1)*μ*k):=by gcongr
    _=_:=by ring

end
end R532.OS29
