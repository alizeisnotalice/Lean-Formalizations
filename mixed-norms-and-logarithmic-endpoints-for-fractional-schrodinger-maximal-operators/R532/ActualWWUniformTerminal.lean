module
public import R532.ActualWWGridShadeScale
public import R532.ActualWWTerminalPositive

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem ww_actual_uniform_terminal_count {m N M:ℕ}{s A C u:ℝ}{D:NiceConfig (m*N) s A C M}
    (hm:0 < m)(hN:0 < N)(H:WWUniformGridShade D)(hS:wwDyadicTailSlope N (wwActualOneProfile H.g) 0 ≤ u):
    (wwLeafProduct H.g N:ℝ) ≤ (delta (m*N))^(-u):=by
  have HH:=ww_actual_tail_leaf_exponent hm H.g (b:=0) hN
  rw[Nat.sub_zero,Nat.cast_zero,sub_zero] at HH
  rw[HH,delta_rpow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg (α:=ℝ) m)) (Nat.cast_nonneg (α:=ℝ) N)]

/-- Local terminal profile gives genuine global relative slope NC
with the explicit coarse-radius factor, on the same selected rows. -/
theorem ww_actual_uniform_terminal_row {m N M:ℕ}{s A C u Hc K:ℝ}{D:NiceConfig (m*N) s A C M}
    (H:WWUniformGridShade D){b:ℕ}(hb:b  ≤  N)(hu:0  ≤  u)(hH:1  ≤  Hc)(hK:0  ≤  K)
    {p:GridPoint}(hp:p∈H.P)
    (hLoc:∀q∈wwNodeSet (2^m) (H.S p) (N-b),
      let V:=(H.S p).filter (fun i=>i/(2^m)^(N-b)=q)
      (V.card:ℝ)=K∧
        ∀a r:ℝ,delta (m*N)  ≤  r  →  r  ≤  delta (m*b)  → 
          ((V.filter (fun i:ℕ=>|delta (m*N)*(i:ℝ)-a|  ≤  r)).card:ℝ)  ≤  Hc*(r/delta (m*b))^u*V.card)
    (hK' : K  ≤  (H.S p).card):
    slopeNC (delta (m*N)) u (5*Hc*(delta (m*b))^(-u)) (H.rows p):=by
  let d:=delta (m*N)
  let R:=delta (m*b)
  have hd:=delta_pos (m*N)
  have hR:=delta_pos (m*b)
  have hRow:(H.rows p).card=(H.S p).card:=Finset.card_image_of_injOn (ww_grid_shade_inj H hp)
  intro a r hr
  let S:=(H.S p).filter (fun i:ℕ=>|d*(i:ℝ)-(a-H.q p)| ≤ r)
  have hSub:(H.rows p).filter (fun T=>|gridX d T-a| ≤ r)⊆S.image (H.F p):=by
    intro T hT
    obtain ⟨hT,hA'⟩:=Finset.mem_filter.mp hT
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hT
    rw[ww_grid_shade_coordinate H hp hi] at hA'
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,by rw[show d*(i:ℝ)-(a-H.q p)=(H.q p:ℝ)+d*(i:ℝ)-a by ring];exact hA'⟩,rfl⟩
  have hC':(((H.rows p).filter (fun T=>|gridX d T-a| ≤ r)).card:ℝ) ≤ S.card:=by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
  by_cases hrR:r ≤ R
  · let Q:=S.image (fun i=>i/(2^m)^(N-b))
    have hQ:(Q.card:ℝ) ≤ 5:=ww_actual_one_interval_parent_count hb (H.S p) (fun i=>d*(i:ℝ))
      (fun i hi=>ww_grid_shade_oneCell m N i) (a-H.q p) r (hd.le.trans hr) hrR
    have hEq:S.card=∑q∈Q,(S.filter (fun i=>i/(2^m)^(N-b)=q)).card:=Finset.card_eq_sum_card_image _ _
    have hSum:(S.card:ℝ) ≤ 5*Hc*(r/R)^u*(H.S p).card:=by
      rw[hEq,Nat.cast_sum]
      calc
        _  ≤  ∑q∈Q,Hc*(r/R)^u*K:=Finset.sum_le_sum (fun q hq=>by
          have hQ':q∈wwNodeSet (2^m) (H.S p) (N-b):=Finset.image_subset_image (Finset.filter_subset _ _) hq
          obtain ⟨hCard,hBound⟩:=hLoc q hQ'
          have HH:=hBound (a-H.q p) r hr hrR
          rw[hCard] at HH
          have he:(S.filter (fun i=>i/(2^m)^(N-b)=q))=((H.S p).filter (fun i=>i/(2^m)^(N-b)=q)).filter
              (fun i:ℕ=>|delta (m*N)*(i:ℝ)-(a-H.q p)|≤r):=by ext i;simp only [S,Finset.mem_filter];tauto
          rw[he];exact HH)
        _ ≤ _:=by
          simp only [Finset.sum_const,nsmul_eq_mul]
          have H':0 ≤ (r/R)^u:=Real.rpow_nonneg (div_nonneg (hd.le.trans hr) hR.le) _
          calc
            _ ≤ 5*(Hc*(r/R)^u*K):=mul_le_mul_of_nonneg_right hQ (by positivity)
            _ ≤ 5*(Hc*(r/R)^u*((H.S p).card:ℝ)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK' (by positivity)) (by norm_num)
            _=_:=by ring
    refine hC'.trans (hSum.trans_eq ?_)
    rw[hRow,Real.div_rpow (hd.le.trans hr) hR.le,Real.rpow_neg hR.le];ring
  · have H':1 ≤ (r/R)^u:=Real.one_le_rpow ((le_div_iff₀ hR).mpr (by simpa using (le_of_not_ge hrR))) hu
    have hQ:1 ≤ 5*Hc*(r/R)^u:=by
      exact (one_le_mul_of_one_le_of_one_le (by linarith) H')
    have he:5*Hc*R^(-u)*r^u=5*Hc*(r/R)^u:=by rw[Real.div_rpow (hd.le.trans hr) hR.le,Real.rpow_neg hR.le];ring
    rw[he]
    exact (by exact_mod_cast Finset.card_filter_le _ _ : (_:ℝ) ≤ (H.rows p).card).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hQ) (Nat.cast_nonneg (α:=ℝ) (H.rows p).card)])

end
end R532.OS29
