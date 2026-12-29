module
public import R532.ActualWWLocalLayerPrep
public import R532.ActualWWLocalSegmentMultiplicity

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- Same prepared physical layer with one genuine outcome of the
local dichotomy. No analytic claim is encoded in the tag itself:
the following structure carries the actual proof of its outcome. -/
structure WWLocalLayerTagged {l n w N k:ℕ}{Q:TubeLabel}{P:Finset GridPoint}{V:GridPoint → Finset TubeLabel}{s A C:ℝ}
    (F:WWLocalCellFrame l n w N k Q P V s A C)(j:Fin F.μ)(η L ν c t:ℝ) where
  prep : WWLocalLayerPrepared F j η L
  tag : Fin 3
  suffix : ℕ
  caseA : tag = 0  →  ∀v∈prep.R.D.used,
    ((fiber prep.R.D.P prep.R.D.rows v).card:ℝ)  ≤  L*(delta (n+w))^((s-t)/2)
  caseB : tag = 1  →  (delta (n+w))^(-(3*s+t)/2+η+ν)  ≤  (prep.R.D.U.card:ℝ)
  caseC : tag = 2  →  suffix<N ∧ Real.sqrt η*(N:ℝ)  ≤  (N-suffix:ℕ) ∧
    WWGridHereditaryAt (w*suffix) (w*(N-suffix)) ((C+2)*(2:ℝ)^w) (ν/4) c s (min s (min t (2-t)))
       ((delta (n+w))^(-η)) prep.R.k' prep.R.D.P prep.R.D.rows prep.R.E

theorem ww_actual_tag_local_layers {s₀ ν ηcap:ℝ}(hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hν:0 < ν)(hηcap:0 < ηcap):
    ∃η:ℝ,0 < η ∧ η ≤ ηcap ∧ η ≤ 1 ∧
      ∀w:ℕ,0 < w → ∀C₀:ℕ,1 ≤ C₀ → ∃c:ℝ,0 < c∧∃N₀:ℕ,
      ∀l n N k:ℕ,N₀ ≤ N → n+w=w*N → 0 < k → ∀ (Q:TubeLabel) (P:Finset GridPoint) (V:GridPoint → Finset TubeLabel) (s A C L t:ℝ),
       s₀ ≤ s → s ≤ 1 → 0 ≤ C → (C+2)*(2:ℝ)^w+2 ≤ C₀ → 0 ≤ L → 0 ≤ t → t ≤ 2 → 
       ∀F:WWLocalCellFrame l n w N k Q P V s A C,∀j:Fin F.μ,
         WWLocalLayerPrepared F j η L → Nonempty (WWLocalLayerTagged F j η L ν c t):=by
  obtain ⟨η,hη,hcap,hη1,H⟩:=actual_WW_local_hereditary_dichotomy hs₀ hs₁ hν hηcap
  refine ⟨η,hη,hcap,hη1,?_⟩
  intro w hw C₀ hC₀
  obtain ⟨c,hc,N₀,HH⟩:=H w hw C₀ hC₀
  refine ⟨c,hc,N₀,?_⟩
  intro l n N k hN hTotal hk Q P V s A C L t hs hs1 hC hC₀' hL ht ht2 F j W
  -- Reindex the identical physical layer at w*N.
  have he:n+w=w*N:=hTotal
  let D:NiceConfig (w*N) s ((delta (w*N))^(-η)) ((C+2)*(2:ℝ)^w) W.R.k':=
    {P:=W.R.D.P,U:=W.R.D.U,rows:=W.R.D.rows,P_pos:=W.R.D.P_pos,
     P_box:=by rw[←he];exact W.R.D.P_box,
     row_card:=W.R.D.row_card,row_sub:=W.R.D.row_sub,
     row_nc:=by rw[←he];exact W.R.D.row_nc,
     row_inc:=by rw[←he];exact W.R.D.row_inc}
  have hDU:D.U=D.used:=W.R.D_used
  have hP:∀u ≤ N,(delta (w*u))^(-s)*(delta (w*N))^η  ≤  ((branchNodes w N D.P u).card:ℝ):=by
    intro u hu
    rw[branch_nodes_eq]
    have hh:n+w-w*u=w*(N-u):=by rw[hTotal,←Nat.mul_sub_left_distrib]
    have H':=(W.P_cover u hu)
    conv_lhs => rw[←he]
    conv_rhs => rw[←hh]
    exact H' 
  have hLow:(delta (w*N))^(-s+η) ≤ (W.R.k':ℝ):=by rw[←he];exact W.k_low
  have hHigh:(W.R.k':ℝ) ≤ (delta (w*N))^(-s-η):=by rw[←he];exact W.k_high
  obtain hA|hB|hC :=HH N hN s ((C+2)*(2:ℝ)^w) hs hs1 (by positivity) hC₀' W.R.k' W.R.k_pos D hDU W.P_uniform hP hLow hHigh
    W.R.E W.R.used_sub W.E_uniform W.row_uniform L hL W.mul_bound t ht ht2
  · refine ⟨⟨W,0,0,?_,?_,?_⟩⟩
    · intro h v hv;conv_rhs => rw[he]
      exact hA v hv
    · intro h;norm_num at h
    · intro h;norm_num at h
  · refine ⟨⟨W,1,0,?_,?_,?_⟩⟩
    · intro h;norm_num at h
    · intro h;conv_lhs => rw[he]
      exact hB
    · intro h;norm_num at h
  · obtain ⟨u,hu,hLen,hHer⟩:=hC
    refine ⟨⟨W,2,u,?_,?_,?_⟩⟩
    · intro h;norm_num at h
    · intro h;norm_num at h
    · intro h
      refine ⟨hu,hLen,?_⟩
      exact Eq.mpr (congrArg (fun K:ℝ=>WWGridHereditaryAt (w*u) (w*(N-u)) ((C+2)*(2:ℝ)^w) (ν/4) c s
        (min s (min t (2-t))) K W.R.k' W.R.D.P W.R.D.rows W.R.E)
        (congrArg (fun m:ℕ=>(delta m)^(-η)) he)) hHer

end
end R532.OS29
