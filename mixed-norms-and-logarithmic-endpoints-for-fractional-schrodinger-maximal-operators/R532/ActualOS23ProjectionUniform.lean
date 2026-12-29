module
public import R532.ActualOS23Iteration
public import R532.OS29.RegularUniformAllC

@[expose] public section
namespace R532.OS23
open Set Finset Filter
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4200000

theorem os23_regular_change {n:ℕ}{t u e' e d:ℝ}{P:Finset GridPoint}
    (hNear:|t-u|≤d)(hd:0≤d)(hLoss:e'+d≤e)
    (h:regularCover n t ((delta n)^(-e')) P):
    regularCover n u ((delta n)^(-e)) P:=by
  intro j hj k hk hjk q
  have hδ:delta n≤delta (k-j):=by
    rw [show n=(k-j)+(n-(k-j)) by omega]
    exact delta_add_le_left _ _
  have hh:=abs_le.mp hNear
  have hpow:(delta (k-j))^(u-t)≤(delta n)^(-d):=by
    calc
      _ ≤ (delta (k-j))^(-d):=Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith)
      _ ≤ _:=Real.rpow_le_rpow_of_nonpos (delta_pos n) hδ (by linarith)
  calc
    _ ≤ (delta n)^(-e')*(delta (k-j))^(-t):=h j hj k hk hjk q
    _ = (delta n)^(-e')*((delta (k-j))^(-u)*(delta (k-j))^(u-t)):=by
      rw [←Real.rpow_add (delta_pos _)];congr 2;ring
    _ ≤ (delta n)^(-e')*((delta (k-j))^(-u)*(delta n)^(-d)) := by gcongr <;> exact Real.rpow_nonneg (delta_pos _).le _
    _ = ((delta n)^(-e')*(delta n)^(-d))*((delta (k-j))^(-u)):=by ring
    _ ≤ _:=by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (delta_pos _).le _)
      rw [←Real.rpow_add (delta_pos n)]
      exact Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n) (by linarith)

theorem os23_projection_change {n:ℕ}{s t u σ τ e e' d W:ℝ}
    (hNear:|t-u|≤d)(hd:0≤d)(hLoss:e'+d≤e)(hSigma:τ≤σ)
    (h:os23PositiveProjectionAt n s u τ e W):os23PositiveProjectionAt n s t σ e' W:=by
  intro P hP hBox hReg E hE hEbox hGrid hNC
  have he:e'≤e:=by linarith
  have hD:(delta n)^(-e')≤(delta n)^(-e):=Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith)
  obtain ⟨θ,hθ,hHigh⟩:=h P hP hBox (os23_regular_change hNear hd hLoss hReg) E hE hEbox hGrid
    (lineNC_enlarge (delta_pos n) hD hNC)
  have hSub:projectionHigh n θ W ((delta n)^(-σ)) P⊆projectionHigh n θ W ((delta n)^(-τ)) P:=by
    intro p hp
    obtain ⟨hpP,hpM⟩:=Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpP,(Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith)).trans hpM⟩
  refine ⟨θ,hθ,lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hSub) (hHigh.trans_le ?_)⟩
  have hh:=abs_le.mp hNear
  exact Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith)

def os23PositivePointwise (s η:ℝ):Prop:=
  ∀t∈Icc s (2-s),∃e>0,∀W≥1,∃N:ℕ,∀n≥N,
    os23PositiveProjectionAt n s t ((t-s)/2+η) e W

/-- Uniform loss and scale threshold on the full compact dimension range.
Same direction exponent throughout, so there is no hidden uniformity
assumption on the original fixed-dimension projection result. -/
theorem os23_uniform_positive {s η:ℝ}(hη:0<η)(h:os23PositivePointwise s (η/2)):
    ∃e>0,∀W≥1,∃N:ℕ,∀n≥N,∀t∈Icc s (2-s),
      os23PositiveProjectionAt n s t ((t-s)/2+η) e W:=by
  let T:=Icc s (2-s)
  have hh:=fun u:T=>h u u.prop
  choose a ha hA using hh
  let b:=fun u:T=>min (a u/4) (min (η/4) (1/4))
  have hb:∀u:T,0<b u:=fun u=>lt_min (by linarith [ha u]) (lt_min (by linarith) (by norm_num))
  have hb1:∀u:T,b u≤1:=fun u=>(min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  have hba:∀u:T,b u≤a u/4:=fun u=>min_le_left _ _
  have hbη:∀u:T,b u≤η/4:=fun u=>(min_le_right _ _).trans (min_le_left _ _)
  let V:=fun u:T=>Ioo ((u:ℝ)-b u) ((u:ℝ)+b u)
  have hCover:T⊆⋃u:T,V u:=by
    intro u hu
    refine Set.mem_iUnion.mpr ⟨⟨u,hu⟩,?_⟩
    exact ⟨by linarith [hb ⟨u,hu⟩],by linarith [hb ⟨u,hu⟩]⟩
  obtain ⟨S,hS⟩:=isCompact_Icc.elim_finite_subcover V (fun _=>isOpen_Ioo) hCover
  let e:=∏u∈S,b u
  have he:0<e:=Finset.prod_pos fun u hu=>hb u
  have hsmall:∀u∈S,e≤b u:=by
    intro u hu
    have hh:∏v∈S.erase u,b v≤1:=Finset.prod_le_one₀ (fun v hv=>(hb v).le) (fun v hv=>hb1 v)
    dsimp [e]
    rw [←Finset.prod_erase_mul _ _ hu]
    simpa using mul_le_mul_of_nonneg_right hh (hb u).le
  refine ⟨e,he,?_⟩
  intro W hW
  choose N hN using (fun u:T=>hA u W hW)
  refine ⟨S.sup N,?_⟩
  intro n hn t ht
  obtain ⟨u,huS,hu⟩:=Set.mem_iUnion₂.mp (hS ht)
  have hNear:|t-(u:ℝ)|≤b u:=abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have htNear:=abs_le.mp hNear
  exact os23_projection_change hNear (hb u).le (by linarith [hsmall u huS,hba u])
    (by linarith [hbη u]) (hN u n ((Finset.le_sup huS).trans hn))

theorem os23_uniform_signed {s η:ℝ}(hs:0<s)(hη:0<η)(h:os23PositivePointwise s (η/2)):
    ∃e>0,∀W≥1,∃N:ℕ,∀n≥N,∀t∈Icc s (2-s),
      os23SignedProjectionAt n s t ((t-s)/2+η) e W:=by
  obtain ⟨e,he,hE⟩:=os23_uniform_positive hη h
  let e':ℝ:=min (e/2) (s/2)
  have he':0<e':=lt_min (by positivity) (by positivity)
  have hee:e'≤e/2:=min_le_left _ _
  have hes : e' ≤ s/2:=min_le_right _ _
  refine ⟨e',he',?_⟩
  intro W hW
  obtain ⟨N,hN⟩:=hE W hW
  obtain ⟨N1,hN1⟩:=dyadic_poly_eventual (show 0<s-e' by linarith) 4 (by norm_num) 0
  obtain ⟨N2,hN2⟩:=dyadic_poly_eventual (show 0<e-e' by linarith) 4 (by norm_num) 0
  refine ⟨max N (max N1 N2),?_⟩
  intro n hn t ht
  have h1:4≤(delta n)^(-(s-e')):=by simpa using hN1 n (by omega)
  have h2:4≤(delta n)^(-(e-e')):=by simpa using hN2 n (by omega)
  apply os23_signed_projection_at (show e'≤e by linarith) _ _ (hN n (by omega) t ht)
  · rw [←Real.rpow_add (delta_pos n),show -e'+s=s-e' by ring]
    have hh:0<(delta n)^(s-e'):=Real.rpow_pos_of_pos (delta_pos n) _
    rw [Real.rpow_neg (delta_pos n).le] at h1
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).2
    have hh' : 4*(delta n)^(s-e')≤1:=by exact (le_div_iff₀ hh).mp (by simpa [one_div] using h1)
    linarith
  · calc
      _ ≤ (delta n)^(-(e-e'))*(delta n)^(-e'):=mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (delta_pos n).le _)
      _ = _:=by rw [←Real.rpow_add (delta_pos n)];congr 1;ring

end
end R532.OS23
