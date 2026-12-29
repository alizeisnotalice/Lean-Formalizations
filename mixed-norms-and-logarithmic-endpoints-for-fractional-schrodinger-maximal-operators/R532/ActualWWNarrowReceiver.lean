module
public import R532.ActualWWVariableEqualize

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

/-- Exact variable-row narrow receiver. Genuine mass equalization
preserves the actual narrow fibers and all original absolute
incidence bounds, and only multiplies the relative budget by the
explicit row-retention loss. -/
theorem ww_actual_narrow_receiver {n m M J:ℕ}{s A C t K β Γ ρ β₀ B e c L:ℝ}
    (D:NiceConfig (n+m) s A C M)(hM:0 < M)(hC:0 ≤ C)(hJ:2*C+3 ≤ J)(hL:1 ≤ L)
    (hβ:0 ≤ β)(hβ1:β ≤ 1)(hβt:β ≤ t)(hβ₀:0 ≤ β₀)(hβ₀1:β₀ ≤ 1)(hB:0 ≤ B)(hρ:0 ≤ ρ)
    (hΓ:0 < Γ)(hc:0 ≤ c)(hKT:wwPointKT (delta (n+m)) t K D.P)
    (hRow:∀p∈D.P,wwRowKT (delta (n+m)) β Γ (D.rows p))
    (hCoarse:∀p∈D.P,wwRowCoarse ρ (delta (n+m)) β₀ B (D.rows p))
    (P:Finset GridPoint)(hP:P⊆D.P)(Y V:GridPoint → Finset TubeLabel)
    (hY:∀p∈P,Y p⊆D.rows p)(hV:∀p∈P,V p⊆Y p)
    (hMass:(M:ℝ)*D.P.card ≤ L*∑p∈P,((V p).card:ℝ))
    (hN:∀T∈P.biUnion V,wwNarrowFiber (delta (n+m)) (delta n) P Y T)
    (hRec:∀μ k:ℕ,0 < μ → 0 < k → ∀E:NiceConfig m 0 1 (C+2) k,
      wwPointKT (delta m) t K E.P  → 
      (∀p∈E.P,wwRowKT (delta m) β (2*Γ/((μ:ℝ)*(delta n)^β)) (E.rows p))  → 
      (∀p∈E.P,wwRowCoarse (max ρ (delta m)) (delta m) β₀ (8*B*L*((Nat.log 2 M:ℝ)+1)) (E.rows p))  → 
      c*(delta m)^e*wwIncidenceQuantity (delta m) t (2*Γ/((μ:ℝ)*(delta n)^β)) k E.P.card  ≤  (E.U.card:ℝ)):
    c*(delta m)^e*wwIncidenceQuantity (delta (n+m)) t Γ M D.P.card  ≤ 
      (2*L)^3*(4*((Nat.log 2 M:ℝ)+1)^3)*((2*J+1:ℕ)^2:ℝ)*D.U.card:=by
  classical
  let V₀:=fun p=>if p∈P then V p else ∅
  have hV₀:∀p∈D.P,V₀ p⊆D.rows p:=by
    intro p hp;dsimp[V₀];split
    · rename_i h;exact (hV p h).trans (hY p h)
    · exact Finset.empty_subset _
  have hM₀: (∑p∈D.P,((V₀ p).card:ℝ))=∑p∈P,((V p).card:ℝ):=by
    calc
      _=∑p∈P,((V₀ p).card:ℝ):= (Finset.sum_subset hP (fun p hp hn=>by simp[V₀,hn])).symm
      _=_:=Finset.sum_congr rfl (fun p hp=>by simp[V₀,hp])
  obtain ⟨M',hM',E,hEP,hER,hMR,hM'M,hEV,hEU⟩:=
    ww_actual_variable_equalize D hM (zero_lt_one.trans_le hL) V₀ hV₀ (by rwa[hM₀])
  have hEP':E.P⊆P:=by
    intro p hp
    by_contra! h
    have hE':E.rows p⊆∅:=by simpa[V₀,h] using hEV p hp
    have HO: M' ≤ 0:=(E.row_card p hp).symm.le.trans (by simpa using Finset.card_le_card hE')
    omega
  have hEV':∀p∈E.P,E.rows p⊆V p:=fun p hp=>by simpa[V₀,hEP' hp] using hEV p hp
  have hES:∀p∈E.P,E.rows p⊆D.rows p:=fun p hp=>(hEV p hp).trans (hV₀ p (hEP hp))
  have hEU':E.U⊆D.U:=by
    rw[hEU]
    intro T hT
    obtain ⟨p,hp,hT⟩:=Finset.mem_biUnion.mp hT
    exact D.row_sub p (hEP hp) (hES p hp hT)
  have hEN:∀T∈E.used,wwNarrowFiber (delta (n+m)) (delta n) E.P E.rows T:=by
    intro T hT
    obtain ⟨p,hp,hTp⟩:=Finset.mem_biUnion.mp hT
    exact ww_actual_narrow_sub hEP' (fun p hp=>(hEV' p hp).trans (hV p (hEP' hp)))
      (hN T (Finset.mem_biUnion.mpr ⟨p,hEP' hp,hEV' p hp hTp⟩))
  have hERow:∀p∈E.P,wwRowKT (delta (n+m)) β Γ (E.rows p):=fun p hp=>wwRowKT_sub (hRow p (hEP hp)) (hES p hp)
  have hECoarse:∀p∈E.P,wwRowCoarse ρ (delta (n+m)) β₀ (B*(2*L)) (E.rows p):=by
    intro p hp
    have hC':((D.rows p).card:ℝ) ≤ 2*L*((E.rows p).card:ℝ):=by rw[D.row_card p (hEP hp),E.row_card p hp];exact hMR
    exact wwRowCoarse_sub hB hρ (hCoarse p (hEP hp)) (hES p hp) hC'
  have hLog: (Nat.log 2 M':ℝ)+1 ≤ (Nat.log 2 M:ℝ)+1:=by
    exact add_le_add (by exact_mod_cast Nat.log_mono_right (b:=2) hM'M) le_rfl
  have H:=ww_actual_uniform_narrow_recursion E hM' hC hJ hβ hβ1 hβt hβ₀ hβ₀1 (show 0 ≤ B*(2*L) by positivity) hΓ hc
    (wwPointKT_subset hKT hEP) hERow hECoarse hEN (by
      intro μ k hμ hk F hKT' hRow' hCoarse'
      apply hRec μ k hμ hk F hKT' hRow'
      intro p hp
      have hB' :4*(B*(2*L))*((Nat.log 2 M':ℝ)+1) ≤ 8*B*L*((Nat.log 2 M:ℝ)+1):=by
        exact (mul_le_mul_of_nonneg_left hLog (show 0 ≤ 4*(B*(2*L)) by positivity)).trans_eq (by ring)
      exact wwRowCoarse_mono ((delta_pos _).le.trans (le_max_right _ _)) hB' (hCoarse' p hp))
  have hMR':(M:ℝ)^3 ≤ (2*L)^4*(M':ℝ)^3:=by
    have hPowers:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) M) hMR 3
    have hL1:1 ≤ 2*L:=by linarith
    calc
      _ ≤ (2*L*(M':ℝ))^3:=hPowers
      _ ≤ _:=by rw[mul_pow];exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (show 0 ≤ (2*L)^3 by positivity) (sub_nonneg.mpr hL1)]) (by positivity)
  have hQ:wwIncidenceQuantity (delta (n+m)) t Γ M D.P.card ≤ (2*L)^3*wwIncidenceQuantity (delta (n+m)) t Γ M' E.P.card:=by
    have hS:=Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hMR' (Real.rpow_nonneg (delta_pos (n+m)).le t)) hΓ.le)
    have he:(2*L)^4*(M':ℝ)^3*(delta (n+m))^t/Γ=((2*L)^2)^2*((M':ℝ)^3*(delta (n+m))^t/Γ):=by ring
    rw[he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)] at hS
    exact (mul_le_mul hS hER (Nat.cast_nonneg _) (by positivity)).trans_eq (by unfold wwIncidenceQuantity;ring)
  have hLogP: 4*((Nat.log 2 M':ℝ)+1)^3 ≤ 4*((Nat.log 2 M:ℝ)+1)^3:=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLog _) (by norm_num)
  calc
    _ ≤ (c*(delta m)^e)*((2*L)^3*wwIncidenceQuantity (delta (n+m)) t Γ M' E.P.card):=
      mul_le_mul_of_nonneg_left hQ (mul_nonneg hc (Real.rpow_nonneg (delta_pos _).le _))
    _=(2*L)^3*(c*(delta m)^e*wwIncidenceQuantity (delta (n+m)) t Γ M' E.P.card):=by ring
    _ ≤ (2*L)^3*((4*((Nat.log 2 M':ℝ)+1)^3)*((2*J+1:ℕ)^2:ℝ)*E.U.card):=mul_le_mul_of_nonneg_left H (by positivity)
    _ ≤ _:=mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hLogP (by positivity))
      (show (E.U.card:ℝ)≤D.U.card by exact_mod_cast Finset.card_le_card hEU') (Nat.cast_nonneg _) (by positivity)) (by positivity) |>.trans_eq (by ring)

end
end R532.OS29
