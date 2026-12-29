module
public import R532.ActualWWNearParallelCoarse

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

theorem wwRowKT_sub {d β Γ:ℝ}{V W:Finset TubeLabel}(hV:wwRowKT d β Γ V)(hW:W⊆V):
    wwRowKT d β Γ W:=fun a r hr=>(by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hW) : (_:ℝ) ≤ _).trans (hV a r hr)

theorem wwRowCoarse_sub {ρ d β B L:ℝ}{V W:Finset TubeLabel}(hB:0 ≤ B)(hrho:0 ≤ ρ)
    (hV:wwRowCoarse ρ d β B V)(hW:W⊆V)(hRet:(V.card:ℝ) ≤ L*W.card):
    wwRowCoarse ρ d β (B*L) W:=by
  intro a r hr
  calc
    _ ≤ ((V.filter (fun T=>|gridX d T-a| ≤ r)).card:ℝ):=by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hW)
    _ ≤ B*r^β*V.card:=hV a r hr
    _ ≤ B*r^β*(L*W.card):=mul_le_mul_of_nonneg_left hRet (mul_nonneg hB (Real.rpow_nonneg (hrho.trans hr) _))
    _=_:=by ring

/-- Same actual coarse configuration after finite incidence
regularization, controlling the maximum number of near-parallel
line incidences by the true coarser-scale induction inequality.
Explicit finite loss and no postulated multiplicity bound. -/
theorem ww_actual_near_parallel_multiplicity {n M:ℕ}{s A C t K β Γ ρ β₀ B c e:ℝ}
    (D:NiceConfig n s A C M)(hM:0 < M)(hΓ:0 < Γ)(hc:0 < c)(hρ:0 ≤ ρ)(hB:0 ≤ B)
    (hKT:wwPointKT (delta n) t K D.P)(hRow:∀p∈D.P,wwRowKT (delta n) β Γ (D.rows p))
    (hCoarse:∀p∈D.P,wwRowCoarse ρ (delta n) β₀ B (D.rows p))
    (hRec:∀k:ℕ,0 < k → ∀E:NiceConfig n 0 1 C k,
      wwPointKT (delta n) t K E.P →
      (∀p∈E.P,wwRowKT (delta n) β Γ (E.rows p)) →
      (∀p∈E.P,wwRowCoarse ρ (delta n) β₀
        (B*(4*((Nat.log 2 D.P.card:ℝ)+1)*((Nat.log 2 D.used.card:ℝ)+1))) (E.rows p)) →
      c*(delta n)^e*wwIncidenceQuantity (delta n) t Γ k E.P.card ≤ (E.U.card:ℝ)):
    ∃k μ:ℕ,0 < k ∧ 0 < μ ∧ ∃E:NiceConfig n 0 1 C k,
      E.P⊆D.P∧(∀p∈E.P,E.rows p⊆D.rows p)∧
      D.P.card*M ≤ 4*(Nat.log 2 D.P.card+1)*(Nat.log 2 D.used.card+1)*E.P.card*k ∧
      (∀v∈E.used,(fiber E.P E.rows v).card ≤ μ) ∧
      (μ:ℝ) ≤ 
        (2*((Nat.log 2 D.used.card:ℝ)+1))/(c*(delta n)^e)*
        Real.sqrt (Γ*(4*((Nat.log 2 D.P.card:ℝ)+1)*((Nat.log 2 D.used.card:ℝ)+1))/((M:ℝ)*(delta n)^t)):=by
  let L:ℝ:=4*((Nat.log 2 D.P.card:ℝ)+1)*((Nat.log 2 D.used.card:ℝ)+1)
  let J:ℝ:=2*((Nat.log 2 D.used.card:ℝ)+1)
  have hSum:∑p∈D.P,(D.rows p∩D.used).card=D.P.card*M:=by
    rw[Finset.sum_congr rfl (fun p hp=>show (D.rows p∩D.used).card=M by
      have hSub:D.rows p⊆D.used:=fun T hT=>Finset.mem_biUnion.mpr ⟨p,hp,hT⟩
      rw[Finset.inter_eq_left.mpr hSub,D.row_card p hp])]
    simp
  have hPos:0 < ∑p∈D.P,(D.rows p∩D.used).card:=by rw[hSum];exact Nat.mul_pos (Finset.card_pos.mpr D.P_pos) hM
  obtain ⟨k,μ,hk,hμ,E,hP,hU,hUsed,hRows,hRet,hCol,hAvg⟩:=
    ww_actual_nice_incidence_refinement D hM D.used (Finset.Subset.rfl) hPos
  rw[hSum] at hRet
  have hRows':∀p∈E.P,E.rows p⊆D.rows p:=fun p hp=>(hRows p hp).trans Finset.inter_subset_left
  have hRetR:(D.P.card:ℝ)*M ≤ L*k*E.P.card:=by
    dsimp[L];exact_mod_cast hRet
  have hPR:(E.P.card:ℝ) ≤ (D.P.card:ℝ):=by exact_mod_cast Finset.card_le_card hP
  have hP₀:0 < (D.P.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr D.P_pos
  have hP₁:0 < (E.P.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr E.P_pos
  have hkR:0 < (k:ℝ):=by exact_mod_cast hk
  have hMR:0 < (M:ℝ):=by exact_mod_cast hM
  have hLP:0 < L:=by dsimp[L];positivity
  have hJP:0 < J:=by dsimp[J];positivity
  have hMret:(M:ℝ) ≤ L*k:=by
    apply (mul_le_mul_iff_of_pos_right hP₀).mp
    rw[mul_comm (M:ℝ) (D.P.card:ℝ)]
    exact hRetR.trans (mul_le_mul_of_nonneg_left hPR (by positivity))
  have hCR:∀p∈E.P,wwRowCoarse ρ (delta n) β₀ (B*L) (E.rows p):=by
    intro p hp
    have hC':((D.rows p).card:ℝ) ≤ L*((E.rows p).card:ℝ):=by rw[D.row_card p (hP hp),E.row_card p hp];exact hMret
    exact wwRowCoarse_sub hB hρ (hCoarse p (hP hp)) (hRows' p hp) hC'
  have H:=hRec k hk E (wwPointKT_subset hKT hP) (fun p hp=>wwRowKT_sub (hRow p (hP hp)) (hRows' p hp)) hCR
  have hAvgR:(μ:ℝ)*E.U.card ≤ J*k*E.P.card:=by dsimp[J];exact_mod_cast hAvg
  have hd:=delta_pos n
  have hdT:0 < (delta n)^t:=Real.rpow_pos_of_pos hd _
  have hcD:0 < c*(delta n)^e:=mul_pos hc (Real.rpow_pos_of_pos hd _)
  have hQ:0 < Real.sqrt ((k:ℝ)^3*(delta n)^t/Γ):=Real.sqrt_pos.2 (by positivity)
  have hMul:(μ:ℝ)*(c*(delta n)^e)*(Real.sqrt ((k:ℝ)^3*(delta n)^t/Γ)*(E.P.card:ℝ)) ≤ J*k*E.P.card:=by
    calc
      _=(μ:ℝ)*(c*(delta n)^e*wwIncidenceQuantity (delta n) t Γ k E.P.card):=by unfold wwIncidenceQuantity;ring
      _ ≤ (μ:ℝ)*E.U.card:=mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)
      _ ≤ _:=hAvgR
  have hMul':(μ:ℝ)*(c*(delta n)^e)*Real.sqrt ((k:ℝ)^3*(delta n)^t/Γ) ≤ J*k:=
    (mul_le_mul_iff_of_pos_right hP₁).mp (by simpa only [mul_assoc] using hMul)
  have hS:Real.sqrt ((k:ℝ)^3*(delta n)^t/Γ)=k*Real.sqrt ((k:ℝ)*(delta n)^t/Γ):=by
    rw[show (k:ℝ)^3*(delta n)^t/Γ=(k:ℝ)^2*((k:ℝ)*(delta n)^t/Γ) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hkR.le]
  rw[hS] at hMul'
  have hRoot:0 < Real.sqrt ((k:ℝ)*(delta n)^t/Γ):=Real.sqrt_pos.2 (by positivity)
  have hCancel:(μ:ℝ)*(c*(delta n)^e)*Real.sqrt ((k:ℝ)*(delta n)^t/Γ) ≤ J:=by
    apply (mul_le_mul_iff_of_pos_right hkR).mp
    simpa only [mul_assoc,mul_comm (Real.sqrt ((k:ℝ)*(delta n)^t/Γ)) (k:ℝ)] using hMul'
  have hDiv:(μ:ℝ) ≤ J/(c*(delta n)^e)/Real.sqrt ((k:ℝ)*(delta n)^t/Γ):=by
    apply (le_div_iff₀ hRoot).2
    apply (le_div_iff₀ hcD).2
    convert hCancel using 1 <;> ring
  have hScale:Γ/((k:ℝ)*(delta n)^t) ≤ Γ*L/((M:ℝ)*(delta n)^t):=by
    rw[div_le_div_iff₀ (by positivity : 0 < (k:ℝ)*(delta n)^t) (by positivity : 0 < (M:ℝ)*(delta n)^t)]
    have H':=mul_le_mul_of_nonneg_left hMret (show 0 ≤ Γ*(delta n)^t by positivity)
    nlinarith only [H']
  have hFinal:(μ:ℝ) ≤ J/(c*(delta n)^e)*Real.sqrt (Γ*L/((M:ℝ)*(delta n)^t)):=by
    refine hDiv.trans ?_
    rw[div_eq_mul_inv,←Real.sqrt_inv]
    have he:((k:ℝ)*(delta n)^t/Γ)⁻¹=Γ/((k:ℝ)*(delta n)^t):=by rw[inv_div]
    rw[he]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hScale) (by positivity)
  refine ⟨k,μ,hk,hμ,E,hP,hRows',?_,?_,hFinal⟩
  · exact hRet.trans_eq (by ring)
  · rw[←hUsed];exact hCol

end
end R532.OS29
