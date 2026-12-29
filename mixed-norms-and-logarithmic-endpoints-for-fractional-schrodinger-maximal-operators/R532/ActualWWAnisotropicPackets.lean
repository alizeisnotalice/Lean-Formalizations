module
public import R532.ActualWWLocalPacketBounds

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Anisotropic packet data, all inherited absolute/relative bounds,
exact selected cardinalities and actual original union contribution.
The relative coefficient tracks the finite retention, rather than
silently resetting precision losses in the induction. -/
theorem ww_actual_anisotropic_packets (n m:ℕ)(q:GridPoint){s A C t K β Γ ρ β₀ B:ℝ}{M:ℕ}
    (hM:0 < M)(hβ:0 ≤ β)(hβ1:β ≤ 1)(hβ₀:0 ≤ β₀)(hβ₀₁:β₀ ≤ 1)(hB:0 ≤ B)
    (D:NiceConfig (n+m) s A C M)(hP:∀p∈D.P,coarseLabel m p=q)
    (hKT:wwPointKT (delta (n+m)) t K D.P)
    (hRow:∀p∈D.P,wwRowKT (delta (n+m)) β Γ (D.rows p))
    (hCoarse:∀p∈D.P,wwRowCoarse ρ (delta (n+m)) β₀ B (D.rows p)):
    ∃μ k:ℕ,0 < μ ∧ 0 < k ∧ ∃D':NiceConfig m 0 1 (C+2) k,
      D.P.card ≤ (Nat.log 2 M+1)*D'.P.card ∧ M ≤ 2*(Nat.log 2 M+1)*μ*k ∧
      μ*D'.U.card ≤ D.U.card ∧ wwPointKT (delta m) t K D'.P ∧
      (∀p∈D'.P,wwRowKT (delta m) β (2*Γ/((μ:ℝ)*(delta n)^β)) (D'.rows p)) ∧
      (∀p∈D'.P,wwRowCoarse (max ρ (delta m)) (delta m) β₀ (4*B*((Nat.log 2 M:ℝ)+1)) (D'.rows p)):=by
  obtain ⟨Q,hQ,W,S,μ,k,hQN,hμ,hk,hRet,hMRet,hRows,D',hP',hQCard,hU',hRow',hUCard⟩:=
    ww_actual_local_packets n m q hM D hP
  refine ⟨μ,k,hμ,hk,D',by rwa [hQCard],hMRet,hUCard,?_,?_,?_⟩
  · rw[hP']
    exact wwPointKT_local n m q Q (fun p hp=>hP p (hQ hp)) (wwPointKT_subset hKT hQ)
  · intro p hp
    rw[hP'] at hp
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hp
    rw[hRow' r hr]
    exact ww_actual_packet_rowKT n m q hβ hβ1 (D.rows r) (S r) (W r) hμ
      (hRows r hr).1 (hRows r hr).2.1 (hRows r hr).2.2.2 (hRow r (hQ hr))
  · intro p hp
    rw[hP'] at hp
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hp
    rw[hRow' r hr]
    have hRet':(D.rows r).card ≤ (2*(Nat.log 2 M+1))*μ*(W r).card:=by
      rw[D.row_card r (hQ hr),(hRows r hr).2.2.1]
      exact hMRet
    have H:=ww_actual_packet_rowCoarse n m q hβ₀ hβ₀₁ hB (D.rows r) (S r) (W r) hμ
      (hRows r hr).1 (hRows r hr).2.1 (hRows r hr).2.2.2 hRet' (hCoarse r (hQ hr))
    convert H using 1
    push_cast
    ring

theorem wwRowKT_one_le {d β Γ:ℝ}{V:Finset TubeLabel}(hd:0 < d)(hV:V.Nonempty)(hKT:wwRowKT d β Γ V):
    1 ≤ Γ:=by
  obtain ⟨T,hT⟩:=hV
  have H:=hKT (gridX d T) d le_rfl
  rw [div_self hd.ne',Real.one_rpow,mul_one] at H
  have hF:T∈V.filter (fun S=>|gridX d S-gridX d T| ≤ d):=Finset.mem_filter.mpr ⟨hT,by simpa using hd.le⟩
  have hC:1 ≤ (V.filter (fun S=>|gridX d S-gridX d T| ≤ d)).card:=Finset.card_pos.mpr ⟨T,hF⟩
  exact (by exact_mod_cast hC : (1:ℝ) ≤ _).trans H

theorem ww_actual_coarse_threshold (n m:ℕ){ρ η:ℝ}(hη:0 ≤ η)(hη1:η ≤ 1)(hρ:ρ ≤ (delta (n+m))^η):
    max ρ (delta m) ≤ (delta m)^η:=by
  have hd:delta (n+m) ≤ delta m:=by rw[delta_add];exact mul_le_of_le_one_left (delta_pos m).le (delta_le_one n)
  exact max_le (hρ.trans (Real.rpow_le_rpow (delta_pos _).le hd hη))
    (by simpa using Real.rpow_le_rpow_of_exponent_ge (delta_pos m) (delta_le_one m) hη1)

end
end R532.OS29
