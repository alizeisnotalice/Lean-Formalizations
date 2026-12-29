module
public import R532.ActualWWDiscreteInputs

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

/-- Count actual preimages in a packet, not all cells in an enlarged box. -/
theorem ww_actual_packet_interval (n m:ℕ)(q:GridPoint)(V S W:Finset TubeLabel)(μ:ℕ)
    (hS:S⊆V)(hW:W=S.image (localTube n m q))
    (hμ:∀u∈W,(S.filter (fun T=>localTube n m q T=u)).card=μ)
    (a r:ℝ)(hr:delta m ≤ r):
    μ*(W.filter (fun T=>|gridX (delta m) T-a| ≤ r)).card ≤
      (V.filter (fun T=>|gridX (delta (n+m)) T-a| ≤ 2*r)).card:=by
  let f:=localTube n m q
  let W':=W.filter (fun T=>|gridX (delta m) T-a| ≤ r)
  let S':=S.filter (fun T=>f T∈W')
  have hi:S'.image f=W':=by
    ext z;constructor
    · intro hz;obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hT).2
    · intro hz
      have hzW: z∈W:=(Finset.mem_filter.mp hz).1
      rw [hW] at hzW
      obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hzW
      exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hT,hz⟩,rfl⟩
  have hFib:∀z∈W',(S'.filter (fun T=>f T=z)).card=μ:=by
    intro z hz
    rw [show S'.filter (fun T=>f T=z)=S.filter (fun T=>f T=z) by
      ext T; simp only [S',Finset.mem_filter];constructor
      · rintro ⟨⟨hT,_⟩,he⟩;exact ⟨hT,he⟩
      · rintro ⟨hT,he⟩;exact ⟨⟨hT,he.symm ▸ hz⟩,he⟩]
    exact hμ z (Finset.mem_filter.mp hz).1
  have hCard:S'.card=μ*W'.card:=by
    calc
      _=∑z∈S'.image f,(S'.filter (fun T=>f T=z)).card:=Finset.card_eq_sum_card_image _ _
      _=∑z∈W',μ:=by rw [hi];exact Finset.sum_congr rfl hFib
      _=_:=by simp [Nat.mul_comm]
  rw [←hCard]
  apply Finset.card_le_card
  intro T hT
  have H:=Finset.mem_filter.mp hT
  have H':= (Finset.mem_filter.mp H.2).2
  have hA:=localTube_slope_round n m q T
  apply Finset.mem_filter.mpr
  refine ⟨hS H.1,?_⟩
  rw [abs_le] at H' ⊢
  change 0 ≤ gridX (delta (n+m)) T-gridX (delta m) (f T) ∧ _ at hA
  constructor <;> linarith [hA.1,hA.2,H'.1,H'.2]

theorem ww_actual_packet_rowKT (n m:ℕ)(q:GridPoint){β Γ:ℝ}(hβ:0 ≤ β)(hβ1:β ≤ 1)
    (V S W:Finset TubeLabel){μ:ℕ}(hμ₀:0 < μ)
    (hS:S⊆V)(hW:W=S.image (localTube n m q))
    (hμ:∀u∈W,(S.filter (fun T=>localTube n m q T=u)).card=μ)
    (hV:wwRowKT (delta (n+m)) β Γ V):
    wwRowKT (delta m) β (2*Γ/((μ:ℝ)*(delta n)^β)) W:=by
  let d:=delta (n+m)
  let D:=delta n
  let h:=delta m
  have hD:0 < D:=delta_pos n
  have hh:0 < h:=delta_pos m
  have hd:0 < d:=delta_pos _
  have hdh:d=D*h:=delta_add n m
  have hdle:d ≤ h:=by rw[hdh];exact mul_le_of_le_one_left hh.le (delta_le_one n)
  have hμR:0 < (μ:ℝ):=by exact_mod_cast hμ₀
  have hΓ:0 ≤ Γ:=by
    have H:=hV 0 d le_rfl
    rw[div_self hd.ne',Real.one_rpow,mul_one] at H
    exact (Nat.cast_nonneg _).trans H
  intro a r hr
  have hr0:0 < r:=hh.trans_le hr
  have h2r:d ≤ 2*r:=by linarith[hdle,hr]
  have hCard:=ww_actual_packet_interval n m q V S W μ hS hW hμ a r hr
  have H: (μ:ℝ)*((W.filter (fun T=>|gridX h T-a| ≤ r)).card:ℝ) ≤ Γ*(2*r/d)^β:=by
    refine le_trans ?_ (hV a (2*r) h2r)
    exact_mod_cast hCard
  have hg:(2*r/d)^β ≤ 2* (r/h)^β / D^β:=by
    rw[show 2*r/d=2*(r/h)/D by rw[hdh];field_simp [hD.ne',hh.ne'] <;> ring,
      Real.div_rpow (by positivity) hD.le,Real.mul_rpow (by norm_num) (by positivity)]
    have h2:(2:ℝ)^β ≤ 2:=by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num:1 ≤ (2:ℝ)) hβ1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg hD.le _)
  have H':(μ:ℝ)*((W.filter (fun T=>|gridX h T-a| ≤ r)).card:ℝ) ≤ Γ*(2*(r/h)^β/D^β):=
    H.trans (mul_le_mul_of_nonneg_left hg hΓ)
  have hDP:0 < D^β:=Real.rpow_pos_of_pos hD _
  change ((W.filter (fun T=>|gridX h T-a| ≤ r)).card:ℝ) ≤ _
  calc
    _ ≤ Γ*(2*(r/h)^β/D^β)/(μ:ℝ):=by simpa only [mul_comm (μ:ℝ)] using (le_div_iff₀ hμR).2 (by simpa only [mul_comm (μ:ℝ)] using H')
    _=2*Γ/((μ:ℝ)*D^β)*(r/h)^β:=by field_simp [hDP.ne',hμR.ne'] <;> ring

theorem ww_actual_packet_rowCoarse (n m:ℕ)(q:GridPoint){ρ β C:ℝ}(hβ:0 ≤ β)(hβ1:β ≤ 1)(hC:0 ≤ C)
    (V S W:Finset TubeLabel){μ L:ℕ}(hμ₀:0 < μ)
    (hS:S⊆V)(hW:W=S.image (localTube n m q))
    (hμ:∀u∈W,(S.filter (fun T=>localTube n m q T=u)).card=μ)
    (hRet:V.card ≤ L*μ*W.card)(hV:wwRowCoarse ρ (delta (n+m)) β C V):
    wwRowCoarse (max ρ (delta m)) (delta m) β (2*C*L) W:=by
  let d:=delta (n+m)
  let h:=delta m
  intro a r hr
  have hh:=delta_pos m
  have hrh:h ≤ r:=(le_max_right ρ h).trans hr
  have hrρ:ρ ≤ r:=(le_max_left ρ h).trans hr
  have hr0:0 < r:=hh.trans_le hrh
  have h2r:ρ ≤ 2*r:=by linarith
  have hμR:0 < (μ:ℝ):=by exact_mod_cast hμ₀
  have hCard:=ww_actual_packet_interval n m q V S W μ hS hW hμ a r hrh
  have H:(μ:ℝ)*((W.filter (fun T=>|gridX h T-a| ≤ r)).card:ℝ) ≤ C*(2*r)^β*V.card:=by
    refine le_trans ?_ (hV a (2*r) h2r)
    exact_mod_cast hCard
  have h₂:(2*r)^β ≤ 2*r^β:=by
    rw[Real.mul_rpow (by norm_num) hr0.le]
    have h':(2:ℝ)^β ≤ 2:=by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num:1 ≤ (2:ℝ)) hβ1
    exact mul_le_mul_of_nonneg_right h' (Real.rpow_nonneg hr0.le _)
  have hRetR:(V.card:ℝ) ≤ L*μ*W.card:=by exact_mod_cast hRet
  have H':(μ:ℝ)*((W.filter (fun T=>|gridX h T-a| ≤ r)).card:ℝ) ≤ C*(2*r^β)*((L:ℝ)*μ*W.card):=
    H.trans (mul_le_mul (mul_le_mul_of_nonneg_left h₂ hC) hRetR (Nat.cast_nonneg _) (by positivity))
  apply (le_of_mul_le_mul_left ?_ hμR)
  calc
    _ ≤ C*(2*r^β)*((L:ℝ)*μ*W.card):=H'
    _=_:=by ring

end
end R532.OS29
