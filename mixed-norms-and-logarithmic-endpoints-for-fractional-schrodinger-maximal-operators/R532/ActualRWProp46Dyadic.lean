module
public import R532.ActualRWProp46FinalAlgebra

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 8000000

def rwLargeBallGrowth (P:Finset (ℤ×ℤ))(δ Δ t C:ℝ):Prop:=
  ∀z:ℂ,∀r:ℝ,Δ≤ r→ r≤1→((rwMeetingCells P δ r z).card:ℝ)≤ C*r^t*P.card

theorem rwLarge_parent_count {δ Δ w t C:ℝ}{V:ℕ}(hδ:0<δ)(hV:0< V)
    (hW:(V:ℝ)*δ= w)(hLow:Δ≤ w)(h1:w≤1)
    (P:Finset (ℤ×ℤ))(hP:rwLargeBallGrowth P δ Δ t C)(q:ℤ×ℤ):
    ((P.filter (fun p=> rwParent V p= q)).card:ℝ)≤ C*w^t*P.card:= by
  have hw:0< w:= by rw [←hW];positivity
  let z:= rwComplexPoint (w*q.1+w/2,w*q.2+w/2)
  have hSub:P.filter (fun p=> rwParent V p= q)⊆rwMeetingCells P δ w z:= by
    intro p hp
    obtain ⟨hpP,hpq⟩:= Finset.mem_filter.mp hp
    have hx:= rwCell_lower_mem hδ p
    have hPar:rwCellCorner δ p∈rwCell w q:= by rw [←hpq,←hW];exact rwCell_parent hδ hV p hx
    have hCl:rwCellCorner δ p∈Icc (w*q.1) (w*q.1+w) ×ˢ Icc (w*q.2) (w*q.2+w):=
      ⟨⟨hPar.1.1,by linarith [hPar.1.2]⟩,⟨hPar.2.1,by linarith [hPar.2.2]⟩⟩
    exact Finset.mem_filter.mpr ⟨hpP,⟨rwComplexPoint (rwCellCorner δ p),Set.mem_image_of_mem _ hx,
      rwSquare_center_ball hw (w*q.1,w*q.2) _ hCl⟩⟩
  exact (by exact_mod_cast Finset.card_le_card hSub : (_:ℝ)≤ _).trans (hP z w hLow h1)

theorem rwScale_refinementLoss_poly (N:ℕ){s C:ℝ}(D:RWNiceData (rwScale 2 N) s 0 C):
    (rwRefinementLoss D.R.card:ℝ)≤(8*((N:ℝ)+1))^5:= by
  have hδ:= rwScale_pos (by norm_num : 0<(2:ℕ)) N
  have hN:= rwScale_total_width (by norm_num : 1≤(2:ℕ)) N
  have hCard:= rwPhysical_relation_card_bound hδ hN D.P D.R D.points_unit D.incidence D.slope
  have H:= rwRefinementLoss_log_bound (show 0<2^N by positivity) hCard
  push_cast at H
  rw [Real.logb_pow,show Real.logb 2 2=1 by unfold Real.logb;exact div_self (ne_of_gt (Real.log_pos (by norm_num))),mul_one,add_comm 1] at H
  exact H

/-- Original RW Proposition 4.6, with a stronger nine-epsilon exponent
for small reciprocal integer epsilon, dyadic physical separation,
exact rows, and fixed scale-independent density multipliers. -/
theorem rw_actual_prop46_dyadic (e:ℕ)(he:32≤ e){C₀ K₀:ℝ}(hC₀:1≤ C₀)(hK₀:1≤ K₀):
    let η:ℝ:=1/(e:ℝ)
    ∃c:ℝ,0< c∧∃N₀:ℕ,∀N≥ N₀,∀M≤ N,∀s C K:ℝ,0≤ s→ s≤1→1≤ C→1≤ K→
      let δ:= rwScale 2 N
      let Δ:= rwScale 2 M
      C≤ C₀*δ^(-η^2)→ K≤ K₀*δ^(-η^2)→∀D:RWNiceData δ s 0 C,
      rwLargeBallGrowth D.P δ Δ (2-s) C→ rwLocalKatzTaoCount D.P δ Δ s K→
      (∀p∈D.P,rwBallDensity (rwTubeRow D.R p) δ s K)→
      c*δ^(9*η)*rwProp46Minimum D.P.card D.M δ≤(D.R.image Prod.snd).card:= by
  dsimp only
  let η:ℝ:=1/(e:ℝ)
  let n:= e*16
  have he0:0< e:= by omega
  have hn:0< n:= by dsimp[n];positivity
  have hη:0<η:= by dsimp[η];positivity
  obtain ⟨A,Cstar,hA,hCstar,HC⟩:= rw_actual_prop46_central e he0
  let J:=2^n
  let F:ℝ:=((2*J+3:ℕ)^2:ℕ)
  have hF:1≤ F:= by dsimp[F];exact_mod_cast (Nat.succ_le_of_lt (show 0<(2*J+3)^2 by positivity))
  obtain ⟨N₀,H₀⟩:= rwProp46_power_controls e he hA hC₀ (one_le_mul_of_one_le_of_one_le hF hK₀)
  let c:=1/(1+(2:ℝ)^(2*n)+Real.sqrt Cstar)
  have hc:0< c:= by dsimp[c];positivity
  have hc1:c≤1:= by dsimp[c];apply (div_le_iff₀ (by positivity)).2;linarith [Real.sqrt_nonneg Cstar,show 0≤(2:ℝ)^(2*n) by positivity]
  have hc2:c*Real.sqrt Cstar≤1:= by dsimp[c];rw [div_mul_eq_mul_div];apply (div_le_iff₀ (by positivity)).2;linarith [show 0≤(2:ℝ)^(2*n) by positivity]
  have hc3:c*(2:ℝ)^(2*n)≤1:= by dsimp[c];rw [div_mul_eq_mul_div];apply (div_le_iff₀ (by positivity)).2;linarith [Real.sqrt_nonneg Cstar]
  refine ⟨c,hc,N₀,?_⟩
  intro N hN M hMN s C K hs0 hs1 hC hK hCb hKb D hLarge hLocal hTG
  let δ:=rwScale 2 N
  let Δ:=rwScale 2 M
  let H:= M/n
  let M':= H*n
  let Δ':= rwScale 2 M'
  let V:=2^(N-M)
  let V':=2^(N-M')
  let K':= F*K
  let L:= rwRefinementLoss D.R.card
  have hM':M'≤ M:= Nat.div_mul_le_self _ _
  have hM'gap:M< M'+n:= by have HH:= Nat.mod_lt M hn;have HH' := Nat.mod_add_div M n;dsimp[M',H];nlinarith
  have hM'N:M'≤ N:= hM'.trans hMN
  have hδ:0<δ:= rwScale_pos (by norm_num) N
  have hδ1:δ≤1:= rwScale_le_one (by norm_num) N
  have hD:0<Δ:= rwScale_pos (by norm_num) M
  have hD':0<Δ':= rwScale_pos (by norm_num) M'
  have hScale:(V:ℝ)*δ=Δ:= rwScale_two_coarse_factor hMN
  have hScale':(V':ℝ)*δ=Δ':= rwScale_two_coarse_factor hM'N
  have hCoarse:((2^(M-M'):ℕ):ℝ)*Δ=Δ':= rwScale_two_coarse_factor hM'
  have hDD:Δ≤Δ':= by
    rw [←hCoarse];simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show 1≤((2^(M-M'):ℕ):ℝ) by exact_mod_cast (Nat.succ_le_of_lt (show 0<2^(M-M') by positivity))) hD.le
  have hδD:δ≤Δ:= by
    rw [←hScale];simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1≤(V:ℝ) by exact_mod_cast (show 0< V by dsimp[V];positivity)) hδ.le
  have hRatio:Δ'≤(J:ℝ)*Δ:= by
    rw [←hCoarse]
    exact mul_le_mul_of_nonneg_right (by dsimp[J];exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0<2) (show M-M'≤ n by omega)) hD.le
  have hK':1≤ K':= one_le_mul_of_one_le_of_one_le hF hK
  have hKb':K'≤(F*K₀)*δ^(-η^2):= by dsimp[K'];exact (mul_le_mul_of_nonneg_left hKb (zero_le_one.trans hF)).trans_eq (by ring)
  have hL:1≤ L:=(by omega : 1≤ Nat.log 2 D.R.card+1).trans (rwRefinementLoss_ge_log _)
  obtain ⟨hCap,hQ,hH⟩:= H₀ N hN L hL (rwScale_refinementLoss_poly N D) C K' hC hK' hCb hKb'
  have hLocal':rwLocalKatzTaoCount D.P δ Δ' s K':=by
    simpa only [K',F,Nat.cast_pow] using rwLocalKatzTao_round hδ (show 0<V by dsimp[V];positivity)
      hScale hδD hDD hs0 (zero_le_one.trans hK) J hRatio D.P hLocal
  have hTG':∀p∈D.P,rwBallDensity (rwTubeRow D.R p) δ s K':= by
    intro p hp z r hr hr1
    have hKK:K≤ K':= by dsimp[K'];simpa only [one_mul] using mul_le_mul_of_nonneg_right hF (zero_le_one.trans hK)
    exact (hTG p hp z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKK (Real.rpow_nonneg (hδ.le.trans hr) _)) (Nat.cast_nonneg _))
  have hMin:0≤ rwProp46Minimum D.P.card D.M δ:= rwProp46_minimum_nonnegative (Nat.cast_nonneg _) (Nat.cast_nonneg _) hδ.le
  by_cases hCentral:4*η*(N:ℝ)≤(M':ℝ)
  · have hLarge':∀U:ℕ,0< U→Δ'*U≤1→∀q:ℤ×ℤ,
      ((D.P.filter (fun p=> rwParent (V'*U) p= q)).card:ℝ)≤ C*(Δ'*U)^(2-s)*D.P.card:= by
      intro U hU hWidth q
      have hWidthEq:((V'*U:ℕ):ℝ)*δ=Δ'*U:= by push_cast;rw [mul_assoc, mul_comm (U:ℝ),←mul_assoc,hScale']
      have hLow:Δ≤Δ'*U:= hDD.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1≤(U:ℝ) by exact_mod_cast hU) hD'.le)
      exact rwLarge_parent_count hδ (Nat.mul_pos (by dsimp[V'];positivity) hU) hWidthEq hLow hWidth D.P hLarge q
    have HH:= HC 16 H N hM'N s (2-s) C K' hs0 hs1 hC hK' (by linarith) D L hL (by rfl) hLarge' hLocal' hTG' (hCap H hCentral)
    let Q:=2*(8*(L:ℝ)^(4*n+5))*(L:ℝ)*(⌈1200*K'^2*(N+1)*(L:ℝ)^(3*n+3)⌉₊:ℝ)
    have hQp:0< Q:= by dsimp[Q];positivity
    have Hfinal:= rwProp46_central_finish hδ hδ1 hη
      (show 0<(D.P.card:ℝ) by exact_mod_cast Finset.card_pos.mpr D.P_nonempty)
      (show 0<(D.M:ℝ) by exact_mod_cast D.M_pos) hQp hQ hCstar hc hc1 hc2 HH
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : 4*η≤9*η)) hc.le) hMin).trans Hfinal
  · have Hlarge:= rw_actual_prop46_large N M hMN hs0 hs1 hK D hLocal hTG
    have hKK:K≤ K':= by dsimp[K'];simpa only [one_mul] using mul_le_mul_of_nonneg_right hF (zero_le_one.trans hK)
    have hH':2400*K^2*(N+1)≤δ^(-η):=by
      apply le_trans _ hH
      gcongr
    have hExp:(2*(M:ℝ))≤2*n+8*η*N:= by
      have hh:(M:ℝ)<(M':ℝ)+n:= by exact_mod_cast hM'gap
      linarith [lt_of_not_ge hCentral]
    have hPexp:(2:ℝ)^(2*M)≤(2:ℝ)^(2*n)*δ^(-8*η):= by
      rw [←Real.rpow_natCast (2:ℝ) (2*M),←Real.rpow_natCast (2:ℝ) (2*n),rwScale_rpow,←Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast;linarith
    have hDen:0<2400*K^2*(N+1)*(2:ℝ)^(2*M):= by positivity
    refine (le_trans ?_ Hlarge)
    apply (le_div_iff₀ hDen).2
    have hmin:rwProp46Minimum D.P.card D.M δ≤(D.P.card:ℝ)*D.M:= min_le_left _ _
    calc
      _≤ c*δ^(9*η)*((D.P.card:ℝ)*D.M)*(δ^(-η)*((2:ℝ)^(2*n)*δ^(-8*η))):= by gcongr
      _=(c*(2:ℝ)^(2*n))*((D.P.card:ℝ)*D.M):= by
        rw [show c*δ^(9*η)*((D.P.card:ℝ)*D.M)*(δ^(-η)*((2:ℝ)^(2*n)*δ^(-8*η)))=
          (c*(2:ℝ)^(2*n))*((D.P.card:ℝ)*D.M)*(δ^(9*η)*δ^(-η)*δ^(-8*η)) by ring,
          ←Real.rpow_add hδ,←Real.rpow_add hδ,show 9*η+-η+-8*η=0 by ring,Real.rpow_zero,mul_one]
      _≤ _:= by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc3 (by positivity : 0≤(D.P.card:ℝ)*D.M)

end
end R532
