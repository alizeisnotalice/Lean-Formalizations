module
public import R532.ActualRWProp46Large

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual integer cell coordinate bound for grid cells meeting a
Euclidean ball. The grid need not be bounded or have positive indices. -/
theorem rwGridMeeting_coordinate {w r x z:ℝ}(hw:0< w){J:ℕ}(hr:r≤(J:ℝ)*w){a:ℤ}
    (hx:x∈Ico (w*a) (w*((a:ℝ)+1)))(hDist:|x-z|< r):
    ⌊z/w⌋-(J:ℤ)-1≤ a ∧ a<⌊z/w⌋+(J:ℤ)+2:= by
  let b:=⌊z/w⌋
  have hB:(b:ℝ)≤ z/w:= Int.floor_le _
  have hB':z/w<(b:ℝ)+1:= Int.lt_floor_add_one _
  have hZ:w*b≤ z:= by
    have HH:= (le_div_iff₀ hw).1 hB
    simpa only [mul_comm] using HH
  have hZ':z< w*((b:ℝ)+1):= by
    have HH:= (div_lt_iff₀ hw).1 hB'
    simpa only [mul_comm] using HH
  obtain ⟨hL,hR⟩:= abs_lt.mp hDist
  have hLo:w*((b:ℝ)-(J:ℝ)-1)≤ w*a:= by nlinarith only [hZ,hx.2,hL,hr]
  have hHi:w*a< w*((b:ℝ)+(J:ℝ)+2):= by nlinarith only [hZ',hx.1,hR,hr,hw]
  have hLo':(b:ℝ)-(J:ℝ)-1≤(a:ℝ):= le_of_mul_le_mul_left hLo hw
  have hHi':(a:ℝ)<(b:ℝ)+(J:ℝ)+2:= lt_of_mul_lt_mul_left hHi hw.le
  exact ⟨by exact_mod_cast hLo',by exact_mod_cast hHi'⟩

theorem rwGridMeeting_card {w r:ℝ}(hw:0< w)(J:ℕ)(hr:r≤(J:ℝ)*w)
    (P:Finset (ℤ×ℤ))(z:ℂ):
    (rwMeetingCells P w r z).card≤(2*J+3)^2:= by
  let u:ℤ:=⌊z.re/w⌋
  let v:ℤ:=⌊z.im/w⌋
  let B:= Finset.Ico (u-(J:ℤ)-1) (u+(J:ℤ)+2) ×ˢ Finset.Ico (v-(J:ℤ)-1) (v+(J:ℤ)+2)
  have hSub:rwMeetingCells P w r z⊆B:= by
    intro p hp
    obtain ⟨hpP,_,⟨x,hx,rfl⟩,hy⟩:= Finset.mem_filter.mp hp
    have hDist:‖rwComplexPoint x-z‖< r:= by simpa only [Metric.mem_ball,dist_eq_norm] using hy
    have h₁:|x.1-z.re|< r:=(Complex.abs_re_le_norm (rwComplexPoint x-z)).trans_lt hDist
    have h₂:|x.2-z.im|< r:=(Complex.abs_im_le_norm (rwComplexPoint x-z)).trans_lt hDist
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr (rwGridMeeting_coordinate hw hr hx.1 h₁),
      Finset.mem_Ico.mpr (rwGridMeeting_coordinate hw hr hx.2 h₂)⟩
  have hB:B.card=(2*J+3)^2:= by
    unfold B
    rw [Finset.card_product,Int.card_Ico,Int.card_Ico]
    have hU:u+(J:ℤ)+2-(u-(J:ℤ)-1)=((2*J+3:ℕ):ℤ):= by push_cast;ring
    have hV:v+(J:ℤ)+2-(v-(J:ℤ)-1)=((2*J+3:ℕ):ℤ):= by push_cast;ring
    rw [hU,hV,Int.toNat_natCast,sq]
  exact (Finset.card_le_card hSub).trans_eq hB

/-- Extending the true small-scale Katz–Tao condition when rounding a
separating dyadic scale to a nearby larger dyadic scale. Only the
explicit bounded number of original physical parent cells is used. -/
theorem rwLocalKatzTao_round {δ Δ Δ' s K:ℝ}{V:ℕ}(hδ:0<δ)(hV:0< V)
    (hD:(V:ℝ)*δ=Δ)(hDδ:δ≤Δ)(hDD:Δ≤Δ')
    (hs:0≤ s)(hK:0≤ K)(J:ℕ)(hJ:Δ'≤(J:ℝ)*Δ)
    (P:Finset (ℤ×ℤ))(hP:rwLocalKatzTaoCount P δ Δ s K):
    rwLocalKatzTaoCount P δ Δ' s ((2*J+3:ℕ)^2*K):= by
  have hΔ:0<Δ:= hδ.trans_le hDδ
  intro z r hr hr'
  by_cases h:r≤Δ
  · exact (hP z r hr h).trans (by
      have hPow:1≤((2*J+3:ℕ)^2:ℝ):= by exact_mod_cast (show 1≤(2*J+3)^2 from Nat.succ_le_of_lt (by positivity))
      have hC:= mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow hK)
        (Real.rpow_nonneg (div_nonneg (hδ.le.trans hr) hδ.le) s)
      simpa only [one_mul] using hC)
  let X:= rwMeetingCells P δ r z
  let Q:= rwMeetingCells (P.image (rwParent V)) Δ r z
  have hMap:(↑X:Set (ℤ×ℤ)).MapsTo (rwParent V) Q:= by
    intro p hp
    obtain ⟨hpP,_,⟨x,hx,rfl⟩,hBall⟩:= Finset.mem_filter.mp hp
    have hxPar:x∈rwCell Δ (rwParent V p):= by rw [←hD];exact rwCell_parent hδ hV p hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP,⟨rwComplexPoint x,Set.mem_image_of_mem _ hxPar,hBall⟩⟩
  have hLocal(q:ℤ×ℤ)(hq:q∈Q):
      ((X.filter (fun p=> rwParent V p= q)).card:ℝ)≤ K*(Δ/δ)^s:= by
    let m:= rwComplexPoint (Δ*q.1+Δ/2,Δ*q.2+Δ/2)
    have hSub:X.filter (fun p=> rwParent V p= q)⊆rwMeetingCells P δ Δ m:= by
      intro p hp
      obtain ⟨hpX,hpq⟩:= Finset.mem_filter.mp hp
      have hpP: p∈P:=(Finset.mem_filter.mp hpX).1
      have hx:= rwCell_lower_mem hδ p
      have hxPar:rwCellCorner δ p∈rwCell Δ q:= by rw [←hpq,←hD];exact rwCell_parent hδ hV p hx
      have hxPar':rwCellCorner δ p∈Icc (Δ*q.1) (Δ*q.1+Δ) ×ˢ Icc (Δ*q.2) (Δ*q.2+Δ):=
        ⟨⟨hxPar.1.1,by linarith [hxPar.1.2]⟩,⟨hxPar.2.1,by linarith [hxPar.2.2]⟩⟩
      exact Finset.mem_filter.mpr ⟨hpP,⟨rwComplexPoint (rwCellCorner δ p),Set.mem_image_of_mem _ hx,
        rwSquare_center_ball hΔ (Δ*q.1,Δ*q.2) _ hxPar'⟩⟩
    exact (by exact_mod_cast Finset.card_le_card hSub : (_:ℝ)≤ _).trans (hP m Δ hDδ le_rfl)
  have hQ:Q.card≤(2*J+3)^2:= rwGridMeeting_card hΔ J (hr'.trans hJ) _ z
  have hX:(X.card:ℝ)≤(Q.card:ℝ)*(K*(Δ/δ)^s):= by
    rw [Finset.card_eq_sum_card_fiberwise hMap,Nat.cast_sum]
    exact (Finset.sum_le_sum hLocal).trans_eq (by simp [nsmul_eq_mul])
  have hQ':(Q.card:ℝ)≤((2*J+3)^2:ℕ):= by exact_mod_cast hQ
  have hPow:(Δ/δ)^s≤(r/δ)^s:= Real.rpow_le_rpow (div_nonneg hΔ.le hδ.le)
    (div_le_div_of_nonneg_right (le_of_not_ge h) hδ.le) hs
  exact hX.trans ((mul_le_mul hQ' (mul_le_mul_of_nonneg_left hPow hK)
    (by positivity) (by positivity)).trans_eq (by push_cast;ring))

end
end R532
