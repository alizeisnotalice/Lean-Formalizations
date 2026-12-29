module
public import R532.ActualRWLemma411

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwClosed_corner_residual {δ:ℝ}(hδ:0<δ){p t:ℤ×ℤ}
    (hp:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (ht:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)(h:rwClosedSixIncidence δ δ p t):
    |(rwCellCorner δ p).2-(rwCellCorner δ t).1*(rwCellCorner δ p).1-(rwCellCorner δ t).2| ≤18*δ:=by
  have hB:=rwTube_closed_fine_plateau hδ ht hp h (rwCell_lower_mem hδ p)
  have hAbs : |((rwCellCorner δ p).2-(rwCellCorner δ t).1*(rwCellCorner δ p).1-(rwCellCorner δ t).2)/δ| <18:=by
    by_contra hh
    have hZ:rwFineBump (((rwCellCorner δ p).2-(rwCellCorner δ t).1*(rwCellCorner δ p).1-(rwCellCorner δ t).2)/δ)=0:=by
      apply rwFineBump.zero_of_le_dist
      simpa only [rwFineBump,Real.dist_eq,sub_zero] using le_of_not_gt hh
    have he:((rwCellCorner δ p).2-(rwCellCorner δ t).1*(rwCellCorner δ p).1-(rwCellCorner δ t).2)/δ=
        ((δ*p.2)-δ*((t.1:ℝ)*(δ*p.1)+(t.2:ℝ)))/δ:=by unfold rwCellCorner;congr 1;ring
    rw [he,hB] at hZ
    norm_num at hZ
  rw [abs_div,abs_of_pos hδ,div_lt_iff₀ hδ] at hAbs
  exact hAbs.le

theorem rwClosed_pair_residual {δ:ℝ}(hδ:0<δ){p q t:ℤ×ℤ}
    (hp:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hq:rwCell δ q⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (ht:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    (hpt:rwClosedSixIncidence δ δ p t)(hqt:rwClosedSixIncidence δ δ q t):
    |((rwCellCorner δ p).2-(rwCellCorner δ q).2)-
      (rwCellCorner δ t).1*((rwCellCorner δ p).1-(rwCellCorner δ q).1)| ≤36*δ:=by
  let a:=rwCellCorner δ t
  let b:=rwCellCorner δ p
  let c:=rwCellCorner δ q
  have H₁:=rwClosed_corner_residual hδ hp ht hpt
  have H₂:=rwClosed_corner_residual hδ hq ht hqt
  change |b.2-c.2-a.1*(b.1-c.1)| ≤36*δ
  rw [show b.2-c.2-a.1*(b.1-c.1)=(b.2-a.1*b.1-a.2)-(c.2-a.1*c.1-a.2) by ring]
  have H:=abs_add_le (b.2-a.1*b.1-a.2) (-(c.2-a.1*c.1-a.2))
  rw [←sub_eq_add_neg,abs_neg] at H
  exact H.trans (by linarith only [H₁,H₂])

theorem rwClosed_common_slope_bound {δ:ℝ}(hδ:0<δ){p q t u:ℤ×ℤ}
    (hp:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hq:rwCell δ q⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (ht:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)(hu:-1≤δ*u.1∧δ*((u.1:ℝ)+1)≤1)
    (hpt:rwClosedSixIncidence δ δ p t)(hqt:rwClosedSixIncidence δ δ q t)
    (hpu:rwClosedSixIncidence δ δ p u)(hqu:rwClosedSixIncidence δ δ q u)
    (hw:0<rwCornerDistance δ p q):
    |(t.1:ℝ)-(u.1:ℝ)| ≤144/rwCornerDistance δ p q:=by
  let w:=rwCornerDistance δ p q
  let x:ℝ:=(rwCellCorner δ p).1-(rwCellCorner δ q).1
  let y:ℝ:=(rwCellCorner δ p).2-(rwCellCorner δ q).2
  let a:ℝ:=δ*t.1
  let b:ℝ:=δ*u.1
  have ha:|a| ≤1:=abs_le.mpr ⟨ht.1,by dsimp[a];nlinarith only [ht.2,hδ]⟩
  have hb:|b| ≤1:=abs_le.mpr ⟨hu.1,by dsimp[b];nlinarith only [hu.2,hδ]⟩
  have hAB:|a-b| ≤2:=(norm_sub_le a b).trans (by simp only [Real.norm_eq_abs];linarith only [ha,hb])
  by_cases hNear:w≤72*δ
  · have H:|(t.1:ℝ)-(u.1:ℝ)| ≤2/δ:=by
      apply (le_div_iff₀ hδ).2
      convert hAB using 1
      dsimp[a,b]
      rw [←mul_sub,abs_mul,abs_of_pos hδ,mul_comm]
    exact H.trans ((div_le_div_iff₀ hδ hw).2 (by linarith only [hNear]))
  · have hE₁:|y-a*x| ≤36*δ:=rwClosed_pair_residual hδ hp hq ht hpt hqt
    have hE₂:|y-b*x| ≤36*δ:=rwClosed_pair_residual hδ hp hq hu hpu hqu
    have hY:|y| ≤ |x|+36*δ:=by
      have HH:=abs_add_le (y-a*x) (a*x)
      rw [sub_add_cancel,abs_mul] at HH
      have HH₂:=mul_le_mul_of_nonneg_right ha (abs_nonneg x)
      linarith only [HH,HH₂,hE₁]
    have hD:w≤ |x|+36*δ:=max_le (by linarith) hY
    have hX:w/2≤ |x|:=by linarith only [hD,lt_of_not_ge hNear]
    have H:|(a-b)*x| ≤72*δ:=by
      rw [show (a-b)*x=(y-b*x)-(y-a*x) by ring]
      have HH:=abs_add_le (y-b*x) (-(y-a*x))
      rw [←sub_eq_add_neg,abs_neg] at HH
      linarith only [HH,hE₁,hE₂]
    rw [abs_mul] at H
    have hSlope:|a-b| *w≤144*δ:=by
      have HH:=mul_le_mul_of_nonneg_left hX (abs_nonneg (a-b))
      nlinarith only [HH,H]
    apply (le_div_iff₀ hw).2
    apply le_of_mul_le_mul_left _ hδ
    change δ*(|(t.1:ℝ)-(u.1:ℝ)| *w)≤δ*144
    have hEq:δ*|(t.1:ℝ)-(u.1:ℝ)| =|a-b|:=by dsimp[a,b];rw [←mul_sub,abs_mul,abs_of_pos hδ]
    rw [←mul_assoc,hEq]
    simpa only [mul_comm δ] using hSlope

theorem rwClosed_same_slope_intercept {δ:ℝ}(hδ:0<δ){p t u:ℤ×ℤ}
    (hp:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (ht:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)(hu:-1≤δ*u.1∧δ*((u.1:ℝ)+1)≤1)
    (hpt:rwClosedSixIncidence δ δ p t)(hpu:rwClosedSixIncidence δ δ p u)(he:t.1=u.1):
    |(t.2:ℝ)-(u.2:ℝ)| ≤36:=by
  let a:=rwCellCorner δ t
  let b:=rwCellCorner δ u
  let p':=rwCellCorner δ p
  have hE:a.1=b.1:=by dsimp[a,b,rwCellCorner];rw [he]
  have H₁:|p'.2-a.1*p'.1-a.2| ≤18*δ:=rwClosed_corner_residual hδ hp ht hpt
  have H₂:|p'.2-b.1*p'.1-b.2| ≤18*δ:=rwClosed_corner_residual hδ hp hu hpu
  have H:|a.2-b.2| ≤36*δ:=by
    rw [show a.2-b.2=(p'.2-b.1*p'.1-b.2)-(p'.2-a.1*p'.1-a.2) by rw [hE];ring]
    have HH:=abs_add_le (p'.2-b.1*p'.1-b.2) (-(p'.2-a.1*p'.1-a.2))
    rw [←sub_eq_add_neg,abs_neg] at HH
    linarith only [HH,H₁,H₂]
  apply le_of_mul_le_mul_left _ hδ
  rw [show δ*|(t.2:ℝ)-(u.2:ℝ)| =|a.2-b.2| by dsimp[a,b,rwCellCorner];rw [←mul_sub,abs_mul,abs_of_pos hδ]]
  simpa only [mul_comm δ] using H

theorem rwInt_interval_count (V:Finset ℤ)(a:ℤ){r:ℝ}(hr:0≤r)
    (h:∀i∈V,|(i:ℝ)-(a:ℝ)| ≤r):
    (V.card:ℝ)≤2*r+3:=by
  let k:=⌈r⌉
  have hk:0 ≤ k:=by exact_mod_cast (show 0≤(k:ℝ) from hr.trans (Int.le_ceil r))
  have hLo:r≤(k:ℝ):=Int.le_ceil _
  have hHi:(k:ℝ)<r+1:=Int.ceil_lt_add_one _
  have hSub:V⊆Finset.Icc (a-k) (a+k):=by
    intro i hi
    obtain ⟨h₁,h₂⟩:=abs_le.mp ((h i hi).trans hLo)
    have h₁':(a:ℝ)-(k:ℝ) ≤ (i:ℝ) :=by linarith
    have h₂':(i:ℝ) ≤ (a:ℝ)+(k:ℝ) :=by linarith
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h₁',by exact_mod_cast h₂'⟩
  have hCard:(V.card:ℝ)≤(Finset.Icc (a-k) (a+k)).card:=by exact_mod_cast Finset.card_le_card hSub
  have hIcc:((Finset.Icc (a-k) (a+k)).card:ℝ)=2*(k:ℝ)+1:=by
    have H:=Int.card_Icc_of_le (a-k) (a+k) (show a-k≤a+k+1 by omega)
    exact_mod_cast (show ((Finset.Icc (a-k) (a+k)).card:ℤ)=2*k+1 by omega)
  rw [hIcc] at hCard
  linarith only [hCard,hHi]

end
end R532
