module
public import R532.ActualRWBallNice
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwUnit_indices {δ:ℝ}(hδ:0<δ){N:ℕ}(hN:δ*N=1){p:ℤ×ℤ}
    (hP:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1):
    p∈Finset.Ico (0:ℤ) (N:ℤ) ×ˢ Finset.Ico (0:ℤ) (N:ℤ):=by
  have H:=hP (rwCell_lower_mem hδ p)
  have h(k:ℤ)(hk:δ*k∈Ico (0:ℝ) 1):k∈Finset.Ico (0:ℤ) (N:ℤ):=by
    have h0:0≤(k:ℝ):=nonneg_of_mul_nonneg_right hk.1 hδ
    have h1:(k:ℝ)<(N:ℝ):=lt_of_mul_lt_mul_left (by simpa only [hN] using hk.2) hδ.le
    exact Finset.mem_Ico.mpr ⟨by exact_mod_cast h0,by exact_mod_cast h1⟩
  exact Finset.mem_product.mpr ⟨h p.1 H.1,h p.2 H.2⟩

theorem rwTube_indices {δ:ℝ}(hδ:0<δ){N:ℕ}(hN:δ*N=1){p t:ℤ×ℤ}
    (hP:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hT:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)(hInc:rwIncident δ p t):
    t∈Finset.Ico (-(N:ℤ)) (N:ℤ) ×ˢ Finset.Ico (-(N:ℤ)) (2*(N:ℤ)):=by
  obtain ⟨z,⟨q,hq,rfl⟩,u,hu,hLine⟩:=hInc
  have hq₀:=hP hq
  have ha:|u.1|≤1:=abs_le.mpr ⟨hT.1.trans hu.1.1,hu.1.2.le.trans hT.2⟩
  have hX:0≤q.1:=hq₀.1.1
  have hX1:q.1<1:=hq₀.1.2
  have hY:0≤q.2:=hq₀.2.1
  have hY1:q.2<1:=hq₀.2.2
  have hProd:|u.1*q.1|<1:=by
    rw [abs_mul,abs_of_nonneg hX]
    exact (mul_le_mul_of_nonneg_right ha hX).trans_lt (by simpa using hX1)
  have hU: -1<u.2∧u.2<2:=by
    change q.2=u.1*q.1+u.2 at hLine
    obtain ⟨hL,hR⟩:=abs_lt.mp hProd
    exact ⟨by linarith only [hLine,hY,hR],by linarith only [hLine,hY1,hL]⟩
  have hA0:-(N:ℝ)≤(t.1:ℝ):=le_of_mul_le_mul_left (by nlinarith only [hN,hT.1]) hδ
  have hA1:(t.1:ℝ)<(N:ℝ):=lt_of_mul_lt_mul_left (by nlinarith only [hN,hT.2,hδ]) hδ.le
  have hB0:-(N:ℝ)<(t.2:ℝ)+1:=lt_of_mul_lt_mul_left
    (by nlinarith only [hN,hu.2.2,hU.1]) hδ.le
  have hB0':-(N:ℤ)<t.2+1:=by exact_mod_cast hB0
  have hB1:(t.2:ℝ)<2*(N:ℝ):=lt_of_mul_lt_mul_left
    (by nlinarith only [hN,hu.2.1,hU.2]) hδ.le
  exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by exact_mod_cast hA0,by exact_mod_cast hA1⟩,
    Finset.mem_Ico.mpr ⟨by omega,by exact_mod_cast hB1⟩⟩

theorem rwPhysical_relation_card_bound {δ:ℝ}(hδ:0<δ){N:ℕ}(hN:δ*N=1)
    (P:Finset (ℤ×ℤ))(R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hInc:∀x∈R,x.1∈P∧rwIncident δ x.1 x.2)
    (hT:∀t∈R.image Prod.snd,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1):
    R.card≤6*N^4:=by
  let A:=Finset.Ico (0:ℤ) (N:ℤ) ×ˢ Finset.Ico (0:ℤ) (N:ℤ)
  let B:=Finset.Ico (-(N:ℤ)) (N:ℤ) ×ˢ Finset.Ico (-(N:ℤ)) (2*(N:ℤ))
  have hSub:R⊆A×ˢB:=by
    intro x hx
    obtain ⟨hp,hi⟩:=hInc x hx
    exact Finset.mem_product.mpr ⟨rwUnit_indices hδ hN (hP x.1 hp),
      rwTube_indices hδ hN (hP x.1 hp) (hT x.2 (Finset.mem_image_of_mem _ hx)) hi⟩
  have hA:A.card=N^2:=by
    simp [A,Finset.card_product,Int.card_Ico,sq]
  have hB:B.card=6*N^2:=by
    unfold B
    rw [Finset.card_product,Int.card_Ico,Int.card_Ico]
    rw [show (N:ℤ)- - (N:ℤ)=(2*N:ℕ) by push_cast;ring,
      show 2*(N:ℤ)- - (N:ℤ)=(3*N:ℕ) by push_cast;ring]
    change (2*N)*(3*N)=6*N^2
    ring
  exact (Finset.card_le_card hSub).trans_eq (by rw [Finset.card_product,hA,hB];ring)

theorem rwRefinementLoss_log_bound {N R:ℕ}(hN:0<N)(hR:R≤6*N^4):
    (rwRefinementLoss R:ℝ)≤(8*(1+Real.logb 2 (N:ℝ)))^5:=by
  have hN':0<(N:ℝ):=by exact_mod_cast hN
  have hR₁:=Nat.log_mono_right (b:=2) hR
  have hR₂:((Nat.log 2 R:ℕ):ℝ)≤((Nat.log 2 (6*N^4):ℕ):ℝ):=by exact_mod_cast hR₁
  have H:=Real.natLog_le_logb (6*N^4) 2
  have hLog:Real.logb 2 ((6*N^4:ℕ):ℝ)≤3+4*Real.logb 2 N:=by
    push_cast
    rw [Real.logb_mul (by norm_num : (6:ℝ)≠0) (pow_ne_zero _ hN'.ne'),Real.logb_pow]
    have H₁:Real.logb 2 (6:ℝ)≤3:=by
      exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<6)).2 (by norm_num [Real.rpow_natCast])
    norm_num
    linarith only [H₁]
  have hLast:2*((Nat.log 2 R:ℝ)+1)≤8*(1+Real.logb 2 (N:ℝ)):=by
    have HH:=hR₂.trans (H.trans hLog)
    linarith only [HH]
  unfold rwRefinementLoss
  push_cast
  exact pow_le_pow_left₀ (by positivity) hLast _

end
end R532
