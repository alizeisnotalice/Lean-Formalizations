module
public import R532.ActualRWProp46Refinement

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwScale_pow_two (H n:ℕ):rwScale (2^H) n= rwScale 2 (H*n):= by
  unfold rwScale
  push_cast
  rw [pow_mul]

theorem rwAligned_strong_scale {e l H N:ℕ}(he:0< e)(hN:H*(e*l)≤ N)
    {j:ℕ}(hj:j≤ e):
    let M:= H*(e*l)
    let E:= rwSemiWellRoundedSchedule M e he
    let k:= l*(e-j)
    k≤ e*l ∧ 2^(N-M)*(2^H)^k=2^(N-E.d j)∧
      (((2^H)^k:ℕ):ℝ)*rwScale 2 M= rwScale 2 (E.d j):= by
  dsimp only
  let M:= H*(e*l)
  let E:= rwSemiWellRoundedSchedule M e he
  let k:= l*(e-j)
  have hM:e∣M:=⟨H*l,by dsimp[M];ring⟩
  have hDiv:M/e= H*l:= by
    rw [show M= e*(H*l) by dsimp[M];ring,Nat.mul_div_cancel_left _ he]
  have hD:E.d j= H*l*j:= by rw [rwSemiWellRounded_scale_exact he hM,hDiv]
  have hk:k≤ e*l:= by dsimp[k];nlinarith only [Nat.mul_le_mul_left l (show e-j≤ e by omega)]
  have heq:H*k+E.d j= M:= by
    rw [hD]
    dsimp[k,M]
    have HJ:e-j+j= e:= Nat.sub_add_cancel hj
    calc
      _= H*l*(e-j+j):= by ring
      _= _:= by rw [HJ];ring
  have hDle:E.d j≤ M:= by omega
  refine ⟨hk,?_,?_⟩
  · rw [←pow_mul,←pow_add]
    congr 1
    change N-M+H*k=N-E.d j
    change M≤N at hN
    omega
  · rw [←pow_mul]
    have he':H*k= M-E.d j:= by omega
    rw [he']
    exact rwScale_two_coarse_factor hDle

theorem rwWeightTotal_one (P:Finset (ℤ×ℤ)):rwWeightTotal P (fun _=>1)= P.card:= by
  simp [rwWeightTotal]

theorem rwUniformAt_mass_one (P:Finset (ℤ×ℤ))(V:ℕ)(hU:rwUniformAt P V):
    ∃b:ℕ,0< b∧∀q∈P.image (rwParent V),rwWeightedParentMass P (fun _=>1) V q=(b:ℝ):= by
  obtain ⟨b,hb,hU⟩:= hU
  refine ⟨b,hb,?_⟩
  intro q hq
  simp only [rwWeightedParentMass,Finset.sum_const,nsmul_eq_mul,mul_one,hU q hq]

/-- Actual unit-weight strong-lemma input on aligned physical scales,
with the exact schedule from the original RW Lemma 5.1. -/
def rwAlignedStrongPoints (e l H N:ℕ)(he:0< e)(hN:H*(e*l)≤ N)
    (P:Finset (ℤ×ℤ))(hP:P.Nonempty)
    (hBox:∀p∈P,rwCell (rwScale 2 N) p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hSep:rwCoarseSeparated P (rwScale 2 (H*(e*l))) (2^(N-H*(e*l))))
    (hU:∀k≤ e*l,rwUniformAt P (2^(N-H*(e*l))*(2^H)^k)):
    RWSemiWellPoints (H*(e*l)) ((H*(e*l)+e-1)/e) N (rwSemiWellRoundedSchedule (H*(e*l)) e he) 1 where
  P:= P
  v:= fun _=>1
  nonempty:= hP
  positive:= fun _ _=> by norm_num
  fine:= hN
  box:= hBox
  separated:= hSep
  uniformUpper:= by
    intro j hj q hq
    obtain ⟨hk,hV,hW⟩:= rwAligned_strong_scale (l:= l) (H:= H) he hN hj
    obtain ⟨b,hb,hB⟩:= rwUniformAt_mass_one P _ (hU (l*(e-j)) hk)
    rw [hV] at hB
    have hF:(rwSemiParents N ((rwSemiWellRoundedSchedule (H*(e*l)) e he).d j) P).Nonempty:= hP.image _
    have hRatio:∀q∈rwSemiParents N ((rwSemiWellRoundedSchedule (H*(e*l)) e he).d j) P,
        ∀r∈rwSemiParents N ((rwSemiWellRoundedSchedule (H*(e*l)) e he).d j) P,
          rwSemiMass N ((rwSemiWellRoundedSchedule (H*(e*l)) e he).d j) P (fun _=>1) q≤
            1*rwSemiMass N ((rwSemiWellRoundedSchedule (H*(e*l)) e he).d j) P (fun _=>1) r:= by
      intro p hp r hr
      unfold rwSemiMass
      rw [hB p hp,hB r hr,one_mul]
    have hMass:= rwSemiWell_uniform_from_ratio _ _ hF
      (fun p hp=> rwParentMass_nonnegative P (fun _=>1) (fun _ _=> zero_le_one) _ p) (by norm_num) hRatio q hq
    simp only [rwSemiParents] at hMass
    rw [rwParentMass_total] at hMass
    exact hMass.1
  uniformLower:= by
    intro j hj q hq
    obtain ⟨hk,hV,hW⟩:= rwAligned_strong_scale (l:= l) (H:= H) he hN hj
    obtain ⟨b,hb,hB⟩:= rwUniformAt_mass_one P _ (hU (l*(e-j)) hk)
    rw [hV] at hB
    have hF:(rwSemiParents N ((rwSemiWellRoundedSchedule (H*(e*l)) e he).d j) P).Nonempty:= hP.image _
    have hRatio:∀q∈rwSemiParents N ((rwSemiWellRoundedSchedule (H*(e*l)) e he).d j) P,
        ∀r∈rwSemiParents N ((rwSemiWellRoundedSchedule (H*(e*l)) e he).d j) P,
          rwSemiMass N ((rwSemiWellRoundedSchedule (H*(e*l)) e he).d j) P (fun _=>1) q≤
            1*rwSemiMass N ((rwSemiWellRoundedSchedule (H*(e*l)) e he).d j) P (fun _=>1) r:= by
      intro p hp r hr
      unfold rwSemiMass
      rw [hB p hp,hB r hr,one_mul]
    have hMass:= rwSemiWell_uniform_from_ratio _ _ hF
      (fun p hp=> rwParentMass_nonnegative P (fun _=>1) (fun _ _=> zero_le_one) _ p) (by norm_num) hRatio q hq
    simp only [rwSemiParents] at hMass
    rw [rwParentMass_total] at hMass
    exact hMass.2

end
end R532
