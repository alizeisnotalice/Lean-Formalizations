module
public import R532.ActualRWCor47

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Literal Ren–Wang Corollary 4.7 with the genuine original
symmetric comparable row assumption and original cardinal
comparability, original exponent ε²/1225 and ε conclusion.
The result concerns the actual selected physical tube family. -/
theorem rw_actual_cor47 (ε:ℝ)(hε:0<ε){A:ℝ}(hA:1≤ A)(B:ℕ)(hB:1≤ B):
    ∃c:ℝ,0< c∧∀N:ℕ,∀s t:ℝ,0< s→ s≤1→ s≤ t→ t≤2-s→∀P:Finset (ℤ×ℤ),
    ∀R:Finset ((ℤ×ℤ)×(ℤ×ℤ)),∀m:ℕ,
    let δ:= rwScale 2 N
    let K:=δ^(-ε^2/1225)
    (1/A)*δ^(-t)≤(P.card:ℝ)→(P.card:ℝ)≤ A*δ^(-t)→
    (∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)→
    (∀x∈R,x.1∈P∧ rwIncident δ x.1 x.2)→
    (∀u∈R.image Prod.snd,-1≤δ*u.1∧δ*((u.1:ℝ)+1)≤1)→
    (∀p∈P,(m:ℝ)/B≤(rwTubeRow R p).card∧(rwTubeRow R p).card≤ B*m)→
    (∀p∈P,rwBallDensity (rwTubeRow R p) δ s K)→
    (∀j≤ N,∀q:ℤ×ℤ,
      ((P.filter (fun p=> rwParent (2^(N-j)) p= q)).card:ℝ)≤ A*K*max ((rwScale 2 j)^(2-s)*P.card) ((rwScale 2 j/δ)^s))→
    c*δ^(-(s+t)/2+ε)*(m:ℝ)≤(R.image Prod.snd).card:= by
  obtain ⟨c,hc,H⟩:= rw_actual_cor47_lower_degree ε hε hA (B^2) (Nat.one_le_pow _ _ hB)
  have hBR:1≤(B:ℝ):= by exact_mod_cast hB
  have hB0:0<(B:ℝ):= zero_lt_one.trans_le hBR
  refine ⟨c/B,by positivity,?_⟩
  intro N s t hs hs1 hst ht P R m δ K hMass₁ hMass₂ hp hi ht' hRow hTG hMax
  have hδ:0<δ:= rwScale_pos (by norm_num) N
  have hP:P.Nonempty:= by
    apply Finset.card_pos.mp
    have H:0<(P.card:ℝ):=(show 0<(1/A)*δ^(-t) by positivity).trans_le hMass₁
    exact_mod_cast H
  by_cases hm:0< m
  · let d:=⌈(m:ℝ)/B⌉₊
    have hD:0< d:= Nat.ceil_pos.mpr (div_pos (by exact_mod_cast hm) hB0)
    have hMd:(m:ℝ)/B≤ d:= Nat.le_ceil _
    have hRow':∀p∈P,d≤(rwTubeRow R p).card∧(rwTubeRow R p).card≤ B^2*d:= by
      intro p hp
      refine ⟨Nat.ceil_le.mpr (hRow p hp).1,?_⟩
      exact (hRow p hp).2.trans (by
        have HH:m≤ B*d:= by
          have H: (m:ℝ)≤(B:ℝ)*d:=((div_le_iff₀ hB0).1 hMd).trans_eq (by ring)
          exact_mod_cast H
        exact (Nat.mul_le_mul_left B HH).trans_eq (by ring))
    have HH:= H N s t hs hs1 hst ht P hP R d hD hMass₁ hMass₂ hp hi ht' hRow' hTG hMax
    exact (by ring : c/(B:ℝ)*δ^(-(s+t)/2+ε)*(m:ℝ)= c*δ^(-(s+t)/2+ε)*((m:ℝ)/B)).le.trans
      ((mul_le_mul_of_nonneg_left hMd (by positivity : 0≤ c*δ^(-(s+t)/2+ε))).trans HH)
  · have hz:m=0:= by omega
    rw [hz,Nat.cast_zero,mul_zero]
    positivity

end
end R532
