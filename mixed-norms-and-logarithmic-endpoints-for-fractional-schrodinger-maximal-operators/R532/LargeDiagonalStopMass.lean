module
public import R532.LargeDiagonalStopGeometry
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def largeDiagonalMass (ν:Measure ℝ)(K:ℕ)(α:ℝ)(a:LargeDiagonalIndex):ℝ:=
  (2:ℝ)^a.1*ν.real (largeDiagonalCell K α a)

theorem largeDiagonalMass_nonneg (ν:Measure ℝ)(K:ℕ)(α:ℝ)(a:LargeDiagonalIndex):
    0 ≤ largeDiagonalMass ν K α a:=by unfold largeDiagonalMass;positivity

def largeDiagonalDecay (α:ℝ):ℝ:=(2:ℝ)^(-α)

theorem largeDiagonalDecay_bounds {α:ℝ}(hα:0 < α):
    0 < largeDiagonalDecay α ∧ largeDiagonalDecay α < 1:=
  ⟨Real.rpow_pos_of_pos (by norm_num) _,Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩

theorem largeDiagonalDepth_ratio {α:ℝ}(hα1:α < 1){i j:ℕ}(hij:i ≤ j):
    (2:ℝ)^(diagonalSpatialDepth α j-diagonalSpatialDepth α i)/(2:ℝ)^j ≤ 2*(largeDiagonalDecay α)^(j-i)/(2:ℝ)^i:=by
  have H:=largeDiagonalDepth_growth hα1 hij
  have hE:(((diagonalSpatialDepth α j-diagonalSpatialDepth α i):ℕ):ℝ)-(j:ℝ) ≤ 1+(-α)*((j:ℝ)-i)-(i:ℝ):=by linarith
  have Hp:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hE
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_natCast,Real.rpow_natCast,
    Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),←Nat.cast_sub hij,Real.rpow_natCast,Real.rpow_natCast] at Hp
  exact Hp

theorem largeDiagonalDescendants_mass {α:ℝ}(hα1:α < 1)(ν:Measure ℝ)(K:ℕ)
    (F:Finset LargeDiagonalIndex)(hF:∀b∈F,(largeDiagonalCell K α b).Nonempty)
    {d:ℝ}(hd:0 < d)(hBin:∀b∈F,d ≤ largeDiagonalMass ν K α b ∧ largeDiagonalMass ν K α b < 2*d)
    {a:LargeDiagonalIndex}(ha:a∈F){j:ℕ}(haj:a.1 ≤ j):
    (∑b∈largeDiagonalDescendants K α F a j,ν.real (largeDiagonalCell K α b)) ≤ 4*(largeDiagonalDecay α)^(j-a.1)*ν.real (largeDiagonalCell K α a):=by
  let S:=largeDiagonalDescendants K α F a j
  have hN:0 < (2:ℝ)^j:=by positivity
  have hiN:0 < (2:ℝ)^a.1:=by positivity
  have hB:∀b∈S,ν.real (largeDiagonalCell K α b) ≤ 2*d/(2:ℝ)^j:=by
    intro b hb
    obtain ⟨hF,hj,_⟩:=Finset.mem_filter.mp hb
    have H:=(hBin b hF).2
    unfold largeDiagonalMass at H
    rw [hj] at H
    exact (le_div_iff₀ hN).mpr (by linarith)
  have hC: (S.card:ℝ) ≤ (2:ℝ)^(diagonalSpatialDepth α j-diagonalSpatialDepth α a.1):=by
    exact_mod_cast largeDiagonalDescendants_card hα1 F hF a haj
  have hPa:d/(2:ℝ)^a.1 ≤ ν.real (largeDiagonalCell K α a):=by
    apply (div_le_iff₀ hiN).mpr
    have H:=(hBin a ha).1
    unfold largeDiagonalMass at H
    linarith
  have hratio:=largeDiagonalDepth_ratio hα1 haj
  calc
    _ ≤ ∑b∈S,2*d/(2:ℝ)^j:=Finset.sum_le_sum hB
    _=(S.card:ℝ)*(2*d/(2:ℝ)^j):=by simp
    _ ≤ (2:ℝ)^(diagonalSpatialDepth α j-diagonalSpatialDepth α a.1)*(2*d/(2:ℝ)^j):=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _=2*d*((2:ℝ)^(diagonalSpatialDepth α j-diagonalSpatialDepth α a.1)/(2:ℝ)^j):=by ring
    _ ≤ 2*d*(2*(largeDiagonalDecay α)^(j-a.1)/(2:ℝ)^a.1):=mul_le_mul_of_nonneg_left hratio (by positivity)
    _=4*(largeDiagonalDecay α)^(j-a.1)*(d/(2:ℝ)^a.1):=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_left hPa (by unfold largeDiagonalDecay;positivity)

theorem largeDiagonalDescendants_empty {K:ℕ}{α:ℝ}(F:Finset LargeDiagonalIndex)
    (a:LargeDiagonalIndex){j:ℕ}(hja:j < a.1):
    largeDiagonalDescendants K α F a j=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨_,hj,hA⟩:=Finset.mem_filter.mp hb
  exact (not_le_of_gt hja) (hj ▸ hA.1)

theorem largeDiagonal_decay_sum {α:ℝ}(hα:0 < α)(n i:ℕ):
    (∑j∈(Finset.range n).filter (fun j=>i ≤ j),(largeDiagonalDecay α)^(j-i)) ≤ (1-largeDiagonalDecay α)⁻¹:=by
  let J:=(Finset.range n).filter (fun j=>i ≤ j)
  let ρ:=largeDiagonalDecay α
  obtain ⟨hρ,hρ1⟩:=largeDiagonalDecay_bounds hα
  have hInj:(J:Set ℕ).InjOn (fun j=>j-i):=by
    intro a ha b hb he
    have hia: i ≤ a:=(Finset.mem_filter.mp ha).2
    have hib: i ≤ b:=(Finset.mem_filter.mp hb).2
    change a-i=b-i at he
    omega
  have H:(∑j∈J,ρ^(j-i))=∑k∈J.image (fun j=>j-i),ρ^k:=(Finset.sum_image hInj).symm
  rw [H,←tsum_geometric_of_lt_one hρ.le hρ1]
  exact Summable.sum_le_tsum _ (fun _ _=>pow_nonneg hρ.le _) (summable_geometric_of_lt_one hρ.le hρ1)

/-- Exact first-qualifying-scale mass budget in Proposition 3.4.
No upper density distribution is assumed beyond the actual bin
d ≤ 2^j ν(Q) < 2d and the actual dyadic geometry. -/
theorem largeDiagonal_bin_stopping {α:ℝ}(hα:0 < α)(hα1:α < 1)
    (ν:Measure ℝ)[IsFiniteMeasure ν](K n:ℕ)(F:Finset LargeDiagonalIndex)
    (hn:∀a∈F,a.1 < n){d:ℝ}(hd:0 < d)
    (hBin:∀a∈F,d ≤ largeDiagonalMass ν K α a ∧ largeDiagonalMass ν K α a < 2*d):
    (∑a∈F,ν.real (largeDiagonalCell K α a)) ≤ 4*(1-largeDiagonalDecay α)⁻¹*ν.real univ:=by
  let S:=largeDiagonalFirst K α F
  have hF:∀a∈F,(largeDiagonalCell K α a).Nonempty:=by
    intro a ha
    by_contra HH
    have h0:largeDiagonalCell K α a=∅:=Set.not_nonempty_iff_eq_empty.mp HH
    have H:=(hBin a ha).1
    simp [largeDiagonalMass,h0] at H
    linarith
  have hFirst:∀a∈F,∃b∈S,largeDiagonalAnc K α b a:=fun a ha=>largeDiagonalFirst_ancestor K α F ha
  have hCov:(∑a∈F,ν.real (largeDiagonalCell K α a)) ≤ ∑a∈F,∑b∈S,if largeDiagonalAnc K α b a then ν.real (largeDiagonalCell K α a) else 0:=by
    apply Finset.sum_le_sum
    intro a ha
    obtain ⟨b,hb,hAnc⟩:=hFirst a ha
    have H:=Finset.single_le_sum (f:=fun b=>if largeDiagonalAnc K α b a then ν.real (largeDiagonalCell K α a) else 0)
      (fun _ _=>by split <;> positivity) hb
    rwa [if_pos hAnc] at H
  have hParent(b:LargeDiagonalIndex)(hb:b∈S):
      ∑a∈F, (if largeDiagonalAnc K α b a then ν.real (largeDiagonalCell K α a) else 0) ≤ 4*(1-largeDiagonalDecay α)⁻¹*ν.real (largeDiagonalCell K α b):=by
    let G:=F.filter (fun a=>largeDiagonalAnc K α b a)
    have hGF:∀a∈G,a.1∈Finset.range n:=fun a ha=>Finset.mem_range.mpr (hn a (Finset.mem_filter.mp ha).1)
    have H:(∑j∈Finset.range n,∑a∈largeDiagonalDescendants K α F b j,ν.real (largeDiagonalCell K α a))=
        ∑a∈G,ν.real (largeDiagonalCell K α a):=by
      have H0:=Finset.sum_fiberwise_of_maps_to hGF (fun a=>ν.real (largeDiagonalCell K α a))
      refine Eq.trans ?_ H0
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      ext a
      simp only [largeDiagonalDescendants,G,Finset.mem_filter]
      tauto
    rw [←Finset.sum_filter,H.symm]
    have hSum:∀j∈Finset.range n, (∑a∈largeDiagonalDescendants K α F b j,ν.real (largeDiagonalCell K α a)) ≤ if b.1 ≤ j then 4*(largeDiagonalDecay α)^(j-b.1)*ν.real (largeDiagonalCell K α b) else 0:=by
      intro j hj
      split
      · rename_i hbj
        exact largeDiagonalDescendants_mass hα1 ν K F hF hd hBin (largeDiagonalFirst_subset _ _ _ hb) hbj
      · rename_i hbj
        rw [largeDiagonalDescendants_empty F b (lt_of_not_ge hbj),Finset.sum_empty]
    refine (Finset.sum_le_sum hSum).trans ?_
    rw [←Finset.sum_filter]
    have HH:(∑j∈(Finset.range n).filter (fun j=>b.1 ≤ j),4*(largeDiagonalDecay α)^(j-b.1)*ν.real (largeDiagonalCell K α b))=
        4*ν.real (largeDiagonalCell K α b)*(∑j∈(Finset.range n).filter (fun j=>b.1 ≤ j),(largeDiagonalDecay α)^(j-b.1)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [HH]
    exact (mul_le_mul_of_nonneg_left (largeDiagonal_decay_sum hα n b.1) (by positivity)).trans_eq (by ring)
  have hDisj:=largeDiagonalFirst_disjoint (K:=K) hα1 F
  have hSsum:(∑b∈S,ν.real (largeDiagonalCell K α b)) ≤ ν.real univ:=by
    rw [←measureReal_biUnion_finset hDisj (fun b _=>largeDiagonalCell_measurable K α b) (fun b _=>measure_ne_top ν _)]
    exact measureReal_mono (subset_univ _) 
  refine hCov.trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑b∈S,4*(1-largeDiagonalDecay α)⁻¹*ν.real (largeDiagonalCell K α b):=Finset.sum_le_sum hParent
    _=4*(1-largeDiagonalDecay α)⁻¹*(∑b∈S,ν.real (largeDiagonalCell K α b)):=by rw [Finset.mul_sum]
    _ ≤ _:=mul_le_mul_of_nonneg_left hSsum (by have H:largeDiagonalDecay α < 1:=(largeDiagonalDecay_bounds hα).2;positivity)

end
end R532
