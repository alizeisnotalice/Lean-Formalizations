module
public import R532.ActualRWWeightedParent

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

theorem rwScale_two_coarse_factor {m n:ℕ}(hm:m≤n):
    ((2^(n-m):ℕ):ℝ)*rwScale 2 n=rwScale 2 m:=by
  unfold rwScale
  push_cast
  have hPow:(2:ℝ)^n=(2:ℝ)^(n-m)*(2:ℝ)^m:=by rw [←pow_add];congr 1;omega
  rw [hPow]
  field_simp <;> ring

def rwWideShellIndex (Δ δ:ℝ)(p q:ℤ×ℤ):ℕ:=
  if h:∃k:ℕ,rwCornerDistance δ p q≤(2:ℝ)^k*Δ then Nat.find h else 0

theorem rwWideShell_index_bound (m:ℕ){δ:ℝ}(hδ:0<δ){p q:ℤ×ℤ}
    (hp:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hq:rwCell δ q⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1):
    rwWideShellIndex (rwScale 2 m) δ p q ≤ m ∧
      rwCornerDistance δ p q≤(2:ℝ)^(rwWideShellIndex (rwScale 2 m) δ p q)*rwScale 2 m∧
      ∀k:ℕ,rwWideShellIndex (rwScale 2 m) δ p q=k+1 →
        (2:ℝ)^k*rwScale 2 m<rwCornerDistance δ p q:=by
  have hD:=rwCornerDistance_le_one hδ hp hq
  have hR:(2:ℝ)^m*rwScale 2 m=1:=by unfold rwScale;exact mul_inv_cancel₀ (by positivity)
  have hm:rwCornerDistance δ p q≤(2:ℝ)^m*rwScale 2 m:=hD.trans (by rw [hR])
  have hExists:∃k:ℕ,rwCornerDistance δ p q≤(2:ℝ)^k*rwScale 2 m:=⟨m,hm⟩
  rw [rwWideShellIndex,dif_pos hExists]
  refine ⟨Nat.find_min' hExists hm,Nat.find_spec hExists,?_⟩
  intro k hk
  apply lt_of_not_ge
  exact Nat.find_min hExists (by omega)

def rwCoarseSeparated (P:Finset (ℤ×ℤ))(Δ:ℝ)(S:ℕ):Prop:=
  ∀p∈P.image (rwParent S),∀q∈P.image (rwParent S),p≠q→
    ∀x∈rwCell Δ p,∀y∈rwCell Δ q,Δ≤dist (rwComplexPoint x) (rwComplexPoint y)

theorem rwCoarseSeparated_corner_lower {δ Δ:ℝ}(hδ:0<δ)(hΔ:0<Δ){S:ℕ}(hS:0<S)
    (hScale:(S:ℝ)*δ=Δ){P:Finset (ℤ×ℤ)}(hSep:rwCoarseSeparated P Δ S)
    {p q:ℤ×ℤ}(hp:p∈P)(hq:q∈P)(hne:rwParent S p≠rwParent S q):
    Δ/3≤rwCornerDistance δ p q:=by
  have hP:rwCellCorner δ p∈rwCell Δ (rwParent S p):=by
    rw [←hScale];exact rwCell_parent hδ hS p (rwCell_lower_mem hδ p)
  have hQ:rwCellCorner δ q∈rwCell Δ (rwParent S q):=by
    rw [←hScale];exact rwCell_parent hδ hS q (rwCell_lower_mem hδ q)
  have hD:=hSep _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ hq) hne _ hP _ hQ
  let w:=rwCornerDistance δ p q
  by_contra hh
  have hW:w<Δ/3:=lt_of_not_ge hh
  have H:=rwCornerBall_bound (show 0<Δ/3 by positivity) hW.le
  rw [dist_comm] at H
  linarith only [hD,H]

def rwSeparatedPairEnergy (P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(δ:ℝ)(S:ℕ):ℝ:=
  ∑p∈P,v p*(∑q∈P.filter (fun q=>rwParent S q≠rwParent S p),
    v q*(rwClosedCommonTubes T δ p q).card)

theorem rwWeightedSeparated_energy {m n:ℕ}(hm:m≤n)(P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)
    (hv:∀p∈P,0≤v p)(K:ℝ)(hK:0≤K)
    (hP:∀p∈P,rwCell (rwScale 2 n) p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hT:∀t∈T,-1≤rwScale 2 n*t.1∧rwScale 2 n*((t.1:ℝ)+1)≤1)
    (hSep:rwCoarseSeparated P (rwScale 2 m) (2^(n-m)))
    (hMass:∀k ≤ m,∀q,rwWeightedParentMass P v (2^(n-m)*2^k) q≤
      K*((2:ℝ)^k*rwScale 2 m)*rwWeightTotal P v):
    rwSeparatedPairEnergy P T v (rwScale 2 n) (2^(n-m))≤
      4000000*K*(m+1)*(rwWeightTotal P v)^2:=by
  let δ:=rwScale 2 n
  let Δ:=rwScale 2 m
  let S:=2^(n-m)
  have hδ:0<δ:=rwScale_pos (by norm_num) _
  have hΔ:0<Δ:=rwScale_pos (by norm_num) _
  have hS:0<S:=by dsimp[S];positivity
  have hScale:(S:ℝ)*δ=Δ:=rwScale_two_coarse_factor hm
  let W:=rwWeightTotal P v
  have hW:0≤W:=Finset.sum_nonneg hv
  have hLocal(p:ℤ×ℤ)(hp:p∈P):
      (∑q∈P.filter (fun q=>rwParent S q≠rwParent S p),v q*(rwClosedCommonTubes T δ p q).card)≤
        4000000*K*(m+1)*W:=by
    let U:=P.filter (fun q=>rwParent S q≠rwParent S p)
    let f(q:ℤ×ℤ):ℕ:=rwWideShellIndex Δ δ p q
    have hMaps:∀q∈U,f q∈Finset.range (m+1):=fun q hq=>Finset.mem_range.mpr (Nat.lt_succ_of_le
      (rwWideShell_index_bound m hδ (hP p hp) (hP q (Finset.mem_filter.mp hq).1)).1)
    change (∑q∈U,_)≤_
    rw [←Finset.sum_fiberwise_of_maps_to hMaps]
    have hShell(k:ℕ)(hk:k∈Finset.range (m+1)):
        (∑q∈U.filter (fun q=>f q=k),v q*(rwClosedCommonTubes T δ p q).card)≤4000000*K*W:=by
      let V:=U.filter (fun q=>f q=k)
      let r:ℝ:=(2:ℝ)^k*Δ
      have hr:0<r:=by dsimp[r];positivity
      have hrScale:((S*2^k:ℕ):ℝ)*δ=r:=by push_cast;rw [mul_assoc,mul_comm ((2:ℝ)^k) δ,←mul_assoc,hScale];dsimp[r];ring
      have hV:V⊆P.filter (fun q=>rwCornerDistance δ p q≤r):=by
        intro q hq
        obtain ⟨hqU,hqK⟩:=Finset.mem_filter.mp hq
        have H₀:= (rwWideShell_index_bound m hδ (hP p hp) (hP q (Finset.mem_filter.mp hqU).1)).2.1
        change rwCornerDistance δ p q≤(2:ℝ)^(f q)*Δ at H₀
        rw [hqK] at H₀
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqU).1,H₀⟩
      have hMass':∀q,rwWeightedParentMass P v (S*2^k) q≤K*((S*2^k:ℕ)*δ)*W:=by
        rw [hrScale]
        exact fun q=>hMass k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) q
      have hWeight:(∑q∈V,v q)≤49*K*r*W:=by
        have H:=rwWeighted_parent_ball hδ (Nat.mul_pos hS (by positivity : 0<2^k)) P v hv p K hMass'
        rw [hrScale] at H
        exact (Finset.sum_le_sum_of_subset_of_nonneg hV (fun q hq _=>hv q (Finset.mem_filter.mp hq).1)).trans H
      have hNear:∀q∈V,r/3≤rwCornerDistance δ p q:=by
        intro q hq
        obtain ⟨hqU,hqK⟩:=Finset.mem_filter.mp hq
        obtain ⟨hqP,hqSep⟩:=Finset.mem_filter.mp hqU
        cases k with
        |zero=>
          have hr0:r=Δ:=by simp [r]
          rw [hr0]
          exact rwCoarseSeparated_corner_lower hδ hΔ hS hScale hSep hp hqP hqSep.symm
        |succ k=>
          have H₀: (2:ℝ)^k*Δ<rwCornerDistance δ p q:=
            (rwWideShell_index_bound m hδ (hP p hp) (hP q hqP)).2.2 k hqK
          have hr':r=2*((2:ℝ)^k*Δ):=by dsimp[r];rw [pow_succ];ring
          linarith only [H₀,hr',show 0≤(2:ℝ)^k*Δ by positivity]
      have hOne(q:ℤ×ℤ)(hq:q∈V):(rwClosedCommonTubes T δ p q).card≤(66000/r:ℝ):=by
        have hqP: q∈P:=(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have hw:0<rwCornerDistance δ p q:=(by positivity : 0<r/3).trans_le (hNear q hq)
        have H:=rwAbsolute_common_count hδ T (hP p hp) (hP q hqP) hT hw
        exact H.trans ((div_le_div_iff₀ hw hr).2 (by nlinarith only [hNear q hq]))
      change (∑q∈V,_)≤_
      calc
        _≤∑q∈V,v q*(66000/r):=Finset.sum_le_sum (fun q hq=>mul_le_mul_of_nonneg_left (hOne q hq)
          (hv q (Finset.mem_filter.mp (hV hq)).1))
        _=(∑q∈V,v q)*(66000/r):=by rw [Finset.sum_mul]
        _≤(49*K*r*W)*(66000/r):=mul_le_mul_of_nonneg_right hWeight (by positivity)
        _≤4000000*K*W:=by
          have he:(49*K*r*W)*(66000/r)=3234000*K*W:=by field_simp [hr.ne'] <;> ring
          rw [he]
          nlinarith only [show 0≤K*W by positivity]
    exact (Finset.sum_le_sum hShell).trans_eq (by simp [nsmul_eq_mul,mul_comm,mul_left_comm];ring)
  unfold rwSeparatedPairEnergy
  calc
    _≤∑p∈P,v p*(4000000*K*(m+1)*W):=Finset.sum_le_sum (fun p hp=>mul_le_mul_of_nonneg_left (hLocal p hp) (hv p hp))
    _=(∑p∈P,v p)*(4000000*K*(m+1)*W):=by rw [Finset.sum_mul]
    _=_:=by change W*(4000000*K*(m+1)*W)=_;ring

end
end R532
