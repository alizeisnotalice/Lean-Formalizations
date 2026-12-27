module

public import R543.ActualUniformPerfect
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric
open scoped ENNReal Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

def separatedRealSamples (S:Set ℝ)(r:ℝ)(n:ℕ):Prop :=
  ∃ t : Fin n → ℝ, (∀ i, t i ∈ S) ∧ ∀ i j, i < j → r ≤ t j - t i

/-- If N separated samples cannot exist, greedily choose strictly fewer
than N centers whose radius-r balls cover the entire actual set. -/
theorem separated_sample_cover (S:Set ℝ){r:ℝ}(hr:0<r)(N:ℕ)
    (hNo:¬separatedRealSamples S r N):
    ∃F:Finset ℝ,F.card<N ∧ (↑F:Set ℝ)⊆S ∧ S⊆⋃x∈F,ball x r := by
  by_contra hC
  have hChoose:∀n≤N,∃F:Finset ℝ,F.card=n ∧ (↑F:Set ℝ)⊆S ∧
      (↑F:Set ℝ).Pairwise (fun x y=>r≤dist x y) :=by
    intro n
    induction n with
    | zero =>
      intro hn
      exact ⟨∅,by simp,by simp,by simp [Set.Pairwise]⟩
    | succ n ih =>
      intro hn
      obtain ⟨F,hcard,hsub,hPair⟩:=ih (by omega)
      have hNot:¬S⊆⋃x∈F,ball x r :=fun hh=>hC ⟨F,by omega,hsub,hh⟩
      obtain ⟨x,hx,hxNot⟩:=not_subset.mp hNot
      have hxF:x∉F :=by
        intro hh
        exact hxNot (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hh,mem_ball_self hr⟩⟩)
      refine ⟨insert x F,by rw [Finset.card_insert_of_notMem hxF,hcard],?_,?_⟩
      · simpa [Finset.coe_insert,Set.insert_subset_iff] using And.intro hx hsub
      · rw [Finset.coe_insert]
        intro y hy z hz hne
        rcases hy with rfl|hy
        · have hzF:z∈F:=hz.resolve_left (Ne.symm hne)
          exact le_of_not_gt fun hh=>hxNot (mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hzF,hh⟩⟩)
        · rcases hz with rfl|hz
          · rw [dist_comm]
            exact le_of_not_gt fun hh=>hxNot (mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨hy,hh⟩⟩)
          · exact hPair hy hz hne
  obtain ⟨F,hcard,hsub,hpair⟩:=hChoose N le_rfl
  let t:=F.orderEmbOfFin hcard
  refine hNo ⟨t,fun i=>hsub (F.orderEmbOfFin_mem hcard i),?_⟩
  intro i j hij
  have hlt:t i<t j:=t.strictMono hij
  have hd:=hpair (F.orderEmbOfFin_mem hcard j) (F.orderEmbOfFin_mem hcard i) hlt.ne'
  change r≤dist (t j) (t i) at hd
  rwa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hlt.le)] at hd

/-- One MVT derivative point per disjoint pair of ordered sample points;
the retained derivative points stay separated by the original gap.
This elementary dyadic pairing replaces the divided-difference argument
with a harmless larger finite covering count. -/
theorem separated_derivative_step {a b r v:ℝ}(hr:0<r)(hv:0≤v)(f f':ℝ→ℝ)
    (hcont:ContinuousOn f (Icc a b))(hder:∀x∈Ioo a b,HasDerivAt f (f' x) x)(N:ℕ)
    (hs:separatedRealSamples (Icc a b∩{x | |f x| ≤v}) r (2*N)):
    separatedRealSamples (Icc a b∩{x | |f' x| ≤2*v/r}) r N := by
  obtain ⟨t,ht,hsep⟩:=hs
  let lo (i:Fin N):Fin (2*N):=⟨2*i.val,by omega⟩
  let hi (i:Fin N):Fin (2*N):=⟨2*i.val+1,by omega⟩
  have hlt (i:Fin N):t (lo i)<t (hi i):=by
    have h:=hsep (lo i) (hi i) (by change 2*i.val<2*i.val+1;omega)
    linarith
  have hc (i:Fin N):∃x∈Ioo (t (lo i)) (t (hi i)),f' x=(f (t (hi i))-f (t (lo i)))/(t (hi i)-t (lo i)) :=by
    apply exists_hasDerivAt_eq_slope f f' (hlt i)
    · exact hcont.mono (Icc_subset_Icc (ht (lo i)).1.1 (ht (hi i)).1.2)
    · intro x hx
      exact hder x ⟨(ht (lo i)).1.1.trans_lt hx.1,hx.2.trans_le (ht (hi i)).1.2⟩
  choose z hz hZ using hc
  refine ⟨z,?_,?_⟩
  · intro i
    refine ⟨⟨(ht (lo i)).1.1.trans (hz i).1.le,(hz i).2.le.trans (ht (hi i)).1.2⟩,?_⟩
    change |f' (z i)| ≤2*v/r
    rw [hZ i,abs_div,abs_of_pos (sub_pos.mpr (hlt i))]
    have hhi:|f (t (hi i))| ≤ v:=(ht (hi i)).2
    have hlo:|f (t (lo i))| ≤ v:=(ht (lo i)).2
    have hnum:|f (t (hi i))-f (t (lo i))| ≤ 2*v:=(abs_sub _ _).trans (by linarith)
    have hden:=hsep (lo i) (hi i) (by change 2*i.val<2*i.val+1;omega)
    exact div_le_div₀ (by positivity) hnum hr hden
  · intro i j hij
    have hh:hi i<lo j:=by change 2*i.val+1<2*j.val;omega
    have h:=hsep (hi i) (lo j) hh
    linarith [(hz i).2,(hz j).1]

/-- Iterate true MVT on disjoint pairs. A high derivative lower bound
excludes 2^j separated low-value samples. -/
theorem separated_derivative_iterate {a b r v:ℝ}(hr:0<r)(hv:0≤v)
    (f:ℕ→ℝ→ℝ)(j:ℕ)
    (hcont:∀k≤j,ContinuousOn (f k) (Icc a b))
    (hder:∀k<j,∀x∈Ioo a b,HasDerivAt (f k) (f (k+1) x) x)
    (hs:separatedRealSamples (Icc a b∩{x | |f 0 x| ≤v}) r (2^j)):
    ∃x∈Icc a b,|f j x| ≤(2/r)^j*v := by
  induction j generalizing f v with
  | zero =>
    obtain ⟨t,ht,hsep⟩:=hs
    refine ⟨t ⟨0,by norm_num⟩,(ht _).1,?_⟩
    simpa using (ht ⟨0,by norm_num⟩).2
  | succ j ih =>
    rw [pow_succ,Nat.mul_comm] at hs
    have hstep:=separated_derivative_step hr hv (f 0) (f 1) (hcont 0 (by omega)) (hder 0 (by omega)) (2^j) hs
    let g (k:ℕ):ℝ→ℝ:=f (k+1)
    obtain ⟨x,hx,hV⟩:=ih (v:=2*v/r) (by positivity) g
      (fun k hk=>hcont (k+1) (by omega)) (fun k hk=>hder (k+1) (by omega)) hstep
    refine ⟨x,hx,?_⟩
    change |g j x| ≤_
    refine hV.trans_eq ?_
    rw [pow_succ]
    ring

theorem actual_derivative_sublevel_cover {a b r v c:ℝ}(hr:0<r)(hv:0≤v)
    (f:ℕ→ℝ→ℝ)(j:ℕ)
    (hcont:∀k≤j,ContinuousOn (f k) (Icc a b))
    (hder:∀k<j,∀x∈Ioo a b,HasDerivAt (f k) (f (k+1) x) x)
    (hlower:∀x∈Icc a b,c≤|f j x|)(hgap:(2/r)^j*v<c):
    ∃F:Finset ℝ,F.card<2^j ∧ (↑F:Set ℝ)⊆Icc a b∩{x | |f 0 x| ≤v} ∧
      Icc a b∩{x | |f 0 x| ≤v}⊆⋃x∈F,ball x r := by
  apply separated_sample_cover _ hr
  intro hs
  obtain ⟨x,hx,h⟩:=separated_derivative_iterate hr hv f j hcont hder hs
  exact (not_lt_of_ge ((hlower x hx).trans h)) hgap

end
end R543.Actual
