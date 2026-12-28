module
public import R533.ActualAccumulationSet

@[expose] public section
namespace R533.Actual
open Real Set Filter
open scoped Topology
noncomputable section

theorem finite_real_gap {S:Set ℝ}(hS:S.Finite){x:ℝ}(hx:x∉S):
    ∃ε:ℝ,0<ε∧∀y∈S,ε≤|y-x|:=by
  obtain ⟨ε,hε,hB⟩:=Metric.isOpen_iff.mp hS.isClosed.isOpen_compl x hx
  refine ⟨ε,hε,fun y hy=>?_⟩
  by_contra! H
  have hyB:y∈Metric.ball x ε:=by rw[Metric.mem_ball,Real.dist_eq];exact H
  exact hB hyB hy

def finiteSecants (N:ℕ):Set ℝ:={1}∪Set.range (fun j:Fin (N+1)=>(cos (π/(2*(((j:ℕ)+2:ℕ):ℝ))))⁻¹)

theorem finiteSecants_finite (N:ℕ):(finiteSecants N).Finite:=
  (Set.finite_singleton 1).union (Set.finite_range _)

def boundedSidonValues (N:ℕ):Set ℝ:=Set.range fun p:Fin (N+1)×Fin (N+1)×Fin (N+1)=>
  sidonConstant (fourTuple p.1 p.2.1 p.2.2)

theorem boundedSidonValues_finite (N:ℕ):(boundedSidonValues N).Finite:=Set.finite_range _

theorem boundedSidonValues_mem {A B H N:ℕ}(hn:normalizedTuple A B H)(hN:H≤N):
    sidonConstant (fourTuple A B H)∈boundedSidonValues N:=by
  have ha:=hn.2.1
  have hb:=hn.2.2.1
  refine ⟨(⟨A,by omega⟩,⟨B,by omega⟩,⟨H,by omega⟩),rfl⟩

/-- Complete set of accumulation points of actual four-frequency Sidon values.
The finite-diameter exclusion concerns distinct *values*, not distinct tuples. -/
theorem actual_sidon_accumulation_iff (x:ℝ):sidonAccumulation x↔
    x=1∨∃j:ℕ,2≤j∧x=(cos (π/(2*j)))⁻¹:=by
  constructor
  · intro hx
    by_contra! h
    obtain ⟨h1,hsec⟩:=h
    let δ:=|1-x|/2
    have hδ:0<δ:=by unfold δ;exact div_pos (abs_pos.mpr (sub_ne_zero.mpr h1.symm)) (by norm_num)
    obtain ⟨N,hN,hNp,hSmall⟩:=arbitrary_small_nat_inverse_square (5*π^2) (by positivity) hδ 10
    have hxS:x∉finiteSecants N:=by
      intro hMem
      rcases hMem with hOne|hSec
      · exact h1 hOne
      · obtain ⟨j,hj⟩:=hSec
        exact hsec ((j:ℕ)+2) (by omega) hj.symm
    obtain ⟨a,ha,hGap⟩:=finite_real_gap (finiteSecants_finite N) hxS
    obtain ⟨K,hK,hKp,hKsmall⟩:=arbitrary_small_nat_inverse_square (π^2*(N:ℝ)^2/2) (by positivity) (by positivity : 0<a/2) (4*N)
    have hxF:x∉boundedSidonValues K\{x}:=by simp
    obtain ⟨b,hb,hFb⟩:=finite_real_gap ((boundedSidonValues_finite K).subset Set.diff_subset) hxF
    let ε:=min δ (min (a/2) b)
    have hε:0<ε:=by unfold ε;positivity
    obtain ⟨s,hs,hsx,hεs⟩:=hx ε hε
    obtain ⟨A,B,H,hn,hsEq⟩:=hs
    obtain ⟨k,v,hk,hv⟩:=normalized_shortest_basis hn
    have hlen:=actual_shortest_length_even hn hk
    have hε1:ε≤δ:=min_le_left _ _
    have hε2:ε≤a/2:=(min_le_right _ _).trans (min_le_left _ _)
    have hε3:ε≤b:=(min_le_right _ _).trans (min_le_right _ _)
    have hH:K<H:=by
      by_contra! Hbad
      have hM:s∈boundedSidonValues K\{x}:=⟨hsEq ▸ boundedSidonValues_mem hn Hbad,hsx⟩
      linarith[hFb s hM,hεs.trans_le hε3]
    have hl:relationLength k<N:=by
      by_contra! hBad
      have Hgrow:=actual_growing_relation_bounds hn hk (by omega)
      rw[hsEq] at Hgrow
      have hS:0≤s-1:=Hgrow.1.trans' (by positivity)
      have hcomp:5*π^2/(relationLength k:ℝ)^2≤5*π^2/(N:ℝ)^2:=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hBad) 2)
      have hs1:|s-1|<δ:=by rw[abs_of_nonneg hS];exact Hgrow.2.trans_lt (hcomp.trans_lt hSmall)
      have hh:|1-x|≤|s-1|+|s-x|:=by
        calc
          _=|(s-x)-(s-1)|:=by ring_nf
          _≤_:=by simpa only[add_comm] using abs_sub (s-x) (s-1)
      unfold δ at *
      linarith
    obtain ⟨j,hj⟩:=hlen.1
    have hj2:2≤j:=by omega
    have hjN:j-2<N+1:=by omega
    let q:Fin (N+1):=⟨j-2,hjN⟩
    let z:ℝ:=(cos (π/(2*j)))⁻¹
    have hz:z∈finiteSecants N:=by
      right
      refine ⟨q,?_⟩
      have hq:(q:ℕ)+2=j:=by unfold q;dsimp;omega
      change (cos (π/(2*(((q:ℕ)+2:ℕ):ℝ))))⁻¹=z
      rw[hq]
    have hFix:=actual_fixed_relation_upper hn hk (by omega)
    rw[hsEq,show relationLength k=2*j by omega] at hFix
    push_cast at hFix
    have hcomp:π^2*(2*(j:ℝ))^2/(2*(H:ℝ)^2)≤π^2*(N:ℝ)^2/2/(K:ℝ)^2:=by
      have h1:(2*(j:ℝ))≤N:=by exact_mod_cast (show 2*j≤N by omega)
      have hN2:(2*(j:ℝ))^2≤(N:ℝ)^2:=pow_le_pow_left₀ (by positivity) h1 2
      rw[div_div]
      calc
        _≤π^2*(N:ℝ)^2/(2*(H:ℝ)^2):=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 (sq_nonneg _)) (by positivity)
        _≤_:=div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hH.le) 2) (by norm_num))
    have hsZ:|s-z|<a/2:=by
      rw[abs_of_nonneg hFix.1]
      exact hFix.2.trans_lt (hcomp.trans_lt hKsmall)
    have hh:|z-x|≤|s-z|+|s-x|:=by
      calc
        _=|(s-x)-(s-z)|:=by ring_nf
        _≤_:=by simpa only[add_comm] using abs_sub (s-x) (s-z)
    linarith[hGap z hz,hεs.trans_le hε2]
  · rintro (rfl|⟨j,hj,rfl⟩)
    · exact one_is_actual_accumulation
    · exact secant_is_actual_accumulation hj

end
end R533.Actual
