module
public import R533.ActualLPIntervals
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter Polynomial
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem inverseSquare_on_unit_two {u v:ℝ}(hu:1≤u)(hv:u≤v)(hv2:v≤2):
    0≤u⁻¹^2-v⁻¹^2∧u⁻¹^2-v⁻¹^2≤4*(v-u):=by
  have hu0:0<u:=by linarith
  have hv0:0<v:=by linarith
  have hprod:0<u^2*v^2:=by positivity
  have hP:1≤u^2*v^2:=by
    have hu2:1≤u^2:=by nlinarith
    have hv2':1≤v^2:=by nlinarith
    nlinarith[mul_le_mul hu2 hv2' (by norm_num : (0:ℝ)≤1) (sq_nonneg u)]
  rw[show u⁻¹^2-v⁻¹^2=(v-u)*(v+u)/(u^2*v^2) by field_simp;ring]
  constructor
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hv) (by positivity)) hprod.le
  · calc
      _≤(v-u)*(v+u):=div_le_self (mul_nonneg (sub_nonneg.mpr hv) (by positivity)) hP
      _≤_:=by nlinarith[mul_le_mul_of_nonneg_left (show v+u≤4 by linarith) (sub_nonneg.mpr hv)]

/-- Once ANY finite actual candidate set containing T* is obtained, the
literal doubling LP rule truly terminates and has no extraneous candidate.
This receiver does not assert the contact elimination theorem. -/
theorem actual_doubling_root_isolation {A B H:ℕ}(hn:normalizedTuple A B H)
    (R:Set ℝ)(hR:R.Finite)(hT:(sidonConstant (fourTuple A B H))⁻¹^2∈R):
    ∃m:ℕ,∀k:ℕ,m≤k→
      let N:ℕ:=(H+2)*2^k
      R∩Icc ((rationalLPUpper A B H N)⁻¹^2) ((rationalLPLower A B H N)⁻¹^2)=
        {(sidonConstant (fourTuple A B H))⁻¹^2}:=by
  let S:=sidonConstant (fourTuple A B H)
  let T:=S⁻¹^2
  obtain ⟨δ,hδ,hGap⟩:=finite_real_gap (hR.subset (Set.sdiff_subset : R\{T}⊆R))
    (show T∉R\{T} by simp)
  let C:ℝ:=4*(4*((H:ℝ)+1)^2+2)
  obtain ⟨M,hM,hMp,hSmall⟩:=arbitrary_small_nat_inverse_square C (by unfold C;positivity) hδ (2*(H+1))
  refine ⟨M,fun k hk=>?_⟩
  let N:ℕ:=(H+2)*2^k
  have hNM:M≤N:=by
    have hm:k≤2^k:=Nat.lt_two_pow_self.le
    unfold N
    exact hk.trans (hm.trans (by nlinarith))
  have hN:2*(H+1)≤N:=hM.trans hNM
  have hN':0<N:=by omega
  let L:=rationalLPLower A B H N
  let U:=rationalLPUpper A B H N
  have hIU:=actual_LP_interval hn (show H+1<N by omega)
  change 1≤L∧L≤S∧S≤U∧U≤2 at hIU
  obtain ⟨hL1,hLS,hSU,hU2⟩:=hIU
  have hErr:=actual_LP_interval_error hn hN
  change S-L≤(2*((H:ℝ)+1)^2+1)/(N:ℝ)^2∧U-S≤(4*((H:ℝ)+1)^2+2)/(N:ℝ)^2 at hErr
  have hC:0≤C:=by unfold C;positivity
  have hcmp:C/(N:ℝ)^2≤C/(M:ℝ)^2:=
    div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hNM) 2)
  have hNsmall:=hcmp.trans_lt hSmall
  have hA:=inverseSquare_on_unit_two hL1 hLS (hSU.trans hU2)
  have hB:=inverseSquare_on_unit_two (hL1.trans hLS) hSU hU2
  have hE1:L⁻¹^2-T<δ:=by
    have hE:=hA.2.trans (mul_le_mul_of_nonneg_left hErr.1 (by norm_num : (0:ℝ)≤4))
    change L⁻¹^2-T≤_ at hE
    have hCmp:4*((2*((H:ℝ)+1)^2+1)/(N:ℝ)^2)≤C/(N:ℝ)^2:=by
      unfold C
      rw[←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    exact hE.trans_lt (hCmp.trans_lt hNsmall)
  have hE2:T-U⁻¹^2<δ:=by
    have hE:=hB.2.trans (mul_le_mul_of_nonneg_left hErr.2 (by norm_num : (0:ℝ)≤4))
    have he:4*((4*((H:ℝ)+1)^2+2)/(N:ℝ)^2)=C/(N:ℝ)^2:=by unfold C;ring
    rw[he] at hE
    exact hE.trans_lt hNsmall
  change R∩Icc (U⁻¹^2) (L⁻¹^2)={T}
  ext x
  constructor
  · intro hx
    have hxR:x∈R:=hx.1
    obtain ⟨hx1,hx2⟩:=hx.2
    by_contra! h
    have hxN:x≠T:=h
    have hg:=hGap x ⟨hxR,hxN⟩
    have hh:|x-T|<δ:=abs_lt.mpr ⟨by linarith,by linarith⟩
    exact (not_lt_of_ge hg) hh
  · rintro rfl
    exact ⟨hT,⟨by linarith[hB.1],by linarith[hA.1]⟩⟩

theorem actual_polynomial_root_isolation {A B H:ℕ}(hn:normalizedTuple A B H)
    (P:ℚ[X])(hP:P≠0)(hRoot:(P.map (algebraMap ℚ ℝ)).IsRoot ((sidonConstant (fourTuple A B H))⁻¹^2)):
    ∃m:ℕ,∀k:ℕ,m≤k→
      let N:ℕ:=(H+2)*2^k
      {x:ℝ|(P.map (algebraMap ℚ ℝ)).IsRoot x}∩Icc ((rationalLPUpper A B H N)⁻¹^2) ((rationalLPLower A B H N)⁻¹^2)=
        {(sidonConstant (fourTuple A B H))⁻¹^2}:=by
  have hP':P.map (algebraMap ℚ ℝ)≠0:=by
    intro H
    exact hP ((Polynomial.map_eq_zero_iff (RingHom.injective _) ).1 H)
  exact actual_doubling_root_isolation hn _ (Polynomial.finite_setOfPred_isRoot hP') hRoot

end
end R533.Actual
