module
public import R532.ActualDiagonalCellNorm
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section
namespace R532
open Set Filter Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- A genuine summable geometric level majorant, with the squared
entropy price left explicit. Constants are independent of the finite
collection and no lower mass cutoff is required. -/
theorem diagonalLevelSummation {ι:Type*} {r v ρ C:ℝ}
    (hr:0<r)(hv:0<v)(hGap:1/v<r)(hρ:0<ρ)(hρ1:ρ<1)(hC:0<C):
    ∃D≥0,∀(S:Finset ι)(l X:ι→ℝ)(M:ℝ),0≤M→
      (∀i∈S,0≤l i)→(∀i∈S,0≤X i)→(∀i∈S,X i≤2*C)→
      (∀d:ℕ,∑i∈S.filter (fun i=>2*C*ρ^(d+1)<X i),l i≤M*((d+1:ℝ)+1)^2*(ρ^(d+1))^(-1/v))→
      ∑i∈S,l i*(X i)^r≤D*M:=by
  let w:ℕ→ℝ:=fun d=>(2*C)^r*(ρ^r)^d
  let z:ℝ:=ρ^(r-1/v)
  have hz:0<z:=Real.rpow_pos_of_pos hρ _
  have hz1:z<1:=Real.rpow_lt_one hρ.le hρ1 (sub_pos.mpr hGap)
  have hW:∀d,0≤w d:=fun _=>by dsimp[w];positivity
  have hWs:Summable w:=(summable_geometric_of_norm_lt_one (by rw[Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hρ _)];exact Real.rpow_lt_one hρ.le hρ1 hr)).mul_left _
  let D:ℝ:=(2*C)^r*ρ^(-1/v)*(∑'d:ℕ,((d:ℝ)+2)^2*z^d)
  have hD:0≤D:=by dsimp[D];positivity
  refine ⟨D,hD,?_⟩
  intro S l X M hM hL hX hXb hTail
  have hxBound:∀i∈S,(X i)^r≤∑'d:ℕ,if 2*C*ρ^(d+1)<X i then w d else 0:=by
    intro i hi
    have hS':Summable (fun d:ℕ=>if 2*C*ρ^(d+1)<X i then w d else 0):=
      Summable.of_nonneg_of_le (fun d=>by split <;> positivity) (fun d=>by split <;> simp[hW]) hWs
    by_cases h0:X i=0
    · rw[h0,Real.zero_rpow hr.ne']
      exact tsum_nonneg fun d=>by split <;> positivity
    have hPos:0<X i:=lt_of_le_of_ne (hX i hi) (Ne.symm h0)
    have hEx:∃d:ℕ,2*C*ρ^(d+1)<X i:=by
      have hT:Tendsto (fun d:ℕ=>2*C*ρ^(d+1)) atTop (𝓝 0):=by
        have H:=tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1
        simp_rw[pow_succ]
        simpa only[mul_zero,zero_mul] using ((H.mul_const ρ).const_mul (2*C))
      exact (hT.eventually (gt_mem_nhds hPos)).exists
    let d:=Nat.find hEx
    have hd:2*C*ρ^(d+1)<X i:=Nat.find_spec hEx
    have hUpper:X i≤2*C*ρ^d:=by
      cases hD:d with
      | zero => simpa[hD] using hXb i hi
      | succ k =>
        have H:¬2*C*ρ^(k+1)<X i:=Nat.find_min hEx (show k<d by omega)
        simpa only[hD,Nat.succ_eq_add_one] using le_of_not_gt H
    have H:(X i)^r≤w d:=by
      refine (Real.rpow_le_rpow (hX i hi) hUpper hr.le).trans_eq ?_
      unfold w
      rw[Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast,←Real.rpow_mul hρ.le,←Real.rpow_natCast,←Real.rpow_mul hρ.le]
      congr 2
      ring
    exact H.trans ((show w d=(if 2*C*ρ^(d+1)<X i then w d else 0) by rw[if_pos hd]).trans_le
      (hS'.le_tsum d (fun k _=>by split <;> positivity)))
  have hSumS:∀i∈S,Summable (fun d:ℕ=>l i*(if 2*C*ρ^(d+1)<X i then w d else 0)):=by
    intro i hi
    exact (Summable.of_nonneg_of_le (fun d=>by split <;> positivity) (fun d=>by split <;> simp[hW]) hWs).mul_left _
  have hPoly:Summable (fun d:ℕ=>((d:ℝ)+2)^2*z^d):=by
    have h0:=summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 0 (show ‖z‖<1 by rw[Real.norm_eq_abs,abs_of_pos hz];exact hz1)
    have h1:=summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 (show ‖z‖<1 by rw[Real.norm_eq_abs,abs_of_pos hz];exact hz1)
    have h2:=summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 2 (show ‖z‖<1 by rw[Real.norm_eq_abs,abs_of_pos hz];exact hz1)
    convert (h2.add (h1.mul_left 4)).add (h0.mul_left 4) using 1
    funext d
    simp
    ring
  calc
    _≤∑i∈S,l i*(∑'d:ℕ,if 2*C*ρ^(d+1)<X i then w d else 0):=Finset.sum_le_sum fun i hi=>
      mul_le_mul_of_nonneg_left (hxBound i hi) (hL i hi)
    _=∑'d:ℕ,∑i∈S,l i*(if 2*C*ρ^(d+1)<X i then w d else 0):=by
      simp_rw[←tsum_mul_left]
      exact (Summable.tsum_finsetSum hSumS).symm
    _≤∑'d:ℕ,((2*C)^r*ρ^(-1/v)*M)*(((d:ℝ)+2)^2*z^d):=by
      apply Summable.tsum_le_tsum _ (summable_sum hSumS) (hPoly.mul_left _)
      intro d
      have he:∑i∈S,l i*(if 2*C*ρ^(d+1)<X i then w d else 0)=w d*∑i∈S.filter (fun i=>2*C*ρ^(d+1)<X i),l i:=by
        rw[Finset.mul_sum,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i hi
        split <;> simp_all[mul_comm]
      rw[he]
      refine (mul_le_mul_of_nonneg_left (hTail d) (hW d)).trans_eq ?_
      have hPow:(ρ^r)^d*(ρ^(d+1))^(-1/v)=ρ^(-1/v)*z^d:=by
        unfold z
        rw[←Real.rpow_natCast,←Real.rpow_mul hρ.le,pow_succ,Real.mul_rpow (by positivity) hρ.le,
          ←Real.rpow_natCast,←Real.rpow_mul hρ.le,←Real.rpow_natCast,←Real.rpow_mul hρ.le]
        calc
          _=ρ^(-1/v)*(ρ^(r*d)*ρ^(d*(-1/v))):=by ring
          _=_:=by rw[←Real.rpow_add hρ];congr 2;ring
      unfold w
      rw[show ((d+1:ℝ)+1)=(d:ℝ)+2 by ring]
      calc
        _=(2*C)^r*M*((d:ℝ)+2)^2*((ρ^r)^d*(ρ^(d+1))^(-1/v)):=by ring
        _=_:=by rw[hPow];ring
    _=_:=by rw[tsum_mul_left];unfold D;ring

end
end R532
