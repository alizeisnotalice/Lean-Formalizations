module
public import R545.ActualFoldNormalizedLaw
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

def latticeVector {d:ℕ}(k:Fin d → ℤ):EVec d:=WithLp.toLp 2 (fun i=>(k i:ℝ))
def latticeCube {d:ℕ}(k:Fin d → ℤ):Set (EVec d):={x|∀i,x i∈Ico (k i:ℝ) ((k i:ℝ)+1)}

theorem latticeCube_measurable {d:ℕ}(k:Fin d → ℤ):MeasurableSet (latticeCube k):=by
  rw[show latticeCube k=⋂i:Fin d,{x:EVec d|x i∈Ico (k i:ℝ) ((k i:ℝ)+1)} from by ext x;simp[latticeCube]]
  exact MeasurableSet.iInter fun i=> (PiLp.continuous_apply _ _ i).measurable measurableSet_Ico

theorem latticeCube_cover {d:ℕ}(x:EVec d): x∈latticeCube (fun i=>⌊x i⌋):=
  fun i=>⟨Int.floor_le _,Int.lt_floor_add_one _⟩

theorem latticeCube_disjoint {d:ℕ}:Pairwise (fun i j:Fin d → ℤ=>Disjoint (latticeCube i) (latticeCube j)):=by
  intro i j hij
  obtain ⟨k,hk⟩:=Function.ne_iff.mp hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hh:=hx k
  have hhh:=hy k
  have h1: i k ≤ j k:=by
    by_contra! h
    have hj:j k+1 ≤ i k:=by omega
    have h':(j k:ℝ)+1≤(i k:ℝ):=by exact_mod_cast hj
    linarith[hh.1,hhh.2]
  have h2:j k ≤ i k:=by
    by_contra! h
    have hi:i k+1 ≤ j k:=by omega
    have h':(i k:ℝ)+1≤(j k:ℝ):=by exact_mod_cast hi
    linarith[hh.2,hhh.1]
  exact hk (le_antisymm h1 h2)

theorem latticeCube_fold_identity {d:ℕ}(k:Fin d → ℤ){x:EVec d}(hx:x∈latticeCube k):
    foldVector (x-latticeVector k)=x-latticeVector k:=by
  apply foldVector_identity
  intro i
  change x i-(k i:ℝ)∈Icc (0:ℝ) 1
  exact ⟨by linarith[(hx i).1],by linarith[(hx i).2]⟩

theorem latticeCube_dist_le {d:ℕ}(k:Fin d → ℤ){x:EVec d}(hx:x∈latticeCube k):
    dist x (latticeVector k)≤Real.sqrt d:=by
  rw[dist_eq_norm]
  apply unitCube_norm_bound
  intro i
  change x i-(k i:ℝ)∈Icc (0:ℝ) 1
  exact ⟨by linarith[(hx i).1],by linarith[(hx i).2]⟩

theorem ennreal_int_geom_bounded {r:ℝ≥0∞}(hr:r<1):
    (∑'k:ℤ,r^k.natAbs)<∞:=by
  rw[←tsum_nat_add_neg_add_one (f:=fun k:ℤ=>r^k.natAbs) ENNReal.summable]
  have H:(∑' n:ℕ,(r^n+r^(n+1)))<∞:=by
    have hLe: (∑' n:ℕ,(r^n+r^(n+1)))≤ ∑' n:ℕ,(2*r^n):=by
      apply ENNReal.tsum_le_tsum
      intro n;rw[pow_succ,two_mul];exact add_le_add le_rfl (mul_le_of_le_one_right bot_le hr.le)
    refine hLe.trans_lt ?_
    rw[ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by norm_num) (by rw[ENNReal.tsum_geometric];exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr))
  convert H using 1
  apply tsum_congr
  intro n
  simp only[Int.natAbs_natCast,Int.natAbs_neg]
  rw[←Nat.cast_add_one,Int.natAbs_natCast]

theorem ennreal_pi_independent_product (f:ℤ→ℝ≥0∞) (d:ℕ):
    (∑'k:Fin d → ℤ,∏i,f (k i))=(∑'k:ℤ,f k)^d:=by
  induction d with
  | zero => simp
  | succ d ih =>
    rw[←(Fin.consEquiv (fun _:Fin (d+1)=>ℤ)).tsum_eq]
    rw[ENNReal.tsum_prod']
    simp only[Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    simp_rw[ENNReal.tsum_mul_left,ih]
    rw[ENNReal.tsum_mul_right,pow_succ,mul_comm]

/-- A dimension-only finite mass budget for exponentially thickened
localizations of an arbitrary probability (no support bound). -/
theorem actual_foldWeightedMass_sum {d:ℕ}(hd:0<d)(μ:Measure (EVec d))[IsProbabilityMeasure μ]:
    (∑'k:Fin d → ℤ,foldWeightedMass μ (latticeVector k))<∞:=by
  let r:=ENNReal.ofReal (Real.exp (-1/(d:ℝ)))
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hr:r<1:=by dsimp[r];rw[ENNReal.ofReal_lt_one];exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hdR)
  let C:=ENNReal.ofReal (Real.exp 1)*(∑'k:ℤ,r^k.natAbs)^d
  have hC:C<∞:=ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top (ennreal_int_geom_bounded hr))
  have hPoint (x:EVec d):(∑'k:Fin d → ℤ,exponentialWeight (latticeVector k) x)≤C:=by
    let j:Fin d → ℤ:=fun i=>⌊x i⌋
    have hLocal(k:Fin d → ℤ):
        exponentialWeight (latticeVector k) x≤ENNReal.ofReal (Real.exp 1)*∏i,r^(j i-k i).natAbs:=by
      have hdist:∑i:Fin d,|(j i:ℝ)-(k i:ℝ)|≤(d:ℝ)*(dist x (latticeVector k)+1):=by
        calc
          _ ≤ ∑i:Fin d,(dist x (latticeVector k)+1):=Finset.sum_le_sum fun i _=>by
            have hn:|(x-latticeVector k) i|≤dist x (latticeVector k):=by
              rw[dist_eq_norm];simpa[Real.norm_eq_abs] using PiLp.norm_apply_le (x-latticeVector k) i
            have hd':|(j i:ℝ)-x i|≤1:=by
              rw[abs_of_nonpos (sub_nonpos.mpr (Int.floor_le _))];dsimp[j];linarith[Int.lt_floor_add_one (x i)]
            have htri:=abs_add_le ((j i:ℝ)-x i) (x i-(k i:ℝ))
            rw[show (j i:ℝ)-x i+(x i-(k i:ℝ))=(j i:ℝ)-(k i:ℝ) by ring] at htri
            change |x i-(k i:ℝ)|≤dist x (latticeVector k) at hn
            linarith
          _ = _:=by simp[nsmul_eq_mul];ring
      have hExp: -dist x (latticeVector k)≤1+∑i:Fin d,-(|(j i:ℝ)-(k i:ℝ)|)/(d:ℝ):=by
        rw[←Finset.sum_div,Finset.sum_neg_distrib,neg_div]
        have hdiv:(∑i:Fin d,|(j i:ℝ)-(k i:ℝ)|)/(d:ℝ)≤dist x (latticeVector k)+1:=
          (div_le_iff₀ hdR).mpr (by rw[mul_comm];exact hdist)
        linarith
      unfold exponentialWeight
      have hProd: (∏i:Fin d,r^(j i-k i).natAbs)=
          ENNReal.ofReal (Real.exp (∑i:Fin d,-(|(j i:ℝ)-(k i:ℝ)|)/(d:ℝ))):=by
        rw[Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun i _=>Real.exp_nonneg _)]
        apply Finset.prod_congr rfl
        intro i _
        dsimp[r]
        rw[←ENNReal.ofReal_pow (Real.exp_nonneg _),←Real.exp_nat_mul]
        congr 2
        rw[Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
        ring
      rw[hProd,←ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hExp)
    have hsum:(∑'k:Fin d → ℤ,∏i,r^(j i-k i).natAbs)=(∑'k:ℤ,r^k.natAbs)^d:=by
      rw[←ennreal_pi_independent_product (fun k=>r^k.natAbs)]
      let e:(Fin d → ℤ)≃(Fin d → ℤ):=⟨fun k=>j-k,fun k=>j-k,
        fun k=>by ext i;change j i-(j i-k i)=k i;ring,
        fun k=>by ext i;change j i-(j i-k i)=k i;ring⟩
      simpa[e] using e.tsum_eq (fun k:Fin d → ℤ=>∏i,r^(k i).natAbs)
    exact (ENNReal.tsum_le_tsum hLocal).trans_eq (by rw[ENNReal.tsum_mul_left,hsum])
  have hMass:∀k:Fin d → ℤ,foldWeightedMass μ (latticeVector k)=
      ∫⁻x,exponentialWeight (latticeVector k) x ∂μ:=by
    intro k;rw[foldWeightedMass,exponentialLocal,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simp_rw[hMass]
  rw[←lintegral_tsum (fun k=>(exponentialWeight_measurable (latticeVector k)).aemeasurable)]
  exact ((lintegral_mono hPoint).trans_eq (by simp)).trans_lt hC

end
end R545.Actual
