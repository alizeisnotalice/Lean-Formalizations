module
public import R532.ActualWWLocalIntervalNC
public import R532.ActualCFJLZDualShading

@[expose] public section
namespace R532
open Set Finset Filter MeasureTheory Metric
open scoped Classical Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 5000000

def wwDiskCenter (o e:ℂ)(x:ℝ):ℂ:=o+x•e

def wwDiskShade (S:Finset ℕ)(x:ℕ → ℝ)(o e:ℂ)(δ:ℝ):Set ℂ:=
  ⋃i∈S,ball (wwDiskCenter o e (x i)) δ

theorem wwDiskCenter_dist (o e:ℂ)(he:‖e‖=1)(x y:ℝ):
    dist (wwDiskCenter o e x) (wwDiskCenter o e y)=|x-y|:=by
  unfold wwDiskCenter
  rw [dist_eq_norm,show o+x•e-(o+y•e)=(x-y)•e by rw [sub_smul];abel,
    norm_smul,Real.norm_eq_abs,he,mul_one]

theorem wwDiskShade_ne_top (S:Finset ℕ)(x:ℕ → ℝ)(o e:ℂ)(δ:ℝ):
    (volume:Measure ℂ) (wwDiskShade S x o e δ)≠⊤:=by
  unfold wwDiskShade
  apply measure_biUnion_ne_top S.finite_toSet
  intro i hi
  rw [Complex.volume_ball]
  finiteness

/-- True Lebesgue area of pairwise disjoint physical disks on one
line, not a counting proxy. -/
theorem wwDiskShade_area (S:Finset ℕ)(x:ℕ → ℝ)(o e:ℂ){δ:ℝ}
    (hδ:0 < δ)(he:‖e‖=1)
    (hSep:∀i∈S,∀j∈S,i≠j → 2*δ ≤ |x i-x j|):
    (volume:Measure ℂ).real (wwDiskShade S x o e δ)=Real.pi*δ^2*(S.card:ℝ):=by
  unfold wwDiskShade
  have hD:∀i∈S,∀j∈S,i≠j → Disjoint (ball (wwDiskCenter o e (x i)) δ) (ball (wwDiskCenter o e (x j)) δ):=by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have H:=dist_triangle (wwDiskCenter o e (x i)) z (wwDiskCenter o e (x j))
    rw [dist_comm (wwDiskCenter o e (x i)) z,wwDiskCenter_dist o e he] at H
    linarith [mem_ball.mp hzi,mem_ball.mp hzj,hSep i hi j hj hij]
  rw [measureReal_biUnion_finset (fun i hi j hj hij=> hD i hi j hj hij) (fun _ _=> Metric.isOpen_ball.measurableSet)]
  · simp_rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hδ.le]
    simp[mul_comm]

/-- Arbitrary intersecting disk family has real volume at most pi delta²
times the number of centers in an actual one-dimensional radius 4r
interval. No assumption on the position of the ambient ball center. -/
theorem wwDiskShade_inter_bound (S:Finset ℕ)(x:ℕ → ℝ)(o e z:ℂ){δ r:ℝ}
    (hδ:0 < δ)(he:‖e‖=1)(hr:δ ≤ r):
    ∃c:ℝ,(volume:Measure ℂ).real (wwDiskShade S x o e δ∩ball z r) ≤ 
      Real.pi*δ^2*((S.filter (fun i=> |x i-c| ≤ 4*r)).card:ℝ):=by
  by_cases h:(wwDiskShade S x o e δ∩ball z r).Nonempty
  · obtain ⟨w,hw,hz⟩:=h
    obtain ⟨i,hi,hwI⟩:=Set.mem_iUnion₂.mp hw
    let c:=x i
    let Q:=S.filter (fun j=> |x j-c| ≤ 4*r)
    have hSub:wwDiskShade S x o e δ∩ball z r⊆wwDiskShade Q x o e δ:=by
      rintro u ⟨hu,huz⟩
      obtain ⟨j,hj,huJ⟩:=Set.mem_iUnion₂.mp hu
      have H:=dist_triangle (wwDiskCenter o e (x j)) u (wwDiskCenter o e (x i))
      have H':=dist_triangle u z (wwDiskCenter o e (x i))
      have H'':=dist_triangle z w (wwDiskCenter o e (x i))
      rw [dist_comm (wwDiskCenter o e (x j)) u,wwDiskCenter_dist o e he] at H
      rw [dist_comm z w] at H''
      have hji:|x j-x i| ≤ 4*r:=by linarith only [H,H',H'',mem_ball.mp huJ,mem_ball.mp huz,mem_ball.mp hz,mem_ball.mp hwI,hr]
      exact Set.mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hji⟩,huJ⟩
    refine ⟨c,(measureReal_mono hSub (wwDiskShade_ne_top Q x o e δ)).trans ?_⟩
    unfold wwDiskShade
    calc
      _ ≤ ∑i∈Q,(volume:Measure ℂ).real (ball (wwDiskCenter o e (x i)) δ):=measureReal_biUnion_finset_le Q _
      _=Real.pi*δ^2*(Q.card:ℝ):=by
        simp_rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hδ.le]
        simp[mul_comm]
  · refine ⟨0,?_⟩
    rw [Set.not_nonempty_iff_eq_empty.mp h,measureReal_empty]
    positivity

end
end R532
