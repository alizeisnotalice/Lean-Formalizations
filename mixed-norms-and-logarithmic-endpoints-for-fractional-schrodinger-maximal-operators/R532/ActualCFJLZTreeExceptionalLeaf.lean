module
public import R532.ActualCFJLZTreeRecurrence

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actual_CFJLZ_tree_exceptional {κ Nbound M R:ℝ}(hκ:0<κ)(hM:0≤M)(hNb:0≤Nbound){N:ℕ}(hN:0<N):
    ∃H₀ C:ℝ,1<H₀ ∧ 1≤C ∧
    ∀{ι:Type*}{D:CFJLZTreeData ι}{φ:ℝ→ℝ}{K:ℝ}(P:CFJLZPhysicalData D φ K M Nbound R N)
      (hκeq:D.κ=κ)(hH:H₀≤D.T.H){r k:ℕ}(hr:r+1≤D.T.depth)(hk:k<D.T.nodeCount (r+1)),
    D.energy (r+1) k≤ENNReal.ofReal (C^2*(D.T.branching:ℝ)^5)*
      ∑j∈Finset.range D.T.branching,D.energy r (D.T.child k j):=by
  obtain ⟨H₀,C,hH₀,hC,h⟩:=actual_CFJLZ_exceptional_stage (show 0≤1+2*Nbound by linarith) hκ hM hN
  refine ⟨H₀,C,hH₀,hC,?_⟩
  intro ι D φ K P hκeq hH r k hr hk
  by_cases hactive:(D.active (r+1) k).Nonempty
  · let S:=D.activeChildren r k
    let W:=fun j=>D.weight r (D.T.child k j)
    have hS:S.Nonempty:=treeActiveChildren_nonempty _ _ _ _ _ hactive
    have hpos:∀j∈S,∀z,0<W j z:=fun j hj z=>(P.node_mass_pos r _ (Finset.mem_filter.mp hj).2 z).2
    have hm:∀j∈S,Measurable (W j):=fun j hj=>(P.node_mass_measurable r _).2
    have hcomp:∀j∈S,weightComparable (W j) (1+2*Nbound) (D.slope (D.T.center (r+1) k)) (D.T.scale (r+1)) D.T.H N:=
      fun j hj=>(P.node_slope_comparable hr hk (treeDesc_subset _ _ _ _ _ _ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))).2
    have hmass:∀x,∑j∈S,W j x≤M:=by
      intro x
      rw [show (∑j∈S,W j x)=D.mass (r+1) k x from (D.mass_active_sum P.hΛ.le r k x).symm]
      exact (P.node_mass_bounds _ _ _).2.2
    have hcard:(S.card:ℝ)≤D.T.branching:=by exact_mod_cast ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range]))
    have hh:=h (D.slope (D.T.center (r+1) k)) (D.T.scale (r+1)) D.T.H (D.cap (r+1))
      (D.T.branching:ℝ) (D.T.scale_pos _) hH (D.T.scale_le_H _) (P.hcap _ hr) S
      (fun j=>D.Y r (D.T.child k j)) W hS hcard hpos hm hcomp hmass
    have hmassEq:D.mass (r+1) k = fun z=>∑j∈S,W j z:=funext (D.mass_active_sum P.hΛ.le r k)
    have hWeightEq:D.weight (r+1) k=fun z=>min (∑j∈S,W j z) (D.cap (r+1)):=by
      funext z; rw [D.weight_eq_min,D.mass_active_sum P.hΛ.le]
    have hYEQ:(D.Y (r+1) k:Plane→ℂ)=fun x=>massCutoff (fun z=>∑j∈S,W j z)
      (D.slope (D.T.center (r+1) k)) (D.T.scale (r+1)) D.T.H κ (D.cap (r+1)) (D.T.scale_pos _) x*
      (∑j∈S,D.Y r (D.T.child k j):Packet) x:=by
      funext x
      rw [D.Y_active_sum,D.cut_apply,CFJLZTreeData.χ,hmassEq,hκeq]
    unfold CFJLZTreeData.energy
    rw [hYEQ,hWeightEq]
    apply hh.trans
    apply mul_le_mul_right
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>zero_le)
  · rw [D.energy_inactive _ _ (Finset.not_nonempty_iff_eq_empty.mp hactive)]
    positivity

end
end R532.Decoupling
