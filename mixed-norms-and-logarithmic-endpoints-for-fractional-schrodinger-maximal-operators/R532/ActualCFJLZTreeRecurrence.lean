module
public import R532.ActualCFJLZTreeLocalStage

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem CFJLZPhysicalData.Y_support {ι:Type*}{D:CFJLZTreeData ι}{φ:ℝ→ℝ}{K M Nbound R:ℝ}{N:ℕ}
    (P:CFJLZPhysicalData D φ K M Nbound R N){r k:ℕ}(hr:r≤D.T.depth)(hk:k<D.T.nodeCount r):
    ForwardSupport (D.Y r k) (phaseBox (cyclePhase φ) (D.T.center r k/twoPi) (D.T.scale r) 6
      (R+32*cycleDerivativeBound Nbound 2+4)):=by
  apply D.Y_support (cyclePhase φ) (cycleDerivativeBound_nonneg P.Nbound_nonneg 2) P.hR
    ((cyclePhase_smooth P.hf).of_le (by simp)).contDiffOn
    (fun x hx=>cyclePhase_deriv_uniform P.hf P.Nbound_nonneg 2 (fun x hx j hj=>P.hφ x hx j (by omega)) x)
    (fun r k hk=>by rw [P.hslope,cyclePhase_center_deriv φ P.hf (D.T.center_bound hk)])
    (fun k hk i hi=>P.leaf_box hk hi) r hr k hk

/-- Actual stage constants now act on the literal finite tree, its actual
weights, actual cutoff convolution, and physical Fourier support.
No abstract child support or weight comparability appears as a premise. -/
theorem actual_CFJLZ_tree_interior {ρ κ Nbound M R c:ℝ}(hρ:0<ρ)(hκ:0<κ)(hM:0≤M)
    (hNb:0≤Nbound)(hR:0≤R)(hc:0<c){N:ℕ}(hN:0<N):
    ∃H₀:ℝ,1<H₀ ∧ ∃C:ℝ≥0∞,C<(⊤:ℝ≥0∞) ∧
    ∀{ι:Type*}{D:CFJLZTreeData ι}{φ:ℝ→ℝ}{K:ℝ}(P:CFJLZPhysicalData D φ K M Nbound R N)
      (n:ℕ)(hκeq:D.κ=κ)(hL:(D.T.branching:ℝ)=(2:ℝ)^n)(hBig:8≤D.T.branching)
      (hH:H₀≤D.T.H)(hcurv:∀x∈phaseDomain,c≤|iteratedDeriv 2 φ x|)
      {r k:ℕ}(hr:r+1≤D.T.depth)(hk:k<D.T.nodeCount (r+1))
      (hA:(D.T.branching:ℝ)^2≤D.T.scale (r+1))
      (hAH:D.T.scale (r+1)*(D.T.branching:ℝ)^2≤D.T.H),
    D.energy (r+1) k≤C*ENNReal.ofReal ((D.T.branching:ℝ)^ρ)*
      ∑j∈Finset.range D.T.branching,D.energy r (D.T.child k j):=by
  let M₂:=cycleDerivativeBound Nbound 2
  let M₃:=cycleDerivativeBound Nbound 3
  let Y:=R+32*M₂+4
  have hM₂:0≤M₂:=cycleDerivativeBound_nonneg hNb _
  have hM₃:0≤M₃:=cycleDerivativeBound_nonneg hNb _
  have hY:0≤Y:=by dsimp [Y]; positivity
  obtain ⟨H₀,hH₀,C,hC,h⟩:=actual_CFJLZ_physical_stage_sep hρ (show 0≤1+2*Nbound by linarith) hκ
    (by norm_num : 0≤(6:ℝ)) hY hM₂ hM₃ hc hM (div_pos (by norm_num : (0:ℝ)<4) twoPi_pos) hN
  refine ⟨H₀,hH₀,C,hC,?_⟩
  intro ι D φ K P n hκeq hL hBig hH hcurv r k hr hk hA hAH
  by_cases hactive:(D.active (r+1) k).Nonempty
  · let S:=D.activeChildren r k
    let a:=D.T.center (r+1) k/twoPi
    let W:=fun j=>D.weight r (D.T.child k j)
    have hS:S.Nonempty:=treeActiveChildren_nonempty _ _ _ _ _ hactive
    have hB:8≤(D.T.branching:ℝ):=by exact_mod_cast hBig
    have ha:a∈phaseDomain:=abs_lt.mp ((twoPi_center_bound D.T hk).trans_lt (by norm_num))
    have ha':D.T.center (r+1) k∈phaseDomain:=abs_lt.mp ((D.T.center_bound hk).trans_lt (by norm_num))
    have hcenter:c≤|iteratedDeriv 2 (cyclePhase φ) a|:=by
      dsimp [a]
      rw [cyclePhase_center_curvature φ P.hf (D.T.center_bound hk),abs_mul,abs_of_pos twoPi_pos]
      exact (hcurv _ ha').trans (le_mul_of_one_le_left (abs_nonneg _) twoPi_one_le)
    have hder:∀x∈phaseDomain,|iteratedDeriv 2 (cyclePhase φ) x|≤M₂ ∧ |iteratedDeriv 3 (cyclePhase φ) x|≤M₃:=by
      intro x hx
      exact ⟨cyclePhase_deriv_uniform P.hf hNb 2 (fun y hy j hj=>P.hφ y hy j (by omega)) x,
        cyclePhase_deriv_uniform P.hf hNb 3 (fun y hy j hj=>P.hφ y hy j (by omega)) x⟩
    have hpos:∀j∈S,∀z,0<W j z:=fun j hj z=>(P.node_mass_pos r _ (Finset.mem_filter.mp hj).2 z).2
    have hm:∀j∈S,Measurable (W j):=fun j hj=>(P.node_mass_measurable r _).2
    have hcomp:∀j∈S,weightComparable (W j) (1+2*Nbound) (deriv (cyclePhase φ) a) (D.T.scale (r+1)) D.T.H N:=by
      intro j hj
      dsimp [a]
      rw [cyclePhase_center_deriv φ P.hf (D.T.center_bound hk),←P.hslope]
      exact (P.node_slope_comparable hr hk (treeDesc_subset _ _ _ _ _ _ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))).2
    have hmass:∀x,∑j∈S,W j x≤M:=by
      intro x
      rw [show (∑j∈S,W j x)=D.mass (r+1) k x from (D.mass_active_sum P.hΛ.le r k x).symm]
      exact (P.node_mass_bounds _ _ _).2.2
    have hν (j:ℕ)(hj:j∈S):|D.T.center r (D.T.child k j)/twoPi-a|≤2/D.T.scale (r+1) ∧
        |D.T.center r (D.T.child k j)/twoPi|≤2:=by
      have hj':j<D.T.branching:=Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact ⟨center_cycle_dist D.T hr hj',twoPi_center_bound D.T (D.T.child_valid hr hk hj')⟩
    have hsp:∀i∈S,∀j∈S,i≠j→(4/twoPi)/(D.T.scale (r+1)*(D.T.branching:ℝ))≤
        |D.T.center r (D.T.child k i)/twoPi-D.T.center r (D.T.child k j)/twoPi|:=
      fun i hi j hj hij=>center_cycle_spacing D.T hr hij
    have hsup:∀j∈S,ForwardSupport (D.Y r (D.T.child k j))
        (phaseBox (cyclePhase φ) (D.T.center r (D.T.child k j)/twoPi) (D.T.scale (r+1)*(D.T.branching:ℝ)) 6 Y):=by
      intro j hj
      rw [←D.T.scale_child hr]
      exact P.Y_support (by omega) (D.T.child_valid hr hk (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
    have hh:=h n (D.T.scale (r+1)) D.T.H (D.T.branching:ℝ) (D.cap (r+1)) (D.T.scale_pos _)
      hL (by linarith) hA hAH hH (P.hcap _ hr) (cyclePhase φ) a
      ((cyclePhase_smooth P.hf).of_le (by simp)).contDiffOn ha hcenter hder
      S (fun j=>D.T.center r (D.T.child k j)/twoPi) (fun j=>D.Y r (D.T.child k j)) W
      hS hpos hm hcomp hmass hν hsp hsup
    have hmassEq:D.mass (r+1) k = fun z=>∑j∈S,W j z:=funext (D.mass_active_sum P.hΛ.le r k)
    have hWeightEq:D.weight (r+1) k=fun z=>min (∑j∈S,W j z) (D.cap (r+1)):=by
      funext z; rw [D.weight_eq_min,D.mass_active_sum P.hΛ.le]
    have hYEQ:(D.Y (r+1) k:Plane→ℂ)=fun x=>massCutoff (fun z=>∑j∈S,W j z)
      (deriv (cyclePhase φ) a) (D.T.scale (r+1)) D.T.H κ (D.cap (r+1)) (D.T.scale_pos _) x*
      (∑j∈S,D.Y r (D.T.child k j):Packet) x:=by
      funext x
      rw [D.Y_active_sum,D.cut_apply,CFJLZTreeData.χ,hmassEq,hκeq,P.hslope]
      rw [cyclePhase_center_deriv φ P.hf (D.T.center_bound hk)]
    unfold CFJLZTreeData.energy
    rw [hYEQ,hWeightEq]
    apply hh.trans
    apply mul_le_mul_right
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>zero_le)
  · rw [D.energy_inactive _ _ (Finset.not_nonempty_iff_eq_empty.mp hactive)]
    positivity

end
end R532.Decoupling
