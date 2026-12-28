module
public import R545.ActualPhysicalMapBox

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

theorem actual_box_block_lipschitz {d n b:ℕ}(hb:0 < b){F:EVec d → EVec n}
    {p:Fin b → EVec d}{r u N I:ℝ}{ell:NNReal}(hell:(ell:ℝ) ≤ 1)
    (W:PhysicalMapBox F p r u N I ell) (j:Fin b):LipschitzWith 1 (W.E j):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hs:0 < Real.sqrt (b:ℝ):=by positivity
  have hs1:1 ≤ Real.sqrt (b:ℝ):=by
    rw[←Real.sqrt_one];exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb.ne')
  have hh:(ell:ℝ)/(2*Real.sqrt (b:ℝ)) ≤ 1:=(div_le_iff₀ (by positivity)).mpr (by nlinarith)
  simpa using (W.lip j x y).trans (mul_le_mul_of_nonneg_right hh dist_nonneg)

theorem actual_box_sum_continuous {d n b:ℕ}(hb:0 < b){F:EVec d → EVec n}
    {p:Fin b → EVec d}{r u N I:ℝ}{ell:NNReal}(hell:(ell:ℝ) ≤ 1)
    (W:PhysicalMapBox F p r u N I ell):Continuous (blockSum W.P W.E):=by
  unfold blockSum
  exact continuous_finsetSum _ fun i _=>((W.P i).continuous.add
    (actual_box_block_lipschitz hb hell W i).continuous).comp (continuous_apply i)

theorem actual_box_sum_dist {d n b:ℕ}(hb:0 < b){F:EVec d → EVec n}
    {p:Fin b → EVec d}{r u N I:ℝ}{ell:NNReal}(hell:(ell:ℝ) ≤ 1)
    (W:PhysicalMapBox F p r u N I ell) (x y:Fin b → EVec d){D:ℝ}(hD:0 ≤ D)
    (hxy:∀i,dist (x i) (y i) ≤ D):
    dist (blockSum W.P W.E x) (blockSum W.P W.E y) ≤ 2*(b:ℝ)*D:=by
  rw[dist_eq_norm]
  unfold blockSum
  rw[←Finset.sum_sub_distrib]
  calc
    _  ≤  ∑i,‖(W.P i (x i)+W.E i (x i))-(W.P i (y i)+W.E i (y i))‖:=norm_sum_le _ _
    _  ≤  ∑_i:Fin b,2*D:=by
      apply Finset.sum_le_sum
      intro j _
      have hh:= (W.P j).le_opNorm (x j-y j)
      rw[map_sub,←dist_eq_norm,←dist_eq_norm] at hh
      have hP:dist (W.P j (x j)) (W.P j (y j)) ≤ D:=by
        calc
          _ ≤ _:=hh
          _ ≤ dist (x j) (y j):=by
            simpa using mul_le_mul_of_nonneg_right (normalizedBlocks_opNorm W.P W.normalized j) (dist_nonneg (x:=x j) (y:=y j))
          _ ≤ D:=hxy j
      have hE:dist (W.E j (x j)) (W.E j (y j)) ≤ D:=by
        have he:= (actual_box_block_lipschitz hb hell W j).dist_le_mul (x j) (y j)
        exact (show dist (W.E j (x j)) (W.E j (y j))≤dist (x j) (y j) by simpa using he).trans (hxy j)
      rw[←dist_eq_norm]
      exact (dist_add_add_le _ _ _ _).trans (by linarith)
    _ = _:=by simp <;> ring

def physicalBoxLaw {d n b:ℕ}(μ:Measure (EVec d)){F:EVec d → EVec n}
    {p:Fin b → EVec d}{r u N I:ℝ}{ell:NNReal}(W:PhysicalMapBox F p r u N I ell):Measure (EVec n):=
  (Measure.pi (fun _:Fin b=>μ)).map (blockSum W.P W.E)

theorem actual_box_law_properties {d n b:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {F:EVec d → EVec n}{p:Fin (b+1) → EVec d}{r u N I:ℝ}{ell:NNReal}
    {ρ C r₀:ℝ}(hell:(ell:ℝ) ≤ 1) (hρ:0 < ρ) (hC:1 ≤ C)
    (hpert:∀(e:EVec d),‖e‖=1 → ∀(t:ℝ) (E:EVec d → ℝ),LipschitzWith ell E → 
      ∀(z:EVec d) (r t':ℝ),0 < r → r ≤ r₀ → 0 < t' → t' < 1 → 
      μ (perturbTube (affinePerturbed e t E) z r (t'*r)) ≤ ENNReal.ofReal (C*t'^ρ)*μ (ball z (2*r)))
    (W:PhysicalMapBox F p r u N I ell)
    (K:Set (EVec d)) (hK:IsCompact K) (hFull:μ Kᶜ=0) (hp:∀i,p i∈K)
    (z:EVec d){R:ℝ}(hR:0 < R) (hBound:K⊆ball z R):
    IsProbabilityMeasure (physicalBoxLaw μ W) ∧
      wideEuclideanANC (physicalBoxLaw μ W) 6 r₀
        (fun t=>C*(Real.sqrt (b+1:ℝ)*t)^ρ*(9:ℝ)^d)∧
      ∀ᵐx∂physicalBoxLaw μ W,dist x (blockSum W.P W.E p) ≤ 4*(b+1:ℝ)*R:=by
  have hm:Measurable (blockSum W.P W.E):=(actual_box_sum_continuous (by omega) hell W).measurable
  have hProb:IsProbabilityMeasure (physicalBoxLaw μ W):=by
    constructor
    unfold physicalBoxLaw
    rw[Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]
  refine ⟨hProb,?_,?_⟩
  · exact actual_normalized_block_ANC (fun _:Fin (b+1)=>μ) (fun _=>K)
      (fun _=>hK) (fun _=>hFull) hell hρ hC (fun _=>hpert)
      W.P W.normalized W.E (by simpa using W.lip)
  · unfold physicalBoxLaw
    rw[ae_map_iff hm.aemeasurable (show MeasurableSet {x:EVec n|dist x (blockSum W.P W.E p) ≤ 4*(b+1:ℝ)*R} from
      measurableSet_le (by fun_prop) measurable_const)]
    have hP:∀ᵐx∂(Measure.pi (fun _:Fin (b+1)=>μ)),∀i,x i∈K:=
      ae_iff.mpr (mapProduct_supported K hK.isClosed.measurableSet hFull (b+1))
    filter_upwards[hP] with x hx
    have hxy (i:Fin (b+1)):dist (x i) (p i) ≤ 2*R:=by
      exact (dist_triangle (x i) z (p i)).trans (by rw[dist_comm z];linarith [show dist (x i) z < R from hBound (hx i),show dist (p i) z < R from hBound (hp i)])
    have hh:=actual_box_sum_dist (by omega : 0 < b+1) hell W x p (show 0 ≤ 2*R by positivity) hxy
    simp only[Nat.cast_add,Nat.cast_one] at hh
    exact hh.trans_eq (by ring)

end
end R545.Actual
