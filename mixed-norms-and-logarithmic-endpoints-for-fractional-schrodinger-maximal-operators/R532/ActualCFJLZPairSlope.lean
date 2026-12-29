module
public import R532.ActualCFJLZCommonLengthEnergy
public import R532.ActualCFJLZLocalPhaseClass

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff

theorem phase_class_slope_lower {φ:ℝ → ℝ}{c:ℝ}{C:ℕ → ℝ}(hφ:ActualCFJLZPhaseClass C c φ)(hc:0<c)
    {x y:ℝ}(hx:|x| ≤ 2)(hy:|y| ≤ 2):
    c*|x-y| ≤ |deriv φ x-deriv φ y|:=by
  have hSub:Icc (-2:ℝ) 2⊆phaseDomain:=by
    intro u hu
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hDiff:ContDiffOn ℝ 1 (deriv φ) phaseDomain:=hφ.smooth.deriv_of_isOpen isOpen_Ioo (by simp)
  exact phaseSlope_bilipschitz_lower (deriv φ) c hc (hDiff.continuousOn.mono hSub)
    (hDiff.differentiableOn (by norm_num) |>.mono (Ioo_subset_Icc_self.trans hSub))
    (fun u hu=>by simpa [iteratedDeriv_succ,iteratedDeriv_one] using hφ.nondegenerate u (hSub (Ioo_subset_Icc_self hu)))
    (abs_le.mp hx) (abs_le.mp hy)

theorem phase_class_slope_upper {φ:ℝ → ℝ}{c:ℝ}{C:ℕ → ℝ}(hφ:ActualCFJLZPhaseClass C c φ)
    {x:ℝ}(hx:|x| ≤ 2):|deriv φ x| ≤ C 1:=by
  have hX:x∈phaseDomain:=⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩
  simpa [iteratedDeriv_one] using hφ.bounds 1 x hX

def BetaFrequencyTree.plusMidpoint (T:BetaFrequencyTree)(n:ℕ)(p:FrequencyNode×ℕ):ℝ:=
  (T.plusCellLo p.1 n p.2+T.plusCellHi p.1 n p.2)/2

theorem BetaFrequencyTree.plusMidpoint_near (T:BetaFrequencyTree)(n:ℕ)(p:FrequencyNode×ℕ)(hk:p.2<2^n):
    |T.plusMidpoint n p-T.center p.1.1 p.1.2| ≤ 6/T.scale p.1.1:=by
  have H:=T.plusCell_endpoints p.1 n p.2 hk
  unfold BetaFrequencyTree.plusMidpoint
  have hlo:H.1 = H.1:=rfl
  have h1:=H.1
  have h2:=H.2.2
  unfold BetaFrequencyTree.plusLeft at h1
  unfold BetaFrequencyTree.plusRight at h2
  exact abs_le.mpr ⟨by linarith only [h1,H.2.1],by linarith only [h2,H.2.1]⟩

theorem projection_pair_bad_members (F:Finset FrequencyNode)(B:Set Plane)(G:Plane → Finset FrequencyNode)
    (code:FrequencyNode → Plane → ℕ)(n:ℕ)(P:Finset (FrequencyNode×ℕ))
    (hP:P⊆selectedPairRoster F n)(μ:Measure Plane)(v:(FrequencyNode×ℕ)→ℝ)(S r b:ℝ)(z:Plane):
    let L:=projectionBadPairs P μ (selectedPairSets B G code n) v S r b z
    (∀p∈L,p.1∈G z∧p.2<2^n)∧Set.InjOn Prod.fst (↑L:Set (FrequencyNode×ℕ)):=by
  dsimp
  let L:=projectionBadPairs P μ (selectedPairSets B G code n) v S r b z
  have hSub:L⊆(selectedPairRoster F n).filter (fun p=>z∈selectedPairSets B G code n p):=by
    intro p hp
    have H:=Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hP H.1,H.2.1⟩
  refine ⟨?_,?_⟩
  · intro p hp
    have H:=Finset.mem_filter.mp (hSub hp)
    exact ⟨H.2.2.1,Finset.mem_range.mp (Finset.mem_product.mp H.1).2⟩
  · exact (selectedPair_one_depth_injective F B G code n z).mono hSub

/-- Literal common group at one point gives both slope counts via
the actual first and final deleter bounds. -/
theorem projection_pair_bad_count (T:BetaFrequencyTree)(F:Finset FrequencyNode)(B:Set Plane)
    (G:Plane → Finset FrequencyNode)(code:FrequencyNode → Plane → ℕ)(n:ℕ)(P:Finset (FrequencyNode×ℕ))
    (hP:P⊆selectedPairRoster F n)(μ:Measure Plane)(φ:ℝ → ℝ)
    (C:ℕ → ℝ)(c:ℝ)(hc:0<c)(hφ:ActualCFJLZPhaseClass C c φ)
    (hν:∀p∈P,|T.plusMidpoint n p| ≤ 2)
    {level:ℕ}(hLevel:level≤T.depth)(hG:∀z∈B,∀I∈G z,T.validNode I∧I.1=level)
    {β Λ:ℝ}(hβ:0 ≤ β)(hΛ:0 ≤ Λ)
    (hCap:∀z∈B,∀J,T.validNode J→level≤J.1→
      ((G z).filter (fun I=>T.ancestor I J)).card ≤ Λ*(1/T.scale J.1)^β)
    (S r b:ℝ)(z:Plane)(hz:z∈B)(x y:ℝ)(hxy:x<y):
    (((projectionBadPairs P μ (selectedPairSets B G code n) (fun p=>deriv φ (T.plusMidpoint n p)) S r b z).filter
        (fun p=>-deriv φ (T.plusMidpoint n p)∈Icc x y)).card:ℝ) ≤
      2*Λ*((T.branching:ℝ)*(12+1/c)*max (y-x) (1/T.scale level))^β:=by
  let v:=fun p=>deriv φ (T.plusMidpoint n p)
  let L:=projectionBadPairs P μ (selectedPairSets B G code n) v S r b z
  have H:=projection_pair_bad_members F B G code n P hP μ v S r b z
  have hSub:L⊆P:=Finset.filter_subset _ _
  have hNear:∀p∈L,|T.plusMidpoint n p-T.center level p.1.2| ≤ 6/T.scale level:=by
    intro p hp
    rw [←(hG z hz p.1 (H.1 p hp).1).2]
    exact T.plusMidpoint_near n p (H.1 p hp).2
  have hCV:∀p∈L,∀q∈L,c*|T.plusMidpoint n p-T.plusMidpoint n q| ≤ |(-v p)-(-v q)|:=by
    intro p hp q hq
    rw [show -v p - -v q=-(v p-v q) by ring,abs_neg]
    exact phase_class_slope_lower hφ hc (hν p (hSub hp)) (hν q (hSub hq))
  have hh:=projection_slope_window_count T (G z) hLevel (hG z hz) hβ hΛ (c:=c) hc
    (hCap z hz) L Prod.fst (T.plusMidpoint n) (fun p=>-v p) (fun p hp=>(H.1 p hp).1) H.2 hNear hCV x (y-x) (sub_pos.mpr hxy)
  rw [show x+(y-x)=y by ring] at hh; exact hh

end R532.CFJLZSelection
