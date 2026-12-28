module
public import R545.ActualFiniteOrderExplicit
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

def vectorJet {d n:ℕ}(F:EVec d → EVec n) (e:ℕ → EVec d):ℕ → EVec d → EVec n
  | 0 => F
  | j+1 => fun x=>fderiv ℝ (vectorJet F e j) x (e j)

theorem vectorJet_contDiffOn {d n:ℕ}(F:EVec d → EVec n) (e:ℕ → EVec d)
    {U:Set (EVec d)}(hU:IsOpen U){k:ℕ}(hF:ContDiffOn ℝ k F U)
    (j l:ℕ) (hjl:j+l ≤ k):ContDiffOn ℝ l (vectorJet F e j) U:=by
  induction j generalizing l with
  | zero => exact hF.of_le (by exact_mod_cast (show l≤k by omega))
  | succ j ih =>
    have hprev:=ih (l+1) (by omega)
    have hh:ContDiffOn ℝ l (fun x=>fderiv ℝ (vectorJet F e j) x) U:=
      hprev.fderiv_of_isOpen hU (by norm_num)
    exact hh.clm_apply contDiffOn_const

def vectorJetDerivative {d n:ℕ}(F:EVec d → EVec n) (e:ℕ → EVec d) (j:ℕ) (x:EVec d):
    EVec d→L[ℝ] EVec n:=fderiv ℝ (vectorJet F e j) x

/-- Uniform compact-neighborhood derivative data for all subsequent
directions, taken before the scalar projection. -/
theorem actual_vector_jet_data {d n:ℕ}(F:EVec d → EVec n) (e:ℕ → EVec d)
    (K U:Set (EVec d)) (hK:IsCompact K) (hU:IsOpen U) (hKU:K⊆U)
    (l:ℕ) (hF:ContDiffOn ℝ (l+1:ℕ) F U):
    ∃a>0,∃B≥0,
      (∀x∈K, ball x a⊆U) ∧
      (∀j < l+1,∀x∈U,HasFDerivAt (vectorJet F e j) (vectorJetDerivative F e j x) x) ∧
      (∀ε>0,∃r>0,∀x∈K,∀y∈ball x r,‖vectorJetDerivative F e l y-vectorJetDerivative F e l x‖ ≤ ε) ∧
      (∀j < l,∀x∈K,∀y∈ball x a,‖vectorJetDerivative F e j y-vectorJetDerivative F e j x‖ ≤ B*dist y x):=by
  obtain ⟨a,ha,hThick⟩:=hK.exists_cthickening_subset_open hU hKU
  let V:=cthickening a K
  have hV:IsCompact V:=hK.cthickening
  have hBall (x:EVec d) (hx:x∈K):ball x a⊆V:=
    ball_subset_closedBall.trans (closedBall_subset_cthickening hx a)
  have hMem (x:EVec d) (hx:x∈K):x∈V:=hBall x hx (mem_ball_self ha)
  have hDiff (j:ℕ) (hj:j < l+1) (x:EVec d) (hx:x∈U):
    HasFDerivAt (vectorJet F e j) (vectorJetDerivative F e j x) x:=by
    have hh:=vectorJet_contDiffOn F e hU hF j 1 (by omega)
    exact ((hh.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hTop:ContinuousOn (vectorJetDerivative F e l) U:=
    (vectorJet_contDiffOn F e hU hF l 1 (by omega)).continuousOn_fderiv_of_isOpen hU le_rfl
  have hUni:=Metric.uniformContinuousOn_iff.mp (hV.uniformContinuousOn_of_continuous (hTop.mono hThick))
  have hLower (j:Fin l):ContDiffOn ℝ 1 (vectorJetDerivative F e j) U:=
    (vectorJet_contDiffOn F e hU hF j 2 (by omega)).fderiv_of_isOpen hU (by norm_num)
  have hBd (j:Fin l):∃B:ℝ,∀x∈V,‖fderiv ℝ (vectorJetDerivative F e j) x‖ ≤ B:=
    hV.exists_bound_of_continuousOn ((hLower j).continuousOn_fderiv_of_isOpen hU le_rfl |>.mono hThick)
  choose b hb using hBd
  let B:=∑j:Fin l,max 0 (b j)
  have hb0:0 ≤ B:=Finset.sum_nonneg fun _ _=>le_max_left _ _
  refine ⟨a,ha,B,hb0,fun x hx=>(hBall x hx).trans hThick,hDiff,?_,?_⟩
  · intro ε hε
    obtain ⟨δ,hδ,huniform⟩:=hUni ε hε
    refine ⟨min δ a,lt_min hδ ha,fun x hx y hy=>?_⟩
    have hyV:=hBall x hx (ball_subset_ball (min_le_right _ _) hy)
    have hyδ:dist y x < δ:=(show dist y x < min δ a from hy).trans_le (min_le_left _ _)
    exact (show ‖vectorJetDerivative F e l y-vectorJetDerivative F e l x‖ < ε from
      by simpa only[dist_eq_norm] using huniform y hyV x (hMem x hx) hyδ).le
  · intro j hj x hx y hy
    let i:Fin l:=⟨j,hj⟩
    have hs:=convex_ball x a
    have hDer (z:EVec d) (hz:z∈ball x a):
      HasFDerivWithinAt (vectorJetDerivative F e j) (fderiv ℝ (vectorJetDerivative F e j) z) (ball x a) z:=by
      exact (((hLower i).differentiableOn (by norm_num) z (hThick (hBall x hx hz))).differentiableAt
        (hU.mem_nhds (hThick (hBall x hx hz)))).hasFDerivAt.hasFDerivWithinAt
    have hBound (z:EVec d) (hz:z∈ball x a):‖fderiv ℝ (vectorJetDerivative F e j) z‖ ≤ B:=by
      refine (hb i z (hBall x hx hz)).trans ((le_max_right (0:ℝ) (b i)).trans ?_)
      exact Finset.single_le_sum (fun k _=>le_max_left _ _) (Finset.mem_univ i)
    simpa only[dist_eq_norm] using hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
      hDer hBound (mem_ball_self ha) hy

theorem actual_inner_derivative_bound {d n:ℕ}(θ:EVec n) (hθ:‖θ‖=1)
    (A B:EVec d→L[ℝ] EVec n):
    ‖(innerSL ℝ θ).comp A-(innerSL ℝ θ).comp B‖ ≤ ‖A-B‖:=by
  rw[←ContinuousLinearMap.comp_sub]
  calc
    _  ≤  ‖innerSL ℝ θ‖*‖A-B‖:=ContinuousLinearMap.opNorm_comp_le _ _
    _ = _:=by rw[innerSL_apply_norm,hθ,one_mul]

/-- Actual finite-order power estimate uniform in the scalar normal
and tested subsets, with constants derived from a compact C^(l+1) map. -/
theorem actual_vector_jet_uniform_tube {d n:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {ell:NNReal}{ρ C r₀:ℝ}(hell:0 < ell) (hρ:0 < ρ) (hC:1 ≤ C) (hr₀:0 < r₀)
    (hpert:∀(e:EVec d),‖e‖=1 → ∀(b:ℝ) (E:EVec d → ℝ),LipschitzWith ell E → ∀(z:EVec d) (r t:ℝ),0 < r → r ≤ r₀ → 0 < t → t < 1 → μ (perturbTube (affinePerturbed e b E) z r (t*r)) ≤ ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r)))
    (F:EVec d → EVec n) (e:ℕ → EVec d) (he:∀j,‖e j‖=1)
    (K U:Set (EVec d)) (hK:IsCompact K) (hU:IsOpen U) (hKU:K⊆U)
    (l:ℕ) (hF:ContDiffOn ℝ (l+1:ℕ) F U){m:ℝ}(hm:0 < m):
    ∃D>0,∀(θ:EVec n),‖θ‖=1 → ∀(S:Set (EVec d)),S⊆K → (∀x∈S,m ≤ |⟪θ,vectorJet F e (l+1) x⟫|) → ∀b v:ℝ,0 < v → v < 1 → μ (S∩{x| |⟪θ,F x⟫-b| ≤ v}) ≤ ENNReal.ofReal (D*v^(finiteOrderExponent ρ l)):=by
  obtain ⟨a,ha,B,hB,hBall,hDer,hUni,hLow⟩:=actual_vector_jet_data F e K U hK hU hKU l hF
  obtain ⟨r,hr,hTop⟩:=hUni ((ell:ℝ)*m) (by positivity)
  let D:=finiteOrderCoeff d (ell:ℝ) ρ C r₀ a m r B l
  have hellR:0 < (ell:ℝ):=by exact_mod_cast hell
  have hD:0 < D:=by dsimp[D,finiteOrderCoeff];positivity
  refine ⟨D,hD,?_⟩
  intro θ hθ S hS hTopValue b v hv hv1
  let f (j:ℕ) (x:EVec d):ℝ:=⟪θ,vectorJet F e j x⟫
  let L (j:ℕ) (x:EVec d):EVec d→L[ℝ] ℝ:=(innerSL ℝ θ).comp (vectorJetDerivative F e j x)
  have hVar (j:ℕ) (x y:EVec d):‖L j y-L j x‖ ≤ ‖vectorJetDerivative F e j y-vectorJetDerivative F e j x‖:=
    actual_inner_derivative_bound θ hθ _ _
  have hChain:ActualDerivativeChain S a (l+1) f L e m:=by
    refine ⟨ha,fun j _=>he j,?_,?_,hTopValue,?_,?_⟩
    · intro j hj x hx y hy
      exact (innerSL ℝ θ).hasFDerivAt.comp y (hDer j hj y (hBall x (hS hx) hy))
    · intro j hj x hx;rfl
    · intro ε hε
      obtain ⟨δ,hδ,h⟩:=hUni ε hε
      exact ⟨δ,hδ,fun x hx y hy=>(hVar _ x y).trans (by simpa using h x (hS hx) y hy)⟩
    · exact ⟨B,hB,fun j hj x hx y hy=>(hVar _ x y).trans (hLow j (by omega) x (hS hx) y hy)⟩
  have hh:=actual_finite_order_tube_explicit μ hell hρ hC hr₀ hpert S (hK.totallyBounded.subset hS) hm l f L e hChain
    hr hB (fun x hx y hy=>(hVar _ x y).trans (hTop x (hS hx) y hy))
    (fun j hj x hx y hy=>(hVar _ x y).trans (hLow j hj x (hS hx) y hy)) b v hv hv1
  exact hh

end
end R545.Actual
