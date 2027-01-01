module
public import Gap.Selection.SmoothEndpointSelection
public import Gap.Moving.IntrinsicHeatGraph
public import Gap.Recovery.RoundResolventCross

/-! # Smooth representatives of the actual weighted resolvent at arbitrary scales -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace YauGap
open Geometry Moving Selection Recovery Limit

variable {n : ℕ} {ρ F G b : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}

/-- The smooth test included into the weighted Hilbert space, with the same
representative in the closed second-derivative graph. -/
def smoothValue (p : RoundDensityBounds ρ) (f : SmoothSphereTests n) : Lp ℝ 2 (weighted ρ) :=
  weightedH2Value p (smoothGraphMap n f)

theorem smooth_resolvent_exists (hn : 0 < n) (h : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) (hs : 0 < s) (g : SmoothSphereTests n) :
    ∃ f : SmoothSphereTests n,
      smoothValue p f = weightedPhysicalResolvent hn p h.1.continuous hs (smoothValue p g) := by
  obtain ⟨f,hf⟩ := weightedGraphShift_preserves_smooth hn h p hs g
  exact ⟨f,congrArg (weightedH2Value p) hf⟩

theorem smooth_resolvent_iff (hn : 0 < n) (h : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) (hs : 0 < s) (f g : SmoothSphereTests n) :
    smoothValue p f = weightedPhysicalResolvent hn p h.1.continuous hs (smoothValue p g) ↔
      ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ f.val x = g.val x - f.val x := by
  let T := weightedGraphShift hn p h.1.continuous hs
  let V := weightedH2Value p
  let X := weightedH2X p h.1.continuous s
  let U := smoothGraphMap n
  change V (U f) = V (T.symm (V (U g))) ↔ _
  rw [(weightedH2Value_injective hn p h).eq_iff, ← T.injective.eq_iff,T.apply_symm_apply]
  change V (U f) + X (U f) = V (U g) ↔ _
  constructor
  · intro he x hx
    apply smooth_graph_chain hn p h s f (g-f) _ hx
    rw [map_sub,map_sub]
    exact eq_sub_of_add_eq' he
  · intro he
    have hv : V (U f) =ᵐ[weighted ρ] f.val := weightedH2Value_smooth_ae p (SmoothSphereTests.smooth f)
    have hw : V (U g) =ᵐ[weighted ρ] g.val := weightedH2Value_smooth_ae p (SmoothSphereTests.smooth g)
    have hu : X (U f) =ᵐ[weighted ρ] Xop s ρ f.val :=
      weightedH2X_smooth_ae p h.1.continuous s (SmoothSphereTests.smooth f)
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (V (U f)) (X (U f)),hv,hu,hw,h.2.2.1.2.1] with x ha hvx hux hwx hx
    rw [ha]
    change V (U f) x + X (U f) x = _
    rw [hvx,hux,hwx,he x hx]
    ring

theorem smooth_resolvent_cross (hn : 0 < n) (h : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) (hs : 0 < s)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hb : ContDiff ℝ ∞ b)
    (hX : ∀ x, ‖x‖ = Real.sqrt n → ρ x * b x = -s * lapS F x)
    (hP : smoothValue p ⟨F,hF⟩ =
      weightedPhysicalResolvent hn p h.1.continuous hs (smoothValue p ⟨G,hG⟩)) :
    ∀ x, ‖x‖ = Real.sqrt n → b x = G x - F x ∧
      F x • gradS b x - b x • gradS F x = F x • gradS G x - G x • gradS F x := by
  have he := (smooth_resolvent_iff hn h p hs ⟨F,hF⟩ ⟨G,hG⟩).mp hP
  have hb' (x) (hx : ‖x‖ = Real.sqrt n) : b x = G x - F x := by
    apply Eq.trans _ (he x hx)
    apply (eq_div_iff (h.2.2.2 x hx).1.ne').mpr
    rw [mul_comm,hX x hx,neg_mul]
  intro x hx
  refine ⟨hb' x hx,?_⟩
  simpa only [inv_one,one_smul] using round_resolvent_product_cross hn hF hG hb
    (δ := 1) one_ne_zero (fun y hy => (one_mul _).trans (hb' y hy)) hx

end YauGap
