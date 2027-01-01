module
public import Gap.Core.Replacement.Weights

/-! # Exact time derivatives of both regularized masses -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Replacement
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Entropy
variable {n : ℕ} {p : ℝ → Amb n → ℝ} {φ : Amb n → ℝ} {x : Amb n} {K t : ℝ}

def logMass (p : ℝ → Amb n → ℝ) (t : ℝ) := ∫ z, p t z * marker t (p t z) ∂round n
def testMass (p : ℝ → Amb n → ℝ) (B : ℝ) (φ : Amb n → ℝ) (t : ℝ) :=
  ∫ z, test B (φ z) t (p t z) ∂round n
def logRate (p : ℝ → Amb n → ℝ) (t : ℝ) (z : Amb n) := dLog t (p t z) (lapS (p t) z)
def testRate (p : ℝ → Amb n → ℝ) (B : ℝ) (φ : Amb n → ℝ) (t : ℝ) (z : Amb n) :=
  dTest B (φ z) t (p t z) (lapS (p t) z)

theorem Bounds.scaled (h : Bounds p K) (γ : ℝ) :
    PositiveJoint (fun t z => scale γ t (p t z)) := by
  have hc : ContinuousOn (fun q : ℝ × Amb n => q.1^γ) (Ioi 0 ×ˢ shell n) :=
    continuousOn_fst.rpow_const fun _ hq => Or.inl (mem_Ioi.mp hq.1).ne'
  exact hc.mul h.joint

theorem Bounds.scale_pos (h : Bounds p K) (γ : ℝ) (q : ℝ × Amb n) (hq : q ∈ Ioi 0 ×ˢ shell n) :
    0 < scale γ q.1 (p q.1 q.2) := pos_scale γ hq.1 (h.positive _ hq.1 _ hq.2)

theorem Bounds.marked (h : Bounds p K) : PositiveJoint (fun t z => marker t (p t z)) :=
  ContinuousOn.log (ContinuousOn.add continuousOn_const (h.scaled (1/2)))
    (fun q hq => (add_pos zero_lt_one (h.scale_pos _ q hq)).ne')

theorem Bounds.share (h : Bounds p K) (γ : ℝ) :
    PositiveJoint (fun t z => fraction (scale γ t (p t z))) :=
  ContinuousOn.div (h.scaled γ) (ContinuousOn.add continuousOn_const (h.scaled γ))
    (fun q hq => (add_pos zero_lt_one (h.scale_pos _ q hq)).ne')

theorem Bounds.logRate (h : Bounds p K) : PositiveJoint (logRate p) :=
  ContinuousOn.add (ContinuousOn.mul h.marked h.lapJoint)
    (ContinuousOn.mul (h.share (1/2)) (ContinuousOn.add h.lapJoint
      (ContinuousOn.div h.joint (continuousOn_const.mul continuousOn_fst)
        (fun _ hq => (mul_pos zero_lt_two (mem_Ioi.mp hq.1)).ne'))))

theorem Bounds.log_mass_deriv (h : Bounds p K) (ht : 0 < t) :
    HasDerivAt (logMass p) (∫ z, Replacement.logRate p t z ∂round n) t :=
  PositiveJoint.deriv_integral (F := fun r z => p r z * marker r (p r z))
    (ContinuousOn.mul h.joint h.marked) h.logRate
    (fun r hr z hz => log_dt (P := fun v => p v z) hr (h.positive _ hr _ hz) (h.deriv r hr z hz)) ht

theorem Bounds.testMass_joint (h : Bounds p K) (B : ℝ) (hφ : Continuous φ) :
    PositiveJoint (fun t z => test B (φ z) t (p t z)) := by
  have hf : PositiveJoint (fun _ z => φ z) := (hφ.comp continuous_snd).continuousOn
  exact ContinuousOn.add (ContinuousOn.mul hf h.joint)
    (ContinuousOn.mul (ContinuousOn.sub continuousOn_const hf)
      (ContinuousOn.mul h.joint (h.share (3/4))))

theorem Bounds.testRate_joint (h : Bounds p K) (B : ℝ) (hφ : Continuous φ) :
    PositiveJoint (testRate p B φ) := by
  have hf : PositiveJoint (fun _ z => φ z) := (hφ.comp continuous_snd).continuousOn
  have hd : PositiveJoint (fun t z => (1+scale (3/4) t (p t z))^2) :=
    ContinuousOn.pow (ContinuousOn.add continuousOn_const (h.scaled (3/4))) 2
  have hne (q : ℝ × Amb n) (hq : q ∈ Ioi 0 ×ˢ shell n) :
      (1+scale (3/4) q.1 (p q.1 q.2))^2 ≠ 0 :=
    (sq_pos_of_pos (add_pos zero_lt_one (h.scale_pos _ q hq))).ne'
  have hr : PositiveJoint (fun t z => response (scale (3/4) t (p t z))) :=
    ContinuousOn.div (h.scaled _) hd hne
  have ha : PositiveJoint (fun t z => flux (scale (3/4) t (p t z)) B (φ z)) :=
    ContinuousOn.add (ContinuousOn.div hf hd hne) (ContinuousOn.mul continuousOn_const (h.share _))
  exact ContinuousOn.add (ContinuousOn.add (ContinuousOn.mul ha h.lapJoint)
    (ContinuousOn.mul (ContinuousOn.mul continuousOn_const hr) h.lapJoint))
    (ContinuousOn.div (ContinuousOn.mul (ContinuousOn.mul
      (ContinuousOn.mul continuousOn_const (ContinuousOn.sub continuousOn_const hf)) hr)
      h.joint) continuousOn_fst (fun _ hq => (mem_Ioi.mp hq.1).ne'))

theorem Bounds.test_mass_deriv (h : Bounds p K) (B : ℝ) (hφ : Continuous φ) (ht : 0 < t) :
    HasDerivAt (testMass p B φ) (∫ z, testRate p B φ t z ∂round n) t :=
  (h.testMass_joint B hφ).deriv_integral (h.testRate_joint B hφ)
    (fun r hr z hz => test_dt (P := fun v => p v z) B (φ z) hr
      (h.positive _ hr _ hz) (h.deriv r hr z hz)) ht

end YauGap.Replacement
