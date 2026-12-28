module
public import Mathlib
public import R545.ActualGlobalGraphOpen
public import R545.ActualProjectionFailure
public import R545.ActualCompactMapTheorem
public import R545.ActualLocalExtension
public import R545.ActualSharpFailure
public import R545.ActualCriticalEndpointComplete
public import R545.ActualCountableGroupedPrinciple

@[expose] public section
namespace PalomarR545
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace MeasureTheory
noncomputable section
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def FT {d : ℕ} (σ : Measure (Space d)) (ξ : Space d) : ℂ :=
  charFun σ (-(2 * Real.pi) • ξ)

def moment {d : ℕ} (σ : Measure (Space d)) (p : ℕ) (R : ℝ) : ℝ :=
  ∫ ξ in closedBall 0 R, ‖FT σ ξ‖ ^ p

def realMoment {d : ℕ} (σ : Measure (Space d)) (p R : ℝ) : ℝ :=
  ∫ ξ in ball 0 R, ‖FT σ ξ‖ ^ p

def convPower {G : Type*} [AddCommGroup G] [MeasurableSpace G] (μ : Measure G) : ℕ  →  Measure G
  | 0 => Measure.dirac 0
  | n+1 => convPower μ n ∗ μ

def groupWeight {d : ℕ} {ι : Type*} (S : Finset ι) (c : ι  →  ℝ)
    (ν : ι  →  Measure (Space d)) : Measure (Space d) :=
  ∑ i ∈ S, ENNReal.ofReal (c i) • ν i

def affinePush {d : ℕ} (ν : Measure (Space d)) (v : Space d)
    (A : Space d  →L[ℝ]  Space d) : Measure (Space d) :=
  ν.map (fun x => v + A x)

structure GroupData {d : ℕ} (μ : Measure (Space d)) (b : ℕ) (u a B D C c : ℝ) where
  good : Measure (Space d)
  error : Measure (Space d)
  goodFinite : IsFiniteMeasure good
  errorFinite : IsFiniteMeasure error
  decomposition : convPower μ b = good + error
  errorBound : error.real univ ≤ C * u^a
  n : ℕ
  weight : Fin n  →  ℝ
  weightNonneg : ∀ i, 0 ≤ weight i
  weightBound : ∑ i, weight i ≤ C * u^(-B)
  law : Fin n  →  Measure (Space d)
  lawProb : ∀ i, IsProbabilityMeasure (law i)
  linear : Fin n  →  (Space d  →L[ℝ]  Space d)
  shift : Fin n  →  Space d
  opBound : ∀ i, ‖linear i‖ ≤ C
  jacBound : ∀ i, c*u^D ≤ |LinearMap.det (linear i).toLinearMap|
  domination : good ≤ groupWeight Finset.univ weight
    (fun i => affinePush (law i) (shift i) (linear i))

universe ℓ

structure CountableGroupData {d : ℕ} (μ : Measure (Space d)) (b : ℕ) (u a B D C c : ℝ) where
  good : Measure (Space d)
  error : Measure (Space d)
  goodFinite : IsFiniteMeasure good
  errorFinite : IsFiniteMeasure error
  decomposition : convPower μ b = good + error
  errorBound : error.real univ ≤ C * u^a
  index : Type ℓ
  countable : Countable index
  weight : index  →  ℝ
  weightNonneg : ∀ i, 0 ≤ weight i
  weightSummable : Summable weight
  weightBound : (∑' i, weight i) ≤ C * u^(-B)
  law : index  →  Measure (Space d)
  lawProb : ∀ i, IsProbabilityMeasure (law i)
  linear : index  →  (Space d  →L[ℝ]  Space d)
  shift : index  →  Space d
  opBound : ∀ i, ‖linear i‖ ≤ C
  jacBound : ∀ i, c*u^D ≤ |LinearMap.det (linear i).toLinearMap|
  domination : good ≤ Measure.sum
    (fun i => ENNReal.ofReal (weight i) • affinePush (law i) (shift i) (linear i))

def κ (ε B D : ℝ) (h : ℕ) : ℝ := ε / (2 * (1 + 2 * B * (h:ℝ) + D))

def copies (d h : ℕ) (a κ : ℝ) : ℕ := h + ⌈(d:ℝ)/(2*a*κ)⌉₊


def slab {d:ℕ}(e:Space d)(b w:ℝ):Set (Space d):={x| |⟪e,x⟫-b|<w}

def modulus (φ:ℝ → ℝ):Prop:=∀ε > 0,∃t₀ > 0,∀t > 0,t < t₀ → φ t ≤ ε

def ANC {d:ℕ}(μ:Measure (Space d))(c r₀:ℝ)(φ:ℝ → ℝ):Prop:=
  ∀x∈μ.support,∀r > 0,r ≤ r₀ → ∀t > 0,t < 1 → ∀e:Space d,‖e‖=1 → ∀b:ℝ,
    μ (ball x r∩slab e b (t*r))≤ENNReal.ofReal (φ t)*μ (ball x (c*r))

def affinePerturbed {d:ℕ}(e:Space d)(b:ℝ)(E:Space d → ℝ)(x:Space d):ℝ:=⟪e,x⟫+b+E x

def perturbTube {d:ℕ}(H:Space d → ℝ)(z:Space d)(s a:ℝ):Set (Space d):=ball z s ∩ {x| |H x|≤a}

def graphMap {d:ℕ}(g:Space d → ℝ)(x:Space d):Space (d+1):=
  WithLp.toLp 2 (Fin.snoc (fun i=>x i) (g x))

def paraboloid {d:ℕ}:Space d → Space (d+1):=graphMap (fun x=>‖x‖^2)

def flattening {d:ℕ}(σ:Measure (Space d)):Prop:=
  ∀ε:ℝ,0 < ε → ∃p:ℝ,1 ≤ p∧∃C:ℝ,0 ≤ C∧∀R:ℝ,1 ≤ R → realMoment σ p R ≤ C*R^ε

def fullProjectionSecondMoment {d:ℕ}(μ:Measure (Space d)):Prop:=
  ∀η:ℝ,0 < η → ∃C:ℝ,0 ≤ C ∧ ∀R:ℝ,1 ≤ R → moment μ 2 R ≤ C*R^η

def criticalExponent (d:ℕ):ℝ:=2+4/(d:ℝ)

def positiveDensity {d:ℕ}(f:Space d → ℝ):Measure (Space d):=volume.withDensity (fun x=>ENNReal.ofReal (f x))

abbrev CoordWord (d k:ℕ):=Σl:Fin k,Fin (l.val+1) → Fin d

def wordDirections {d k:ℕ}(hd:0 < d)(w:CoordWord d k)(j:ℕ):Space d:=
  EuclideanSpace.basisFun (Fin d) ℝ (if hj:j < w.1.val+1 then w.2 ⟨j,hj⟩ else ⟨0,hd⟩)

def vectorJet {d n:ℕ}(F:Space d → Space n)(e:ℕ → Space d):ℕ → Space d → Space n
  | 0 => F
  | j+1 => fun x=>fderiv ℝ (vectorJet F e j) x (e j)

def coordJet {d n k:ℕ}(F:Space d → Space n)(hd:0 < d)(w:CoordWord d k)(x:Space d):Space n:=
  vectorJet F (wordDirections hd w) (w.1.val+1) x

def finiteJetSpanning {d n k:ℕ}(F:Space d → Space n)(hd:0 < d)(K:Set (Space d)):Prop:=
  ∀x∈K,Submodule.span ℝ (range (fun w:CoordWord d k=>coordJet F hd w x))=⊤

def reverseJetArgs {d:ℕ}(e:ℕ → Space d)(j:ℕ):Fin j → Space d:=fun i=>e (j-1-i.val)

def scalarCoordJet {d k:ℕ}(g:Space d → ℝ)(hd:0 < d)(w:CoordWord d k)(x:Space d):ℝ:=
  iteratedFDeriv ℝ (w.1.val+1) g x (reverseJetArgs (wordDirections hd w) (w.1.val+1))

def uniformGraphJet {d k:ℕ}(g:Space d → ℝ)(hd:0 < d)(m:ℝ):Prop:=
  ∀x,∃w:CoordWord d k,2 ≤ w.1.val+1∧m≤|scalarCoordJet g hd w x|


set_option maxHeartbeats 10000000
private theorem convPower_eq {G:Type*} [AddCommGroup G] [MeasurableSpace G]
    (μ:Measure G)(n:ℕ) : convPower μ n=R543.Actual.measurePower μ n := by
  induction n with
  | zero=>rfl
  | succ n ih => rw [convPower,R543.Actual.measurePower,ih]


private theorem vectorJet_eq {d n:ℕ}(F:Space d → Space n)(e:ℕ → Space d)(j:ℕ):
    vectorJet F e j=R545.Actual.vectorJet F e j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>rw[vectorJet,R545.Actual.vectorJet,ih]

private theorem coordJet_eq {d n k:ℕ}(F:Space d → Space n)(hd:0 < d)(w:CoordWord d k)(x:Space d):
    coordJet F hd w x=R545.Actual.coordJet F hd w x:=by
  unfold coordJet R545.Actual.coordJet
  rw[vectorJet_eq]
  rfl

private theorem span_eq {d n k:ℕ}(F:Space d → Space n)(hd:0 < d)(K:Set (Space d)):
    finiteJetSpanning (k:=k) F hd K ↔ R545.Actual.finiteJetSpanning (k:=k) F hd K:=by
  unfold finiteJetSpanning R545.Actual.finiteJetSpanning
  simp_rw[coordJet_eq]



theorem theorem_1_1_anc {d:ℕ}(hd:0 < d)(μ:Measure (Space d))[IsProbabilityMeasure μ]
    {c r₀:ℝ}(hc:1 ≤ c)(hr₀:0 < r₀)(φ:ℝ → ℝ)(hmod:modulus φ)(hANC:ANC μ c r₀ φ):
    flattening (μ.map (paraboloid (d:=d))) := by
  exact R545.Actual.actual_paraboloid_ANC_open hd μ hc hr₀ φ hmod hANC

theorem theorem_1_1_decay_counterexample {d:ℕ}(hd:0 < d){α:ℝ}(hα:0 < α)(hαd:α<(d:ℝ)/2):
    ∃μ:Measure (Space d),IsProbabilityMeasure μ∧μ (closedBall 0 2)ᶜ=0∧
      (∃C > 0,∀ξ,‖FT μ ξ‖ ≤ C*(1+‖ξ‖)^(-α))∧
      ∀p:ℝ,0 < p → ((min ((d:ℝ)/2-α) 1:ℝ):EReal)≤
        limsup (fun R:ℝ=>((Real.log (realMoment (μ.map (paraboloid (d:=d))) p R)/Real.log R:ℝ):EReal)) atTop := by
  exact R545.Actual.actual_paraboloid_decay_counterexample hd hα hαd

theorem theorem_1_1_projection_Lp_counterexample {d:ℕ}(hd:0 < d){p₀:ℝ}(hp₀:2 < p₀):
    ∃μ:Measure (Space d),IsProbabilityMeasure μ∧μ (closedBall 0 2)ᶜ=0∧
      MemLp (FT μ) (ENNReal.ofReal p₀) volume∧¬flattening (μ.map (paraboloid (d:=d))) := by
  exact R545.Actual.actual_projection_Lp_counterexample hd hp₀

theorem theorem_1_1_critical_endpoint {d:ℕ}(hd:0 < d)(μ:Measure (Space d))[IsProbabilityMeasure μ]
    (hM:fullProjectionSecondMoment μ):
    ∀ε:ℝ,0 < ε → ∃C:ℝ,0 ≤ C∧∀R:ℝ,1 ≤ R → realMoment (μ.map (paraboloid (d:=d))) (criticalExponent d) R ≤ C*R^ε := by
  exact R545.Actual.actual_paraboloid_critical_endpoint hd μ hM

theorem theorem_1_1_critical_sharpness {d:ℕ}(hd:0 < d):
    ∃μ:Measure (Space d),IsProbabilityMeasure μ∧μ (closedBall 0 1)ᶜ=0∧
      (∃f:Space d → ℝ,Measurable f∧(∀x,0 ≤ f x)∧MemLp f 2 volume∧μ=positiveDensity f)∧
      fullProjectionSecondMoment μ∧
      ∀p:ℝ,0 < p → p < criticalExponent d → 
        ∃ε:ℝ,0 < ε∧¬∃C:ℝ,0 ≤ C∧∀R:ℝ,1 ≤ R → realMoment (μ.map (paraboloid (d:=d))) p R ≤ C*R^ε := by
  exact R545.Actual.actual_paraboloid_critical_sharpness hd

theorem lemma_2_1_local_perturbation {d:ℕ}(c:ℝ)(φ:ℝ → ℝ)(hmod:modulus φ):
    ∃ell:NNReal,∃ρ C:ℝ,0 < ell∧0 < ρ∧0 < C∧
      ∀(μ:Measure (Space d))[IsProbabilityMeasure μ],∀r₀:ℝ,ANC μ c r₀ φ → 
      ∀(e:Space d),‖e‖=1 → ∀(b:ℝ)(E:Space d → ℝ),LipschitzWith ell E → 
      ∀(z:Space d)(r t:ℝ),0 < r → r ≤ r₀ → 0 < t → t < 1 → 
      μ (perturbTube (affinePerturbed e b E) z r (t*r))≤ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r)) := by
  exact R545.Actual.actual_local_perturbation c φ hmod

theorem lemma_2_1_local_extension {d:ℕ}(c:ℝ)(φ:ℝ → ℝ)(hmod:modulus φ):
    ∃ell:NNReal,∃ρ C:ℝ,0 < ell∧0 < ρ∧0 < C∧
      ∀(μ:Measure (Space d))[IsProbabilityMeasure μ],∀r₀:ℝ,ANC μ c r₀ φ → 
      ∀(e:Space d),‖e‖=1 → ∀(b:ℝ)(E:Space d → ℝ)(S:Set (Space d)),LipschitzOnWith ell E S → 
      ∀(z:Space d)(r t:ℝ),0 < r → r ≤ r₀ → 0 < t → t < 1 → ball z r⊆S → 
      μ (perturbTube (affinePerturbed e b E) z r (t*r))≤ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r)) := by
  exact R545.Actual.actual_local_perturbation_on c φ hmod

theorem proposition_3_1_grouped {d:ℕ}(μ:Measure (Space d))[IsFiniteMeasure μ]
    (hm:μ univ≤ 1){b:ℕ}(hb:0< b){a B D C c u₀:ℝ}
    (ha:0< a)(hB:0≤ B)(hD:0≤ D)(hC:1≤ C)(hc:0< c)(hu₀:0< u₀)
    (F:∀u:ℝ,u∈Ioo 0 u₀ →  GroupData μ b u a B D C c)
    (hUniform:∀η:ℝ,0< η → ∃h:ℕ,0< h ∧ ∃Q:ℝ,0≤ Q ∧
      ∀u (hu:u∈Ioo 0 u₀) (i:Fin (F u hu).n) r,1≤ r → 
        moment ((F u hu).law i) (2*h) r≤ Q*r^η)
    {ε:ℝ}(hε:0< ε)(hε1:ε< 1):
    ∃h:ℕ,0< h ∧ (∃Q:ℝ,0≤ Q ∧ ∀u (hu:u∈Ioo 0 u₀) (i:Fin (F u hu).n) r,1≤ r → 
      moment ((F u hu).law i) (2*h) r≤ Q*r^(ε/2)) ∧
    ∃K:ℝ,0≤ K ∧ ∀R≥1,moment μ (2*b*copies d h a (κ ε B D h)) R≤ K*R^ε := by
  let F' (u:ℝ) (hu:u∈Ioo 0 u₀) : R543.Actual.ActualGroupAt μ b u a B D C c :=
    { G := (F u hu).good
      E := (F u hu).error
      Gfinite := (F u hu).goodFinite
      Efinite := (F u hu).errorFinite
      split := by simpa [convPower_eq] using (F u hu).decomposition
      errorMass := (F u hu).errorBound
      n := (F u hu).n
      coeff := (F u hu).weight
      nonneg := (F u hu).weightNonneg
      coeffBound := (F u hu).weightBound
      ν := (F u hu).law
      prob := (F u hu).lawProb
      A := (F u hu).linear
      v := (F u hu).shift
      normBound := (F u hu).opBound
      detBound := (F u hu).jacBound
      domination := (F u hu).domination }
  exact R543.Actual.actual_grouped_convolution_principle μ hm hb ha hB hD hC hc hu₀ F' hUniform hε hε1

theorem proposition_3_1_grouped_countable {d:ℕ}(μ:Measure (Space d))[IsFiniteMeasure μ]
    (hm:μ univ≤ 1){b:ℕ}(hb:0< b){a B D C c u₀:ℝ}
    (ha:0< a)(hB:0≤ B)(hD:0≤ D)(hC:1≤ C)(hc:0< c)(hu₀:0< u₀)
    (F:∀u:ℝ,u∈Ioo 0 u₀ →  CountableGroupData μ b u a B D C c)
    (hUniform:∀η:ℝ,0< η → ∃h:ℕ,0< h ∧ ∃Q:ℝ,0≤ Q ∧
      ∀u (hu:u∈Ioo 0 u₀) (i:(F u hu).index) r,1≤ r → 
        moment ((F u hu).law i) (2*h) r≤ Q*r^η)
    {ε:ℝ}(hε:0< ε)(hε1:ε< 1):
    ∃h:ℕ,0< h ∧ (∃Q:ℝ,0≤ Q ∧ ∀u (hu:u∈Ioo 0 u₀) (i:(F u hu).index) r,1≤ r → 
      moment ((F u hu).law i) (2*h) r≤ Q*r^(ε/2)) ∧
    ∃K:ℝ,0≤ K ∧ ∀R≥1,moment μ (2*b*copies d h a (κ ε B D h)) R≤ K*R^ε := by
  let F' (u:ℝ) (hu:u∈Ioo 0 u₀) : R545.Actual.ActualCountableGroupAt μ b u a B D C c :=
    { G := (F u hu).good
      E := (F u hu).error
      Gfinite := (F u hu).goodFinite
      Efinite := (F u hu).errorFinite
      split := by simpa [convPower_eq] using (F u hu).decomposition
      errorMass := (F u hu).errorBound
      index := (F u hu).index
      countable := (F u hu).countable
      coeff := (F u hu).weight
      nonneg := (F u hu).weightNonneg
      summable := (F u hu).weightSummable
      coeffBound := (F u hu).weightBound
      ν := (F u hu).law
      prob := (F u hu).lawProb
      A := (F u hu).linear
      v := (F u hu).shift
      normBound := (F u hu).opBound
      detBound := (F u hu).jacBound
      domination := (F u hu).domination }
  exact R545.Actual.actual_countable_grouped_convolution_principle μ hm hb ha hB hD hC hc hu₀ F' hUniform hε hε1

theorem theorem_4_1_compact_finite_map {d n k:ℕ}(hd:0 < d)(hk:2 ≤ k)
    (c:ℝ)(φ:ℝ → ℝ)(hmod:modulus φ){ε:ℝ}(hε:0 < ε):
    ∃p:ℕ,0 < p∧Even p∧∀(μ:Measure (Space d))[IsProbabilityMeasure μ],∀r₀:ℝ,0 < r₀ → 
      ANC μ c r₀ φ → ∀(F:Space d → Space (n+1))(K U:Set (Space d)),
      IsCompact K → μ Kᶜ=0 → IsOpen U → K⊆U → ContDiffOn ℝ k F U → finiteJetSpanning (k:=k) F hd K → 
      ∃C:ℝ,0 ≤ C∧∀R:ℝ,1 ≤ R → moment (μ.map F) p R ≤ C*R^ε := by
  obtain ⟨p,hp,hEven,H⟩:=R545.Actual.actual_compact_finite_map (n:=n) hd hk c φ hmod hε
  refine ⟨p,hp,hEven,fun μ _ r₀ hr₀ hANC F K U hK hFull hU hKU hF hSpan=>?_⟩
  exact H μ r₀ hr₀ hANC F K U hK hFull hU hKU hF ((span_eq F hd K).1 hSpan)

theorem theorem_5_1_global_graph {d k:ℕ}(hd:0 < d)(hk:2 ≤ k)
    (μ:Measure (Space d))[IsProbabilityMeasure μ]
    {c r₀:ℝ}(hc:1 ≤ c)(hr₀:0 < r₀)(φ:ℝ → ℝ)(hmod:modulus φ)(hANC:ANC μ c r₀ φ)
    (g:Space d → ℝ)(hg:ContDiff ℝ k g){B m:ℝ}(hB:0 ≤ B)(hm:0 < m)
    (hDer:∀j:ℕ,2 ≤ j → j ≤ k → ∀x,‖iteratedFDeriv ℝ j g x‖ ≤ B)
    (hTop:UniformContinuous (iteratedFDeriv ℝ k g))(hJet:uniformGraphJet (k:=k) g hd m):
    flattening (μ.map (graphMap g)) := by
  exact R545.Actual.actual_global_finite_type_graph_open hd hk μ hc hr₀ φ hmod hANC g hg hB hm hDer hTop hJet

end
end PalomarR545
