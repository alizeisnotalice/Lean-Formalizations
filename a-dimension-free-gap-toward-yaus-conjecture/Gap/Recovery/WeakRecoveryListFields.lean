module

public import Gap.Recovery.WeakRecoveryRepresentative
public import Gap.Recovery.WeakBorelNormalFamily
public import Gap.Recovery.RecoveryClippedFieldJets
public import Gap.Recovery.WeakBivectorJet

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Moving Endpoint TensorProduct
open scoped ContDiff Topology TensorProduct ENNReal

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance weakRecoveryBivectorMeasurableSpace : MeasurableSpace (FixedBivectors n) := borel _
local instance weakRecoveryBivectorBorelSpace : BorelSpace (FixedBivectors n) := ⟨rfl⟩

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

/-- Joint representatives of two projections of the same closed local
potential. The second parameter is the physical heat time. -/
structure WeakRecoveryJets (hn : 0 < n) (g : ι → ℝ → Amb n → ℝ) where
  source : ∀ i t,MemLp (fun x => L.ρ x*g i t x) 2 (round n)
  grad : ι → (ℝ × ℝ) → Amb n → Amb n
  hess : ι → (ℝ × ℝ) → Amb n → End n
  grad_measurable : ∀ i,Measurable (Function.uncurry (grad i))
  hess_measurable : ∀ i,Measurable (Function.uncurry (hess i))
  grad_repr : ∀ i t q,grad i (t,q) =ᵐ[round n]
    roundH2Gradient (closedRecoveryPrimitive hn (le_max_left 0 q) (source i t))
  hess_repr : ∀ i t q,hess i (t,q) =ᵐ[round n]
    roundH2Hess (closedRecoveryPrimitive hn (le_max_left 0 q) (source i t))

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem weakRecoveryJets_nonempty (hn : 0 < n) (hρ : Continuous L.ρ)
    {g : ι → ℝ → Amb n → ℝ} (hg : ∀ i,Measurable (Function.uncurry (g i)))
    (h₂ : ∀ i t,MemLp (fun x => L.ρ x*g i t x) 2 (round n)) :
    Nonempty (L.WeakRecoveryJets hn g) := by
  let F := fun (i : ι) (p : ℝ × ℝ) (x : Amb n) => L.ρ x*g i p.1 x
  have hF (i : ι) : Measurable (Function.uncurry (F i)) :=
    (hρ.measurable.comp measurable_snd).mul ((hg i).comp (measurable_fst.fst.prodMk measurable_snd))
  have hT : Measurable (fun q : ℝ × ℝ => max 0 q.2) := measurable_const.max measurable_snd
  choose G H hG hH hGe hHe using fun i =>
    closedRecoveryPrimitive_borel_jets hn (hF i) (fun p => h₂ i p.1) hT (fun p => le_max_left 0 p.2)
  exact ⟨⟨h₂,G,H,hG,hH,(fun i t q => hGe i (t,q)),fun i t q => hHe i (t,q)⟩⟩

variable {L} {hn : 0 < n} {g : ι → ℝ → Amb n → ℝ}

def weakPotentialBivector (J : L.WeakRecoveryJets hn g) (q : ℝ → ℝ → ℝ)
    (p : Sample n ι) : FixedBivectors n :=
  (Real.sqrt p.2.1/L.s) • sphereBivector n p.2.2.2
    (J.grad p.1 (p.2.1,q p.2.1 p.2.2.1) p.2.2.2)

set_option maxHeartbeats 850000 in
theorem weakPotentialBivector_measurable (J : L.WeakRecoveryJets hn g)
    {q : ℝ → ℝ → ℝ} (hq : Measurable (Function.uncurry q)) :
    Measurable (weakPotentialBivector J q) := by
  let R₀ := ℝ × ℝ × Amb n
  let p₀ : R₀ → (ℝ × ℝ) × Amb n := fun p => ((p.1,q p.1 p.2.1),p.2.2)
  have hq₀ : Measurable (fun p : R₀ => q p.1 p.2.1) :=
    hq.comp (measurable_fst.prodMk measurable_snd.fst)
  have hp₀ : Measurable p₀ := (measurable_fst.prodMk hq₀).prodMk measurable_snd.snd
  let D : Sample n ι → Amb n := fun p => J.grad p.1 (p₀ p.2).1 (p₀ p.2).2
  have hD : Measurable D :=
    measurable_from_prod_countable_right fun i => (J.grad_measurable i).comp hp₀
  have hL : Continuous (fun p : Amb n × Amb n => sphereBivector n p.1 p.2) :=
    sphereBivector_continuous continuous_fst continuous_snd
  have hB := hL.measurable.comp (measurable_snd.snd.snd.prodMk hD)
  have hC : Measurable (fun p : Sample n ι => Real.sqrt p.2.1/L.s) :=
    (Real.continuous_sqrt.measurable.comp measurable_snd.fst).div_const L.s
  exact hC.smul hB

def weakInitialLocalField (J : L.WeakRecoveryJets hn g) (p : Sample n ι) : FixedBivectors n :=
  L.scaledGradient p-weakPotentialBivector J (fun t _ => t) p

def weakShortLocalField (J : L.WeakRecoveryJets hn g) (p : Sample n ι) : FixedBivectors n :=
  L.scaledGradient p-weakPotentialBivector J (fun t r => r*t) p

def weakLocalAnnulusField (J : L.WeakRecoveryJets hn g) (p : Sample n ι) : FixedBivectors n :=
  weakPotentialBivector J (fun t r => t+r*t) p-weakPotentialBivector J (fun t _ => t) p

def weakClippedField (J : L.WeakRecoveryJets hn g) (β : ι → ℝ → Amb n → ℝ)
    (h : ℝ) (p : Sample n ι) : FixedBivectors n :=
  β p.1 p.2.1 p.2.2.2 • radialDetector (h^(-1/16 : ℝ)) (weakInitialLocalField J p)

theorem weakInitialLocalField_measurable (J : L.WeakRecoveryJets hn g) :
    Measurable (weakInitialLocalField J) :=
  L.scaledGradient_measurable.sub (weakPotentialBivector_measurable J (q := fun t _ => t) measurable_fst)

theorem weakShortLocalField_measurable (J : L.WeakRecoveryJets hn g) :
    Measurable (weakShortLocalField J) :=
  L.scaledGradient_measurable.sub (weakPotentialBivector_measurable J (q := fun t r => r*t) (measurable_snd.mul measurable_fst))

theorem weakLocalAnnulusField_measurable (J : L.WeakRecoveryJets hn g) :
    Measurable (weakLocalAnnulusField J) :=
  (weakPotentialBivector_measurable J (q := fun t r => t+r*t) (measurable_fst.add (measurable_snd.mul measurable_fst))).sub
    (weakPotentialBivector_measurable J (q := fun t _ => t) measurable_fst)

theorem weakClippedField_measurable (J : L.WeakRecoveryJets hn g)
    {β : ι → ℝ → Amb n → ℝ} (hβ : ∀ i,Measurable (Function.uncurry (β i))) {h : ℝ} (hh : 0 < h) :
    Measurable (weakClippedField J β h) := by
  have hm : Measurable (fun p : Sample n ι => β p.1 p.2.1 p.2.2.2) :=
    measurable_from_prod_countable_right fun i => (hβ i).comp (measurable_fst.prodMk measurable_snd.snd)
  exact hm.smul ((radialDetector_contDiff (Real.rpow_pos_of_pos hh _)).continuous.measurable.comp
    (weakInitialLocalField_measurable J))

end RecoveryGradientList

end YauGap.Recovery
