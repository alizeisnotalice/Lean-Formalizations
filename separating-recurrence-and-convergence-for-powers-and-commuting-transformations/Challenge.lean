module
public import Mathlib

/-! Independent manuscript statements under construction. This is not an accepted package. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace Cslib.Probability.PMF

open ENNReal

universe u v
variable {α : Type u} {β : Type v}

noncomputable def uniformOfFinset (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  refine PMF.ofFinset (fun a => if a ∈ s then s.card⁻¹ else 0) s ?_ ?_
  · simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    have : (s.card : ℝ≥0∞) ≠ 0 := by
      simpa only [Ne, Nat.cast_eq_zero, Finset.card_eq_zero] using
        Finset.ne_empty_iff_nonempty.2 hs
    exact ENNReal.mul_inv_cancel this <| ENNReal.natCast_ne_top s.card
  · exact fun x hx => by simp only [hx, ite_false]

noncomputable def uniformOfFintype (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  uniformOfFinset Finset.univ Finset.univ_nonempty

section Pi
variable {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, Finite (α i)]

open Classical in
/-- Draw each coordinate independently from its specified finite distribution. -/
noncomputable def pi (p : ∀ i, PMF (α i)) : PMF (∀ i, α i) :=
  let (i : ι) := Fintype.ofFinite (α i)
  PMF.ofFintype (fun outcome => ∏ i, p i (outcome i)) (by
    have hsum (i : ι) : ∑ a, p i a = 1 := by simpa only [tsum_fintype] using (p i).tsum_coe
    rw [← Fintype.prod_sum (fun i a => p i a)]
    simp only [hsum, Finset.prod_const_one])
end Pi
end Cslib.Probability.PMF

namespace PTZ.R564R566

def elemSym {d : ℕ} {K : Type*} [CommRing K] (k : ℕ) (x : Fin d → K) : K :=
  ∑ U ∈ (Finset.univ : Finset (Fin d)).powersetCard k, ∏ i ∈ U, x i

def elemGrad {d : ℕ} {K : Type*} [CommRing K] (k : ℕ) (x : Fin d → K) (i : Fin d) : K :=
  ∑ U ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
    if i ∈ U then ∏ j ∈ U.erase i, x j else 0

def axis {d : ℕ} (i : Fin d) : Fin d → ℤ := fun j => if j = i then 1 else 0

def diagonal (d : ℕ) : Fin d → ℤ := fun _ => 1

def labelQ (p : ℕ) (x : Fin (2*p-2) → ℤ) : ZMod p :=
  elemSym p (fun i => (x i : ZMod p))

def labelGrad (p : ℕ) (x : Fin (2*p-2) → ℤ) (i : Fin (2*p-2)) : ZMod p :=
  elemGrad p (fun j => (x j : ZMod p)) i

def circularA (p : ℕ) [NeZero p] (x y : Fin (2*p-2) → ℤ) : UnitAddCircle :=
  ZMod.toAddCircle (labelQ p x)

def circularB (p : ℕ) [NeZero p] (x y : Fin (2*p-2) → ℤ) : UnitAddCircle :=
  -ZMod.toAddCircle (∑ i, labelGrad p x i * (y i : ZMod p))

theorem lemma_direction {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (x : Fin (2*p-2) → ℤ) (t : ℤ) :
    (∀ i : Fin (2*p-2), let s := t • axis i;
       labelQ p (x+s)-labelQ p x-∑ j, labelGrad p x j * (s j : ZMod p) =
         labelQ p s ∧ labelQ p s = 0) ∧
    (let s := t • diagonal (2*p-2);
      labelQ p (x+s)-labelQ p x-∑ j, labelGrad p x j * (s j : ZMod p) =
         labelQ p s ∧ labelQ p s = (t : ZMod p)) ∧
    (∀ (s y : Fin (2*p-2) → ℤ), (∃ i, s = t • axis i) ∨ s = t • diagonal (2*p-2) →
      circularA p (x+s) y - circularA p x y + circularB p x (y+s) - circularB p x y =
        ZMod.toAddCircle (labelQ p s)) := by
  sorry

open Set MeasureTheory
open scoped Pointwise ENNReal

def unitCircleTripleIntegral (U V W : Set UnitAddCircle) : ℝ :=
  ∫ a : UnitAddCircle, ∫ b : UnitAddCircle,
    U.indicator (fun _=> (1:ℝ)) a * V.indicator (fun _=> (1:ℝ)) b *
      W.indicator (fun _=> (1:ℝ)) (a+b)

def centeredArc (h : ℝ) : Set UnitAddCircle := {x| ‖x‖<h}

theorem proposition_area :
    (∀ U V W : Set UnitAddCircle, MeasurableSet U → MeasurableSet V → MeasurableSet W →
      (∃ ξ : UnitAddCircle,ξ∉U+V-W) → unitCircleTripleIntegral U V W ≤ 1/12) ∧
    (∃ ξ : UnitAddCircle,ξ∉centeredArc (1/6)+centeredArc (1/6)-centeredArc (1/6)) ∧
    unitCircleTripleIntegral (centeredArc (1/6)) (centeredArc (1/6)) (centeredArc (1/6))=1/12 := by
  sorry

open Finset

abbrev IntWeights := AddMonoidAlgebra ℝ ℤ

def lawL1 (w : IntWeights) : ℝ := w.coeff.sum fun _ v => |v|

def lawTranslate (z : ℤ) (w : IntWeights) : IntWeights := AddMonoidAlgebra.single z 1*w

def intDirac (z : ℤ) : IntWeights := AddMonoidAlgebra.single z 1

def uniformIntLaw (H : ℕ) : IntWeights :=
  ∑ j∈range H,AddMonoidAlgebra.single ((j:ℤ)+1) ((H:ℝ)⁻¹)

def intScaleHom (c : ℤ) : ℤ→+ℤ where
  toFun x := c*x
  map_zero' := mul_zero _
  map_add' := mul_add _

def scaledLaw (c : ℤ) (a : IntWeights) : IntWeights :=
  AddMonoidAlgebra.mapDomainRingHom ℝ (intScaleHom c) a

structure ParameterBoxes where
  count : ℕ→ℕ
  coeff : ℕ→ℕ→ℤ
  orderCoeff : ℕ→ℤ
  orderMax : ℕ→ℕ
  H : ℝ→ℕ→ℕ
  J : ℝ→ℕ→ℕ
  H_pos : ∀ u i,0<H u i
  J_pos : ∀ u i,0<J u i
  orderMax_pos : ∀ i,0<orderMax i

def boxBudget (B : ParameterBoxes) (u v : ℝ) (i : ℕ) : ℝ :=
  (B.count i:ℝ)*(B.H u i:ℝ)/(B.H v i:ℝ)+((B.J u i:ℝ)+(B.orderMax i:ℝ))/(B.J v i:ℝ)

def boxGamma (B : ParameterBoxes) (u : ℝ) (i : ℕ) : IntWeights :=
  ∏j∈range (B.count i),scaledLaw (B.coeff i j) (uniformIntLaw (B.H u i))

def boxRho (B : ParameterBoxes) (u : ℝ) (i : ℕ) : IntWeights :=
  boxGamma B u i * scaledLaw (B.orderCoeff i) (uniformIntLaw (B.J u i))

def boxTerminals (B : ParameterBoxes) (i : ℕ) : Finset ℤ :=
  (Finset.Icc (1:ℤ) (B.orderMax i:ℤ)).image (fun s=>B.orderCoeff i*s)

def finiteSigma (ρ γ : ℕ→IntWeights) (r N : ℕ) (t : ℤ) : IntWeights :=
  (∏i∈Finset.Ico r N,ρ i) * γ N * intDirac t

def Absorbs (ρ γ : ℝ→ℕ→IntWeights) (C : ℕ→Finset ℤ) : Prop :=
  ∀ u v : ℝ, 0 < u → u < v → v < 1 → ∀ ε > 0, ∃ K : ℕ,
    ∀ (r m N M : ℕ), K ≤ m → r ≤ m → m ≤ N → N < M →
      ∀ t∈C N,∀ z∈C M,∀ h : ℤ,(finiteSigma (ρ u) (γ u) m N t).coeff h≠0 →
        lawL1 (lawTranslate h (finiteSigma (ρ v) (γ v) r M z)-finiteSigma (ρ v) (γ v) r M z)<ε

theorem corollary_boxes (B : ParameterBoxes)
    (hSum : ∀ u v : ℝ, 0 < u → u < v → v < 1 → Summable (boxBudget B u v)) :
    Absorbs (boxRho B) (boxGamma B) (boxTerminals B) := by
  sorry

section FiniteRecurrenceStatement

variable {p : ℕ} [Fact p.Prime] {P E : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype E] {Q : P→Type*} [∀ i,Fintype (Q i)]

def tableTensor (w : PMF E) (row : E→∀ i,Q i) (label : E→ZMod p)
    {n : ℕ} (a : Fin n→ZMod p) (F : ∀ i,(Fin n→Q i)→ℂ) : ℂ :=
  ∑ e : Fin n→E,
    (((∏ j, (w (e j)).toReal : ℝ)):ℂ) *
      (∏ j, ZMod.stdAddChar (a j*label (e j))) *
      (∏ i, F i (fun j=>row (e j) i))

end FiniteRecurrenceStatement

section ProbabilityActionStatement

structure ProbabilityAction (G Ω : Type*) [AddCommGroup G] [MeasurableSpace Ω]
    (μ : Measure Ω) where
  shift : G→Ω→Ω
  shift_zero : ∀ x,shift 0 x=x
  shift_add : ∀ h k x,shift (h+k) x=shift h (shift k x)
  preserving : ∀ h,MeasurePreserving (shift h) μ μ

variable {G Ω : Type*} [AddCommGroup G] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {α : Type*} [Fintype α] [Nonempty α]

def actionRecEvent (V : ProbabilityAction G Ω μ) (A : Set Ω) (a : α→ℤ) (h : G) : Set Ω :=
  ⋂ i : α, V.shift (a i • h) ⁻¹' A

def actionRec (V : ProbabilityAction G Ω μ) (A : Set Ω) (a : α→ℤ) (h : G) : ℝ :=
  μ.real (actionRecEvent V A a h)

end ProbabilityActionStatement

section ActualRecurrenceStatement

variable {p:ℕ} [Fact p.Prime] {X E α Ω:Type*} [AddCommGroup X] [Fintype E] [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def finiteTableColumns (a : α→ℤ) (base step : E→X) (e:E) (i:α) : X := base e+a i • step e

def finiteColumnAlphabet (a:α→ℤ) (base step:E→X) (i:α) := Set.range (fun e=>finiteTableColumns a base step e i)

instance finiteColumnAlphabet_finite (a:α→ℤ) (base step:E→X) (i:α) : Finite (finiteColumnAlphabet a base step i) :=
  Set.Finite.to_subtype (Set.finite_range _)

noncomputable instance finiteColumnAlphabet_fintype (a:α→ℤ) (base step:E→X) (i:α) : Fintype (finiteColumnAlphabet a base step i) := Fintype.ofFinite _

def finiteTableRow (a:α→ℤ) (base step:E→X) (e:E) (i:α) : finiteColumnAlphabet a base step i :=
  ⟨finiteTableColumns a base step e i,⟨e,rfl⟩⟩

def TableAdmitsDecay (a:α→ℤ) (base step:E→X) (q:X→ZMod p) : Prop :=
  ∀ w:PMF E,(∀ e,e∈w.support) → ∃ρ:ℝ,0≤ρ ∧ ρ<1 ∧ ∀ (n:ℕ) (c:Fin n→ZMod p) (F:∀i:α,(Fin n→finiteColumnAlphabet a base step i)→ℂ),
    (∀i v,‖F i v‖≤1) → ‖tableTensor w (finiteTableRow a base step) (q∘step) c F‖≤ρ^(univ.filter fun j=>c j≠0).card

universe u_4 u_5 u_6 u_7
theorem lemma_finite_recurrence (α:Type u_4) [Fintype α] [DecidableEq α] [Nonempty α]
    (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) :
    ∃ c:ℝ,0<c ∧ ∀ (p:ℕ) [Fact p.Prime] (X:Type u_5) (E:Type u_6) [AddCommGroup X] [Fintype E]
      (a:α→ℤ) (base step:E→X) (q:X→ZMod p) (hq:q 0=0) (e0:E) (_h0:step e0=0)
      (w:PMF E) (hw:∀e,e∈w.support),
      TableAdmitsDecay a base step q →
      ∃ R:ℕ, ∀ r≥R,∀ {Ω:Type u_7} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
        (V:ProbabilityAction (Fin r→X) Ω μ) (A:Set Ω), MeasurableSet A → δ≤μ.real A →
        ∀ b:ZMod p, ∃ h:Fin r→X, h≠0 ∧ (∀j,∃ e:E, h j=step e) ∧
            (∑j,q (h j))=b ∧ c≤actionRec V A a h := by
  sorry

end ActualRecurrenceStatement

section TableCorrelationStatement
variable {p:ℕ} [Fact p.Prime] {X E α Ω:Type*} [AddCommGroup X] [Fintype E] [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def tableStepVec {r:ℕ} (step:E→X) (e:Fin r→E) : Fin r→X := fun l=>step (e l)

def rowPi (w : PMF E) (r:ℕ) : PMF (Fin r→E) := Cslib.Probability.PMF.pi fun _=>w
end TableCorrelationStatement

section LabelFourierStatement
variable {A : Type*} [Fintype A] {p:ℕ} [Fact p.Prime]

def pmfExpectR (w : PMF A) (F : A→ℝ) : ℝ := ∑x,(w x).toReal*F x

def pmfExpectC (w : PMF A) (F : A→ℂ) : ℂ := ∑x,((w x).toReal:ℂ)*F x

def labelRestricted (w : PMF A) (ℓ : A→ZMod p) (b : ZMod p) (F : A→ℝ) : ℝ :=
  pmfExpectR w (fun x=>if ℓ x=b then F x else 0)
end LabelFourierStatement

section ComplexConditionStatement
variable {A : Type*} [Fintype A] {p:ℕ} [Fact p.Prime]

def labelRestrictedC (w:PMF A) (ℓ:A→ZMod p) (b:ZMod p) (F:A→ℂ) : ℂ :=
  pmfExpectC w (fun x=>if ℓ x=b then F x else 0)

def conditionedExpectC (w:PMF A) (ℓ:A→ZMod p) (b:ZMod p) (F:A→ℂ) : ℂ :=
  labelRestrictedC w ℓ b F / (labelRestricted w ℓ b (fun _=>1):ℂ)
end ComplexConditionStatement

section UniformMultiplierStatement
variable {p:ℕ} [Fact p.Prime]

def multiplier (H:ℕ) (j:Fin H) : ℤ := (j.val:ℤ)+1
end UniformMultiplierStatement

section MultiplierCorrelationStatement
variable {p:ℕ} [Fact p.Prime] {X E α Ω:Type*} [AddCommGroup X] [Fintype E] [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]

def multiScale {r:ℕ} (t:Fin r→ℤ) : (Fin r→X)→+(Fin r→X) where
  toFun v:=fun j=>t j • v j
  map_zero' := by funext j; simp
  map_add' x y := by funext j; simp [smul_add]

def multiLabel {r:ℕ} (lab:E→ZMod p) (t:Fin r→ℤ) (e:Fin r→E) : ZMod p := ∑j,(t j:ZMod p)*lab (e j)

def powerPoint (V:ProbabilityAction ℤ Ω μ) (a:α→ℤ) (f:α→Ω→ℂ) (n:ℤ) (x:Ω) : ℂ :=
  ∏ i,f i (V.shift (a i*n) x)

def powerCorrelation (V:ProbabilityAction ℤ Ω μ) (a:α→ℤ) (f:α→Ω→ℂ) (n:ℤ) : ℂ :=
  ∫x,powerPoint V a f n x ∂μ

end MultiplierCorrelationStatement

section MultiplierJointStatement
variable {p:ℕ} [Fact p.Prime] {E:Type*} [Fintype E]

def uniformMultiplierPMF (H:ℕ) (hH:0<H) : PMF (Fin H) := by
  letI : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
  exact Cslib.Probability.PMF.uniformOfFintype (Fin H)

def multiplierTuplePMF {r:ℕ} (H:Fin r→ℕ) (hH:∀j,0<H j) : PMF (∀j,Fin (H j)) :=
  Cslib.Probability.PMF.pi fun j=>uniformMultiplierPMF (H j) (hH j)

def jointMultiplierPMF {r:ℕ} (H:Fin r→ℕ) (hH:∀j,0<H j) (w:PMF E) : PMF ((∀j,Fin (H j))×(Fin r→E)) :=
  (multiplierTuplePMF H hH).bind (fun t=>(rowPi w r).map (Prod.mk t))

def tupleMultiplier {r:ℕ} (H:Fin r→ℕ) (t:∀j,Fin (H j)) : Fin r→ℤ := fun j=>multiplier (H j) (t j)
end MultiplierJointStatement

section MultiplierBoundStatement
variable {p:ℕ} [Fact p.Prime] {E X α Ω:Type*} [Fintype E] [AddCommGroup X]
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]

def jointLabel {r:ℕ} (lab:E→ZMod p) (H:Fin r→ℕ) (x:(∀j,Fin (H j))×(Fin r→E)) : ZMod p :=
  multiLabel lab (tupleMultiplier H x.1) x.2

def jointEffective {r:ℕ} (step:E→X) (H:Fin r→ℕ) (x:(∀j,Fin (H j))×(Fin r→E)) : Fin r→X :=
  multiScale (tupleMultiplier H x.1) (tableStepVec step x.2)

def jointTime {r:ℕ} (step:E→X) (H:Fin r→ℕ) (φ:(Fin r→X)→+ℤ) (c:ℤ) (x:(∀j,Fin (H j))×(Fin r→E)) : ℤ :=
  c+φ (jointEffective step H x)

def fixedTableTensorDecay (a:α→ℤ) (base step:E→X) (w:PMF E) (lab:E→ZMod p) (ρ:ℝ) : Prop :=
  ∀ (r:ℕ) (c:Fin r→ZMod p) (F:∀i:α,(Fin r→finiteColumnAlphabet a base step i)→ℂ),
    (∀i v,‖F i v‖≤1) → ‖tableTensor w (finiteTableRow a base step) lab c F‖≤ρ^(univ.filter fun j=>c j≠0).card
end MultiplierBoundStatement

section SpanFillStatement
variable {Ω β:Type*} [MeasurableSpace Ω] [Fintype β] {μ:Measure Ω} [IsProbabilityMeasure μ]

def withZeroPosition (a:β→ℤ) : Option β→ℤ := fun i=>i.elim 0 a
end SpanFillStatement

section ConditionL2Statement
variable {A Ω:Type*} [Fintype A] [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {p:ℕ} [Fact p.Prime]

def conditionDiff (w:PMF A) (ℓ:A→ZMod p) (b:ZMod p) (ψ:A→Ω→ℂ) (x:Ω) : ℂ :=
  conditionedExpectC w ℓ b (fun a=>ψ a x)-pmfExpectC w (fun a=>ψ a x)
end ConditionL2Statement
section UniformConditioningTheoremStatement
universe u_1 u_3 u_4
variable {p:ℕ} [Fact p.Prime] {E:Type u_1} [Fintype E]
theorem lemma_uniform_conditioning {r k:ℕ} (hp:2<p) (base step:E→(Fin (2*p-2)→ℤ)) (w:PMF E)
    (hdir:∀ e:E,∃ t:ℤ,(∃ i,step e=t • axis i) ∨ step e=t • diagonal (2*p-2))
    (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ<1) (hT:fixedTableTensorDecay (fun i:Fin (k+1)=>(i.val:ℤ)) base step w (labelQ p∘step) ρ)
    (H:Fin r→ℕ) (hH:∀j,0<H j) (hpτ:(p:ℝ)*((1+ρ)/2)^r≤1/2) :
    (∀ x:(∀j,Fin (H j))×(Fin r→E),jointLabel (labelQ p∘step) H x=∑j,labelQ p (jointEffective step H x j)) ∧
    (∀ b:ZMod p,|labelRestricted (jointMultiplierPMF H hH w) (jointLabel (labelQ p∘step) H) b (fun _=>1)-1/(p:ℝ)|≤((1+ρ)/2)^r) ∧
    (∀ {Ω:Type u_3} {β:Type u_4} [MeasurableSpace Ω] [Fintype β] (μ:Measure Ω) [IsProbabilityMeasure μ] (V:ProbabilityAction ℤ Ω μ)
      (a:β→ℤ) (d:ℤ) (ha:∀i:Option β,d≤withZeroPosition a i ∧ withZeroPosition a i≤d+(k:ℤ))
      (f:β→Ω→ℂ), (∀i,Measurable (f i)) → (∀i x,‖f i x‖≤1) →
      ∀ (φ:(Fin r→(Fin (2*p-2)→ℤ))→+ℤ) (c:ℤ) (b:ZMod p),
      Real.sqrt (∫ x,‖conditionDiff (jointMultiplierPMF H hH w) (jointLabel (labelQ p∘step) H) b
         (fun v=>powerPoint V a f (jointTime step H φ c v)) x‖^2 ∂μ) ≤ Real.sqrt (8*(p:ℝ)*((1+ρ)/2)^r)) := by
  sorry
end UniformConditioningTheoremStatement

section MixedRadixStatement
open scoped BoundedContinuousFunction Topology

def radixPos (b : ℕ→ℕ) (P₀ : ℕ) : ℕ→ℕ
  | 0 => P₀
  | l+1 => b l * radixPos b P₀ l

abbrev PlaneShiftSpace (K : Type*) := (ℤ×ℤ)→K

def planeShift {K : Type*} (h : ℤ×ℤ) (ω : PlaneShiftSpace K) : PlaneShiftSpace K :=
  fun z=>ω (z+h)

def blockOffset (m:ℕ→ℕ) (j:ℕ) : ℕ := ∑i∈range j,m i

def blockIndex (m:ℕ→ℕ) (j:ℕ) (i:Fin (m j)) : ℕ := blockOffset m j+i.val

def blockLinearCode (m P:ℕ→ℕ) (j:ℕ) : (Fin (m j)→ℤ)→+ℤ where
  toFun h:=∑i,(P (blockIndex m j i):ℤ)*h i
  map_zero':=by simp
  map_add' x y:=by simp [mul_add,sum_add_distrib]

def blockDigitBound (m:ℕ→ℕ) (S:∀ j,Finset (Fin (m j)→ℤ)) (j:ℕ) (i:Fin (m j)) : ℕ :=
  (S j).sup (fun v=>(v i).natAbs)

def universalDigitBound (m:ℕ→ℕ) (S:∀ j,Finset (Fin (m j)→ℤ)) (l:ℕ) : ℕ := by
  classical
  exact if h:∃ z:Σj:ℕ,Fin (m j),blockIndex m z.1 z.2=l then
    max 1 (blockDigitBound m S h.choose.1 h.choose.2) else 1

def allowedBlockPrefix (m:ℕ→ℕ) (S:∀j,Finset (Fin (m j)→ℤ)) (N:ℕ) (h:∀j,Fin (m j)→ℤ) : Prop :=
  (∀j,h j∈S j) ∧ ∀j≥N,h j=0

def blockPrefixCode (m P:ℕ→ℕ) (N:ℕ) (h:∀j,Fin (m j)→ℤ) : ℤ :=
  ∑j:Fin N,blockLinearCode m P j (h j)

abbrev CircleBlockFunctions (m:ℕ→ℕ) := ∀j,(Fin (m j)→ℤ)→(Fin (m j)→ℤ)→UnitAddCircle

abbrev CircleBlockLabels (m:ℕ→ℕ) := ∀j,(Fin (m j)→ℤ)→UnitAddCircle

def blockPrefixLabel (m:ℕ→ℕ) (q:CircleBlockLabels m) (N:ℕ) (h:∀j,Fin (m j)→ℤ) : UnitAddCircle := ∑j:Fin N,q j (h j)

theorem blockCircleNormal : (AddSubgroup.zmultiples (1:ℝ)).Normal := inferInstance

def BlockCircuit (m:ℕ→ℕ) (S:∀j,Finset (Fin (m j)→ℤ)) (A B:CircleBlockFunctions m) (q:CircleBlockLabels m) : Prop :=
  letI : (AddSubgroup.zmultiples (1:ℝ)).Normal := blockCircleNormal
  ∀ j (h:Fin (m j)→ℤ),h∈S j→∀ x y,A j (x+h) y-A j x y+B j x (y+h)-B j x y=q j h

theorem blockCircuit_literal (m:ℕ→ℕ) (S:∀j,Finset (Fin (m j)→ℤ)) (A B:CircleBlockFunctions m) (q:CircleBlockLabels m) :
    BlockCircuit m S A B q ↔ (∀ j (h:Fin (m j)→ℤ),h∈S j→∀ x y,A j (x+h) y-A j x y+B j x (y+h)-B j x y=q j h) := Iff.rfl

def circleCharacter (x:UnitAddCircle) : ℂ := (AddCircle.toCircle x:Circle)

abbrev PhaseSymbolSpace := PlaneShiftSpace (UnitAddCircle×UnitAddCircle)

theorem phaseCircleNormal : (AddSubgroup.zmultiples (1:ℝ)).Normal := inferInstance

def phaseOrigin₀ (ω:PhaseSymbolSpace) : ℂ :=
  letI : (AddSubgroup.zmultiples (1:ℝ)).Normal := phaseCircleNormal
  circleCharacter (-(ω (0,0)).1-(ω (0,0)).2)

theorem phaseOrigin₀_literal (ω:PhaseSymbolSpace) :
    phaseOrigin₀ ω = circleCharacter (-(ω (0,0)).1-(ω (0,0)).2) := rfl

def phaseOrigin₁ (ω:PhaseSymbolSpace) : ℂ := circleCharacter (ω (0,0)).1

def phaseOrigin₂ (ω:PhaseSymbolSpace) : ℂ := circleCharacter (ω (0,0)).2

abbrev EventSymbolSpace := PlaneShiftSpace Bool

def originEvent : Set EventSymbolSpace := {ω|ω (0,0)=true}

theorem lemma_mixed_radix_embedding (m:ℕ→ℕ) (S:∀j,Finset (Fin (m j)→ℤ)) (h0:∀j,0∈S j)
    (A B:CircleBlockFunctions m) (q:CircleBlockLabels m) (hC:BlockCircuit m S A B q)
    (F:ℕ→ℕ) (w ε:ℝ) (hw:0<w) (hw':w<1/3) (hε:0<ε) :
    ∃ b:ℕ→ℕ,∃ P₀:ℕ,0<P₀ ∧ (∀i,4*universalDigitBound m S i+1<b i) ∧
      (∀i,F i<radixPos b P₀ i) ∧
      (∀ N M:ℕ,∀ h g:∀j,Fin (m j)→ℤ,allowedBlockPrefix m S N h→allowedBlockPrefix m S M g→
        blockPrefixCode m (radixPos b P₀) N h=blockPrefixCode m (radixPos b P₀) M g→h=g) ∧
      (∃ν:ProbabilityMeasure EventSymbolSpace,(∀h:ℤ×ℤ,MeasurePreserving (planeShift h) (ν:Measure EventSymbolSpace) ν) ∧
        (1-ε)*(3*w^2/4)≤(ν:Measure EventSymbolSpace).real originEvent ∧
        ∀ N:ℕ,∀h:∀j,Fin (m j)→ℤ,allowedBlockPrefix m S N h→3*w/2≤‖blockPrefixLabel m q N h‖→
          (ν:Measure EventSymbolSpace) (originEvent ∩ planeShift (blockPrefixCode m (radixPos b P₀) N h,0) ⁻¹' originEvent ∩
            planeShift (0,blockPrefixCode m (radixPos b P₀) N h) ⁻¹' originEvent)=0) ∧
      (∃ν:ProbabilityMeasure PhaseSymbolSpace,(∀h:ℤ×ℤ,MeasurePreserving (planeShift h) (ν:Measure PhaseSymbolSpace) ν) ∧
        (∀ω,‖phaseOrigin₀ ω‖=1 ∧ ‖phaseOrigin₁ ω‖=1 ∧ ‖phaseOrigin₂ ω‖=1) ∧
        ∀ N:ℕ,∀h:∀j,Fin (m j)→ℤ,allowedBlockPrefix m S N h→
          ‖(∫ω,phaseOrigin₀ ω*phaseOrigin₁ (planeShift (blockPrefixCode m (radixPos b P₀) N h,0) ω)*
            phaseOrigin₂ (planeShift (0,blockPrefixCode m (radixPos b P₀) N h) ω) ∂(ν:Measure PhaseSymbolSpace))-
              circleCharacter (blockPrefixLabel m q N h)‖≤2*ε) := by
  sorry
end MixedRadixStatement

section RecurrenceSeparationStatement
open scoped BoundedContinuousFunction Topology
open Filter

universe u

def JointErgodic {K:Type*} [MeasurableSpace K] (ν:ProbabilityMeasure (PlaneShiftSpace K)) : Prop :=
  ∀ E:Set (PlaneShiftSpace K),MeasurableSet E→
    (∀ h:ℤ×ℤ,planeShift h ⁻¹' E=ᵐ[(ν:Measure (PlaneShiftSpace K))] E)→
    (ν:Measure (PlaneShiftSpace K)) E=0 ∨ (ν:Measure (PlaneShiftSpace K)) E=1

def blockUnion (B:ℕ → Finset ℕ) : Set ℕ := {n | ∃j,n∈B j}

theorem manuscript_recurrence_separation (β:ℝ) (hβ:0 < β) (hβ1:β < 1/12) (F:ℕ → ℕ) :
    ∃ r:ℕ → ℕ,∃ B:ℕ → Finset ℕ,StrictMono r ∧ F 1 < r 0 ∧ (∀j,F (j+1) < r (j+1)-r j) ∧
      (∀j,(B j).Nonempty) ∧ (∀j k,j < k → ∀n∈B j,∀q∈B k,n < q) ∧ Set.range r=blockUnion B ∧
      (∀ k≥1,∀ δ:ℝ,0 < δ → δ≤1 → ∃ c:ℝ,0 < c ∧ ∃ J:ℕ,∀ j≥J,
        ∀ {Ω:Type u} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
        (V:ProbabilityAction ℤ Ω μ) (A:Set Ω),MeasurableSet A → δ≤μ.real A → 
        ∃ n∈B j,c≤actionRec V A (fun i:Fin (k+1)=>(i.val:ℤ)) (n:ℤ)) ∧
      (∃ν:ProbabilityMeasure EventSymbolSpace,
        (∀h:ℤ×ℤ,MeasurePreserving (planeShift h) (ν:Measure EventSymbolSpace) ν) ∧ JointErgodic ν ∧
        β≤(ν:Measure EventSymbolSpace).real originEvent ∧
        ∀ n:ℤ,(∃j,n=(r j:ℤ) ∨ n=-(r j:ℤ)) → 
          (ν:Measure EventSymbolSpace) (originEvent ∩ planeShift (n,0) ⁻¹' originEvent ∩
            planeShift (0,n) ⁻¹' originEvent)=0) := by
  sorry
end RecurrenceSeparationStatement


section ParameterL2Statement
variable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
abbrev ParameterL2 (μ:Measure Ω) := Lp ℂ 2 μ
end ParameterL2Statement

section ExtractionStatement
open MeasureTheory
open scoped BigOperators ENNReal
universe extractU extractV
def extractionExponent (k:ℕ) : ℝ := ((Nat.cast 2:ℝ)^(k+5))⁻¹

theorem extractionExponent_literal (k:ℕ) : extractionExponent k=(2^(k+5):ℝ)⁻¹ := rfl
def extractionK (k M:ℕ) : ℕ := Nat.ceil ((M:ℝ)^(1+extractionExponent k))
def extractionL (k M:ℕ) : ℝ := (M:ℝ)^(1-extractionExponent k)

def uniformSetWeight {I:Type*} [DecidableEq I] (B:Finset I) (i:I) : ℝ := if i∈B then 1/(B.card:ℝ) else 0

def weightedPowerAverage {Ω I α:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
    [Fintype I] [Fintype α] (π:I→ℝ) (time:I→ℤ) (V:ProbabilityAction ℤ Ω μ)
    (a:α→ℤ) (f:α→Ω→ℂ) (x:Ω) : ℂ :=
  ∑ i,(π i:ℂ)*powerPoint V a f (time i) x
theorem lemma_equal_weight_extraction (k:ℕ) (hk:2 ≤ k) :
    ∃ C:ℝ,0 < C ∧ ∃ M₀:ℕ,∀ M≥M₀,
      ∀ {Y:Type extractV} [Fintype Y] [DecidableEq Y] [Nonempty Y] (yVal:Y→ℤ),
      (Fintype.card Y:ℝ) ≤ (M:ℝ)^extractionExponent k →
      ∀ (π:Y×Fin (extractionK k M)→ℝ),
        (∀i,0 ≤ π i) → (∑i,π i=1) →
        (∀s,∑y,π (y,s) ≤ 1/(M:ℝ)) →
        ∃ B:Finset (Y×Fin (extractionK k M)),B.Nonempty ∧
          (∀i∈B,π i≠0) ∧ (∀i∈B,∀j∈B,i.2=j.2 → i=j) ∧
          |(B.card:ℝ)/extractionL k M-1| ≤ C*(M:ℝ)^(-extractionExponent k) ∧
          (∀ {Ω:Type extractU} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
            (V:ProbabilityAction ℤ Ω μ) (P z:ℤ) (f:Fin (k+1)→Ω→ℂ)
            (hf:∀i,Measurable (f i)) (hb:∀i x,‖f i x‖ ≤ 1),
            ‖(∑i,(uniformSetWeight B i:ℂ)*powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) f
               (z+yVal i.1+P*(i.2.val+1:ℕ)))-
              (∑i,(π i:ℂ)*powerCorrelation V (fun j:Fin (k+1)=>(j.val:ℤ)) f
               (z+yVal i.1+P*(i.2.val+1:ℕ)))‖ ≤ 2*C*(M:ℝ)^(-extractionExponent k)) ∧
          (∀ {Ω:Type extractU} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
            (V:ProbabilityAction ℤ Ω μ) (P z:ℤ) {α:Type extractV} [Fintype α]
            (a:α→ℤ) (d:ℤ) (ha:∀i:Option α,d ≤ withZeroPosition a i ∧ withZeroPosition a i ≤ d+(k:ℤ))
            (f:α→Ω→ℂ) (hf:∀i,Measurable (f i)) (hb:∀i x,‖f i x‖ ≤ 1),
            lpNorm (fun x=>weightedPowerAverage (uniformSetWeight B)
                 (fun i=>z+yVal i.1+P*(i.2.val+1:ℕ)) V a f x-
               weightedPowerAverage π (fun i=>z+yVal i.1+P*(i.2.val+1:ℕ)) V a f x) 2 μ
                 ≤ Real.sqrt (4*C)*(M:ℝ)^(-extractionExponent k/2)) := by
  sorry
end ExtractionStatement


section ParameterStatement
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
open scoped ENNReal BigOperators InnerProductSpace
def lawMass (w : IntWeights) : ℝ := w.coeff.sum fun _ v=>v

def IsFiniteProb (w : IntWeights) : Prop := (∀ z,0≤w.coeff z) ∧ lawMass w=1


section IntAverageStatement
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def intAverage (w : IntWeights) (f : ℤ → E) : E :=
  w.coeff.sum (fun n c => c • f n)

end IntAverageStatement
structure IntegerParameterLaw where
  rho : ℝ   →   ℕ   →   IntWeights
  gamma : ℝ   →   ℕ   →   IntWeights
  terminals : ℕ   →   Finset ℤ
  rho_prob : ∀ u i, IsFiniteProb (rho u i)
  gamma_prob : ∀ u i, IsFiniteProb (gamma u i)
  nonempty_terminal : ∀ i, (terminals i).Nonempty
  absorption : Absorbs rho gamma terminals

def IntegerParameterLaw.sigma (P:IntegerParameterLaw) (u:ℝ) (r N:ℕ) (t:ℤ) : IntWeights :=
  finiteSigma (P.rho u) (P.gamma u) r N t


def parameterMeasure : Measure ℝ := volume.restrict (Set.Ioo 0 1)

section BoundedStatement
variable {Ω:Type*} [MeasurableSpace Ω] {G:Type} [AddCommGroup G] [Countable G] {k:ℕ}
def actualBoundedAverage (T:G   →   Ω   →   Ω) (f:Fin k   →   Ω   →   ℂ) (a:Fin k   →   G) (w:IntWeights) (x:Ω) : ℂ :=
  intAverage w (fun n=>∏ i,f i (T (n • a i) x))


variable (μ:Measure Ω) [IsProbabilityMeasure μ] (T:G → Ω → Ω)
variable (hT:∀g,MeasurePreserving (T g) μ μ) (hadd:∀ h k x,T (h+k) x=T h (T k x))
include hT hadd
theorem theorem10_1_bounded_actual (P:IntegerParameterLaw) (f:Fin k   →   Ω   →   ℂ)
    (hfm:∀ i,Measurable (f i)) (B:ℝ) (hB:0<B) (hfb:∀ i x,‖f i x‖  ≤  B) (a:Fin k   →   G) :
    ∀ᵐ u ∂parameterMeasure,∀ r ε,0<ε   →   ∃ K:ℕ,∀ N N':ℕ,K  ≤  N   →   K  ≤  N'   →   
      ∀ t∈P.terminals N,∀ t'∈P.terminals N',
        (∫ x,‖actualBoundedAverage T f a (P.sigma u r N t) x-
          actualBoundedAverage T f a (P.sigma u r N' t') x‖^2 ∂μ)<ε^2 := by
  sorry
end BoundedStatement

abbrev ComplexDisk := Metric.closedBall (0:ℂ) 1
theorem disk_norm_le (z:ComplexDisk) : ‖(z:ℂ)‖≤1 :=
  by
    have h : (z:ℂ) ∈ Metric.closedBall (0:ℂ) 1 := z.property
    exact (dist_zero_right (z:ℂ)) ▸ Metric.mem_closedBall.mp h
section ProductStatement
variable {G I Ω:Type*} [AddCommGroup G] [Fintype I] [MeasurableSpace Ω]
def shiftedProduct (T : G   →   Ω   →   Ω) (f : I   →   Ω   →   ComplexDisk)
    (a:I  →  G) (n:ℤ) (x:Ω) : ℂ :=
  ∏ i, (f i (T (n • a i) x) : ℂ)

theorem shiftedProduct_norm_le (T : G   →   Ω   →   Ω) (f : I   →   Ω   →   ComplexDisk)
    (a:I  →  G) (n:ℤ) (x:Ω) : ‖shiftedProduct T f a n x‖ ≤ 1 := by
  unfold shiftedProduct
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _=>norm_nonneg _) (fun _ _=>disk_norm_le _)

end ProductStatement

section ParameterL2Statement
variable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
variable {G I:Type*} [AddCommGroup G] [Fintype I]
variable (T:G → Ω → Ω) (f:I → Ω → ComplexDisk)
variable (hT:∀g,MeasurePreserving (T g) μ μ) (hf:∀i,Measurable (f i))
include hT hf
theorem shiftedProduct_measurable (a:I → G) (n:ℤ) : Measurable (shiftedProduct T f a n) := by
  unfold shiftedProduct
  exact Finset.measurable_prod _ (fun i _=>measurable_subtypeVal.comp ((hf i).comp (hT _).measurable))

end ParameterL2Statement

section ConvolutionLpStatement
variable {Ω:Type*} [MeasurableSpace Ω] {G:Type} [AddCommGroup G] [Countable G] {k:ℕ}
variable (μ:Measure Ω) [IsProbabilityMeasure μ] (T:G → Ω → Ω) (f:Fin k → Ω → ComplexDisk)
variable (hT:∀g,MeasurePreserving (T g) μ μ) (hf:∀i,Measurable (f i))
def productStepLp (a:Fin k  →  G) (n:ℤ) : ParameterL2 μ :=
  (MemLp.of_bound (shiftedProduct_measurable μ T f hT hf a n).aestronglyMeasurable 1
    (ae_of_all μ (shiftedProduct_norm_le T f a n))).toLp _

def convolutionAverageLp (a:Fin k  →  G) (w:IntWeights) : ParameterL2 μ :=
  intAverage w (productStepLp μ T f hT hf a)


variable (hadd:∀ h k x,T (h+k) x=T h (T k x))
include hadd
theorem theorem10_1_pointwise_limit (P:IntegerParameterLaw) (a:Fin k  →  G) :
    ∀ᵐ u ∂parameterMeasure,∀ r,∃ g:ParameterL2 μ,∀ ε>0,∃ K:ℕ,∀ N ≥ K,∀ t∈P.terminals N,
      ‖convolutionAverageLp μ T f hT hf a (P.sigma u r N t)-g‖<ε := by
  sorry
theorem theorem10_1_parameter_limit (P:IntegerParameterLaw) (a:Fin k  →  G)
    (hρ:∀ i n,Measurable (fun u=>(P.rho u i).coeff n))
    (hγ:∀ i n,Measurable (fun u=>(P.gamma u i).coeff n)) (r:ℕ) :
    ∃ g:ParameterL2 μ,∀ ε>0,∃ K:ℕ,∀ N ≥ K,∀ t∈P.terminals N,
      ‖(∫ u,convolutionAverageLp μ T f hT hf a (P.sigma u r N t) ∂parameterMeasure)-g‖<ε := by
  sorry
theorem theorem10_1_mixture_limit {Path:Type*} [MeasurableSpace Path]
    (Q:Measure Path) [IsProbabilityMeasure Q] (P:Path   →   IntegerParameterLaw)
    (C:ℕ   →   Finset ℤ) (hC:∀ p,(P p).terminals=C) (hne:∀ N,(C N).Nonempty)
    (hρ:∀ i n,Measurable (fun z:Path×ℝ=>((P z.1).rho z.2 i).coeff n))
    (hγ:∀ i n,Measurable (fun z:Path×ℝ=>((P z.1).gamma z.2 i).coeff n))
    (f:Fin k   →   Ω   →   ComplexDisk) (hf:∀ i,Measurable (f i))
    (a:Fin k   →   G) (r:ℕ) :
    ∃ g:ParameterL2 μ,∀ ε>0,∃ K:ℕ,∀ N  ≥  K,∀ t∈C N,
      ‖(∫ p,∫ u,convolutionAverageLp μ T f hT hf a ((P p).sigma u r N t)
        ∂parameterMeasure ∂Q)-g‖<ε := by
  sorry
end ConvolutionLpStatement
end ParameterStatement


section ConvergenceSeparationStatement
open Finset Filter MeasureTheory
open scoped Topology ENNReal
universe convU

def cornerEvent (n:ℤ) : Set EventSymbolSpace := {ω|ω (0,0)=true ∧ ω (n,0)=true ∧ ω (0,n)=true}

def actualCornerAverage (r:ℕ → ℕ) (η:ProbabilityMeasure EventSymbolSpace) (N:ℕ) : ℝ :=
  (∑ i∈range N,(η:Measure EventSymbolSpace).real (cornerEvent (r i:ℤ)))/(N:ℝ)

theorem manuscript_convergence_separation (F:ℕ → ℕ) :
    ∃ r:ℕ → ℕ,StrictMono r ∧ F 1 < r 0 ∧ (∀ j,F (j+1) < r (j+1)-r j) ∧
      (∀ j,r j % 3=1) ∧
      (∀ {Ω:Type convU} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
        (V:ProbabilityAction ℤ Ω μ) (k:ℕ) (a:Fin k → ℤ) (f:Fin k → Ω → ℂ)
        (_hf:∀ i,Measurable (f i)) (B:ℝ) (_hB:0<B) (_hb:∀ i x,‖f i x‖≤B),
        ∃ g:ParameterL2 μ,Tendsto
          (fun N:ℕ=>Real.sqrt (∫x,‖(∑j∈range N,powerPoint V a f (r j:ℤ) x)/(N:ℂ)-g x‖^2 ∂μ))
          atTop (𝓝 0)) ∧
      (∃ η:ProbabilityMeasure EventSymbolSpace,
        (∀ h,MeasurePreserving (planeShift h) (η:Measure EventSymbolSpace) η) ∧ JointErgodic η ∧
        0 < (η:Measure EventSymbolSpace).real originEvent ∧ ¬∃ L:ℝ,Tendsto (actualCornerAverage r η) atTop (𝓝 L)) := by
  sorry
end ConvergenceSeparationStatement

end PTZ.R564R566
