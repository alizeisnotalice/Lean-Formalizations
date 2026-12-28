module
public import R564R566.MultiplierBound
public import R564R566.SpanFill
public import R564R566.ConditionL2
public import R564R566.Direction
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory Set
namespace PTZ.R564R566

variable {p:ℕ} [Fact p.Prime] {E X:Type*} [Fintype E] [AddCommGroup X]

theorem label_mass_positive {r:ℕ} (w:PMF E) (lab:E→ZMod p) (H:Fin r→ℕ) (hH:∀j,0<H j) (b:ZMod p) (ε:ℝ)
    (hpε:(p:ℝ)*ε≤1/2) (hMass: |labelRestricted (jointMultiplierPMF H hH w) (jointLabel lab H) b (fun _=>1)-1/(p:ℝ)|≤ε) :
    0<labelRestricted (jointMultiplierPMF H hH w) (jointLabel lab H) b (fun _=>1) := by
  have hp : 0<(p:ℝ) := by exact_mod_cast (Fact.out:p.Prime).pos
  have h1: ε≤1/(2*(p:ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h2 := (abs_le.mp hMass).1
  have he : 1/(p:ℝ)=2*(1/(2*(p:ℝ))) := by ring
  have hpos : 0<1/(2*(p:ℝ)) := by positivity
  linarith

theorem uniform_conditioning_general {r k:ℕ} (base step:E→X) (w:PMF E) (q:X→ZMod p)
    (hHom:∀e (t:ℤ),q (t • step e)=(t:ZMod p)*q (step e))
    (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ<1) (hT:fixedTableTensorDecay (fun i:Fin (k+1)=>(i.val:ℤ)) base step w (q∘step) ρ)
    (H:Fin r→ℕ) (hH:∀j,0<H j) (hpτ:(p:ℝ)*((1+ρ)/2)^r≤1/2) :
    (∀ x:(∀j,Fin (H j))×(Fin r→E),jointLabel (q∘step) H x=∑j,q (jointEffective step H x j)) ∧
    (∀ b:ZMod p,|labelRestricted (jointMultiplierPMF H hH w) (jointLabel (q∘step) H) b (fun _=>1)-1/(p:ℝ)|≤((1+ρ)/2)^r) ∧
    (∀ {Ω β:Type*} [MeasurableSpace Ω] [Fintype β] (μ:Measure Ω) [IsProbabilityMeasure μ] (V:ProbabilityAction ℤ Ω μ)
      (a:β→ℤ) (d:ℤ) (ha:∀i:Option β,d≤withZeroPosition a i ∧ withZeroPosition a i≤d+(k:ℤ))
      (f:β→Ω→ℂ), (∀i,Measurable (f i)) → (∀i x,‖f i x‖≤1) →
      ∀ (φ:(Fin r→X)→+ℤ) (c:ℤ) (b:ZMod p),
      Real.sqrt (∫ x,‖conditionDiff (jointMultiplierPMF H hH w) (jointLabel (q∘step) H) b
         (fun v=>powerPoint V a f (jointTime step H φ c v)) x‖^2 ∂μ) ≤ Real.sqrt (8*(p:ℝ)*((1+ρ)/2)^r)) := by
  classical
  have hMass := multiplied_label_probability (fun i:Fin (k+1)=>(i.val:ℤ)) base step w (q∘step) H hH ρ hρ hρ1.le hT
  refine ⟨jointLabel_effective q step hHom H,hMass,?_⟩
  intro Ω β _ _ μ _ V a d ha f hf hb φ c b
  have hm := label_mass_positive w (q∘step) H hH b _ hpτ (hMass b)
  have h := conditionDiff_L2_of_scalar (μ:=μ) (jointMultiplierPMF H hH w) (jointLabel (q∘step) H) b
    (fun v=>powerPoint V a f (jointTime step H φ c v))
    (fun v=>powerPoint_measurable V a f hf _) (fun v x=>powerPoint_norm V a f hb _ _) hm
    (4*(p:ℝ)*((1+ρ)/2)^r) (by positivity) ?_
  · exact Real.sqrt_le_sqrt (h.trans_eq (by ring))
  · intro g hg hgB
    have hSc := multiplied_conditioned_scalar_bound V (fun i:Fin (k+1)=>(i.val:ℤ)) (filledInputs a d k ha f g)
      (filledInputs_measurable a d k ha f g hf hg) (filledInputs_norm a d k ha f g hb hgB) base step w (q∘step)
      H hH φ c ρ hρ hρ1.le hT hpτ b
    simp_rw [filled_scalar_correlation V a d k ha f g] at hSc
    exact hSc

theorem directional_label_homogeneous (hp:2<p) (s:Fin (2*p-2)→ℤ)
    (hs:∃ k:ℤ,(∃ i,s=k • axis i) ∨ s=k • diagonal (2*p-2)) (t:ℤ) :
    labelQ p (t • s)=(t:ZMod p)*labelQ p s := by
  obtain ⟨k,⟨i,rfl⟩|rfl⟩:=hs
  · rw [smul_smul,(direction_axis hp 0 (t*k) i).2,(direction_axis hp 0 k i).2,mul_zero]
  · rw [smul_smul,(direction_diag hp 0 (t*k)).2,(direction_diag hp 0 k).2,Int.cast_mul]

theorem lemma_uniform_conditioning {r k:ℕ} (hp:2<p) (base step:E→(Fin (2*p-2)→ℤ)) (w:PMF E)
    (hdir:∀ e:E,∃ t:ℤ,(∃ i,step e=t • axis i) ∨ step e=t • diagonal (2*p-2))
    (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ<1) (hT:fixedTableTensorDecay (fun i:Fin (k+1)=>(i.val:ℤ)) base step w (labelQ p∘step) ρ)
    (H:Fin r→ℕ) (hH:∀j,0<H j) (hpτ:(p:ℝ)*((1+ρ)/2)^r≤1/2) :
    (∀ x:(∀j,Fin (H j))×(Fin r→E),jointLabel (labelQ p∘step) H x=∑j,labelQ p (jointEffective step H x j)) ∧
    (∀ b:ZMod p,|labelRestricted (jointMultiplierPMF H hH w) (jointLabel (labelQ p∘step) H) b (fun _=>1)-1/(p:ℝ)|≤((1+ρ)/2)^r) ∧
    (∀ {Ω β:Type*} [MeasurableSpace Ω] [Fintype β] (μ:Measure Ω) [IsProbabilityMeasure μ] (V:ProbabilityAction ℤ Ω μ)
      (a:β→ℤ) (d:ℤ) (ha:∀i:Option β,d≤withZeroPosition a i ∧ withZeroPosition a i≤d+(k:ℤ))
      (f:β→Ω→ℂ), (∀i,Measurable (f i)) → (∀i x,‖f i x‖≤1) →
      ∀ (φ:(Fin r→(Fin (2*p-2)→ℤ))→+ℤ) (c:ℤ) (b:ZMod p),
      Real.sqrt (∫ x,‖conditionDiff (jointMultiplierPMF H hH w) (jointLabel (labelQ p∘step) H) b
         (fun v=>powerPoint V a f (jointTime step H φ c v)) x‖^2 ∂μ) ≤ Real.sqrt (8*(p:ℝ)*((1+ρ)/2)^r)) :=
  uniform_conditioning_general base step w (labelQ p) (fun e t=>directional_label_homogeneous hp (step e) (hdir e) t)
    ρ hρ hρ1 hT H hH hpτ

end PTZ.R564R566
