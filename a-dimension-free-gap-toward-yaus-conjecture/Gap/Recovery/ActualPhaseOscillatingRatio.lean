module
public import Gap.Recovery.Section10.ActualPhaseOscillatingCutoffCurrent
public import Gap.Angular.LocalRatioCutoff

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C : ℝ} {hδ : 0<δ}
namespace ActualPhaseP18Data
variable (S : ActualPhaseP18Data P δ C hδ)

/-- Both original oscillatory and normalized phases use the same
actual u and its weak derivative. The remainder is exactly another
supported oscillatory scalar multiplier times the actual df. -/
theorem phase_oscillating_ratio_exact (hK : 0<K)
    {φ ψ : ℝ→ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψv : ∀ v,1/4≤v→|v|≤3→ψ v=1/v)
    (hψd : ∀ v,1/4<v→|v|≤3→deriv ψ v=-(v^2)⁻¹)
    (i : ℕ) (hi : i∈P.indices) {t : ℝ} (ht : t∈Ioc 0 T) :
    let f := P.list.f i
    let ξ := phaseOscillating (P:=P) (φ*ψ) i t
    let dξ := S.phaseOscillatingD (φ*ψ) i t
    let m := phaseOscillating (P:=P) φ i t
    let dm := S.phaseOscillatingD φ i t
    let d₁ x := phaseOscillating (P:=P) (deriv φ-φ*ψ) i t x • gradS f x
    (∀ᵐ x ∂round (I k).dim,m x=f x*ξ x) ∧
    (∀ᵐ x ∂round (I k).dim,dm x-ξ x • gradS f x=f x • dξ x) ∧
    (fun x=>f x • dξ x)=ᵐ[round (I k).dim] S.phaseCutoffD φ i t+d₁ := by
  intro f ξ dξ m dm d₁
  let n := (I k).dim
  have hNoM := S.phaseOscillating_support hφ i hi ht
  have hNoX := S.phaseOscillating_support (hφ.mul hψ) i hi ht
  have hφDiff := hφ.differentiable (by simp)
  have hψDiff := hψ.differentiable (by simp)
  have hValGrad : ∀ᵐ x ∂round n,m x=f x*ξ x ∧
      dm x-ξ x • gradS f x=f x • dξ x := by
    filter_upwards [hNoM,hNoX] with x hm hx
    by_cases hw : P.phaseWeight i t x≤1/4
    · rcases hm hw with ⟨hm,hdm⟩
      rcases hx hw with ⟨hξ,hdξ⟩
      change m x=0 at hm
      change dm x=0 at hdm
      change ξ x=0 at hξ
      change dξ x=0 at hdξ
      rw [hm,hdm,hξ,hdξ,mul_zero,zero_smul,sub_zero,smul_zero]
      exact ⟨rfl,rfl⟩
    · have hw' : activationWeight K (P.ctx i t x)≠0 := (lt_trans (by norm_num : 0<(1/4:ℝ)) (lt_of_not_ge hw)).ne'
      obtain ⟨hA,_,_,_,_⟩ := activationWeight_support hK hw'
      have hF : f x=(P.ctx i t x) 0 := by
        change (amplitudeLevel i)⁻¹*r.a k x=r.a k x/amplitudeLevel i
        rw [div_eq_mul_inv,mul_comm]
      have hF₁ : 1/4<f x := by rw [hF];linarith only [hA.1]
      have hF₂ : |f x|≤3 := by
        rw [abs_of_nonneg (by linarith only [hF₁]),hF]
        linarith only [hA.2]
      have hRecV := hψv _ hF₁.le hF₂
      have hRecD := hψd _ hF₁ hF₂
      have hf0 : f x≠0 := (lt_trans (by norm_num) hF₁).ne'
      have hRec : f x*ψ (f x)=1 := by rw [hRecV];field_simp
      have hRec' : f x*deriv ψ (f x)= -ψ (f x) := by
        rw [hRecV,hRecD]
        field_simp
      let u := phaseActivation (P:=P) i t x
      let du := S.phaseActivationD i t x
      let G := gradS f x
      constructor
      · change u*φ (f x)=f x*(u*(φ (f x)*ψ (f x)))
        calc
          _ = (f x*ψ (f x))*(u*φ (f x)) := by rw [hRec,one_mul]
          _ = _ := by ring
      · change φ (f x) • du+(u*deriv φ (f x)) • G-(u*(φ (f x)*ψ (f x))) • G=
          f x • ((φ (f x)*ψ (f x)) • du+(u*deriv (φ*ψ) (f x)) • G)
        rw [deriv_mul (hφDiff _) (hψDiff _),smul_add,smul_smul,smul_smul]
        change _= (f x*(φ (f x)*ψ (f x))) • du+(f x*(u*(deriv φ (f x)*ψ (f x)+φ (f x)*deriv ψ (f x)))) • G
        have h₁ : f x*(φ (f x)*ψ (f x))=φ (f x) := by
          calc
            _ = (f x*ψ (f x))*φ (f x) := by ring
            _ = _ := by rw [hRec,one_mul]
        have h₂ : f x*(u*(deriv φ (f x)*ψ (f x)+φ (f x)*deriv ψ (f x)))=
            u*deriv φ (f x)-u*(φ (f x)*ψ (f x)) := by
          calc
            _ = u*((f x*ψ (f x))*deriv φ (f x)+(f x*deriv ψ (f x))*φ (f x)) := by ring
            _ = _ := by rw [hRec,hRec'];ring
        rw [h₁,h₂,sub_smul,←add_sub_assoc]
  refine ⟨hValGrad.mono fun x hx=>hx.1,hValGrad.mono fun x hx=>hx.2,?_⟩
  filter_upwards [hValGrad] with x hx
  change f x • dξ x=S.phaseCutoffD φ i t x+d₁ x
  rw [←hx.2]
  change φ (f x) • S.phaseActivationD i t x+
    (phaseActivation (P:=P) i t x*deriv φ (f x)) • gradS f x-
    (phaseActivation (P:=P) i t x*(φ (f x)*ψ (f x))) • gradS f x=
      φ (f x) • S.phaseActivationD i t x+
      (phaseActivation (P:=P) i t x*(deriv φ (f x)-φ (f x)*ψ (f x))) • gradS f x
  rw [mul_sub,sub_smul,←add_sub_assoc]

end ActualPhaseP18Data
end YauGap.Recovery
