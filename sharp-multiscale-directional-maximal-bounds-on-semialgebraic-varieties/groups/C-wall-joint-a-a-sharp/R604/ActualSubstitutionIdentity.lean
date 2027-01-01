module
public import R604.ActualBoundedMultiplier

@[expose] public section
namespace R604
open MeasureTheory Set Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

def BoundedFrequencySymbol.prod {n:ℕ} {ι:Type*} (I:Finset ι)
    (m:ι→BoundedFrequencySymbol n):BoundedFrequencySymbol n where
  value ξ:=∏i∈I,(m i).value ξ
  measurable:=Finset.measurable_prod _ (fun i hi=>(m i).measurable)
  bound:=∏i∈I,max (m i).bound 0
  bounded ξ:=by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i hi=>(m i).bounded ξ |>.trans (le_max_left _ _))

def directionFrequency {n:ℕ} (v:Ambient n) (r:ℝ) (φ:ℝ→ℂ)
    (hφ:Measurable φ) (B:ℝ) (hB:∀x,‖φ x‖≤B):BoundedFrequencySymbol n where
  value ξ:=φ (r*⟪ξ,v⟫_ℝ)
  measurable:=hφ.comp (by fun_prop)
  bound:=B
  bounded ξ:=hB _

def smoothDirectionSymbol {n s:ℕ} (v:Fin s→Ambient n) (r:Fin s→ℝ)
    (φ:ℝ→ℂ) (hφ:Measurable φ) (A:ℝ) (hA:∀x,‖φ x‖≤A):BoundedFrequencySymbol n:=
  BoundedFrequencySymbol.prod Finset.univ (fun i=>directionFrequency (v i) (r i) φ hφ A hA)

def substitutedCutoffSymbol {n s b:ℕ} (W:Fin s→Fin b→Ambient n) (c:Fin s→Fin b→ℝ)
    (r:Fin s→ℝ) (B:ℝ) (ψ:ℝ→ℂ) (hψ:Measurable ψ) (A:ℝ)
    (hA:∀x,‖ψ x‖≤A):BoundedFrequencySymbol n:=
  BoundedFrequencySymbol.prod Finset.univ (fun i:Fin s×Fin b=>
    directionFrequency (W i.1 i.2) (B⁻¹*r i.1*c i.1 i.2) ψ hψ A hA)

theorem substitution_single_exact {n s b:ℕ} (v:Fin s→Ambient n)
    (W:Fin s→Fin b→Ambient n) (c:Fin s→Fin b→ℝ) (r:Fin s→ℝ)
    {B:ℝ} (hB:0<B) (φ ψ:ℝ→ℂ) (hφ:Measurable φ) (hψ:Measurable ψ)
    (Aφ Aψ:ℝ) (hAφ:∀x,‖φ x‖≤Aφ) (hAψ:∀x,‖ψ x‖≤Aψ)
    (hSupport:∀x,1 < |x|→φ x=0) (hOne:∀x, |x| ≤ 1→ψ x=1) (ξ:Ambient n)
    (hComp:∀i a, |c i a*⟪ξ,W i a⟫_ℝ| ≤ B* |⟪ξ,v i⟫_ℝ|):
    let m:=smoothDirectionSymbol v r φ hφ Aφ hAφ
    let Q:=substitutedCutoffSymbol W c r B ψ hψ Aψ hAψ
    m.value ξ=(m.mul Q).value ξ:=by
  dsimp
  by_cases hZero:(smoothDirectionSymbol v r φ hφ Aφ hAφ).value ξ=0
  · simp [hZero,BoundedFrequencySymbol.mul]
  · have hR:∀i:Fin s, |r i*⟪ξ,v i⟫_ℝ| ≤ 1:=by
      intro i
      by_contra! h
      apply hZero
      change ∏i:Fin s,φ (r i*⟪ξ,v i⟫_ℝ)=0
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hSupport _ h)
    have hCut:∀i:Fin s,∀a:Fin b, |B⁻¹*r i*c i a*⟪ξ,W i a⟫_ℝ| ≤ 1:=by
      intro i a
      calc
        _=B⁻¹* |r i| * |c i a*⟪ξ,W i a⟫_ℝ| :=by
          simp only [abs_mul,abs_of_pos (inv_pos.mpr hB)]
          ring
        _≤B⁻¹* |r i| *(B* |⟪ξ,v i⟫_ℝ|):=mul_le_mul_of_nonneg_left (hComp i a) (by positivity)
        _=|r i*⟪ξ,v i⟫_ℝ| :=by rw [abs_mul];field_simp <;> ring
        _≤1:=hR i
    have hQ:(substitutedCutoffSymbol W c r B ψ hψ Aψ hAψ).value ξ=1:=by
      change ∏i:Fin s×Fin b,ψ (B⁻¹*r i.1*c i.1 i.2*⟪ξ,W i.1 i.2⟫_ℝ)=1
      exact Finset.prod_eq_one (fun i hi=>hOne _ (hCut i.1 i.2))
    change (smoothDirectionSymbol v r φ hφ Aφ hAφ).value ξ=
      (smoothDirectionSymbol v r φ hφ Aφ hAφ).value ξ*(substitutedCutoffSymbol W c r B ψ hψ Aψ hAψ).value ξ
    rw [hQ,mul_one]

def alternativeComparisonSymbol {n:ℕ} {ι:Type*} (I:Finset ι)
    (m:BoundedFrequencySymbol n) (Q:ι→BoundedFrequencySymbol n):
    BoundedFrequencySymbol n:=
  m.mul ((BoundedFrequencySymbol.one n).sub
    (BoundedFrequencySymbol.prod I (fun i=>(BoundedFrequencySymbol.one n).sub (Q i))))

/-- Actual finite alternative cutoffs, including overlapping good sets.
No frequency-dependent choice of multiplier is made. -/
theorem alternativeComparison_good {n:ℕ} {ι:Type*} (I:Finset ι)
    (m:BoundedFrequencySymbol n) (Q:ι→BoundedFrequencySymbol n) (ξ:Ambient n)
    (h: m.value ξ=0∨∃i∈I,(Q i).value ξ=1):
    (alternativeComparisonSymbol I m Q).value ξ=m.value ξ:=by
  change m.value ξ*(1-∏i∈I,(1-(Q i).value ξ))=m.value ξ
  rcases h with h|⟨i,hi,hq⟩
  · rw [h,zero_mul]
  · rw [Finset.prod_eq_zero hi (by rw [hq,sub_self]),sub_zero,mul_one]

theorem substitution_actual_good_projection {n:ℕ} {ι:Type*} (I:Finset ι)
    (m:BoundedFrequencySymbol n) (Q:ι→BoundedFrequencySymbol n)
    (S:Set (Ambient n)) (hS:MeasurableSet S)
    (h:∀ᵐξ:Ambient n ∂volume,ξ∉S→m.value ξ=0∨∃i∈I,(Q i).value ξ=1)
    (f:AmbientL2 n):
    actualBoundedMultiplier m f=actualBoundedMultiplier (alternativeComparisonSymbol I m Q) f+
      actualBoundedMultiplier m (actualFrequencyProjection n S hS f)-
      actualBoundedMultiplier (alternativeComparisonSymbol I m Q) (actualFrequencyProjection n S hS f):=
  actual_multiplier_good_identity m _ S hS (h.mono (fun ξ h hξ=>(alternativeComparison_good I m Q ξ (h hξ)).symm)) f

end
end R604
