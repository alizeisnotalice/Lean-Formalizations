module
public import R604.ActualRemark92
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section

theorem paper_remark_9_2_same_radii_mono {α:Type*}{n s:ℕ}
    {E F:Finset α}(hEF:E⊆F)(v:α→Fin s→Ambient (n+1))
    (U:α→Set (Fin s→ℝ))(f:AmbientL2 (n+1)):
    ∃R:α→(Fin s→ℝ)→Ambient (n+1)→ℂ,
      (∀z r,(actualBoundedMultiplier (actualSmoothGroupSymbol (v z) r) f:Ambient (n+1)→ℂ)=ᵐ[volume] R z r)∧
      (∀z,∀ᵐx:Ambient (n+1)∂volume,Continuous (fun r=>R z r x))∧
      allowedRadiusMax E U R≤allowedRadiusMax F U R:=by
  exact ⟨fun z=>actualAllowedSmoothRep (v z) f,fun z=>(actualAllowedSmoothRep_spec (v z) f).1,
    fun z=>(actualAllowedSmoothRep_spec (v z) f).2,actual_remark_9_2_same_radii_mono hEF v U f⟩

theorem paper_remark_9_2_square_sum {α β:Type*}{n s:ℕ}
    (I:Finset β)(E:Finset α)(F:β→Finset α)(hCover:∀z∈E,∃i∈I,z∈F i)
    (v:α→Fin s→Ambient (n+1))(U:α→Set (Fin s→ℝ))(f:AmbientL2 (n+1)):
    ∃R:α→(Fin s→ℝ)→Ambient (n+1)→ℂ,
      (∀z r,(actualBoundedMultiplier (actualSmoothGroupSymbol (v z) r) f:Ambient (n+1)→ℂ)=ᵐ[volume] R z r)∧
      (∀z,∀ᵐx:Ambient (n+1)∂volume,Continuous (fun r=>R z r x))∧
      ennL2Size volume (allowedRadiusMax E U R)≤
      (∑i∈I,(ennL2Size volume (allowedRadiusMax (F i) U R))^2)^(1/2:ℝ)∧
      (∑i∈I,(ennL2Size volume (allowedRadiusMax (F i) U R))^2)^(1/2:ℝ)≤
      (I.card:ℝ≥0∞)^(1/2:ℝ)*(⨆i∈I,ennL2Size volume (allowedRadiusMax (F i) U R)):=by
  exact ⟨fun z=>actualAllowedSmoothRep (v z) f,fun z=>(actualAllowedSmoothRep_spec (v z) f).1,
    fun z=>(actualAllowedSmoothRep_spec (v z) f).2,actual_remark_9_2_square_sum I E F hCover v U f⟩

end
end R604
