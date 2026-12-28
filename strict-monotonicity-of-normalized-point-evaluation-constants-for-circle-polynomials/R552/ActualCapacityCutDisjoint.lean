module
public import R552.ActualCapacityCutBottom
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem capacityCut_image_null_side {n:ℕ}(hn:0<n)(p:StrictExponent)(hp:(p:ℝ)≤2)(i:CapacityCutIndex n)
    {a c d:ℝ}(hc:0<c)(ha:a∈Icc (capacityCutA i) (capacityCutB i)):
    volume (capacityCutMap hn p i '' complexRectangle a a c d)=0:=by
  let S:=complexRectangle a a c d
  have hD(z:ℂ)(hz:z∈S):z∈upperHalfPlane ∧ z.re∈Icc (capacityCutA i) (capacityCutB i):=by
    have hr:z.re=a:=le_antisymm hz.1.2 hz.1.1
    exact ⟨hc.trans_le hz.2.1,hr.symm ▸ ha⟩
  have hd(z:ℂ)(hz:z∈S):HasDerivAt (capacityCutMap hn p i) (deriv (capacityCutMap hn p i) z) z:=
    (capacityCutMap_analyticAt hn p hp i (hD z hz).1 (hD z hz).2).differentiableAt.hasDerivAt
  have hsub : S ⊆ {z:ℂ|z∈upperHalfPlane ∧ z.re∈Icc (capacityCutA i) (capacityCutB i)} := by intro z hz; exact hD z hz
  have hInj : InjOn (capacityCutMap hn p i) S := (capacityCutMap_injOn hn p hp i).mono hsub
  change volume (Set.image (capacityCutMap hn p i) S)=0
  rw [actual_conformal_area (complexRectangle_measurable a a c d) hd hInj]
  have hS:volume S=0:=by simp [S,complexRectangle_volume]
  rw [Measure.restrict_eq_zero.mpr hS]
  simp

theorem capacityCut_images_aedisjoint {n:ℕ}(hn:0<n)(p:StrictExponent)(hp:(p:ℝ)≤2)(c d:CapacityCutIndex n→ℝ)
    (hc:∀i,0<c i):Pairwise (fun i j=>AEDisjoint volume
      (capacityCutMap hn p i '' complexRectangle (capacityCutA i) (capacityCutB i) (c i) (d i))
      (capacityCutMap hn p j '' complexRectangle (capacityCutA j) (capacityCutB j) (c j) (d j))) :=by
  intro i j hij
  unfold AEDisjoint
  have hsub:(capacityCutMap hn p i '' complexRectangle (capacityCutA i) (capacityCutB i) (c i) (d i))∩
      (capacityCutMap hn p j '' complexRectangle (capacityCutA j) (capacityCutB j) (c j) (d j)) ⊆
      (capacityCutMap hn p i '' complexRectangle (capacityCutA i) (capacityCutA i) (c i) (d i))∪
      (capacityCutMap hn p i '' complexRectangle (capacityCutB i) (capacityCutB i) (c i) (d i)):=by
    rintro w ⟨⟨z,hz,rfl⟩,u,hu,hEq⟩
    have hzH:z∈upperHalfPlane:=(hc i).trans_le hz.2.1
    have huH:u∈upperHalfPlane:=(hc j).trans_le hu.2.1
    have hzi:=capacityCutPhysical_domain p hp i hzH hz.1
    have huj:=capacityCutPhysical_domain p hp j huH hu.1
    have hb:(toothSlope n p:ℂ)≠0:=by exact_mod_cast (toothSlope_pos n p).ne'
    have hE:actualToothInverse n hn p (capacityCutPhysical p j u)=actualToothInverse n hn p (capacityCutPhysical p i z):=mul_left_cancel₀ hb hEq
    have hh:=congrArg (actualToothMap n p) hE
    rw [(actualToothInverse_right hn p huj).2,(actualToothInverse_right hn p hzi).2] at hh
    have huR:=capacityCut_physical_range p j huH hu.1
    rw [hh] at huR
    rcases hz.1.1.eq_or_lt with h|h
    · exact Or.inl ⟨z,⟨⟨h.le,h.ge⟩,hz.2⟩,rfl⟩
    · rcases hz.1.2.eq_or_lt with h'|h'
      · exact Or.inr ⟨z,⟨⟨h'.ge,h'.le⟩,hz.2⟩,rfl⟩
      · exact False.elim (capacityCut_no_interior_overlap p hij (capacityCutPhysical_strict_range p i hzH ⟨h,h'⟩) huR)
  have hA:=capacityCut_image_null_side hn p hp i (hc i) (show capacityCutA i∈Icc (capacityCutA i) (capacityCutB i) from ⟨le_rfl,(capacityCutA_lt_B i).le⟩) (d:=d i)
  have hB:=capacityCut_image_null_side hn p hp i (hc i) (show capacityCutB i∈Icc (capacityCutA i) (capacityCutB i) from ⟨(capacityCutA_lt_B i).le,le_rfl⟩) (d:=d i)
  exact measure_mono_null hsub (measure_union_null hA hB)

end R552
