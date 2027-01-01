module
public import R604.ActualConflictLemma81

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

theorem actualSampleRadius_mono_marker {n s r r':ℕ} {a c t:ℝ}
    (D:Fin s→FiberChainData n a c)(ht:t∈Ioo a c)(R:Fin r→Ambient n)(R':Fin r'→Ambient n)
    (hSub:actualSampleMarkerSet D R⊆actualSampleMarkerSet D R'):
    actualSampleRadius D t R'≤actualSampleRadius D t R:=by
  rw [actualSampleRadius_eq_nearest D ht R',actualSampleRadius_eq_nearest D ht R]
  apply le_csInf
  · exact ⟨|a-t|,⟨a,mem_insert_self _ _,rfl⟩⟩
  · rintro z ⟨u,hu,rfl⟩
    apply csInf_le
    · exact ⟨0,fun z ⟨v,hv,he⟩=>he ▸ abs_nonneg _⟩
    · exact ⟨u,hSub hu,rfl⟩

theorem actualSampleRadius_le_mark {n s r:ℕ}{a c t:ℝ}
    (D:Fin s→FiberChainData n a c)(ht:t∈Ioo a c)(R:Fin r→Ambient n)
    (u:ℝ)(hu:u∈actualSampleMarkerSet D R):actualSampleRadius D t R≤|u-t|:=by
  rw [actualSampleRadius_eq_nearest D ht R]
  apply csInf_le
  · exact ⟨0,fun z ⟨v,_,he⟩=>he ▸ abs_nonneg _⟩
  · exact ⟨u,hu,rfl⟩

def actualStrictGapConflict {n s:ℕ}{a c:ℝ}(D:Fin s→FiberChainData n a c)(l u:ℝ):Set (Ambient n):=
  {ξ|∃q∈actualFiberMarkers D ξ,q∈Ioo l u}

theorem actualStrictGapConflict_measurable {n s:ℕ}{a c:ℝ}(D:Fin s→FiberChainData n a c)
    (hac:a<c)(l u:ℝ):MeasurableSet (actualStrictGapConflict D l u):=by
  have H:actualStrictGapConflict D l u=⋃i:Fin s,fiberFrequencyBad (min (D i).b 1) (chainExtended (D i)) (max a l) (min c u):=by
    ext ξ
    constructor
    · rintro ⟨q,⟨hq,i,j,hj,hz⟩,hLU⟩
      exact mem_iUnion.mpr ⟨i,j,hj,q,⟨max_lt hq.1 hLU.1,lt_min hq.2 hLU.2⟩,hz⟩
    · intro h
      obtain ⟨i,j,hj,q,hq,hz⟩:=mem_iUnion.mp h
      exact ⟨q,⟨⟨lt_of_le_of_lt (le_max_left _ _) hq.1,hq.2.trans_le (min_le_left _ _)⟩,i,j,hj,hz⟩,
        ⟨lt_of_le_of_lt (le_max_right _ _) hq.1,hq.2.trans_le (min_le_right _ _)⟩⟩
  rw [H]
  exact MeasurableSet.iUnion (fun i=>fiberFrequencyBad_measurable _ _ (fun j _=>chainExtended_continuous (D i) hac j) _ _)

theorem actualSampleBad_inside_old_gap {n s r r':ℕ}{a c t l u:ℝ}
    (D:Fin s→FiberChainData n a c)(ht:t∈Ioo a c)(R:Fin r→Ambient n)(R':Fin r'→Ambient n)
    (hl:l∈actualSampleMarkerSet D R)(hu:u∈actualSampleMarkerSet D R)(hlt:l<t)(htu:t<u)
    (hSub:actualSampleMarkerSet D R⊆actualSampleMarkerSet D R'):
    actualFiberMarkBad D t (actualSampleRadius D t R)⊆actualStrictGapConflict D l u∧
    actualFiberMarkBad D t (actualSampleRadius D t R')⊆actualStrictGapConflict D l u:=by
  have H1:=actualSampleRadius_le_mark D ht R l hl
  have H2:=actualSampleRadius_le_mark D ht R u hu
  rw [abs_of_neg (sub_neg.mpr hlt),neg_sub] at H1
  rw [abs_of_pos (sub_pos.mpr htu)] at H2
  have H:=actualSampleRadius_mono_marker D ht R R' hSub
  have HC:∀ρ≤actualSampleRadius D t R,actualFiberMarkBad D t ρ⊆actualStrictGapConflict D l u:=by
    intro ρ hρ ξ hξ
    obtain ⟨q,hq,hDist⟩:=hξ
    have h:=abs_lt.mp hDist
    exact ⟨q,hq,⟨by linarith [h.1],by linarith [h.2]⟩⟩
  exact ⟨HC _ le_rfl,HC _ H⟩

theorem ActualComparisonFamily.err_shared {n s d K:ℕ}{α:Type*}{v:α→Fin s→Ambient n}
    (F:ActualComparisonFamily n s d K α v)(z:α)(r:Fin s→ℚ)(f:AmbientL2 n)
    (S:Set (Ambient n))(hS:MeasurableSet S)(hInc:F.bad z⊆S):
    F.err z r f=F.err z r (actualFrequencyProjection n S hS f):=by
  rw [F.err_projected z r f,F.err_projected z r (actualFrequencyProjection n S hS f)]
  congr 1
  exact (actualProjection_nested (F.bad_meas z) hS hInc f).symm

def comparisonDifference {n s d₁ d₂ K₁ K₂:ℕ}{α:Type*}{v:α→Fin s→Ambient n}
    (F:ActualComparisonFamily n s d₁ K₁ α v)(G:ActualComparisonFamily n s d₂ K₂ α v)
    (z:α)(r:Fin s→ℚ)(f:AmbientL2 n):AmbientL2 n:=
  actualBoundedMultiplier (G.op z r) f-actualBoundedMultiplier (F.op z r) f

theorem comparisonDifference_shared {n s d₁ d₂ K₁ K₂:ℕ}{α:Type*}{v:α→Fin s→Ambient n}
    (F:ActualComparisonFamily n s d₁ K₁ α v)(G:ActualComparisonFamily n s d₂ K₂ α v)
    (z:α)(r:Fin s→ℚ)(f:AmbientL2 n)(S:Set (Ambient n))(hS:MeasurableSet S)
    (hF:F.bad z⊆S)(hG:G.bad z⊆S):
    comparisonDifference F G z r f=comparisonDifference F G z r (actualFrequencyProjection n S hS f):=by
  have H:∀u:AmbientL2 n,comparisonDifference F G z r u=F.err z r u-G.err z r u:=by
    intro u
    unfold comparisonDifference ActualComparisonFamily.err
    abel
  rw [H,H,F.err_shared z r f S hS hF,G.err_shared z r f S hS hG]

end
end R604
