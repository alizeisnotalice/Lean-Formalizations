module
public import R604.ActualPhysicalNearestGapEndpoint
public import R604.ActualCanonicalMarkerSource

@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- The original nearest actual marker, resolving equal distance by
the smaller height. This is a fixed function of the sample, not a
fresh choice made for each adjacent comparison. -/
def canonicalNearestHeight {n s r:ℕ}{a c:ℝ}(D:Fin s→FiberChainData n a c)
    (t:ℝ)(R:Fin r→Ambient n):ℝ:=
  sInf {u∈actualSampleMarkerSet D R | |u-t|=actualSampleRadius D t R}

theorem canonicalNearestHeight_eq_gap {n s r:ℕ}{a c t l u:ℝ}
    (D:Fin s→FiberChainData n a c)(R:Fin r→Ambient n)(ht:t∈Ioo a c)
    (hl:l∈actualSampleMarkerSet D R)(hu:u∈actualSampleMarkerSet D R)(hlt:l<t)(htu:t<u)
    (hAvoid:t∉actualSampleMarkerSet D R)
    (hLeft:∀v∈actualSampleMarkerSet D R,v<t→v≤l)
    (hRight:∀v∈actualSampleMarkerSet D R,t<v→u≤v):
    canonicalNearestHeight D t R=(if |l-t|≤|u-t| then l else u):=by
  let e:=if |l-t|≤|u-t| then l else u
  have H:=actual_nearest_gap_endpoint D R ht hl hu hlt htu hAvoid hLeft hRight
  change e∈actualSampleMarkerSet D R∧0< |e-t|∧ |e-t|=actualSampleRadius D t R∧_ at H
  let S: Set ℝ:={v∈actualSampleMarkerSet D R | |v-t|=actualSampleRadius D t R}
  have he:e∈S:=⟨H.1,H.2.2.1⟩
  have hMin:∀v∈S,e≤v:=by
    intro v hv
    have hNE:v≠t:=fun he=>hAvoid (he ▸ hv.1)
    have hEq:|v-t|=|e-t|:=hv.2.trans H.2.2.1.symm
    by_cases h:|l-t|≤|u-t|
    · have heL:e=l:=if_pos h
      rw [heL]
      rcases lt_or_gt_of_ne hNE with hvT|hvT
      · rw [heL,abs_of_neg (sub_neg.mpr hlt),abs_of_neg (sub_neg.mpr hvT)] at hEq
        linarith
      · exact (hlt.trans hvT).le
    · have heU:e=u:=if_neg h
      rw [heU]
      rcases lt_or_gt_of_ne hNE with hvT|hvT
      · have H1:=hLeft v hv.1 hvT
        rw [heU,abs_of_pos (sub_pos.mpr htu),abs_of_neg (sub_neg.mpr hvT)] at hEq
        rw [abs_of_neg (sub_neg.mpr hlt),abs_of_pos (sub_pos.mpr htu)] at h
        exact (h (by linarith)).elim
      · exact hRight v hv.1 hvT
  exact le_antisymm (csInf_le ⟨e,hMin⟩ he) (le_csInf ⟨e,he⟩ hMin)

end
end R604
