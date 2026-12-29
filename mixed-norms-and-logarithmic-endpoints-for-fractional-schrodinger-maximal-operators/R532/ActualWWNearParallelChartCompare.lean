module
public import R532.ActualWWPhysicalCellChart

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

/-- Equal true physical-cell segment labels give simultaneous
control of the original slope and the original intercept after
subtracting the physical block's center contribution. -/
theorem ww_physicalPointChart_same (l n:ℕ)(Q:TubeLabel)(p p':GridPoint)
    (h:wwPhysicalPointChart l n Q p=wwPhysicalPointChart l n Q p'):
    |gridY (delta (n+l)) p-gridY (delta (n+l)) p'| ≤ delta n ∧
    |gridX (delta (n+l)) p-gridX (delta (n+l)) p'-
      gridX (delta l) Q*(gridY (delta (n+l)) p-gridY (delta (n+l)) p')| ≤ delta (n+l):=by
  have ha:=ww_physicalPointChart_round l n Q p
  have hb:=ww_physicalPointChart_round l n Q p'
  rw[h,ww_delta_eighth] at ha
  rw[ww_delta_eighth] at hb
  have hX:|wwPhysicalPointX l n Q p-wwPhysicalPointX l n Q p'| ≤ delta n/8:=abs_le.mpr
    ⟨by linarith[ha.1,ha.2.1,hb.1,hb.2.1],by linarith[ha.1,ha.2.1,hb.1,hb.2.1]⟩
  have hY:|wwPhysicalPointY l n p-wwPhysicalPointY l n p'| ≤ delta n/8:=abs_le.mpr
    ⟨by linarith[ha.2.2.1,ha.2.2.2,hb.2.2.1,hb.2.2.2],by linarith[ha.2.2.1,ha.2.2.2,hb.2.2.1,hb.2.2.2]⟩
  unfold wwPhysicalPointY at hY
  rw[←sub_div,abs_div,show |(8:ℝ)|=8 by norm_num] at hY
  rw[Nat.add_comm n l]
  refine ⟨by linarith [(div_le_div_iff_of_pos_right (by norm_num:0<(8:ℝ))).1 hY],?_⟩
  unfold wwPhysicalPointX at hX
  have he:(gridX (delta (l+n)) p-gridX (delta l) Q*gridY (delta (l+n)) p-gridY (delta l) Q)/(8*delta l)+1/2-
        ((gridX (delta (l+n)) p'-gridX (delta l) Q*gridY (delta (l+n)) p'-gridY (delta l) Q)/(8*delta l)+1/2)=
      (gridX (delta (l+n)) p-gridX (delta (l+n)) p'-gridX (delta l) Q*(gridY (delta (l+n)) p-gridY (delta (l+n)) p'))/(8*delta l):=by ring
  rw[he,abs_div,abs_of_pos (show 0 < 8*delta l from mul_pos (by norm_num) (delta_pos l))] at hX
  have H:|gridX (delta (l+n)) p-gridX (delta (l+n)) p'-gridX (delta l) Q*(gridY (delta (l+n)) p-gridY (delta (l+n)) p')| ≤
      (delta n/8)*(8*delta l):=(div_le_iff₀ (mul_pos (by norm_num:0<(8:ℝ)) (delta_pos l))).1 hX
  exact H.trans_eq (by rw[delta_add];ring)

/-- Two true labels in the same local physical-cell line-segment
fiber and the same near-parallel parent map to anisotropic
coarse shade labels with identical slope and uniformly bounded
vertical index spread. This is the geometric bridge for (3.53)
without treating near-parallel multiplicity as a hypothesis. -/
theorem ww_actual_near_parallel_chart_compare (l n:ℕ)(Q T S:TubeLabel)(p p' q:GridPoint){C:ℝ}
    (hC:0 ≤ C)(hT:coarseLabel n T=Q)(hS:coarseLabel n S=Q)
    (hp:coarseLabel l p=q)(hp':coarseLabel l p'=q)
    (hI:incidence (delta (n+l)) C p T)(hJ:incidence (delta (n+l)) C p' S)
    (hChart:wwPhysicalPointChart l n Q p=wwPhysicalPointChart l n Q p'):
    (localTube n l q T).1=(localTube n l q S).1 ∧
    |gridY (delta l) (localTube n l q T)-gridY (delta l) (localTube n l q S)| ≤ (5+2*C)*delta l:=by
  let d:=delta (n+l)
  let r:=delta l
  let α:=delta n
  have hα:0 < α:=delta_pos _
  have hr:0 < r:=delta_pos _
  have hD:d=α*r:=delta_add n l
  have hxy:=ww_physicalPointChart_same l n Q p p' hChart
  have hP:=offsets_general n l p
  have hP':=offsets_general n l p'
  rw[hp] at hP;rw[hp'] at hP'
  have hT':=offsets_general l n T
  have hS':=offsets_general l n S
  rw[Nat.add_comm l n,hT] at hT'
  rw[Nat.add_comm l n,hS] at hS'
  have hTerm:|(gridX d T-gridX r Q)*(gridY α q-gridY d p)| ≤ d:=by
    rw[abs_mul,abs_of_nonneg hT'.1,abs_sub_comm (gridY α q),abs_of_nonneg hP.2.2.1,hD]
    exact (mul_le_mul hT'.2.1.le hP.2.2.2.le hP.2.2.1 hr.le).trans_eq (mul_comm r α)
  have hTerm':|(gridX d S-gridX r Q)*(gridY d p'-gridY α q)| ≤ d:=by
    rw[abs_mul,abs_of_nonneg hS'.1,abs_of_nonneg hP'.2.2.1,hD]
    exact (mul_le_mul hS'.2.1.le hP'.2.2.2.le hP'.2.2.1 hr.le).trans_eq (mul_comm r α)
  let e:=fun p:GridPoint=>fun T:TubeLabel=>gridX d T*gridY d p+gridY d T-gridX d p
  have hE:|e p T| ≤ C*d:=hI
  have hE':|e p' S| ≤ C*d:=hJ
  have he:localTubeIntercept n l q T-localTubeIntercept n l q S=
    ((gridX d p-gridX d p'-gridX r Q*(gridY d p-gridY d p'))+
      (gridX d T-gridX r Q)*(gridY α q-gridY d p)+
      (gridX d S-gridX r Q)*(gridY d p'-gridY α q)+e p T-e p' S)/α:=by
    dsimp[localTubeIntercept,e,d,r,α]
    field_simp [(delta_pos n).ne'] <;> ring
  have hB:|localTubeIntercept n l q T-localTubeIntercept n l q S| ≤ (3+2*C)*r:=by
    rw[he,abs_div,abs_of_pos hα]
    apply (div_le_iff₀ hα).2
    obtain ⟨h1,h2⟩:=abs_le.mp hxy.2
    obtain ⟨h3,h4⟩:=abs_le.mp hTerm
    obtain ⟨h5,h6⟩:=abs_le.mp hTerm'
    obtain ⟨h7,h8⟩:=abs_le.mp hE
    obtain ⟨h9,h10⟩:=abs_le.mp hE'
    have hEq:(3+2*C)*r*α=3*d+2*(C*d):=by rw[hD];ring
    rw[hEq]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hR:=localTube_intercept_round n l q T
  have hR':=localTube_intercept_round n l q S
  constructor
  · change (coarseLabel n T).1=(coarseLabel n S).1
    rw[hT,hS]
  · obtain ⟨h1,h2⟩:=abs_le.mp hB
    change |gridY r (localTube n l q T)-gridY r (localTube n l q S)| ≤ (5+2*C)*r
    exact abs_le.mpr ⟨by linarith[hR.1,hR.2,hR'.1,hR'.2],by linarith[hR.1,hR.2,hR'.1,hR'.2]⟩

end
end R532.OS29
