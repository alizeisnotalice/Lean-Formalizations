module
public import R532.ActualWWGlobalCaseA

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Convert total actual retained incidence mass to a definite
family of rows each retaining the required original mass.
No regularity is changed and the selection is deterministic. -/
theorem ww_actual_retain_rows {α β:Type*}[DecidableEq α][DecidableEq β]
    (P:Finset α)(V:α→Finset β){M L:ℝ}(hM:0<M)(hL:0<L)
    (hCard:∀p∈P,((V p).card:ℝ)≤M)
    (hMass:M*P.card≤L*∑p∈P,((V p).card:ℝ)):
    ∃P'⊆P,((P.card:ℝ))≤2*L*P'.card∧∀p∈P',M≤2*L*((V p).card:ℝ):=by
  let P':=P.filter (fun p=>M≤2*L*((V p).card:ℝ))
  let Q:=P.filter (fun p=>¬M≤2*L*((V p).card:ℝ))
  have hSum: (∑p∈P',((V p).card:ℝ))+(∑p∈Q,((V p).card:ℝ))=∑p∈P,((V p).card:ℝ):=by
    rw[←Finset.sum_union]
    · congr 1;ext p;simp only [P',Q,Finset.mem_filter,Finset.mem_union];tauto
    · rw[Finset.disjoint_left];intro p hp hq;exact (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hp).2
  have hS':∑p∈P',((V p).card:ℝ)≤M*P'.card:=by
    calc
      _≤∑p∈P',M:=Finset.sum_le_sum (fun p hp=>hCard p (Finset.mem_filter.mp hp).1)
      _=_:=by simp[nsmul_eq_mul,mul_comm]
  have hQ':∑p∈Q,((V p).card:ℝ)≤(M/(2*L))*P.card:=by
    calc
      _≤∑p∈Q,M/(2*L):=Finset.sum_le_sum (fun p hp=>(le_div_iff₀ (by positivity)).mpr (by linarith only [(Finset.mem_filter.mp hp).2]))
      _=(M/(2*L))*Q.card:=by simp[nsmul_eq_mul,mul_comm]
      _≤_:=mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
  refine ⟨P',Finset.filter_subset _ _,?_,fun p hp=>(Finset.mem_filter.mp hp).2⟩
  have H:=mul_le_mul_of_nonneg_left (add_le_add hS' hQ') hL.le
  rw[hSum] at H
  have he:L*(M*P'.card+M/(2*L)*P.card)=M*(L*P'.card)+(M*P.card)/2:=by field_simp [hL.ne'] <;> ring
  rw[he] at H
  apply (mul_le_mul_iff_of_pos_left hM).mp
  nlinarith only [H,hMass]

theorem ww_actual_caseB_density {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint→Finset TubeLabel}{s A C η L ν c t:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)(I:Finset (WWBroadIndex G B))(hI:∀i∈I,(H.F i).tag=1)
    (p:GridPoint)(Q:TubeLabel)(hQ:Q∈(H.rows I p).image (coarseLabel n)):
    (delta (n+w))^(-(3*s+t)/2+η+ν) ≤ ((wwPhysicalCellRow n (fun _=>P.biUnion Y) Q (0,0)).card:ℝ):=by
  obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hQ
  obtain ⟨i,hi,hTi⟩:=Finset.mem_biUnion.mp hT
  have hTQ:coarseLabel n T=i.1.val.val:=(H.lift_mem i hTi).2.2
  have hSub:((H.F i).prep.R.D.U)⊆(wwPhysicalCellRow n (fun _=>P.biUnion Y) i.1.val.val (0,0)).image (wwPaddedTubeChart n w):=by
    rw[(H.F i).prep.R.D_used]
    exact (H.F i).prep.R.used_sub.trans (H.carrier_sub i)
  have hCard:((H.F i).prep.R.D.U.card:ℝ)≤((wwPhysicalCellRow n (fun _=>P.biUnion Y) (coarseLabel n T) (0,0)).card:ℝ):=by
    rw[hTQ]
    exact_mod_cast ((Finset.card_le_card hSub).trans Finset.card_image_le)
  exact ((H.F i).caseB (hI i hi)).trans hCard

end
end R532.OS29
