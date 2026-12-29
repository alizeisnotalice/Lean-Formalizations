module
public import R532.ActualWWLocalCellBroad

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 7000000

def wwPhysicalCells (n:ℕ)(P:Finset GridPoint)(Y:GridPoint→Finset TubeLabel):Finset TubeLabel:=
  (P.biUnion Y).image (coarseLabel n)

def wwPhysicalCellRow (n:ℕ)(Y:GridPoint→Finset TubeLabel)(Q:TubeLabel)(p:GridPoint):Finset TubeLabel:=
  (Y p).filter (fun T=>coarseLabel n T=Q)

def wwPhysicalCellPoints (n:ℕ)(P:Finset GridPoint)(Y:GridPoint→Finset TubeLabel)(Q:TubeLabel):Finset GridPoint:=
  P.filter (fun p=>(wwPhysicalCellRow n Y Q p).Nonempty)

/-- Global actual physical-cell family, all local frames determined
on the same original row data. Retained physical fine rows keep
the exact per-cell lift and no fabricated labels. -/
structure WWGlobalCellFrame (l n w N k:ℕ)(P:Finset GridPoint)(Y:GridPoint→Finset TubeLabel)(s A C:ℝ) where
  F : ∀Q:wwPhysicalCells n P Y,WWLocalCellFrame l n w N k Q.val
    (wwPhysicalCellPoints n P Y Q.val) (wwPhysicalCellRow n Y Q.val) s A C
  Z : GridPoint→Finset TubeLabel
  Z_sub : ∀p∈P,Z p⊆Y p
  Z_cell : ∀Q:wwPhysicalCells n P Y,∀p∈P,
    wwPhysicalCellRow n Z Q.val p=if p∈(F Q).R then (F Q).Z p else ∅

theorem ww_actual_cell_sum (n:ℕ)(P:Finset GridPoint)(Y:GridPoint→Finset TubeLabel):
    (∑p∈P,(Y p).card)=∑Q∈wwPhysicalCells n P Y,∑p∈wwPhysicalCellPoints n P Y Q,(wwPhysicalCellRow n Y Q p).card:=by
  let U:=wwPhysicalCells n P Y
  let V:=wwPhysicalCellRow n Y
  have h1:∀p∈P,(Y p).card=∑Q∈U,(V Q p).card:=by
    intro p hp
    change (Y p).card=∑Q∈U,((Y p).filter (fun T=>coarseLabel n T=Q)).card
    exact (by
      simpa only [Finset.sum_const_nat,mul_one] using
        (Finset.sum_fiberwise_of_maps_to (fun T hT=>show coarseLabel n T∈U from
          Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p,hp,hT⟩)) (fun _=>1:TubeLabel→ℕ)).symm)
  calc
    _=∑p∈P,∑Q∈U,(V Q p).card:=Finset.sum_congr rfl h1
    _=∑Q∈U,∑p∈P,(V Q p).card:=Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl
      intro Q hQ
      rw[show wwPhysicalCellPoints n P Y Q=P.filter (fun p=>(V Q p).Nonempty) by rfl,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      split
      · rfl
      · rename_i h;rw[Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]

theorem ww_actual_global_cell_frame (l n w N k:ℕ)(hw:3 ≤ w)(hk:0<k)
    (P:Finset GridPoint)(Y:GridPoint→Finset TubeLabel){s A C L:ℝ}(hC:0≤C)(hL:0≤L)
    (hScale:C*delta n≤1)(hBox:∀p∈P,inBox (l+n) p)
    (hI:∀p∈P,∀T∈Y p,incidence (delta (l+n)) C p T)
    (hSize:∀Q∈wwPhysicalCells n P Y,∀p∈wwPhysicalCellPoints n P Y Q,
      k≤(wwPhysicalCellRow n Y Q p).card ∧ (((wwPhysicalCellRow n Y Q p).card:ℝ))≤L*k)
    (hNC:∀Q∈wwPhysicalCells n P Y,∀p∈wwPhysicalCellPoints n P Y Q,
       ∀S⊆wwPhysicalCellRow n Y Q p,S.card=k→slopeNC (delta (n+w)) s A (S.image (wwPaddedTubeChart n w))):
    ∃G:WWGlobalCellFrame l n w N k P Y s A C,
      (∑p∈P,((Y p).card:ℝ))≤L*(2*((Nat.log 2 P.card:ℝ)+1)*(2*(2*w+1):ℝ)^N)*
        (∑p∈P,((G.Z p).card:ℝ)):=by
  classical
  let U:=wwPhysicalCells n P Y
  let Pq:=wwPhysicalCellPoints n P Y
  let V:=wwPhysicalCellRow n Y
  have hPq:∀Q∈U,(Pq Q).Nonempty:=by
    intro Q hQ
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hQ
    obtain ⟨p,hp,hT'⟩:=Finset.mem_biUnion.mp hT
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,⟨T,Finset.mem_filter.mpr ⟨hT',rfl⟩⟩⟩⟩
  have hF:∀Q:U,∃F:WWLocalCellFrame l n w N k Q.val (Pq Q.val) (V Q.val) s A C,
      (Pq Q.val).card≤2*(Nat.log 2 (Pq Q.val).card+1)*(2*(2*w+1))^N*F.R.card:=by
    intro Q
    exact ww_actual_local_cell_frame l n w N k hw hk Q.val (Pq Q.val) (V Q.val) hC (hPq Q.val Q.property)
      (fun p hp=>hBox p (Finset.mem_filter.mp hp).1) hScale
      (fun p hp=>(hSize Q.val Q.property p hp).1)
      (fun p hp T hT=>⟨(Finset.mem_filter.mp hT).2,hI p (Finset.mem_filter.mp hp).1 T (Finset.mem_filter.mp hT).1⟩)
      (hNC Q.val Q.property)
  let F:=fun Q:U=>(hF Q).choose
  let W:=fun Q:TubeLabel=>fun p:GridPoint=>if hQ:Q∈U then
    if hp:p∈(F ⟨Q,hQ⟩).R then (F ⟨Q,hQ⟩).Z p else ∅ else ∅
  let Z:=fun p=>U.biUnion (fun Q=>W Q p)
  have hW:∀Q∈U,∀p,W Q p⊆V Q p:=by
    intro Q hQ p;dsimp[W];rw[dif_pos hQ]
    split
    · rename_i hp;exact (F ⟨Q,hQ⟩).Z_sub p hp
    · exact Finset.empty_subset _
  have hZ:∀p∈P,Z p⊆Y p:=by
    intro p hp T hT
    obtain ⟨Q,hQ,hT'⟩:=Finset.mem_biUnion.mp hT
    exact (Finset.mem_filter.mp (hW Q hQ p hT')).1
  have hZQ:∀Q∈U,∀p∈P,wwPhysicalCellRow n Z Q p=W Q p:=by
    intro Q hQ p hp
    ext T;constructor
    · intro hT
      obtain ⟨hT,hTQ⟩:=Finset.mem_filter.mp hT
      obtain ⟨Q',hQ',hT'⟩:=Finset.mem_biUnion.mp hT
      have he:coarseLabel n T=Q':=(Finset.mem_filter.mp (hW Q' hQ' p hT')).2
      rwa[←he,hTQ] at hT'
    · intro hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Q,hQ,hT⟩,
        (Finset.mem_filter.mp (hW Q hQ p hT)).2⟩
  let G:WWGlobalCellFrame l n w N k P Y s A C:=
    {F:=F,Z:=Z,Z_sub:=hZ,Z_cell:=by
      intro Q p hp;rw[hZQ Q.val Q.property p hp];dsimp[W];rw[dif_pos Q.property]}
  let L':ℝ:=2*((Nat.log 2 P.card:ℝ)+1)*(2*(2*w+1):ℝ)^N
  have hL':0≤L':=by dsimp[L'];positivity
  have hMass:∀Q∈U,∑p∈Pq Q,((V Q p).card:ℝ)≤L*L'*(∑p∈P,((W Q p).card:ℝ)):=by
    intro Q hQ
    let R:=(F ⟨Q,hQ⟩).R
    have hR:R⊆P:= (F ⟨Q,hQ⟩).R_sub.trans (Finset.filter_subset _ _)
    have hLoss:((Pq Q).card:ℝ) ≤ L'*(R.card:ℝ):=by
      have H':=((hF ⟨Q,hQ⟩).choose_spec)
      have hLog: (Nat.log 2 (Pq Q).card:ℝ) ≤ Nat.log 2 P.card:=by exact_mod_cast Nat.log_mono_right (Finset.card_filter_le _ _)
      have hR':((Pq Q).card:ℝ) ≤ 2*((Nat.log 2 (Pq Q).card:ℝ)+1)*(2*(2*w+1):ℝ)^N*R.card:=by exact_mod_cast H'
      exact hR'.trans (by dsimp[L'];gcongr)
    have hSum:∑p∈P,((W Q p).card:ℝ)=(R.card:ℝ)*k:=by
      have hEq:∀p∈P,((W Q p).card:ℝ)=if p∈R then (k:ℝ) else 0:=by
        intro p hp
        dsimp[W];rw[dif_pos hQ]
        by_cases h:p∈R
        · simp only [R] at h;rw[if_pos h,(F ⟨Q,hQ⟩).Z_card p h,if_pos h]
        · change ¬p∈(F ⟨Q,hQ⟩).R at h;rw[if_neg h,if_neg h,Finset.card_empty,Nat.cast_zero]
      rw[Finset.sum_congr rfl hEq,←Finset.sum_filter]
      have hEq':P.filter (fun p=>p∈R)=R:=by ext p;simp only [Finset.mem_filter];exact ⟨And.right,fun hp=>⟨hR hp,hp⟩⟩
      rw[hEq'];simp[nsmul_eq_mul]
    calc
      _ ≤ ∑p∈Pq Q,L*(k:ℝ):=Finset.sum_le_sum (fun p hp=>(hSize Q hQ p hp).2)
      _=(Pq Q).card*(L*(k:ℝ)):=by simp[nsmul_eq_mul]
      _ ≤ L'*(R.card:ℝ)*(L*(k:ℝ)):=mul_le_mul_of_nonneg_right hLoss (by positivity)
      _=_:=by rw[hSum];ring
  have hZSum:(∑Q∈U,∑p∈P,((W Q p).card:ℝ))=∑p∈P,((Z p).card:ℝ):=by
    rw[Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    have hDisj:(↑U:Set TubeLabel).PairwiseDisjoint (fun Q=>W Q p):=by
      intro Q hQ R hR he
      change Disjoint (W Q p) (W R p)
      rw[Finset.disjoint_left]
      intro T hT hT'
      exact he (((Finset.mem_filter.mp (hW Q hQ p hT)).2).symm.trans (Finset.mem_filter.mp (hW R hR p hT')).2)
    rw[show (Z p).card=∑Q∈U,(W Q p).card by exact Finset.card_biUnion hDisj,Nat.cast_sum]
  refine ⟨G,?_⟩
  calc
    _=∑Q∈U,∑p∈Pq Q,((V Q p).card:ℝ):=by exact_mod_cast ww_actual_cell_sum n P Y
    _ ≤ ∑Q∈U,L*L'*(∑p∈P,((W Q p).card:ℝ)):=Finset.sum_le_sum hMass
    _=_:=by rw[←Finset.mul_sum,hZSum]

end
end R532.OS29
