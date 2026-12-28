module
public import R545.ActualMapGroupReceiver

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

structure GoodProductCover {d b:ℕ}(G:Set (Fin b→EVec d)) (r C:ℝ) where
  N:ℕ
  cell:Fin N→Set (Fin b→EVec d)
  representative:Fin N→Fin b→EVec d
  good:∀i,representative i∈G
  cover:G⊆⋃i,cell i
  near:∀i x,x∈cell i→∀j,x j∈ball (representative i j) (2*r)
  count:(N:ℝ)≤C

/-- Every actual retained product box gets a true good representative.
No measurable choice of representatives over the continuous samples
is needed: these are finite, fixed choices after forming the net. -/
theorem actual_good_product_cover {d b:ℕ}(K:Set (EVec d)) (hK:IsCompact K)
    (z:EVec d){R r:ℝ}(hR:0<R) (hKbound:K⊆ball z R) (hr:0<r) (hr1:r≤1)
    (G:Set (Fin b→EVec d)) (hG:∀x∈G,∀i,x i∈K):
    Nonempty (GoodProductCover G r (((4*R+9)/r)^(d*b))) :=by
  obtain ⟨P,hP,hCover,hCount⟩:=actual_compact_net_count K hK z hR hKbound hr hr1
  let Cell (I:Fin b→↥P):Set (Fin b→EVec d):={x|∀i,x i∈ball (I i).val r}
  let J:=Finset.univ.filter (fun I:Fin b→↥P=>(G∩Cell I).Nonempty)
  have hJ (I:↥J):(G∩Cell I.val).Nonempty:=(Finset.mem_filter.mp I.property).2
  choose p hp using fun I:↥J=>hJ I
  let e:=Fintype.equivFin ↥J
  let N:=Fintype.card ↥J
  let cell (i:Fin N):Set (Fin b→EVec d):=Cell (e.symm i).val
  let rep (i:Fin N):Fin b→EVec d:=p (e.symm i)
  refine ⟨⟨N,cell,rep,fun i=>(hp (e.symm i)).1,?_,?_,?_⟩⟩
  · intro x hx
    have hChoice (i:Fin b):∃y:↥P,x i∈ball y.val r:=by
      obtain ⟨y,hy,hxy⟩:=mem_iUnion₂.mp (hCover (hG x hx i))
      exact ⟨⟨y,hy⟩,hxy⟩
    choose I hI using hChoice
    have hIG:(G∩Cell I).Nonempty:=⟨x,hx,hI⟩
    let j:↥J:=⟨I,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hIG⟩⟩
    exact mem_iUnion.mpr ⟨e j,by simpa[cell,Cell,j] using hI⟩
  · intro i x hx j
    have hxj:dist (x j) ((e.symm i).val j).val<r:=hx j
    have hpj:dist (rep i j) ((e.symm i).val j).val<r:=(hp (e.symm i)).2 j
    exact (dist_triangle (x j) ((e.symm i).val j).val (rep i j)).trans_lt (by rw[dist_comm _ (rep i j)];linarith)
  · have hh:N≤P.card^b:=by
      dsimp[N]
      rw[Fintype.card_coe]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have h' : (N:ℝ)≤(P.card:ℝ)^b:=by exact_mod_cast hh
    refine h'.trans ?_
    rw[pow_mul]
    exact pow_le_pow_left₀ (by positivity) hCount _

end
end R545.Actual
