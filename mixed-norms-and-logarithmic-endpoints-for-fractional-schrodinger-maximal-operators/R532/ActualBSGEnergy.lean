module
public import R532.ActualBSGAdditive

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

variable {G:Type*}[AddCommGroup G]

def bsgAddFiber (A B:Finset G)(z:G):Finset (G × G):=
  (A ×ˢ B).filter (fun p=>p.1+p.2=z)
def bsgAddEnergy (A B:Finset G):ℝ:=
  ∑z∈A+B,((bsgAddFiber A B z).card:ℝ)^2

theorem bsgAddFiber_sum (A B:Finset G):
    (∑z∈A+B,((bsgAddFiber A B z).card:ℝ))=(A.card:ℝ)*(B.card:ℝ):=by
  have hS:(A ×ˢ B).image (fun p=>p.1+p.2)=A+B:=by
    ext z
    simp [Finset.mem_add]
    constructor
    · rintro ⟨a,b,⟨ha,hb⟩,h⟩;exact ⟨a,ha,b,hb,h⟩
    · rintro ⟨a,ha,b,hb,h⟩;exact ⟨a,b,⟨ha,hb⟩,h⟩
  have H:=Finset.card_eq_sum_card_image (fun p:G × G=>p.1+p.2) (A ×ˢ B)
  rw [hS,Finset.card_product] at H
  exact_mod_cast H.symm

theorem bsgAddFiber_le_left (A B:Finset G)(z:G):(bsgAddFiber A B z).card ≤ A.card:=by
  have hI:(bsgAddFiber A B z).image Prod.fst ⊆ A:=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hInj:InjOn (Prod.fst : G × G→G) (↑(bsgAddFiber A B z):Set (G × G)):=by
    intro p hp q hq he
    refine Prod.ext he ?_
    have hp':p.1+p.2=z:=(Finset.mem_filter.mp hp).2
    have hq':q.1+q.2=z:=(Finset.mem_filter.mp hq).2
    rw [he] at hp'
    exact add_left_cancel (hp'.trans hq'.symm)
  rw [←Finset.card_image_of_injOn hInj]
  exact Finset.card_le_card hI

theorem bsgEdgeCount_card (A B:Finset G)(E:G → G → Prop):
    bsgEdgeCount A B E=(((A ×ˢ B).filter (fun p=>E p.1 p.2)).card:ℝ):=by
  have he(a:G):((bsgNbrB B E a).card:ℝ)=∑b∈B,if E a b then (1:ℝ) else 0:=bsgCard_filter_real B (E a)
  unfold bsgEdgeCount
  simp_rw [he]
  calc
    _ = ∑p∈A ×ˢ B,if E p.1 p.2 then (1:ℝ) else 0:=(Finset.sum_product A B _).symm
    _ = _:=(bsgCard_filter_real (A ×ˢ B) (fun p=>E p.1 p.2)).symm

/-- Actual additive-energy to dense restricted graph conversion,
valid for balanced cardinal upper N (neither input needs to
have exactly N elements). Polynomial dependence is explicit. -/
theorem bsgEnergy_heavy_graph (A B:Finset G){N d:ℝ}(hN:0<N)(hd:0<d)
    (hA:(A.card:ℝ) ≤ N)(hB:(B.card:ℝ) ≤ N)
    (hEnergy:d*N^3 ≤ bsgAddEnergy A B):
    ∃E:G → G → Prop, d/2*(A.card:ℝ)*(B.card:ℝ) ≤ bsgEdgeCount A B E∧
      ((bsgRestrictedSum A B E).card:ℝ) ≤ 2*N/d:=by
  let τ:=d*N/2
  let S:=(A+B).filter (fun z=>τ ≤ ((bsgAddFiber A B z).card:ℝ))
  let E:G → G → Prop:=fun a b=>a+b∈S
  have hτ:0<τ:=by dsimp[τ];positivity
  have hM(z:G):((bsgAddFiber A B z).card:ℝ) ≤ N:=(by exact_mod_cast bsgAddFiber_le_left A B z :
    ((bsgAddFiber A B z).card:ℝ) ≤ A.card).trans hA
  have hSum:(∑z∈A+B,((bsgAddFiber A B z).card:ℝ)) ≤ N^2:=by
    rw [bsgAddFiber_sum,pow_two]
    exact mul_le_mul hA hB (by positivity) hN.le
  have hSc: (S.card:ℝ)*τ ≤ N^2:=by
    calc
      _ = ∑_z∈S,τ:=by simp [nsmul_eq_mul]
      _  ≤  ∑z∈S,((bsgAddFiber A B z).card:ℝ):=Finset.sum_le_sum (fun z hz=>(Finset.mem_filter.mp hz).2)
      _  ≤  _:= (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>by positivity)).trans hSum
  have hCount:((bsgRestrictedSum A B E).card:ℝ) ≤ 2*N/d:=by
    have hSub:bsgRestrictedSum A B E ⊆ S:=by
      intro z hz
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
      have HH:E p.1 p.2:=(@Finset.mem_filter _ (fun p:G×G=>E p.1 p.2) (fun _=>Classical.propDecidable _) _ _).mp hp |>.2
      exact HH
    have H:((bsgRestrictedSum A B E).card:ℝ) ≤ S.card:=by exact_mod_cast Finset.card_le_card hSub
    apply H.trans
    apply (le_div_iff₀ hd).2
    dsimp[τ] at hSc
    apply le_of_mul_le_mul_right _ (show 0<N/2 by positivity)
    nlinarith only [hSc]
  let T:=(A ×ˢ B).filter (fun p=>E p.1 p.2)
  have hTE:((T.card:ℝ))=bsgEdgeCount A B E:=by
    rw [bsgEdgeCount_card]
    congr 2
    ext p
    simp only [T,Finset.mem_filter]
  have hTC:((T.card:ℝ))=∑z∈S,((bsgAddFiber A B z).card:ℝ):=by
    have hImg:T.image (fun p=>p.1+p.2)=S:=by
      ext z
      constructor
      · intro hz
        obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp hp).2
      · intro hz
        obtain ⟨a,ha,b,hb,he⟩:=Finset.mem_add.mp (Finset.mem_filter.mp hz).1
        exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,by simpa only [E,he] using hz⟩,he⟩
    have hFib(z:G)(hz:z∈S):T.filter (fun p=>p.1+p.2=z)=bsgAddFiber A B z:=by
      ext p
      simp only [T,bsgAddFiber,Finset.mem_filter,E]
      exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ hz⟩,h.2⟩⟩
    have H:=Finset.card_eq_sum_card_image (fun p:G × G=>p.1+p.2) T
    rw [hImg] at H
    exact (by exact_mod_cast H : (T.card:ℝ)=∑z∈S,((T.filter (fun p=>p.1+p.2=z)).card:ℝ)).trans
      (Finset.sum_congr rfl (fun z hz=>by rw [hFib z hz]))
  have hEnergyBound:bsgAddEnergy A B ≤ τ*(A.card:ℝ)*(B.card:ℝ)+N*(T.card:ℝ):=by
    have hEach(z:G):((bsgAddFiber A B z).card:ℝ)^2 ≤ 
        τ*(bsgAddFiber A B z).card + (if z∈S then N*(bsgAddFiber A B z).card else 0):=by
      by_cases hz:z∈S
      · rw [if_pos hz,pow_two]
        have H:=mul_le_mul_of_nonneg_right (hM z) (by positivity : 0 ≤ ((bsgAddFiber A B z).card:ℝ))
        have H':0 ≤ τ*(bsgAddFiber A B z).card:=by positivity
        linarith only [H,H']
      · rw [if_neg hz,add_zero,pow_two]
        by_cases h:(bsgAddFiber A B z).Nonempty
        · have hAdd:z∈A+B:=by
            obtain ⟨p,hp⟩:=h
            have H:=Finset.mem_filter.mp hp
            exact Finset.mem_add.mpr ⟨p.1,(Finset.mem_product.mp H.1).1,p.2,(Finset.mem_product.mp H.1).2,H.2⟩
          have hτ':((bsgAddFiber A B z).card:ℝ)<τ:=lt_of_not_ge (fun H=>hz (Finset.mem_filter.mpr ⟨hAdd,H⟩))
          exact mul_le_mul_of_nonneg_right hτ'.le (by positivity)
        · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero,mul_zero,mul_zero]
    unfold bsgAddEnergy
    refine (Finset.sum_le_sum (fun z _=>hEach z)).trans_eq ?_
    rw [Finset.sum_add_distrib,←Finset.mul_sum,bsgAddFiber_sum,←Finset.sum_filter,show (A+B).filter (fun z=>z∈S)=S by
      ext z;exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,h⟩⟩] -- may need sum_filter before
    rw [←Finset.mul_sum,←hTC]
    ring
  have hE:d*N^2/2 ≤ (T.card:ℝ):=by
    apply le_of_mul_le_mul_left _ hN
    have H:=mul_le_mul_of_nonneg_left (mul_le_mul hA hB (by positivity) hN.le) hτ.le
    dsimp[τ] at H hEnergyBound
    nlinarith only [hEnergy,hEnergyBound,H]
  have hDense:d/2*(A.card:ℝ)*(B.card:ℝ) ≤ bsgEdgeCount A B E:=by
    rw [←hTE]
    have H:=mul_le_mul_of_nonneg_left (mul_le_mul hA hB (by positivity) hN.le) (show 0 ≤ d/2 by positivity)
    exact (by convert H using 1 <;> ring : d/2*(A.card:ℝ)*(B.card:ℝ) ≤ d*N^2/2).trans hE
  exact ⟨E,hDense,hCount⟩

end
end R532
