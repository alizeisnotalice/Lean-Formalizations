module
public import R532.ActualABCSymmetrySeed
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace R532
open Set Finset
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 1200000
variable {G:Type*}[AddCommGroup G]

def abcDiffFiber (E:Finset (G×G))(z:G):Finset (G×G):=E.filter (fun p=>p.1-p.2=z)
def abcDiffImage (E:Finset (G×G)):Finset G:=E.image fun p=>p.1-p.2

theorem abcDiffFiber_bound (B:Finset G)(E:Finset (G×G))(hE:E⊆B×ˢB)(z:G):
    (abcDiffFiber E z).card≤B.card:=by
  have hSub:(abcDiffFiber E z).image Prod.snd⊆B:=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (hE (Finset.mem_filter.mp hp).1)).2
  have hInj:Set.InjOn Prod.snd (↑(abcDiffFiber E z):Set (G×G)):=by
    intro p hp q hq h
    have hp':p.1-p.2=z:=(Finset.mem_filter.mp hp).2
    have hq':q.1-q.2=z:=(Finset.mem_filter.mp hq).2
    rw[h] at hp'
    exact Prod.ext (sub_left_inj.mp (hp'.trans hq'.symm)) h
  rw[←Finset.card_image_of_injOn hInj]
  exact Finset.card_le_card hSub

theorem abcDiffFiber_sum (E:Finset (G×G)):
    ∑z∈abcDiffImage E,((abcDiffFiber E z).card:ℝ)=E.card:=by
  have h:=Finset.card_eq_sum_card_image (fun p:G×G=>p.1-p.2) E
  exact_mod_cast h.symm

/-- Dyadic pigeonhole lemma on the actual original difference fibers.
Every retained fiber has at least a factor-1/2 relative weight. -/
theorem abc_diff_dyadic_uniform (B:Finset G)(E:Finset (G×G))(hE:E⊆B×ˢB)(hEn:E.Nonempty):
    ∃F⊆E,(E.card:ℝ)/(Nat.log 2 B.card+1:ℕ)≤F.card ∧
      F.Nonempty ∧ ∀z∈abcDiffImage F,
        (F.card:ℝ)/(2*(abcDiffImage F).card)≤(abcDiffFiber F z).card:=by
  let k(p:G×G):ℕ:=Nat.log 2 (abcDiffFiber E (p.1-p.2)).card
  let J:=Finset.range (Nat.log 2 B.card+1)
  have hK:∀p∈E,k p∈J:=by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (abcDiffFiber_bound B E hE _)))
  have hSum:(E.card:ℝ)=∑j∈J,((E.filter (fun p=>k p=j)).card:ℝ):=by
    have H:=Finset.card_biUnion
      (s:=J) (t:=fun j=>(E.filter fun p=>k p=j))
      (by intro i hi j hj hne;apply Finset.disjoint_left.mpr;intro p hp hq;exact hne ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2))
    have he:J.biUnion (fun j=>E.filter fun p=>k p=j)=E:=by
      ext p;constructor
      · intro hp;obtain ⟨j,hj,hp⟩:=Finset.mem_biUnion.mp hp;exact (Finset.mem_filter.mp hp).1
      · intro hp;exact Finset.mem_biUnion.mpr ⟨k p,hK p hp,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
    rw[he] at H
    exact_mod_cast H
  have hJ:0<(J.card:ℝ):=by simp [J]; positivity
  have hExist:∃j∈J,(E.card:ℝ)/(J.card:ℝ)≤((E.filter (fun p=>k p=j)).card:ℝ):=by
    by_contra hn
    push_neg at hn
    have H:∑j∈J,((E.filter (fun p=>k p=j)).card:ℝ)<∑j∈J,(E.card:ℝ)/(J.card:ℝ):=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by exact_mod_cast hJ)) hn
    simp only[Finset.sum_const,nsmul_eq_mul] at H
    have he:(J.card:ℝ)*((E.card:ℝ)/J.card)=E.card:=by field_simp
    rw [←hSum,he] at H
    exact lt_irrefl _ H
  obtain ⟨j,hj,hjC⟩:=hExist
  let F:=E.filter (fun p=>k p=j)
  have hFpos:0<(F.card:ℝ):=(div_pos (by exact_mod_cast hEn.card_pos) hJ).trans_le hjC
  have hFn:F.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hFpos)
  refine ⟨F,Finset.filter_subset _ _,?_,hFn,?_⟩
  · simpa only[Finset.card_range,J,F] using hjC
  have hFiber:∀z∈abcDiffImage F,abcDiffFiber F z=abcDiffFiber E z:=by
    intro z hz
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hz
    have hk:= (Finset.mem_filter.mp hp).2
    ext q
    constructor
    · intro h;obtain ⟨hq,hv⟩:=Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,hv⟩
    · intro h;obtain ⟨hq,hv⟩:=Finset.mem_filter.mp h
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hq,?_⟩,hv⟩
      unfold k at hk ⊢
      change p.1-p.2=z at he
      rw[hv,←he]
      exact hk
  have hLog:∀z∈abcDiffImage F,Nat.log 2 (abcDiffFiber F z).card=j:=by
    intro z hz
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hz
    rw[hFiber z hz,←he];exact (Finset.mem_filter.mp hp).2
  have hL:∀z∈abcDiffImage F,(2:ℕ)^j≤(abcDiffFiber F z).card:=by
    intro z hz
    rw[←hLog z hz]
    apply Nat.pow_log_le_self
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hz
    exact (Finset.card_ne_zero.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,he⟩⟩)
  have hU:∀z∈abcDiffImage F,(abcDiffFiber F z).card≤2^(j+1):=by
    intro z hz
    have H:=Nat.lt_pow_succ_log_self (by norm_num : 1<(2:ℕ)) (abcDiffFiber F z).card
    rw[hLog z hz] at H
    exact H.le
  have hCard:F.card≤(abcDiffImage F).card*2^(j+1):=by
    have H:=Finset.card_eq_sum_card_image (fun p:G×G=>p.1-p.2) F
    change F.card=∑z∈abcDiffImage F,(abcDiffFiber F z).card at H
    rw[H]
    have H' : (∑z∈abcDiffImage F,(abcDiffFiber F z).card)≤ ∑z∈abcDiffImage F,(2:ℕ)^(j+1) := Finset.sum_le_sum hU
    rw [Finset.sum_const,nsmul_eq_mul] at H'
    exact H' 
  intro z hz
  have hZpos:0<((abcDiffImage F).card:ℝ):=by exact_mod_cast (Finset.card_pos.mpr ⟨z,hz⟩)
  apply (div_le_iff₀ (by positivity : 0<2*((abcDiffImage F).card:ℝ))).2
  have hC:(F.card:ℝ)≤((abcDiffImage F).card:ℝ)*(2:ℝ)^(j+1):=by exact_mod_cast hCard
  have hLow:(2:ℝ)^j≤((abcDiffFiber F z).card:ℝ):=by exact_mod_cast hL z hz
  rw[pow_succ] at hC
  have H:=mul_le_mul_of_nonneg_left hLow (show 0≤2*((abcDiffImage F).card:ℝ) by positivity)
  nlinarith only [hC,H]

end
end R532
