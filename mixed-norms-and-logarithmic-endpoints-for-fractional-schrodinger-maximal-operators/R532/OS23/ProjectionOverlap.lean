module
public import R532.OS23.ProjectionStripCount
public import R532.OS23.ProjectionBaseAll

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem overlap_total_actual {ι:Type*}{X:Type*}[DecidableEq X][DecidableEq ι]
    (E:Finset ι)(P:Finset X)(H:ι→Finset X){η:ℝ}
    (hE:E.Nonempty)(hP:P.Nonempty)(hη:0 < η)
    (hSub:∀a∈E,H a⊆P)(hMass:∀a∈E,η*P.card≤(H a).card):
    (η^2*(E.card:ℝ)^2)*P.card≤∑a∈E,∑b∈E,((H a∩H b).card:ℝ):=by
  let deg:=fun p:X=>((E.filter (fun a=>p∈H a)).card:ℝ)
  have hEp:0 < (E.card:ℝ):=by exact_mod_cast hE.card_pos
  have hPp:0 < (P.card:ℝ):=by exact_mod_cast hP.card_pos
  have hDeg:∑p∈P,deg p=∑a∈E,((H a).card:ℝ):=by
    have he:∀a∈E,P.filter (fun p=>p∈H a)=H a:=by
      intro a ha;ext p;simp only [Finset.mem_filter]; exact ⟨And.right,fun hp=>⟨hSub a ha hp,hp⟩⟩
    have hh:∑a∈E,((H a).card:ℝ)=∑a∈E,((P.filter (fun p=>p∈H a)).card:ℝ):=Finset.sum_congr rfl fun a ha=>by rw [he a ha]
    rw [hh]
    simp only [deg,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact Finset.sum_comm
  have hDegLower:η*P.card*E.card≤∑p∈P,deg p:=by
    rw [hDeg,show η*(P.card:ℝ)*E.card=∑a∈E,η*P.card by simp [nsmul_eq_mul];ring]
    exact Finset.sum_le_sum hMass
  have hPairEq:∑a∈E,∑b∈E,((H a∩H b).card:ℝ)=∑p∈P,deg p^2:=by
    have he:∀a∈E,∀b∈E,P.filter (fun p=>p∈H a∧p∈H b)=H a∩H b:=by
      intro a ha b hb;ext p;simp only [Finset.mem_filter,Finset.mem_inter]
      exact ⟨And.right,fun h=>⟨hSub a ha h.1,h⟩⟩
    calc
      _ = ∑a∈E,∑b∈E,((P.filter (fun p=>p∈H a∧p∈H b)).card:ℝ):=by
        apply Finset.sum_congr rfl; intro a ha
        apply Finset.sum_congr rfl;intro b hb;rw [he a ha b hb]
      _ = _:=by
        simp only [deg,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,pow_two,Finset.sum_mul,Finset.mul_sum]
        calc
          _ = ∑a∈E,∑p∈P,∑b∈E,(if p∈H a∧p∈H b then (1:ℝ) else 0):=
            Finset.sum_congr rfl (fun a _=>Finset.sum_comm)
          _ = ∑p∈P,∑a∈E,∑b∈E,(if p∈H a∧p∈H b then (1:ℝ) else 0):=Finset.sum_comm
          _ = _:=by
            apply Finset.sum_congr rfl;intro p hp
            apply Finset.sum_congr rfl;intro a ha
            apply Finset.sum_congr rfl;intro b hb
            by_cases hp1:p∈H a <;> by_cases hp2:p∈H b <;> simp [hp1,hp2]
  have hCS:=sq_sum_le_card_mul_sum_sq (s:=P) (f:=deg)
  have hPair:(η^2*(E.card:ℝ)^2)*P.card≤∑a∈E,∑b∈E,((H a∩H b).card:ℝ):=by
    rw [hPairEq]
    apply (mul_le_mul_iff_left₀ hPp).mp
    calc
      _ = (η*P.card*E.card)^2:=by ring
      _ ≤ (∑p∈P,deg p)^2:=pow_le_pow_left₀ (by positivity) hDegLower _
      _ ≤ _:=hCS.trans_eq (by ring)

  exact hPair

theorem dense_overlap_actual {ι:Type*}{X:Type*}[DecidableEq X][DecidableEq ι]
    (E:Finset ι)(P:Finset X)(H:ι→Finset X){η:ℝ}
    (hE:E.Nonempty)(hP:P.Nonempty)(hη:0 < η)
    (hSub:∀a∈E,H a⊆P)(hMass:∀a∈E,η*P.card≤(H a).card):
    ∃a∈E,∃E'⊆E,E'.Nonempty∧η^2/2*E.card≤E'.card∧
      ∀b∈E',η^2/2*P.card≤((H a∩H b).card:ℝ):=by
  have hEp:0 < (E.card:ℝ):=by exact_mod_cast hE.card_pos
  have hPp:0 < (P.card:ℝ):=by exact_mod_cast hP.card_pos
  obtain ⟨a,ha,hmax⟩:=E.exists_max_image (fun a=>∑b∈E,((H a∩H b).card:ℝ)) hE
  have hTotal:=overlap_total_actual E P H hE hP hη hSub hMass
  have hMass'':η^2*P.card*E.card≤∑b∈E,((H a∩H b).card:ℝ):=by
    -- the maximal row average is the full pair average divided once
    have hh:∑a'∈E,∑b∈E,((H a'∩H b).card:ℝ)≤E.card*(∑b∈E,((H a∩H b).card:ℝ)):=by
      exact (Finset.sum_le_sum hmax).trans_eq (by simp [nsmul_eq_mul])
    apply (mul_le_mul_iff_left₀ hEp).mp
    calc
      _ = (η^2*(E.card:ℝ)^2)*P.card:=by ring
      _ ≤ _:=hTotal.trans (hh.trans_eq (by ring))
  obtain ⟨E',hE',hE'0,hCard,hRich⟩:=rich_points E hE (fun b=>((H a∩H b).card:ℝ))
    (show 0 < η^2*P.card by positivity) hPp
    (fun b hb=>⟨by positivity,by exact_mod_cast Finset.card_le_card ((Finset.inter_subset_left : H a∩H b⊆H a).trans (hSub a ha))⟩) hMass''
  refine ⟨a,ha,E',hE',hE'0,?_,fun b hb=>by simpa [mul_div_assoc,mul_comm,mul_left_comm] using hRich b hb⟩
  have he:η^2*P.card*E.card/(2*(P.card:ℝ))=η^2/2*E.card:=by field_simp [hPp.ne'] <;> ring
  rwa [he] at hCard

end
end R532.OS23
