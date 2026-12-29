module
public import R532.OS23.ProjectionHighCount

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

theorem average_overlap_separated {ι:Type*}{X:Type*}[DecidableEq X][DecidableEq ι]
    (E:Finset ι)(P:Finset X)(H:ι→Finset X){η ν:ℝ}
    (hE:E.Nonempty)(hP:P.Nonempty)(hη:0 < η)(hν:ν≤η^2/2)
    (hSub:∀a∈E,H a⊆P)(hMass:∀a∈E,η*P.card≤(H a).card)
    (near:ι→ι→Prop)[DecidableRel near]
    (hNear:∀a∈E,((E.filter (near a)).card:ℝ)≤ν*E.card):
    ∃a∈E,∃b∈E,¬near a b∧η^2/2*P.card≤((H a∩H b).card:ℝ):=by
  let deg:=fun p:X=>((E.filter (fun a=>p∈H a)).card:ℝ)
  have hEp:0 < (E.card:ℝ):=by exact_mod_cast hE.card_pos
  have hPp:0 < (P.card:ℝ):=by exact_mod_cast hP.card_pos
  have hν0:0 ≤ ν:=by
    obtain ⟨a,ha⟩:=hE
    have hh:=hNear a ha
    exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hh) hEp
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
  by_contra! hNo
  have hf:∀a∈E,∑b∈E,((H a∩H b).card:ℝ)<η^2/2*P.card*E.card+ν*P.card*E.card:=by
    intro a ha
    rw [←Finset.sum_filter_add_sum_filter_not E (near a)]
    have hF:((E.filter (fun b=>¬near a b)).card:ℝ)≤E.card:=by exact_mod_cast Finset.card_filter_le _ _
    have hN:∀b∈E.filter (near a),((H a∩H b).card:ℝ)≤P.card:=fun b hb=>by exact_mod_cast Finset.card_le_card ((Finset.inter_subset_left : H a∩H b⊆H a).trans (hSub a ha))
    have hNsum:∑b∈E.filter (near a),((H a∩H b).card:ℝ)≤ν*P.card*E.card:=by
      calc
        _ ≤ ∑b∈E.filter (near a),(P.card:ℝ):=Finset.sum_le_sum hN
        _ = ((E.filter (near a)).card:ℝ)*P.card:=by simp [nsmul_eq_mul]
        _ ≤ _:= (mul_le_mul_of_nonneg_right (hNear a ha) hPp.le).trans_eq (by ring)
    have hFS:(E.filter (fun b=>¬near a b)).Nonempty:=by
      by_contra! hF0
      have he:E.filter (near a)=E:=by
        ext b
        simp only [Finset.mem_filter]
        exact ⟨And.left,fun hb=>⟨hb,by
          by_contra! hn
          have hh: b∈E.filter (fun b=>¬near a b):=Finset.mem_filter.mpr ⟨hb,hn⟩
          rw [hF0] at hh
          exact Finset.notMem_empty b hh⟩⟩
      -- if all directions near, use mass and near threshold below
      have hh:=hNear a ha
      rw [he] at hh
      have hη1:η≤1:=by
        have hMa:=hMass a ha
        have hC:(H a).card≤P.card:=Finset.card_le_card (hSub a ha)
        have hCr:((H a).card:ℝ)≤(P.card:ℝ):=by exact_mod_cast hC
        apply (mul_le_mul_iff_right₀ hPp).mp
        simpa [mul_comm] using hMa.trans hCr
      have hν1:ν<1:=hν.trans_lt (by nlinarith [sq_nonneg η])
      have hh':1≤ν:=(mul_le_mul_iff_right₀ hEp).mp (by simpa [mul_comm] using hh)
      linarith
    have hfar:∑b∈E.filter (fun b=>¬near a b),((H a∩H b).card:ℝ)<η^2/2*P.card*E.card:=by
      calc
        _ < ∑b∈E.filter (fun b=>¬near a b),η^2/2*P.card:=Finset.sum_lt_sum_of_nonempty hFS (fun b hb=>hNo a ha b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2)
        _ = ((E.filter (fun b=>¬near a b)).card:ℝ)*(η^2/2*P.card):=by simp [nsmul_eq_mul]
        _ ≤ _:= (mul_le_mul_of_nonneg_right hF (by positivity)).trans_eq (by ring)
    linarith only [hNsum,hfar]
  have hh:∑a∈E,∑b∈E,((H a∩H b).card:ℝ) <
      (η^2/2+ν)*P.card*(E.card:ℝ)^2:=by
    calc
      _ < ∑a∈E,(η^2/2*P.card*E.card+ν*P.card*E.card):=Finset.sum_lt_sum_of_nonempty hE hf
      _ = _:=by simp [nsmul_eq_mul];ring
  have hh':(η^2/2+ν)*P.card*(E.card:ℝ)^2≤(η^2*(E.card:ℝ)^2)*P.card:=by
    calc
      _ ≤ η^2*P.card*(E.card:ℝ)^2:=by gcongr;linarith
      _ = _:=by ring
  exact (not_lt_of_ge hPair) (hh.trans_le hh')

theorem projection_base_quantitative {n:ℕ}{s A W M η a:ℝ}
    (hA:0 ≤ A)(hW:0 ≤ W)(hM:0 < M)(hη:0 < η)
    (ha:0 < a)(ha1:a ≤ 1)(haδ:delta n≤a)(hSmall:A*a^s≤η^2/2)
    (E:Finset ℝ)(P:Finset GridPoint)(hE:E.Nonempty)(hP:P.Nonempty)
    (hEbox:∀θ∈E,|θ|≤1)(hNC:lineNC (delta n) s A E)
    (hBig:98*(2*W+3)^2*P.card < η^2*a^2*M^2):
    ∃θ∈E,((projectionHigh n θ W M P).card:ℝ)<η*P.card:=by
  by_contra! hBad
  obtain ⟨θ,hθ,φ,hφ,hSep,hOverlap⟩:=average_overlap_separated E P (fun θ=>projectionHigh n θ W M P)
    hE hP hη hSmall (fun _ _=>Finset.filter_subset _ _) hBad
    (fun θ φ=>|φ-θ|≤a) (fun θ hθ=>hNC θ a haδ)
  have hSep':a≤|θ-φ|:=by rw [abs_sub_comm];exact (lt_of_not_ge hSep).le
  let Q:=projectionHigh n θ W M P∩projectionHigh n φ W M P
  have hBound:=two_projection_count (n:=n) ha ha1 (hEbox θ hθ) hSep' Q
  have hθC:((projectionCells n θ Q).card:ℝ)≤(2*W+3)*P.card/M:=
    (by exact_mod_cast Finset.card_le_card (Finset.image_subset_image Finset.inter_subset_left) :
      ((projectionCells n θ Q).card:ℝ)≤(projectionCells n θ (projectionHigh n θ W M P)).card).trans (high_projection_upper hW hM P)
  have hφC:((projectionCells n φ Q).card:ℝ)≤(2*W+3)*P.card/M:=
    (by exact_mod_cast Finset.card_le_card (Finset.image_subset_image Finset.inter_subset_right) :
      ((projectionCells n φ Q).card:ℝ)≤(projectionCells n φ (projectionHigh n φ W M P)).card).trans (high_projection_upper hW hM P)
  have hQ:η^2/2*P.card≤(49/a^2)*((2*W+3)*P.card/M)*((2*W+3)*P.card/M):=
    hOverlap.trans (hBound.trans (by gcongr))
  have hPp:0 < (P.card:ℝ):=by exact_mod_cast hP.card_pos
  have hPos:0 < 2*a^2*M^2/(P.card:ℝ):=by positivity
  have hh:=mul_le_mul_of_nonneg_left hQ hPos.le
  have he:2*a^2*M^2/(P.card:ℝ)*(η^2/2*P.card)=η^2*a^2*M^2:=by field_simp [hPp.ne'] <;> ring
  have he':2*a^2*M^2/(P.card:ℝ)*(49/a^2*((2*W+3)*P.card/M)*((2*W+3)*P.card/M))=
      98*(2*W+3)^2*P.card:=by field_simp [ha.ne',hM.ne',hPp.ne'];ring
  rw [he,he'] at hh
  exact (not_le_of_gt hBig) hh

end
end R532.OS23
