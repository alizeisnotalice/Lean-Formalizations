module
public import R532.ActualWWCoarseShadeCounting

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Refinement with exact row count and controlled maximum column
multiplicity. This is the true finite incidence analogue of
WW Lemma 2.24 on the actual NiceConfig, not a new abstract graph. -/
theorem ww_actual_nice_incidence_refinement {n M:ℕ}{s A C:ℝ}(D:NiceConfig n s A C M)(hM:0 < M)
    (V:Finset TubeLabel)(hV:V⊆D.used)(hMass:0 < ∑p∈D.P,(D.rows p∩V).card):
    ∃k μ:ℕ,0 < k ∧ 0 < μ ∧ ∃E:NiceConfig n 0 1 C k,
      E.P⊆D.P ∧ E.U⊆V ∧ E.U=E.used ∧ (∀p∈E.P,E.rows p⊆D.rows p∩V) ∧
      (∑p∈D.P,(D.rows p∩V).card) ≤
        4*(Nat.log 2 D.P.card+1)*(Nat.log 2 V.card+1)*k*E.P.card ∧
      (∀v∈E.U,(fiber E.P E.rows v).card ≤ μ) ∧
      μ*E.U.card ≤ 2*(Nat.log 2 V.card+1)*k*E.P.card:=by
  classical
  let I:=D.P.biUnion (fun p=>(D.rows p∩V).image (Prod.mk p))
  have hI:∀a:GridPoint×TubeLabel,a∈I ↔ a.1∈D.P ∧ a.2∈D.rows a.1∩V:=by
    rintro ⟨p,t⟩
    simp only [I,Finset.mem_biUnion,Finset.mem_image]
    constructor
    · rintro ⟨q,hq,u,hu,he⟩
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj he
      exact ⟨hq,hu⟩
    · rintro ⟨hp,ht⟩;exact ⟨p,hp,t,ht,rfl⟩
  have hIP:I.image Prod.fst⊆D.P:=by
    intro p hp;obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp;exact (hI a).mp ha |>.1
  have hIV:I.image Prod.snd⊆V:=by
    intro t ht;obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht;exact (Finset.mem_inter.mp ((hI a).mp ha).2).2
  have hIF:∀p∈D.P,(I.filter (fun a=>a.1=p)).card=(D.rows p∩V).card:=by
    intro p hp
    have he:I.filter (fun a=>a.1=p)=(D.rows p∩V).image (Prod.mk p):=by
      ext a;rcases a with ⟨q,t⟩
      simp only [Finset.mem_filter,hI,Finset.mem_image]
      constructor
      · rintro ⟨⟨hq,ht⟩,rfl⟩;exact ⟨t,ht,rfl⟩
      · rintro ⟨u,hu,he⟩
        obtain ⟨rfl,rfl⟩:=Prod.mk.inj he
        exact ⟨⟨hp,hu⟩,rfl⟩
    rw[he,Finset.card_image_of_injective _ (Prod.mk_right_injective p)]
  have hIC:I.card=∑p∈D.P,(D.rows p∩V).card:=by
    calc
      _=∑p∈D.P,(I.filter (fun a=>a.1=p)).card:=by
        simpa only [Finset.sum_const_nat,mul_one] using
          (Finset.sum_fiberwise_of_maps_to (fun a ha=>(hI a).mp ha |>.1) (fun _=>1:GridPoint×TubeLabel→ℕ)).symm
      _=_:=Finset.sum_congr rfl hIF
  have hIpos:I.Nonempty:=Finset.card_pos.mp (by rw[hIC];exact hMass)
  obtain ⟨R,hR,k,μ,hk,hμ,hRpos,hRet,hDeg,hCol,hAvg⟩:=ww_actual_incidence_regularize I hIpos
  let Q:=R.image Prod.fst
  let U:=R.image Prod.snd
  let W:=fun p:GridPoint=>(R.filter (fun a=>a.1=p)).image Prod.snd
  have hQ:Q⊆D.P:=(Finset.image_subset_image hR).trans hIP
  have hU:U⊆V:=(Finset.image_subset_image hR).trans hIV
  have hW:∀p∈Q,W p⊆D.rows p∩V:=by
    intro p hp t ht
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
    obtain ⟨haR,he⟩:=Finset.mem_filter.mp ha
    rw[←he]
    exact (hI a).mp (hR haR) |>.2
  have hWC:∀p∈Q,(W p).card=k:=by
    intro p hp
    rw[show W p=(R.filter (fun a=>a.1=p)).image Prod.snd by rfl,
      Finset.card_image_of_injOn (fun a ha b hb he=>Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he),hDeg p hp]
  let E:NiceConfig n 0 1 C k:=
    { P:=Q,U:=U,rows:=W,P_pos:=hRpos.image _,P_box:=fun p hp=>D.P_box p (hQ hp)
      row_sub:=by
        intro p hp t ht
        obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1
      row_card:=hWC
      row_nc:=by intro p hp a r hr;rw[Real.rpow_zero,one_mul,one_mul];exact_mod_cast Finset.card_filter_le _ _
      row_inc:=fun p hp t ht=>D.row_inc p (hQ hp) t (Finset.mem_inter.mp (hW p hp ht)).1 }
  have hUsed:U=E.used:=by
    ext t;constructor
    · intro ht
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
      exact Finset.mem_biUnion.mpr ⟨a.1,Finset.mem_image_of_mem _ ha,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,rfl⟩)⟩
    · exact fun ht=>E.used_subset ht
  have hRC:R.card=k*Q.card:=by
    rw[Finset.card_eq_sum_card_image Prod.fst R]
    rw[Finset.sum_const_nat hDeg,Nat.mul_comm]
  have hLog1:Nat.log 2 (I.image Prod.fst).card ≤ Nat.log 2 D.P.card:=Nat.log_mono_right (Finset.card_le_card hIP)
  have hLog2:Nat.log 2 (I.image Prod.snd).card ≤ Nat.log 2 V.card:=Nat.log_mono_right (Finset.card_le_card hIV)
  have hColEq:∀t∈U,(fiber Q W t).card=(R.filter (fun a=>a.2=t)).card:=by
    intro t ht
    have he:fiber Q W t=(R.filter (fun a=>a.2=t)).image Prod.fst:=by
      ext p;simp only [fiber,Finset.mem_filter,Finset.mem_image,W]
      constructor
      · rintro ⟨hp,a,⟨ha,he⟩,ht'⟩
        exact ⟨a,⟨ha,ht'⟩,he⟩
      · rintro ⟨a,⟨ha,ht'⟩,he⟩
        exact ⟨he ▸ Finset.mem_image_of_mem _ ha,a,⟨ha,he⟩,ht'⟩
    rw[he,Finset.card_image_of_injOn (fun a ha b hb he=>Prod.ext he ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))]
  refine ⟨k,μ,hk,hμ,E,hQ,hU,hUsed,hW,?_,?_,?_⟩
  · rw[←hIC]
    have hH:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 4) (Nat.add_le_add_right hLog1 1)) (Nat.add_le_add_right hLog2 1)
    have H:=hRet.trans (Nat.mul_le_mul_right R.card hH)
    rw[hRC,mul_assoc] at H
    simpa only [mul_assoc] using H
  · intro t ht
    exact (hColEq t ht).trans_le (hCol t ht)
  · refine hAvg.trans ?_; rw[hRC]; change 2*(Nat.log 2 (I.image Prod.snd).card+1)*(k*Q.card) ≤ 2*(Nat.log 2 V.card+1)*k*Q.card; rw[mul_assoc (2*(Nat.log 2 V.card+1))]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hLog2 1))

end
end R532.OS29
