module
public import R532.ActualWWTranslateFill
public import R532.ActualRWBranchADRegular

@[expose] public section
namespace R532
open Set Finset
open scoped Classical BigOperators
noncomputable section

def wwGridBlock (W:ℕ)(q:ℤ×ℤ):Finset (ℤ×ℤ):=
  (Finset.Ico ((W:ℤ)*q.1) ((W:ℤ)*(q.1+1))) ×ˢ
    (Finset.Ico ((W:ℤ)*q.2) ((W:ℤ)*(q.2+1)))

theorem wwGridBlock_card (W:ℕ)(q:ℤ×ℤ):
    (wwGridBlock W q).card=W^2:=by
  rw [wwGridBlock,Finset.card_product,Int.card_Ico,Int.card_Ico]
  have h1: (W:ℤ)*(q.1+1)-(W:ℤ)*q.1=(W:ℤ):=by ring
  have h2: (W:ℤ)*(q.2+1)-(W:ℤ)*q.2=(W:ℤ):=by ring
  rw [h1,h2,Int.toNat_natCast,pow_two]

theorem wwGridBlock_mem {W:ℕ}(hW:0 < W)(q p:ℤ×ℤ):
    p∈wwGridBlock W q ↔ rwParent W p=q:=by
  have hWi:0 < (W:ℤ):=by exact_mod_cast hW
  have hI:∀ x y:ℤ, (W:ℤ)*y≤x∧x < (W:ℤ)*(y+1) ↔ x/(W:ℤ)=y:=by
    intro x y
    constructor
    · intro h
      apply le_antisymm
      · have H: x/(W:ℤ)<y+1:=(Int.ediv_lt_iff_lt_mul hWi).2 (by simpa only [mul_comm (W:ℤ)] using h.2)
        omega
      · exact (Int.le_ediv_iff_mul_le hWi).2 (by simpa only [mul_comm (W:ℤ)] using h.1)
    · intro h
      constructor
      · rw [mul_comm]
        exact (Int.le_ediv_iff_mul_le hWi).1 (by rw [h])
      · rw [mul_comm]
        exact (Int.ediv_lt_iff_lt_mul hWi).1 (by rw [h];omega)
  rw [wwGridBlock,Finset.mem_product,Finset.mem_Ico,Finset.mem_Ico,hI,hI]
  exact ⟨fun h=>Prod.ext h.1 h.2,fun h=>⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

def wwGridBlockFamily (W:ℕ)(H:Finset (ℤ×ℤ)):Finset (Finset (ℤ×ℤ)):=
  (H.image (rwParent W)).image (wwGridBlock W)

theorem wwGridBlockFamily_disjoint {W:ℕ}(hW:0 < W)(H:Finset (ℤ×ℤ)):
    (↑(wwGridBlockFamily W H):Set (Finset (ℤ×ℤ))).PairwiseDisjoint id:=by
  intro A hA B hB hAB
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hA
  obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hB
  change Disjoint (wwGridBlock W q) (wwGridBlock W r)
  rw [Finset.disjoint_left]
  intro p hp hp'
  have he: q=r:=((wwGridBlock_mem hW q p).1 hp).symm.trans ((wwGridBlock_mem hW r p).1 hp')
  exact hAB (by rw [he])

theorem wwGridBlockFamily_card {W:ℕ}(H:Finset (ℤ×ℤ)){Q:Finset (ℤ×ℤ)}(hQ:Q∈wwGridBlockFamily W H):
    Q.card=W^2:=by
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hQ
  exact wwGridBlock_card W q

theorem wwGridBlock_count_eq {W:ℕ}(hW:0 < W)(U:Finset (ℤ×ℤ))(q:ℤ×ℤ):
    U ∩ wwGridBlock W q = U.filter (fun p=>rwParent W p=q):=by
  ext p
  rw [Finset.mem_inter,Finset.mem_filter,wwGridBlock_mem hW]

theorem wwGridBlock_zero_add {L:ℕ}(P:Finset (ℤ×ℤ))(hP:P⊆wwGridBlock L 0)
    {q:ℤ×ℤ}(hq:q∈wwGridBlock L 0):
    wwShift q P⊆wwGridBlock (2*L) 0:=by
  intro z hz
  simp only [wwShift,Finset.mem_image] at hz
  obtain ⟨p,hp,rfl⟩:=hz
  have hp':=hP hp
  simp only [wwGridBlock,Finset.mem_product,Finset.mem_Ico,Prod.fst_zero,Prod.snd_zero,
    mul_zero,zero_add,mul_one] at hq hp' ⊢
  push_cast
  exact ⟨⟨by change 0 ≤ p.1+q.1;omega,by change p.1+q.1 < 2*(L:ℤ);omega⟩,
    ⟨by change 0 ≤ p.2+q.2;omega,by change p.2+q.2 < 2*(L:ℤ);omega⟩⟩

/-- A true translated cell lies in at most four original parents of the
same scale. This is a geometric covering fact, not a filling premise. -/
theorem wwGridBlock_shift_count {W:ℕ}(hW:0 < W)(P:Finset (ℤ×ℤ))(q r:ℤ×ℤ)
    {D:ℝ}(hD:0 ≤ D)(h:∀u:ℤ×ℤ,((P∩wwGridBlock W u).card:ℝ)≤D):
    ((wwShift q P∩wwGridBlock W r).card:ℝ)≤4*D:=by
  let T := P.filter (fun p=>p+q∈wwGridBlock W r)
  have hEq: wwShift q P∩wwGridBlock W r=wwShift q T:=by
    ext z
    simp only [wwShift,T,Finset.mem_inter,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hz⟩
      exact ⟨p,⟨hp,hz⟩,rfl⟩
    · rintro ⟨p,⟨hp,hz⟩,rfl⟩
      exact ⟨⟨p,hp,rfl⟩,hz⟩
  rw [hEq,wwShift_card]
  let k:= (W:ℤ) • r - q
  let u:=rwParent W k
  let F:Finset (ℤ×ℤ):= ({u.1,u.1+1}:Finset ℤ) ×ˢ ({u.2,u.2+1}:Finset ℤ)
  have hWi:0 < (W:ℤ):=by exact_mod_cast hW
  have hAnc:∀p∈T,rwParent W p∈F:=by
    intro p hp
    have hp':= (Finset.mem_filter.mp hp).2
    simp only [wwGridBlock,Finset.mem_product,Finset.mem_Ico] at hp'
    have hL:(W:ℤ)*r.1-q.1≤p.1∧p.1 < (W:ℤ)*(r.1+1)-q.1:=by
      change _≤p.1∧p.1 < _
      have h1:=hp'.1.1; have h2:=hp'.1.2
      change (W:ℤ)*r.1≤p.1+q.1 at h1
      change p.1+q.1 < (W:ℤ)*(r.1+1) at h2
      omega
    have hR:(W:ℤ)*r.2-q.2≤p.2∧p.2 < (W:ℤ)*(r.2+1)-q.2:=by
      have h1:=hp'.2.1; have h2:=hp'.2.2
      change (W:ℤ)*r.2≤p.2+q.2 at h1
      change p.2+q.2 < (W:ℤ)*(r.2+1) at h2
      omega
    have hMono:∀x y:ℤ,y≤x→x < y+(W:ℤ)→ x/(W:ℤ)=y/(W:ℤ)∨x/(W:ℤ)=y/(W:ℤ)+1:=by
      intro x y hy hx
      have h1 : y/(W:ℤ) ≤ x/(W:ℤ) := (Int.le_ediv_iff_mul_le hWi).2
        (((Int.le_ediv_iff_mul_le hWi).1 (le_rfl : y/(W:ℤ)≤y/(W:ℤ))).trans hy)
      have hY:=Int.mul_ediv_add_emod y (W:ℤ)
      have hRem:=Int.emod_lt_of_pos y hWi
      have h2:x < (y/(W:ℤ)+2)*(W:ℤ):=by rw [add_mul];nlinarith
      have h3: x/(W:ℤ) < y/(W:ℤ)+2:=(Int.ediv_lt_iff_lt_mul hWi).2 h2
      omega
    have hA:=hMono p.1 ((W:ℤ)*r.1-q.1) hL.1 (by rw [mul_add,mul_one] at hL;omega)
    have hB:=hMono p.2 ((W:ℤ)*r.2-q.2) hR.1 (by rw [mul_add,mul_one] at hR;omega)
    simp only [F,Finset.mem_product,Finset.mem_insert,Finset.mem_singleton]
    change (p.1/(W:ℤ)=u.1∨p.1/(W:ℤ)=u.1+1)∧(p.2/(W:ℤ)=u.2∨p.2/(W:ℤ)=u.2+1)
    simpa [u,k,rwParent,zsmul_eq_mul] using And.intro hA hB
  have hF:F.card=4:=by simp [F,Finset.card_product]
  rw [Finset.card_eq_sum_card_fiberwise hAnc,Nat.cast_sum]
  calc
    _≤∑v∈F,D:=Finset.sum_le_sum (fun v hv=>
      (by exact_mod_cast Finset.card_le_card (show T.filter (fun x=>rwParent W x=v) ⊆
        P∩wwGridBlock W v from fun x hx=>Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
          (wwGridBlock_mem hW v x).2 (Finset.mem_filter.mp hx).2⟩) : (_:ℝ)≤_).trans (h v))
    _=_:=by simp [hF]

end
end R532
