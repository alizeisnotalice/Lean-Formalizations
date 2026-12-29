module
public import R532.OS29.ProductChart

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

def rowExpansion (n J:ℕ)(U:Finset TubeLabel):Finset TubeLabel:=
    U.biUnion fun T => (Finset.Icc (-(J:ℤ)) (J:ℤ)).image
      (fun j=>((rawRowTube n T).1,(rawRowTube n T).2+j))

theorem rowExpansion_card (n J:ℕ)(U:Finset TubeLabel):
    (rowExpansion n J U).card≤(2*J+1)*U.card:=by
  let I:=Finset.Icc (-(J:ℤ)) (J:ℤ)
  have hI:I.card=2*J+1:=by dsimp [I]; rw [Int.card_Icc]; omega
  have hEach:∀T:TubeLabel,(I.image (fun j=>((rawRowTube n T).1,(rawRowTube n T).2+j))).card≤2*J+1:=fun T=>Finset.card_image_le.trans hI.le
  unfold rowExpansion
  calc
    _ ≤ ∑T∈U,((Finset.Icc (-(J:ℤ)) (J:ℤ)).image
        (fun j=>((rawRowTube n T).1,(rawRowTube n T).2+j))).card:=Finset.card_biUnion_le
    _ ≤ ∑_T∈U,(2*J+1):=by
      apply Finset.sum_le_sum
      intro T hT
      exact hEach T
    _ = _:=by simp [Nat.mul_comm]

theorem rowTube_mem_expansion (n J:ℕ){U:Finset TubeLabel}{T₀ T:TubeLabel}{p:GridPoint}
    (hT:T∈U)(hj:|(rowInterceptShift n T₀ p T:ℝ)|≤J):
    rowTube n T₀ p T∈rowExpansion n J U:=by
  have hj': |rowInterceptShift n T₀ p T|≤(J:ℤ):=by exact_mod_cast hj
  exact Finset.mem_biUnion.mpr ⟨T,hT,Finset.mem_image.mpr ⟨rowInterceptShift n T₀ p T,Finset.mem_Icc.mpr (abs_le.mp hj'),rfl⟩⟩

/-- The image of the literal rich fine row under the true shear, scale,
and bounded intercept corrections. Distinct fine slopes keep every tube. -/
theorem actual_row_family (n J:ℕ){s A C m M:ℝ}
    (hs:0≤s)(hA:1≤A)(hC:0≤C)(hSmall:C*delta n≤1/2)
    (hm:0<m)(hM:0<M)(hJ:C+3≤J)(hJbox:(J:ℤ)≤gridBase n)
    (p:GridPoint)(hp:inBox (2*n) p)(T₀:TubeLabel)(U row:Finset TubeLabel)
    (hsub:row⊆U)(hNC:slopeNC (delta (2*n)) s A row)
    (hInj:Set.InjOn (gridX (delta (2*n))) row)
    (hMrow:(row.card:ℝ)≤M)
    (hshape:∀T∈row,incidence (delta (2*n)) C p T)
    (hRich:m≤((row.filter fun T=>coarseLabel n T=T₀).card:ℝ)):
    ∃R⊆rowExpansion n J (U.filter fun T=>coarseLabel n T=T₀),
      m≤(R.card:ℝ) ∧ (R.card:ℝ)≤A*(delta n)^s*M ∧
      slopeNC (delta n) s (A*(delta n)^s*M/m) R ∧
      ∀T∈R,|T.1|≤gridBase n∧|T.2|≤6*gridBase n∧incidence (delta n) 2 (rowPoint n T₀ p) T:=by
  let D:=delta n
  let S:=row.filter (fun T=>coarseLabel n T=T₀)
  let f:=rowTube n T₀ p
  let R:=S.image f
  have hf:Set.InjOn f S:=by
    intro T hT T' hT' he
    have hslope:=congrArg (gridX D) he
    rw [rowTube_slope n (Finset.mem_filter.mp hT).2, rowTube_slope n (Finset.mem_filter.mp hT').2] at hslope
    apply hInj (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hT').1
    have hD:=delta_pos n
    field_simp [ne_of_gt hD] at hslope
    linarith
  have hCard:R.card=S.card:=Finset.card_image_of_injOn hf
  have hRp:m≤(R.card:ℝ):=by simpa [hCard] using hRich
  have hRup:(R.card:ℝ)≤A*D^s*M:=by
    rw [hCard]
    exact (fine_row_coarse_fiber_bound n hs (by linarith) row hNC T₀).trans
      (mul_le_mul_of_nonneg_left hMrow (by positivity [delta_pos n]))
  have hRinc:∀T∈S,|(rowInterceptShift n T₀ p T:ℝ)|≤J:=by
    intro T hT
    exact (rowInterceptShift_bound n (rawRow_bounds n hC hSmall (Finset.mem_filter.mp hT).2 hp
      (hshape T (Finset.mem_filter.mp hT).1)).2.2).trans hJ
  refine ⟨R,?_,hRp,hRup,?_,?_⟩
  · intro T hT
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hT
    exact rowTube_mem_expansion n J
      (Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2⟩) (hRinc t ht)
  · intro u r hr
    let V:=S.filter (fun T=>|gridX D (f T)-u|≤r)
    have he:R.filter (fun T=>|gridX D T-u|≤r)=V.image f:=by
      ext T; simp only [R,V,Finset.mem_filter,Finset.mem_image]
      constructor <;> rintro h
      · obtain ⟨⟨t,ht,rfl⟩,hu⟩:=h; exact ⟨t,⟨ht,hu⟩,rfl⟩
      · obtain ⟨t,⟨ht,hu⟩,rfl⟩:=h; exact ⟨⟨t,ht,rfl⟩,hu⟩
    rw [he,Finset.card_image_of_injOn (hf.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    let c:=gridX D T₀+D*u
    have hsub':V⊆row.filter (fun T=>|gridX (delta (2*n)) T-c|≤D*r):=by
      intro T hT
      have ht:=Finset.mem_filter.mp hT
      have hct:=Finset.mem_filter.mp ht.1
      refine Finset.mem_filter.mpr ⟨hct.1,?_⟩
      have h:=ht.2
      dsimp [f] at h
      rw [rowTube_slope n hct.2] at h
      have hD:=delta_pos n
      have he':gridX (delta (2*n)) T-c=D*((gridX (delta (2*n)) T-gridX D T₀)/D-u):=by dsimp [c,D]; field_simp [ne_of_gt hD] <;> ring
      rw [he',abs_mul,abs_of_pos hD]
      exact mul_le_mul_of_nonneg_left h hD.le
    have hd:delta (2*n)≤D*r:=by rw [delta_double]; dsimp [D]; nlinarith [delta_pos n]
    have hcount:(V.card:ℝ)≤A*(D*r)^s*row.card:=
      (by exact_mod_cast Finset.card_le_card hsub' : (V.card:ℝ)≤_).trans (hNC _ _ hd)
    have hrp:0<r:=(delta_pos n).trans_le hr
    calc
      _ ≤ A*(D*r)^s*M:=hcount.trans (mul_le_mul_of_nonneg_left hMrow (by positivity [delta_pos n]))
      _ = (A*D^s*M/m)*r^s*m:=by rw [Real.mul_rpow (delta_pos n).le hrp.le]; field_simp; ring
      _ ≤ _:=mul_le_mul_of_nonneg_left hRp (by positivity [delta_pos n])
  · intro T hT
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hT
    have hB:=rowTube_label_bounds n J (hRinc t ht) hJbox
    exact ⟨hB.1,hB.2,rowTube_residual n T₀ p t⟩

theorem lineNC_translate {d s A:ℝ}(S:Finset ℝ)(hS:lineNC d s A S)(c:ℝ):
    lineNC d s A (S.image (fun x=>x+c)):=by
  intro u r hr
  have hf:Set.InjOn (fun x:ℝ=>x+c) S:=fun x hx y hy h=>add_right_cancel h
  have he:(S.image (fun x=>x+c)).filter (fun x=>|x-u|≤r)=
      (S.filter (fun x=>|x-(u-c)|≤r)).image (fun x=>x+c):=by
    ext y; simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,h⟩; refine ⟨x,⟨hx,?_⟩,rfl⟩
      convert h using 1 <;> ring
    · rintro ⟨x,⟨hx,h⟩,rfl⟩; refine ⟨⟨x,hx,rfl⟩,?_⟩
      convert h using 1 <;> ring
  rw [he,Finset.card_image_of_injOn hf,Finset.card_image_of_injOn (hf.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  exact hS (u-c) r hr

end
end R532.OS29
