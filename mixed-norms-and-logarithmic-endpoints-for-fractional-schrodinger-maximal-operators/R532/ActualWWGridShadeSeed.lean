module
public import R532.ActualWWBroadGridCover
public import R532.ActualWWUniformFamilyGeometry

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

/-- Extract a genuine disjoint horizontal-grid shade at fixed line.
One representative per slope, then the largest of three top-level
signed intervals. This keeps a fixed fraction of all original
labels and gives actual indexed support in one dyadic unit cell. -/
theorem ww_actual_grid_shade_seed (N:ℕ){C:ℝ}(hC:0 ≤ C)(p:GridPoint)(V:Finset TubeLabel)(hV:V.Nonempty)
    (hI:∀T∈V,incidence (delta N) C p T ∧ |gridX (delta N) T| ≤ 1):
    ∃q:ℤ,∃S:Finset ℕ,∃F:ℕ→TubeLabel,
      S.Nonempty ∧ (∀i∈S,i<(gridBase N).toNat) ∧
      (∀i∈S,F i∈V ∧ (F i).1=q*gridBase N+(i:ℤ))∧
      (V.card:ℝ) ≤ 3*(2*C+1)*S.card:=by
  classical
  let Z:=V.image Prod.fst
  let g:=fun a:ℤ=>a/gridBase N
  have hB:0 < gridBase N:=gridBase_pos _
  have hZ:Z.Nonempty:=hV.image _
  have hCoarse:∀a∈Z,g a∈Finset.Icc (-1:ℤ) 1:=by
    intro a ha
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp ha
    have H:=hI T hT
    have hA:-(gridBase N:ℤ) ≤ T.1 ∧ T.1 ≤ gridBase N:=by
      have hD:=delta_pos N
      have hDB:=delta_mul_base N
      have hA:=abs_le.mp H.2
      unfold gridX at hA
      have hL:-(gridBase N:ℝ) ≤ (T.1:ℝ):=by
        apply (mul_le_mul_iff_right₀ hD).mp
        rw[mul_neg,hDB]
        linarith only[hDB,hA.1]
      have hU:(T.1:ℝ) ≤ gridBase N:=by
        apply (mul_le_mul_iff_right₀ hD).mp
        rw[hDB]
        linarith only[hDB,hA.2]
      exact ⟨by exact_mod_cast hL,by exact_mod_cast hU⟩
    apply Finset.mem_Icc.mpr
    constructor
    · exact (Int.le_ediv_iff_mul_le hB).2 (by simpa using hA.1)
    · have H':g T.1 < 2:=(Int.ediv_lt_iff_lt_mul hB).2 (by omega)
      omega
  let I:Finset ℤ:=Finset.Icc (-1:ℤ) 1
  let w:=fun q:ℤ=>(Z.filter (fun a=>g a=q)).card
  have hIpos:I.Nonempty:=⟨0,by simp [I]⟩
  have hSum:∑q∈I,w q=Z.card:=by
    simpa only [I,w,Finset.sum_const_nat,mul_one] using
      (Finset.sum_fiberwise_of_maps_to (fun a ha=>hCoarse a ha) (fun _=>1:ℤ→ℕ))
  obtain ⟨q,hq,hMass⟩:=ww_weighted_pigeonhole I hIpos w
  rw[hSum,show I.card=3 by decide] at hMass
  let Z₀:=Z.filter (fun a=>g a=q)
  let j:=fun a:ℤ=>(a-q*gridBase N).toNat
  have hOff:∀a∈Z₀,0 ≤ a-q*gridBase N ∧ a-q*gridBase N<gridBase N:=by
    intro a ha
    have hq':g a=q:=(Finset.mem_filter.mp ha).2
    have hEq:a-q*gridBase N=a%gridBase N:=by
      dsimp[g] at hq'
      rw[←hq']
      have H:=Int.emod_add_mul_ediv a (gridBase N)
      nlinarith only [H]
    rw[hEq]
    exact ⟨Int.emod_nonneg _ hB.ne',Int.emod_lt_of_pos _ hB⟩
  let S:=Z₀.image j
  have hJInj:Set.InjOn j (↑Z₀:Set ℤ):=by
    intro a ha b hb he
    have hA:=Int.toNat_of_nonneg (hOff a ha).1
    have hB':=Int.toNat_of_nonneg (hOff b hb).1
    dsimp[j] at he
    omega
  have hCard:S.card=Z₀.card:=Finset.card_image_of_injOn hJInj
  have hS:S.Nonempty:=Finset.card_pos.mp (by
    have H:0 < Z.card:=Finset.card_pos.mpr hZ
    rw[hCard];change Z.card ≤ 3*Z₀.card at hMass;omega)
  have hex:∀i∈S,∃T∈V,T.1=q*gridBase N+(i:ℤ):=by
    intro i hi
    obtain ⟨a,ha,he⟩:=Finset.mem_image.mp hi
    have haZ: a∈Z:=(Finset.mem_filter.mp ha).1
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp haZ
    have h:=Int.toNat_of_nonneg (hOff T.1 ha).1
    dsimp[j] at he
    exact ⟨T,hT,by omega⟩
  let F:=fun i:ℕ=>if hi:i∈S then (hex i hi).choose else 0
  refine ⟨q,S,F,hS,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hi
    have H:=hOff a ha
    dsimp[j]
    omega
  · intro i hi
    dsimp[F];rw[dif_pos hi]
    exact (hex i hi).choose_spec
  · have hZCard:(Z.card:ℝ) ≤ 3*S.card:=by rw[hCard];exact_mod_cast hMass
    exact (tube_card_from_slopes (delta_pos N) hC p V (fun T hT=>(hI T hT).1)).trans
      ((mul_le_mul_of_nonneg_left hZCard (by positivity)).trans_eq (by ring))

end
end R532.OS29
