module
public import R532.ActualWWGridShadeSeed
public import R532.ActualWWPhysicalGamma

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

theorem ww_gridBase_toNat (n:ℕ):(gridBase n).toNat=2^n:=by rw [gridBase,Int.toNat_pow_of_nonneg (by decide : 0 ≤ (2:ℤ))];rfl

theorem ww_actual_grid_seed_full_card {m N:ℕ}{S:Finset ℕ}{g:wwBranchProfile (2^m) N}
    (hS:S.Nonempty)(hBox:∀i∈S,i<2^(m*N))(hReg:wwHasProfile (2^m) N S g):
    S.card=wwLeafProduct g N:=by
  have hZero:∀i∈S,i/(2^m)^N=0:=by
    intro i hi
    rw[←pow_mul]
    exact Nat.div_eq_of_lt (hBox i hi)
  have hNode:0∈wwNodeSet (2^m) S N:=by
    obtain ⟨i,hi⟩:=hS
    exact Finset.mem_image.mpr ⟨i,hi,hZero i hi⟩
  have hF:S.filter (fun i=>i/(2^m)^N=0)=S:=Finset.filter_true_of_mem hZero
  have H:=wwProfileLeafCard hReg N le_rfl 0 hNode
  rwa[hF] at H

/-- Common genuine physical one-dimensional branching profile for
all retained line shades in a grid. Exact labels and slope indices,
all nonempty, and actual retained mass. No independent local chooser. -/
structure WWUniformGridShade {m N M:ℕ}{s A C:ℝ}(D:NiceConfig (m*N) s A C M) where
  P : Finset GridPoint
  q : GridPoint→ℤ
  S : GridPoint→Finset ℕ
  F : GridPoint→ℕ→TubeLabel
  g : wwBranchProfile (2^m) N
  P_pos : P.Nonempty
  P_sub : P⊆D.P
  S_pos : ∀p∈P,(S p).Nonempty
  S_box : ∀p∈P,∀i∈S p,i<2^(m*N)
  S_profile : ∀p∈P,wwHasProfile (2^m) N (S p) g
  F_mem : ∀p∈P,∀i∈S p,F p i∈D.rows p
  F_slope : ∀p∈P,∀i∈S p,(F p i).1=q p*gridBase (m*N)+(i:ℤ)

def WWUniformGridShade.rows {m N M:ℕ}{s A C:ℝ}{D:NiceConfig (m*N) s A C M}(H:WWUniformGridShade D)
    (p:GridPoint):Finset TubeLabel:=(H.S p).image (H.F p)

theorem WWUniformGridShade.row_card {m N M:ℕ}{s A C:ℝ}{D:NiceConfig (m*N) s A C M}(H:WWUniformGridShade D)
    {p:GridPoint}(hp:p∈H.P):
    (H.rows p).card=wwLeafProduct H.g N:=by
  unfold WWUniformGridShade.rows
  rw[Finset.card_image_of_injOn]
  · exact ww_actual_grid_seed_full_card (H.S_pos p hp) (H.S_box p hp) (H.S_profile p hp)
  · intro i hi j hj he
    have h1:=H.F_slope p hp i hi
    have h2:=H.F_slope p hp j hj
    have h3:=congrArg Prod.fst he
    omega

theorem ww_actual_grid_shade_uniform {ξ:ℝ}(hξ:0 < ξ):
    ∃m₀:ℕ,∀m≥m₀,∀N M:ℕ,0 < M → ∀s A C:ℝ,0 ≤ C →
      ∀D:NiceConfig (m*N) s A C M,∃H:WWUniformGridShade D,
      (D.P.card:ℝ)*M ≤ 3*(2*C+1)*(delta (m*N))^(-ξ)*
        (H.P.card:ℝ)*wwLeafProduct H.g N:=by
  obtain ⟨B,hB,HB⟩:=ww_uniform_family_subpower (I:=GridPoint) hξ
  obtain ⟨m₀,hm₀⟩:=exists_nat_gt (B:ℝ)
  refine ⟨max m₀ 1,?_⟩
  intro m hm N M hM s A C hC D
  have hBm:B ≤ 2^m:=by
    have h1:B ≤ m₀:=by exact_mod_cast hm₀.le
    have h2:m₀ ≤ m:=(le_max_left _ _).trans hm
    exact (h1.trans h2).trans (by simpa using (Nat.lt_two_pow_self (n:=m)).le)
  have hRows:∀p∈D.P,(D.rows p).Nonempty:=fun p hp=>Finset.card_pos.mp (by rw[D.row_card p hp];exact hM)
  choose q S F hS0 hBound hF hMass using
    (fun p:D.P=>ww_actual_grid_shade_seed (m*N) hC p.val (D.rows p.val) (hRows p.val p.property)
      (D.row_inc p.val p.property))
  let Q:=fun p:GridPoint=>if hp:p∈D.P then q ⟨p,hp⟩ else 0
  let U:=fun p:GridPoint=>if hp:p∈D.P then S ⟨p,hp⟩ else ∅
  let G:=fun p:GridPoint=>if hp:p∈D.P then F ⟨p,hp⟩ else fun _=>0
  have hG:∀p∈D.P,∀i∈U p,G p i∈D.rows p ∧ (G p i).1=Q p*gridBase (m*N)+(i:ℤ):=by
    intro p hp i hi
    dsimp[Q,U,G] at *
    rw[dif_pos hp] at hi
    rw[dif_pos hp,dif_pos hp]
    exact hF ⟨p,hp⟩ i hi
  have hU:∀p∈D.P,∀i∈U p,i<2^(m*N):=by
    intro p hp i hi
    dsimp[U] at hi;rw[dif_pos hp] at hi
    simpa only [ww_gridBase_toNat] using hBound ⟨p,hp⟩ i hi
  have hMass':∀p∈D.P,(M:ℝ) ≤ 3*(2*C+1)*(U p).card:=by
    intro p hp
    dsimp[U];rw[dif_pos hp]
    have h := hMass ⟨p,hp⟩
    simpa only [Subtype.coe_mk,D.row_card p hp] using h
  obtain ⟨J,hJ,T,g,hReg,hRet⟩:=HB (2^m) hBm N D.P U
  let J':=J.filter (fun p=>(T p).Nonempty)
  have hJ'S:J'⊆D.P:=(Finset.filter_subset _ _).trans hJ
  have hEq:∑p∈J',((T p).card:ℝ)=∑p∈J,((T p).card:ℝ):=by
    rw[Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    split
    · rfl
    · rename_i h
      rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero]
  have hR:(D.P.card:ℝ)*M ≤ 3*(2*C+1)*((2^m:ℝ)^(ξ*N))*(∑p∈J',((T p).card:ℝ)):=by
    calc
      _=∑p∈D.P,(M:ℝ):=by simp[nsmul_eq_mul]
      _ ≤ ∑p∈D.P,3*(2*C+1)*((U p).card:ℝ):=Finset.sum_le_sum hMass'
      _=3*(2*C+1)*(∑p∈D.P,((U p).card:ℝ)):=by rw[Finset.mul_sum]
      _ ≤ _:=by
        rw[hEq]
        push_cast at hRet
        have H:=mul_le_mul_of_nonneg_left hRet (show 0 ≤ 3*(2*C+1) by positivity)
        simpa only [mul_assoc] using H
  have hJ'pos:J'.Nonempty:=by
    by_contra! hh
    rw[hh,Finset.sum_empty,mul_zero] at hR
    have hP:0 < (D.P.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr D.P_pos
    have hMR:0 < (M:ℝ):=by exact_mod_cast hM
    exact (not_lt_of_ge hR) (mul_pos hP hMR)
  let H:WWUniformGridShade D:=
    {P:=J',q:=Q,S:=T,F:=G,g:=g,P_pos:=hJ'pos,P_sub:=hJ'S
     S_pos:=fun p hp=>(Finset.mem_filter.mp hp).2
     S_box:=fun p hp i hi=>hU p (hJ'S hp) i ((hReg p (Finset.mem_filter.mp hp).1).1 hi)
     S_profile:=fun p hp=>(hReg p (Finset.mem_filter.mp hp).1).2
     F_mem:=fun p hp i hi=>(hG p (hJ'S hp) i ((hReg p (Finset.mem_filter.mp hp).1).1 hi)).1
     F_slope:=fun p hp i hi=>(hG p (hJ'S hp) i ((hReg p (Finset.mem_filter.mp hp).1).1 hi)).2}
  have hSum:∑p∈J',((T p).card:ℝ)=(J'.card:ℝ)*wwLeafProduct g N:=by
    rw[Finset.sum_congr rfl (fun p hp=>show ((T p).card:ℝ)=(wwLeafProduct g N:ℝ) by
      exact_mod_cast ww_actual_grid_seed_full_card (H.S_pos p hp) (H.S_box p hp) (H.S_profile p hp))]
    simp[nsmul_eq_mul]
  rw[hSum] at hR
  have hExponent:(2^m:ℝ)^(ξ*N)=(delta (m*N))^(-ξ):=by
    rw[delta_rpow,←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw[hExponent] at hR
  exact ⟨H,by simpa only[mul_assoc] using hR⟩

end
end R532.OS29
