module
public import R532.ActualRWRichHighLow

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Actual dyadic configuration with exact per-point degree, relative
ancestral density on points and on each incident row. These are
geometric hypotheses on the original point/line family; nothing
concerning unrestricted incidence counts is assumed. -/
structure RWNiceData (δ s t C:ℝ) where
  P:Finset (ℤ×ℤ)
  R:Finset ((ℤ×ℤ)×(ℤ×ℤ))
  M:ℕ
  P_nonempty:P.Nonempty
  M_pos:0<M
  points_unit:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1
  incidence:∀x∈R,x.1∈P∧rwIncident δ x.1 x.2
  slope:∀t∈R.image Prod.snd,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1
  degree:∀p∈P,(R.filter (fun x=>x.1=p)).card=M
  pointGrowth:∀S:ℕ,0<S→(S:ℝ)*δ≤1→∀q:ℤ×ℤ,
    ((P.filter (fun p=>rwParent S p=q)).card:ℝ)≤
      C*((S:ℝ)*δ)^t*P.card
  tubeGrowth:∀p∈P,∀S:ℕ,0<S→(S:ℝ)*δ≤1→∀q:ℤ×ℤ,
    ((R.filter (fun x=>x.1=p∧rwParent S x.2=q)).card:ℝ)≤
      C*((S:ℝ)*δ)^s*M

theorem rwNice_point_image {δ s t C:ℝ}(D:RWNiceData δ s t C):D.R.image Prod.fst=D.P:=by
  apply Finset.Subset.antisymm
  · intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    exact (D.incidence x hx).1
  · intro p hp
    have hN:0<(D.R.filter (fun x=>x.1=p)).card:=by rw [D.degree p hp];exact D.M_pos
    obtain ⟨x,hx⟩:=Finset.card_pos.mp hN
    exact Finset.mem_image.mpr ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩

theorem rwNice_R_card {δ s t C:ℝ}(D:RWNiceData δ s t C):
    D.R.card=D.P.card*D.M:=by
  rw [Finset.card_eq_sum_card_image Prod.fst D.R,rwNice_point_image D]
  exact Finset.sum_const_nat D.degree

theorem rwNice_R_nonempty {δ s t C:ℝ}(D:RWNiceData δ s t C):D.R.Nonempty:=by
  apply Finset.card_pos.mp
  rw [rwNice_R_card]
  exact Nat.mul_pos (Finset.card_pos.mpr D.P_nonempty) D.M_pos

theorem rwParent_one (p:ℤ×ℤ):rwParent 1 p=p:=by
  rcases p with ⟨a,b⟩
  simp [rwParent]

theorem rwNice_mass_lower {δ s t C:ℝ}(D:RWNiceData δ s t C)(hδ:0<δ)(hδ1:δ≤1):
    1≤C*δ^t*D.P.card ∧ 1≤C*δ^s*D.M:=by
  obtain ⟨p,hp⟩:=D.P_nonempty
  have H:=D.pointGrowth 1 (by norm_num) (by simpa) p
  simp only [Nat.cast_one,one_mul,rwParent_one] at H
  have hF:0<(D.P.filter (fun x=>x=p)).card:=Finset.card_pos.mpr
    ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  have hF':(1:ℝ)≤(D.P.filter (fun x=>x=p)).card:=by exact_mod_cast (show 1≤_ from hF)
  obtain ⟨x,hx⟩:=rwNice_R_nonempty D
  have H₂:=D.tubeGrowth x.1 (D.incidence x hx).1 1 (by norm_num) (by simpa) x.2
  simp only [Nat.cast_one,one_mul,rwParent_one] at H₂
  have hF₂:0<(D.R.filter (fun y=>y.1=x.1∧y.2=x.2)).card:=Finset.card_pos.mpr
    ⟨x,Finset.mem_filter.mpr ⟨hx,rfl,rfl⟩⟩
  have hF₂':(1:ℝ)≤(D.R.filter (fun y=>y.1=x.1∧y.2=x.2)).card:=by exact_mod_cast (show 1≤_ from hF₂)
  exact ⟨hF'.trans H,hF₂'.trans H₂⟩

theorem rwInterval_parent_grid_bounds {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S)(k lo hi:ℤ)
    (hLo:(S:ℝ)*δ*lo≤δ*k)(hHi:δ*((k:ℝ)+1)≤(S:ℝ)*δ*hi):
    lo≤k/(S:ℤ)∧k/(S:ℤ)+1≤hi:=by
  let ρ:ℝ:=(S:ℝ)*δ
  let q:ℤ:=k/(S:ℤ)
  have hρ:0<ρ:=by dsimp[ρ];positivity
  have hmem:δ*k∈Ico (ρ*q) (ρ*((q:ℝ)+1)):=
    rwInterval_parent hδ hS k ⟨le_rfl,by nlinarith⟩
  constructor
  · by_contra h
    have hQ:q+1≤lo:=by dsimp[q] at *;omega
    have hQ':(q:ℝ)+1≤lo:=by exact_mod_cast hQ
    have H:=mul_le_mul_of_nonneg_left hQ' hρ.le
    change ρ*lo≤δ*k at hLo
    linarith only [hmem.2,H,hLo]
  · by_contra h
    have hQ:hi≤q:=by dsimp[q] at *;omega
    have hQ':(hi:ℝ)≤q:=by exact_mod_cast hQ
    have H:=mul_le_mul_of_nonneg_left hQ' hρ.le
    change δ*((k:ℝ)+1)≤ρ*hi at hHi
    linarith only [hmem.1,H,hHi,hδ]

theorem rwCell_unit_parent {δ:ℝ}(hδ:0<δ){S N:ℕ}(hS:0<S)(hScale:(S:ℝ)*δ*N=1)
    {p:ℤ×ℤ}(hp:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1):
    rwCell ((S:ℝ)*δ) (rwParent S p)⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1:=by
  let ρ:ℝ:=(S:ℝ)*δ
  have hρ:0<ρ:=by dsimp[ρ];positivity
  have hX0:0≤δ*p.1:=(hp (rwCell_lower_mem hδ p)).1.1
  have hY0:0≤δ*p.2:=(hp (rwCell_lower_mem hδ p)).2.1
  have H(k:ℤ)(h:∀x∈Ico (δ*k) (δ*((k:ℝ)+1)),x<1):
      δ*((k:ℝ)+1)≤1:=by
    by_contra hh
    have hZ: max (δ*k) (1:ℝ)∈Ico (δ*k) (δ*((k:ℝ)+1)):=
      ⟨le_max_left _ _,max_lt (by nlinarith) (lt_of_not_ge hh)⟩
    exact not_lt_of_ge (le_max_right _ _) (h _ hZ)
  have hX1:=H p.1 (fun x hx=>(hp (show (x,δ*p.2)∈rwCell δ p from ⟨hx,(rwCell_lower_mem hδ p).2⟩)).1.2)
  have hY1:=H p.2 (fun y hy=>(hp (show (δ*p.1,y)∈rwCell δ p from ⟨(rwCell_lower_mem hδ p).1,hy⟩)).2.2)
  have H'(k:ℤ)(hk0:0≤δ*k)(hk1:δ*((k:ℝ)+1)≤1):
      Ico (ρ*((k/(S:ℤ):ℤ):ℝ)) (ρ*(((k/(S:ℤ):ℤ):ℝ)+1))⊆Ico (0:ℝ) 1:=by
    have hLo:ρ*(0:ℤ)≤δ*k:=by simpa
    have hHi:δ*((k:ℝ)+1)≤ρ*(N:ℤ):=by change ρ*(N:ℝ)=1 at hScale; simpa only [Int.cast_natCast,hScale] using hk1
    obtain ⟨hL,hU⟩:=rwInterval_parent_grid_bounds hδ hS k 0 N hLo hHi
    have hL':(0:ℝ)≤((k/(S:ℤ):ℤ):ℝ):=by exact_mod_cast hL
    have hU':((k/(S:ℤ):ℤ):ℝ)+1≤(N:ℝ):=by exact_mod_cast hU
    intro x hx
    exact ⟨(mul_nonneg hρ.le hL').trans hx.1,
      hx.2.trans_le (by have H:=mul_le_mul_of_nonneg_left hU' hρ.le;change ρ*(N:ℝ)=1 at hScale;linarith only [H,hScale])⟩
  intro z hz
  exact ⟨H' p.1 hX0 hX1 hz.1,H' p.2 hY0 hY1 hz.2⟩

theorem rwSlope_parent {δ:ℝ}(hδ:0<δ){S N:ℕ}(hS:0<S)(hScale:(S:ℝ)*δ*N=1)
    {t:ℤ×ℤ}(ht:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1):
    -1≤(S:ℝ)*δ*(rwParent S t).1∧(S:ℝ)*δ*(((rwParent S t).1:ℝ)+1)≤1:=by
  let ρ:ℝ:=(S:ℝ)*δ
  have hρ:0<ρ:=by dsimp[ρ];positivity
  have hLo:ρ*(-(N:ℤ))≤δ*t.1:=by push_cast;change ρ*(N:ℝ)=1 at hScale;linarith only [hScale,ht.1]
  have hHi:δ*((t.1:ℝ)+1)≤ρ*(N:ℤ):=by change ρ*(N:ℝ)=1 at hScale; simpa only [Int.cast_natCast,hScale] using ht.2
  obtain ⟨hL,hU⟩:=rwInterval_parent_grid_bounds hδ hS t.1 (-(N:ℤ)) N (by simpa only [Int.cast_neg,ρ] using hLo) hHi
  have hL':-(N:ℝ)≤((t.1/(S:ℤ):ℤ):ℝ):=by exact_mod_cast hL
  have hU':((t.1/(S:ℤ):ℤ):ℝ)+1≤(N:ℝ):=by exact_mod_cast hU
  change ρ*(N:ℝ)=1 at hScale
  exact ⟨by change -1≤ρ*((t.1/(S:ℤ):ℤ):ℝ);nlinarith only [hScale,mul_le_mul_of_nonneg_left hL' hρ.le],
    by change ρ*(((t.1/(S:ℤ):ℤ):ℝ)+1)≤1;linarith only [hScale,mul_le_mul_of_nonneg_left hU' hρ.le]⟩

end
end R532
