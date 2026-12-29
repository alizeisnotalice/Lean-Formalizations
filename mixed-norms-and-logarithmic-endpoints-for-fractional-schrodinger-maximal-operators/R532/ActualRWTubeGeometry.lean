module
public import R532.ActualRWPositiveProfiles
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def rwCell (δ:ℝ)(p:ℤ×ℤ):Set (ℝ×ℝ):=
  Ico (δ*p.1) (δ*(p.1+1)) ×ˢ Ico (δ*p.2) (δ*(p.2+1))

def rwCellInterior (δ:ℝ)(p:ℤ×ℤ):Set (ℝ×ℝ):=
  Ioo (δ*p.1) (δ*(p.1+1)) ×ˢ Ioo (δ*p.2) (δ*(p.2+1))

def rwParent (S:ℕ)(p:ℤ×ℤ):ℤ×ℤ:=(p.1/(S:ℤ),p.2/(S:ℤ))

def rwComplexPoint (p:ℝ×ℝ):ℂ:=⟨p.1,p.2⟩

/-- The actual unbounded tube is the union of all physical lines whose
slope/intercept parameters lie in the specified half-open dyadic cell. -/
def rwPhysicalTube (δ:ℝ)(t:ℤ×ℤ):Set ℂ:=
  {z|∃p∈rwCell δ t,z.im=p.1*z.re+p.2}

def rwSixIncidence (δ ρ:ℝ)(p t:ℤ×ℤ):Prop:=
  rwComplexPoint '' (rwCell δ p) ⊆ Metric.thickening (6*ρ) (rwPhysicalTube ρ t)

theorem rwCellInterior_subset (δ:ℝ)(p:ℤ×ℤ):rwCellInterior δ p⊆rwCell δ p:=
  fun _ h=>⟨⟨h.1.1.le,h.1.2⟩,⟨h.2.1.le,h.2.2⟩⟩

theorem rwInterval_parent {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S)(k:ℤ):
    Ico (δ*(k:ℝ)) (δ*((k:ℝ)+1))⊆
      Ico ((S:ℝ)*δ*((k/(S:ℤ):ℤ):ℝ)) ((S:ℝ)*δ*(((k/(S:ℤ):ℤ):ℝ)+1)):=by
  have hSi:0<(S:ℤ):=by exact_mod_cast hS
  have hm:=Int.emod_nonneg k hSi.ne'
  have hm':=Int.emod_lt_of_pos k hSi
  have hEq:=Int.mul_ediv_add_emod k (S:ℤ)
  have hLo:(S:ℤ)*(k/(S:ℤ))≤k:=by omega
  have hHi:k+1≤(S:ℤ)*(k/(S:ℤ)+1):=by
    rw [mul_add,mul_one]
    omega
  have hL:(S:ℝ)*((k/(S:ℤ):ℤ):ℝ)≤(k:ℝ):=by exact_mod_cast hLo
  have hH:(k:ℝ)+1≤(S:ℝ)*(((k/(S:ℤ):ℤ):ℝ)+1):=by exact_mod_cast hHi
  intro x hx
  exact ⟨(by nlinarith only [mul_le_mul_of_nonneg_left hL hδ.le,hx.1]),
    lt_of_lt_of_le hx.2 (by nlinarith only [mul_le_mul_of_nonneg_left hH hδ.le])⟩

theorem rwCell_parent {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S)(p:ℤ×ℤ):
    rwCell δ p⊆rwCell ((S:ℝ)*δ) (rwParent S p):=by
  intro z hz
  exact ⟨rwInterval_parent hδ hS p.1 hz.1,rwInterval_parent hδ hS p.2 hz.2⟩

theorem rwCell_lower_mem {δ:ℝ}(hδ:0<δ)(p:ℤ×ℤ):
    (δ*p.1,δ*p.2)∈rwCell δ p:=by
  unfold rwCell
  exact ⟨⟨le_rfl,by nlinarith⟩,⟨le_rfl,by nlinarith⟩⟩

theorem rwTube_parent {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S)(t:ℤ×ℤ):
    rwPhysicalTube δ t⊆rwPhysicalTube ((S:ℝ)*δ) (rwParent S t):=by
  rintro z ⟨p,hp,hEq⟩
  exact ⟨p,rwCell_parent hδ hS t hp,hEq⟩

theorem rwAbs_sub_of_Ico {r u x y:ℝ}(hX:x∈Ico u (u+r))(hY:y∈Ico u (u+r)):
    |x-y| <r:=abs_lt.mpr ⟨by linarith [hX.1,hY.2],by linarith [hX.2,hY.1]⟩

theorem rwCell_coordinate_close {δ:ℝ}{p:ℤ×ℤ}{x y:ℝ×ℝ}
    (hx:x∈rwCell δ p)(hy:y∈rwCell δ p):|x.1-y.1| <δ∧|x.2-y.2| <δ:=by
  have H₁:x.1∈Ico (δ*p.1) (δ*p.1+δ):=by
    convert hx.1 using 1 <;> ring
  have H₂:y.1∈Ico (δ*p.1) (δ*p.1+δ):=by
    convert hy.1 using 1 <;> ring
  have H₃:x.2∈Ico (δ*p.2) (δ*p.2+δ):=by
    convert hx.2 using 1 <;> ring
  have H₄:y.2∈Ico (δ*p.2) (δ*p.2+δ):=by
    convert hy.2 using 1 <;> ring
  exact ⟨rwAbs_sub_of_Ico H₁ H₂,rwAbs_sub_of_Ico H₃ H₄⟩

theorem rwTube_fine_plateau {δ:ℝ}(hδ:0<δ){p t:ℤ×ℤ}
    (ht:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    (hP:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hI:rwSixIncidence δ δ p t){q:ℝ×ℝ}(hq:q∈rwCell δ p):
    rwFineBump ((q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))/δ)=1:=by
  obtain ⟨z,hz,hDist⟩:=Metric.mem_thickening_iff.mp
    (hI (Set.mem_image_of_mem rwComplexPoint hq))
  obtain ⟨a,ha,hLine⟩:=hz
  have habs:|a.1| ≤1:=abs_le.mpr ⟨ht.1.trans ha.1.1,ha.1.2.le.trans ht.2⟩
  have hX:|q.1-z.re| <6*δ:=by
    rw [dist_eq_norm] at hDist
    exact (Complex.abs_re_le_norm (rwComplexPoint q-z)).trans_lt hDist
  have hY:|q.2-z.im| <6*δ:=by
    rw [dist_eq_norm] at hDist
    exact (Complex.abs_im_le_norm (rwComplexPoint q-z)).trans_lt hDist
  have hq1:|q.1| ≤1:=abs_le.mpr ⟨by linarith [(hP hq).1.1],(hP hq).1.2.le⟩
  obtain ⟨ha₁,ha₂⟩:=rwCell_coordinate_close ha (rwCell_lower_mem hδ t)
  have hA:|a.1*(z.re-q.1)| ≤6*δ:=by
    rw [abs_mul,abs_sub_comm z.re q.1]
    nlinarith only [mul_le_mul_of_nonneg_right habs (abs_nonneg (q.1-z.re)),hX.le]
  have hB:|(a.1-δ*t.1)*q.1| ≤δ:=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hq1 (abs_nonneg _)).trans (by simpa using ha₁.le)
  have he:q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ))=
      (q.2-z.im)+a.1*(z.re-q.1)+(a.1-δ*t.1)*q.1+(a.2-δ*t.2):=by
    rw [hLine]
    ring
  apply rwFineProfile_plateau
  rw [abs_div,abs_of_pos hδ]
  apply (div_le_iff₀ hδ).2
  rw [he]
  have H₁:=abs_add_le (q.2-z.im) (a.1*(z.re-q.1))
  have H₂:=abs_add_le ((q.2-z.im)+a.1*(z.re-q.1)) ((a.1-δ*t.1)*q.1)
  have H₃:=abs_add_le ((q.2-z.im)+a.1*(z.re-q.1)+(a.1-δ*t.1)*q.1) (a.2-δ*t.2)
  linarith only [H₁,H₂,H₃,hY,hA,hB,ha₂,hδ]

theorem rwTube_vertical_residual {a b:ℝ}{q:ℝ×ℝ}:
    dist (rwComplexPoint q) (rwComplexPoint (q.1,a*q.1+b))=
      |q.2-(a*q.1+b)|:=by
  rw [Complex.dist_of_re_eq (show (rwComplexPoint q).re=(rwComplexPoint (q.1,a*q.1+b)).re by rfl),Real.dist_eq]
  rfl

theorem rwTube_low_incidence {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S){p t:ℤ×ℤ}
    (ht:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    {q:ℝ×ℝ}(hq:q∈rwCell δ p)
    (hLow:rwLowBump ((q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))/((S:ℝ)*δ))≠0):
    rwSixIncidence ((S:ℝ)*δ) ((S:ℝ)*δ) (rwParent S p) (rwParent S t):=by
  let ρ:ℝ:=(S:ℝ)*δ
  have hρ:0<ρ:=by dsimp[ρ];positivity
  let a:ℝ:=δ*t.1
  let b:ℝ:=δ*t.2
  have ha:|a| ≤1:=abs_le.mpr ⟨ht.1,by dsimp[a];nlinarith only [ht.2,hδ]⟩
  have hL:|q.2-(a*q.1+b)| <ρ:=by
    have H: |(q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))/ρ| <1:=
      lt_of_not_ge (fun h=>hLow (rwLowBump_support h))
    rw [abs_div,abs_of_pos hρ,div_lt_one hρ] at H
    convert H using 1
    dsimp[a,b]
    ring
  rintro z ⟨q',hq',rfl⟩
  have hqC:q∈rwCell ρ (rwParent S p):=rwCell_parent hδ hS p hq
  obtain ⟨hX,hY⟩:=rwCell_coordinate_close hq' hqC
  have H:|a*(q'.1-q.1)| ≤ρ:=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (by simpa using hX.le)
  apply Metric.mem_thickening_iff.mpr
  refine ⟨rwComplexPoint (q'.1,a*q'.1+b),rwTube_parent hδ hS t ?_,?_⟩
  · exact ⟨(a,b),rwCell_lower_mem hδ t,rfl⟩
  · rw [rwTube_vertical_residual]
    have he:q'.2-(a*q'.1+b)=(q'.2-q.2)+(q.2-(a*q.1+b))-a*(q'.1-q.1):=by ring
    rw [he]
    have H₁:=abs_add_le (q'.2-q.2) (q.2-(a*q.1+b))
    have H₂:=abs_add_le (q'.2-q.2+(q.2-(a*q.1+b))) (-a*(q'.1-q.1))
    rw [neg_mul,abs_neg,←sub_eq_add_neg] at H₂
    change |q'.2-q.2| <ρ at hY
    change |q'.2-q.2+(q.2-(a*q.1+b))-a*(q'.1-q.1)| <6*ρ
    linarith only [H₁,H₂,hX,hY,hL,H,hρ]

end
end R532
