module
public import R532.ActualRWLocalIncidencePrune

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def rwParity (q:ℤ×ℤ):ℤ×ℤ:=(q.1%2,q.2%2)

theorem rwParity_interval {r:ℝ}(hr:0<r){a b:ℤ}(hne:a≠b)(hpar:a%2=b%2)
    {x y:ℝ}(hx:x∈Ico (r*a) (r*((a:ℝ)+1)))(hy:y∈Ico (r*b) (r*((b:ℝ)+1))):
    r≤|x-y|:=by
  have hAB:a+2≤b ∨ b+2≤a:=by omega
  rw [le_abs]
  rcases hAB with h|h
  · right
    have H:(a:ℝ)+2≤b:=by exact_mod_cast h
    nlinarith only [hx.2,hy.1,mul_le_mul_of_nonneg_left H hr.le]
  · left
    have H:(b:ℝ)+2≤a:=by exact_mod_cast h
    nlinarith only [hy.2,hx.1,mul_le_mul_of_nonneg_left H hr.le]

theorem rwParity_cell_separated {r:ℝ}(hr:0<r){p q:ℤ×ℤ}(hne:p≠q)(hpq:rwParity p=rwParity q)
    {x y:ℝ×ℝ}(hx:x∈rwCell r p)(hy:y∈rwCell r q):
    r≤dist (rwComplexPoint x) (rwComplexPoint y):=by
  rw [dist_eq_norm]
  by_cases hh:p.1=q.1
  · have h₂:p.2≠q.2:=fun h=>hne (Prod.ext hh h)
    have hM:p.2%2=q.2%2:=congrArg Prod.snd hpq
    have H:=rwParity_interval hr h₂ hM hx.2 hy.2
    exact H.trans (Complex.abs_im_le_norm (rwComplexPoint x-rwComplexPoint y))
  · have hM:p.1%2=q.1%2:=congrArg Prod.fst hpq
    have H:=rwParity_interval hr hh hM hx.1 hy.1
    exact H.trans (Complex.abs_re_le_norm (rwComplexPoint x-rwComplexPoint y))

/-- Select one of the four physical parent-square parity classes by
actual restricted incidence mass, not just by unweighted point count. -/
theorem rwActual_parity_refinement (V:ℕ)(R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))
    {Δ:ℝ}(hΔ:0<Δ):
    ∃R'⊆R,R.card≤4*R'.card∧rwCoarseSeparated (R'.image Prod.fst) Δ V:=by
  let f:((ℤ×ℤ)×(ℤ×ℤ))→ℤ×ℤ:=fun x=>rwParity (rwParent V x.1)
  let J:Finset (ℤ×ℤ):=(Finset.Icc (0:ℤ) 1)×ˢ(Finset.Icc (0:ℤ) 1)
  have hJ:J.card=4:=by decide
  have hJne:J.Nonempty:=Finset.card_pos.mp (hJ ▸ by norm_num)
  have hf:∀x∈R,f x∈J:=by
    intro x hx
    apply Finset.mem_product.mpr
    constructor <;> apply Finset.mem_Icc.mpr
    · exact ⟨Int.emod_nonneg _ (by norm_num),by have H:=Int.emod_lt_of_pos (rwParent V x.1).1 (by norm_num : (0:ℤ)<2); change _≤1; exact Int.le_of_lt_add_one H⟩
    · exact ⟨Int.emod_nonneg _ (by norm_num),by have H:=Int.emod_lt_of_pos (rwParent V x.1).2 (by norm_num : (0:ℤ)<2); change _≤1; exact Int.le_of_lt_add_one H⟩
  let w(q:ℤ×ℤ):ℕ:=(R.filter (fun x=>f x=q)).card
  have hSum:R.card=∑q∈J,w q:=Finset.card_eq_sum_card_fiberwise hf
  obtain ⟨q,hq,hMass⟩:=ww_weighted_pigeonhole J hJne w
  let R':=R.filter (fun x=>f x=q)
  refine ⟨R',Finset.filter_subset _ _,?_,?_⟩
  · rw [hSum]
    exact hMass.trans_eq (by rw [hJ])
  · intro p hp p' hp' hn x hx y hy
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hp'
    obtain ⟨u,hu,hu'⟩:=Finset.mem_image.mp ha
    obtain ⟨v,hv,hv'⟩:=Finset.mem_image.mp hb
    have h₁:rwParity (rwParent V a)=q:=by rw [←hu'];exact (Finset.mem_filter.mp hu).2
    have h₂:rwParity (rwParent V b)=q:=by rw [←hv'];exact (Finset.mem_filter.mp hv).2
    exact rwParity_cell_separated hΔ hn (h₁.trans h₂.symm) hx hy

end
end R532
