module
public import R532.ActualSPAmpTree
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spAmpWeight (c:ℝ):{sh:List SPAmpLayer}→SPAmpTree sh→SPAmpTree sh→SPPath sh→SPPath sh→ℝ
  | _, .leaf A,.leaf B,_,_=>1
  | _, .node L rest A,.node _ _ B,p,q=>
    spBlockWeight L.M L.R c (spAmpChildCarrier A) (spAmpChildCarrier B) (p.1.val,q.1.val)*
      spAmpWeight c (A p.1) (B q.1) p.2 q.2

def spAmpPenalty (c:ℝ):{sh:List SPAmpLayer}→SPAmpTree sh→SPAmpTree sh→SPPath sh→SPPath sh→ℕ
  | _, .leaf A,.leaf B,_,_=>0
  | _, .node L rest A,.node _ _ B,p,q=>
    (if spBlockBad L.M c (spAmpChildCarrier A) (spAmpChildCarrier B) (p.1.val,q.1.val) then L.m+2 else 0)+
      spAmpPenalty c (A p.1) (B q.1) p.2 q.2

theorem spBlockWeight_dyadic (L:SPAmpLayer)(c:ℝ)(A B:ℕ→Finset ℕ)(p:ℕ × ℕ):
    spBlockWeight L.M L.R c A B p=
      ((2:ℝ)^(L.r+2+(if spBlockBad L.M c A B p then L.m+2 else 0)))⁻¹:=by
  unfold spBlockWeight spInnerWeight
  by_cases hb:spBlockBad L.M c A B p
  · rw [if_pos hb,if_pos hb,←mul_inv]
    congr 1
    simp only [SPAmpLayer.R,SPAmpLayer.M,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    ring
  · rw [if_neg hb,if_neg hb,add_zero,mul_one]
    congr 1
    simp only [SPAmpLayer.R,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    ring

/-- The path weight is exactly a dyadic power whose exponent
records every actual collision along the path. -/
theorem spAmpWeight_exact {sh:List SPAmpLayer}(c:ℝ)(A B:SPAmpTree sh)(p q:SPPath sh):
    spAmpWeight c A B p q=((2:ℝ)^(spAmpBase sh+spAmpPenalty c A B p q))⁻¹:=by
  induction sh with
  |nil=>cases A;cases B;simp [spAmpWeight,spAmpBase,spAmpPenalty]
  |cons L rest ih=>
    cases A with
    |node _ _ A=>
      cases B with
      |node _ _ B=>
        simp only [spAmpWeight,spAmpBase,spAmpPenalty]
        rw [spBlockWeight_dyadic,ih,←mul_inv,←pow_add]
        congr 2
        omega

theorem spAmpWeight_nonneg {sh:List SPAmpLayer}(c:ℝ)(A B:SPAmpTree sh)(p q:SPPath sh):
    0≤ spAmpWeight c A B p q:=by rw [spAmpWeight_exact];positivity

theorem spProjectedCells_card_left {A B:Finset ℕ}(hB:B.Nonempty)(c:ℝ):
    A.card≤ (spProjectedCells c A B).card:=by
  obtain ⟨y,hy⟩:=hB
  let f(x:ℕ):ℤ:=(x:ℤ)+⌊c*(y:ℝ)⌋
  exact Finset.card_le_card_of_injOn f
    (fun x hx=>Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,by simp only [f,Int.floor_natCast_add]⟩)
    (fun x hx z hz he=>by change (x:ℤ)+⌊c*(y:ℝ)⌋=(z:ℤ)+⌊c*(y:ℝ)⌋ at he;omega)

end
end R532
