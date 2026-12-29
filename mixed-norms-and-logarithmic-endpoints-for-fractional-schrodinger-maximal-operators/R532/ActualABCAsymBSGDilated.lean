module
public import R532.ActualABCStrongSlope
@[expose] public section
namespace R532.OS29
open Finset Set Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem abc_asym_bsg_dilated {ζ:ℝ}(hζ:0<ζ)(hζ1:ζ ≤ 1):
    ∃ξ:ℝ,0<ξ∧ξ ≤ ζ∧∃N:ℕ,∀n≥N,∀A B:Finset ℝ,A.Nonempty→B.Nonempty→
      (A.card:ℝ) ≤ (delta n)^(-2:ℝ)→(B.card:ℝ) ≤ (delta n)^(-2:ℝ)→
      (∀a∈A,∀b∈A,a≠b→delta n  ≤  |a-b|)→
      (∀a∈B,∀b∈B,a≠b→delta n  ≤  |a-b|)→
      ∀c≥(1:ℝ),∀R:Finset (ℝ×ℝ),R⊆A×ˢB→
      (delta n)^ξ*(A.card:ℝ)*B.card  ≤  R.card→
      spN (delta n) (R.image (fun p=>p.1+c*p.2))  ≤  (delta n)^(-ξ)*A.card→
      ∃A'⊆A,∃B'⊆B,(delta n)^ζ*(A.card:ℝ) ≤ A'.card∧
        (delta n)^ζ*(B.card:ℝ) ≤ B'.card∧spN (delta n) (A'+abcDil c B') ≤ (delta n)^(-ζ)*A.card:=by
  obtain ⟨η,hη,N,hBSG⟩:=abc_asym_bsg_metric hζ hζ1
  let ξ:=min η ζ
  have hξ:0<ξ:=lt_min hη hζ
  refine ⟨ξ,hξ,min_le_right _ _,N,?_⟩
  intro n hn A B hA hB hAc hBc hAs hBs c hc R hR hDense hSmall
  let δ:=delta n
  have hd:0<δ:=delta_pos n
  have hd1:δ ≤ 1:=delta_le_one n
  have hc0:0<c:=by linarith
  let Y:=abcDil c B
  let RY:=R.image (fun p:ℝ×ℝ=>(p.1,c*p.2))
  have hYc:Y.card=B.card:=Finset.card_image_of_injective _ (fun a b h=>mul_left_cancel₀ hc0.ne' h)
  have hRYc:RY.card=R.card:=by
    apply Finset.card_image_of_injective
    intro p q he
    have h1:p.1=q.1:=by simpa using congrArg Prod.fst he
    have h2:c*p.2=c*q.2:=by simpa using congrArg Prod.snd he
    exact Prod.ext h1 (mul_left_cancel₀ hc0.ne' h2)
  have hRY:RY⊆A×ˢY:=by
    intro z hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp (hR hp)
    exact Finset.mem_product.mpr ⟨h1,Finset.mem_image_of_mem _ h2⟩
  have hAI:Set.InjOn (spFloor δ) (↑A:Set ℝ):=by simpa only[add_zero] using abc_shift_floor_inj hd A hAs 0
  have hYS:∀a∈Y,∀b∈Y,a≠b→δ ≤ |a-b|:=by
    intro a ha b hb hne
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hb
    have hxy:x≠y:=fun h=>hne (by rw[h])
    rw[←mul_sub,abs_mul,abs_of_pos hc0]
    exact (hBs x hx y hy hxy).trans (le_mul_of_one_le_left (abs_nonneg _) hc)
  have hYI:Set.InjOn (spFloor δ) (↑Y:Set ℝ):=by simpa only[add_zero] using abc_shift_floor_inj hd Y hYS 0
  have hD:δ^η*(A.card:ℝ)*Y.card ≤ RY.card:=by
    rw[hYc,hRYc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hd hd1 (min_le_left _ _)) (by positivity)) (by positivity)).trans hDense
  have hS:spN δ (RY.image (fun p=>p.1+p.2)) ≤ δ^(-η)*A.card:=by
    rw[show RY.image (fun p=>p.1+p.2)=R.image (fun p=>p.1+c*p.2) by simp[RY,Finset.image_image,Function.comp_def]]
    exact hSmall.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hd hd1 (neg_le_neg (min_le_left _ _))) (by positivity))
  obtain ⟨A',hA',Y',hY',hAl,hYl,hSum⟩:=hBSG n hn A Y hA (hB.image _) hAc (hYc ▸ hBc) hAI hYI RY hRY hD hS
  let B':=B.filter (fun b=>c*b∈Y')
  have hYeq:abcDil c B'=Y':=by
    ext z;constructor
    · intro hz;obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hz;exact (Finset.mem_filter.mp hb).2
    · intro hz;obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp (hY' hz);exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,hz⟩,rfl⟩
  have hB'c:B'.card=Y'.card:=by rw[←hYeq];symm;exact Finset.card_image_of_injective _ (fun a b h=>mul_left_cancel₀ hc0.ne' h)
  refine ⟨A',hA',B',Finset.filter_subset _ _,hAl,?_,?_⟩
  · rwa[hB'c,←hYc]
  · rwa[hYeq]
end
end R532.OS29
