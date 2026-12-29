module
public import R532.OS23.ProjectionPatchGeometry
public import R532.OS23.ProjectionBaseAll
public import R532.OS23.ProjectionStructuredPowers

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

/-- Absolute, regular-grid form of the paper's Projection(s,σ,t).
The improvement loss is chosen before the fixed physical tube width. -/
def ProjectionAt (n:ℕ)(s t σ e W:ℝ):Prop:=
  ∀P:Finset GridPoint,P.Nonempty → (∀p∈P,inBox n p) → regularCover n t ((delta n)^(-e)) P → 
  ∀E:Finset ℝ,E.Nonempty → (∀θ∈E,0 ≤ θ∧θ < 1) → onGrid (delta n) E → 
  lineNC (delta n) s ((delta n)^(-e)) E → 
  ∃θ∈E,((projectionHigh n θ W ((delta n)^(-σ)) P).card:ℝ) < (delta n)^(-t+e)

def ProjectionProperty (s t σ:ℝ):Prop:=
  ∃e:ℝ,0<e∧∀W:ℝ,1≤W → ∃N:ℕ,∀n≥N,ProjectionAt n s t σ e W

theorem projectionAt_smaller_loss {n:ℕ}{s t σ e e' W:ℝ}(he:e'≤e)
    (h:ProjectionAt n s t σ e W):ProjectionAt n s t σ e' W:=by
  intro P hP hBox hReg E hE hEbox hGrid hNC
  have hD:(delta n)^(-e')≤(delta n)^(-e):=Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith)
  have hNew:lineNC (delta n) s ((delta n)^(-e)) E:=by
    intro z r hr
    exact (hNC z r hr).trans (by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg ((delta_pos n).le.trans hr) _)) (by positivity))
  obtain ⟨θ,hθ,hHigh⟩:=h P hP hBox (regular_cover_enlarge hD hReg) E hE hEbox hGrid hNew
  exact ⟨θ,hθ,hHigh.trans_le (Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith))⟩

theorem projectionAt_larger_sigma {n:ℕ}{s t σ σ' e W:ℝ}(hσ:σ≤σ')
    (h:ProjectionAt n s t σ e W):ProjectionAt n s t σ' e W:=by
  intro P hP hBox hReg E hE hEbox hGrid hNC
  obtain ⟨θ,hθ,hHigh⟩:=h P hP hBox hReg E hE hEbox hGrid hNC
  have hD:(delta n)^(-σ)≤(delta n)^(-σ'):=Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith)
  have hsub:projectionHigh n θ W ((delta n)^(-σ')) P⊆projectionHigh n θ W ((delta n)^(-σ)) P:=by
    intro p hp
    obtain ⟨hpP,hpM⟩:=Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpP,hD.trans hpM⟩
  exact ⟨θ,hθ,lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hsub) hHigh⟩

theorem projectionProperty_larger_sigma {s t σ σ':ℝ}(hσ:σ≤σ')
    (h:ProjectionProperty s t σ):ProjectionProperty s t σ':=by
  obtain ⟨e,he,h⟩:=h
  exact ⟨e,he,fun W hW=>by obtain ⟨N,hN⟩:=h W hW;exact ⟨N,fun n hn=>projectionAt_larger_sigma hσ (hN n hn)⟩⟩

theorem projectionProperty_base {s t σ:ℝ}(hs:0<s)(hσ:t/2<σ):
    ProjectionProperty s t σ:=by
  obtain ⟨e,he,h⟩:=actual_projection_base_all hs hσ
  refine ⟨e/2,by positivity,?_⟩
  intro W hW
  obtain ⟨N,hN⟩:=h W (by linarith)
  refine ⟨N,?_⟩
  intro n hn P hP hBox hReg E hE hEbox hGrid hNC
  have hPbound:=regular_cover_root_count hBox hReg
  have hPbound':(P.card:ℝ)≤(delta n)^(-(t+e)):=by
    rw [←Real.rpow_add (delta_pos n)] at hPbound
    exact hPbound.trans (Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith))
  have hEabs:∀θ∈E,|θ|≤1:=by intro θ hθ;rw [abs_of_nonneg (hEbox θ hθ).1];exact (hEbox θ hθ).2.le
  have hD:(delta n)^(-(e/2))≤(delta n)^(-e):=Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith)
  have hNC':lineNC (delta n) s ((delta n)^(-e)) E:=by
    intro z r hr
    exact (hNC z r hr).trans (by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg ((delta_pos n).le.trans hr) _)) (by positivity))
  obtain ⟨θ,hθ,hHigh⟩:=hN n hn P hP hPbound' E hE hEabs hNC'
  refine ⟨θ,hθ,hHigh.trans_le ?_⟩
  calc
    _ ≤ (delta n)^e*((delta n)^(-(e/2))*(delta n)^(-t)):=mul_le_mul_of_nonneg_left hPbound (Real.rpow_nonneg (delta_pos n).le _)
    _ = _:=by rw [←Real.rpow_add (delta_pos _),←Real.rpow_add (delta_pos _)];congr 1;ring

theorem finite_small_average {ι:Type*}{E:Finset ι}{f:ι → ℝ}{a b C:ℝ}
    (ha:0<a)(hb:0≤b)(hC:0≤C)(hNon:∀x∈E,0≤f x)(hBound:∀x∈E,f x≤C)
    (hGood:∀F⊆E,F.Nonempty → a*E.card≤F.card → ∃x∈F,f x<b):
    ∑x∈E,f x ≤ (b+a*C)*E.card:=by
  let B:=E.filter (fun x=>b≤f x)
  let G:=E.filter (fun x=>¬b≤f x)
  have hB:(B.card:ℝ)≤a*E.card:=by
    by_cases hB:B.Nonempty
    · by_contra! hBad
      obtain ⟨x,hx,hfx⟩:=hGood B (Finset.filter_subset _ _) hB hBad.le
      exact (not_lt_of_ge (Finset.mem_filter.mp hx).2) hfx
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB,Finset.card_empty,Nat.cast_zero];positivity
  have hG:∑x∈G,f x≤b*E.card:=by
    calc
      _ ≤ ∑x∈G,b:=Finset.sum_le_sum fun x hx=>(lt_of_not_ge (Finset.mem_filter.mp hx).2).le
      _ = (G.card:ℝ)*b:=by simp [nsmul_eq_mul]
      _ ≤ _:=by rw [mul_comm b];exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hb
  have hBS:∑x∈B,f x≤a*C*E.card:=by
    calc
      _ ≤ ∑x∈B,C:=Finset.sum_le_sum fun x hx=>hBound x (Finset.mem_filter.mp hx).1
      _ = (B.card:ℝ)*C:=by simp [nsmul_eq_mul]
      _ ≤ (a*E.card)*C:=mul_le_mul_of_nonneg_right hB hC
      _ = _:=by ring
  have hEq:=Finset.sum_filter_add_sum_filter_not E (fun x=>b≤f x) f
  change (∑x∈B,f x)+(∑x∈G,f x)=_ at hEq
  rw [←hEq]
  linarith only [hG,hBS]

end
end R532.OS23
