module
public import R532.OS23.ProjectionStripNC

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

def onGrid (d:ℝ)(A:Finset ℝ):Prop:=∀x∈A,∃k:ℤ,x=d*k

theorem onGrid_separated {d:ℝ}{A:Finset ℝ}(hd:0 < d)(hA:onGrid d A):
    ∀x∈A,∀y∈A,x≠y→d≤|x-y|:=by
  intro x hx y hy hxy
  obtain ⟨a,rfl⟩:=hA x hx
  obtain ⟨b,rfl⟩:=hA y hy
  have hab:a≠b:=by intro h;exact hxy (by rw [h])
  rw [←mul_sub,abs_mul,abs_of_pos hd]
  have h1:1≤|(a:ℝ)-(b:ℝ)|:=by
    exact_mod_cast (show (1:ℤ)≤|a-b| by
      by_cases h:a≤b
      · rw [abs_of_nonpos (sub_nonpos.mpr h)];omega
      · rw [abs_of_nonneg (by omega : 0≤a-b)];omega)
  exact le_mul_of_one_le_right hd.le h1

theorem abcChartA_onGrid (m:ℕ)(θ:ℝ)(a:ℤ)(Q:Finset GridPoint)
    (hQ:∀p∈Q,stripKey (2*m) m θ p=a):
    onGrid (delta m) (abcChartA m θ a Q)∧
      (∀x∈abcChartA m θ a Q,x∈Icc (0:ℝ) 1):=by
  constructor
  · intro x hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨k,hk0,hk1,hk⟩:=abcChartA_range (hQ p hp)
    exact ⟨k,hk⟩
  · intro x hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨k,hk0,hk1,hk⟩:=abcChartA_range (hQ p hp)
    rw [hk]
    exact ⟨mul_nonneg (delta_pos m).le (by exact_mod_cast hk0),
      (mul_lt_mul_of_pos_left (by exact_mod_cast hk1) (delta_pos m)).le.trans_eq (delta_mul_base m)⟩

theorem abcChartB_onGrid (m:ℕ)(θ:ℝ)(a:ℤ)(Q:Finset GridPoint)
    (hQ:∀p∈Q,inBox (2*m) p):
    onGrid (delta m) (abcChartB m θ a Q)∧
      (∀x∈abcChartB m θ a Q,x∈Icc (0:ℝ) 1):=by
  constructor
  · intro x hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨k,hk0,hk1,hk⟩:=abcChartB_range (θ:=θ) (a:=a) (hQ p hp)
    exact ⟨k,hk⟩
  · intro x hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨k,hk0,hk1,hk⟩:=abcChartB_range (θ:=θ) (a:=a) (hQ p hp)
    rw [hk]
    exact ⟨mul_nonneg (delta_pos m).le (by exact_mod_cast hk0),
      (mul_lt_mul_of_pos_left (by exact_mod_cast hk1) (delta_pos m)).le.trans_eq (delta_mul_base m)⟩

def normalizedDirections (m:ℕ)(θ₀:ℝ)(E:Finset ℝ):Finset ℝ:=E.image (fun θ=>(θ-θ₀)/delta m)

theorem normalizedDirections_card (m:ℕ)(θ₀:ℝ)(E:Finset ℝ):
    (normalizedDirections m θ₀ E).card=E.card:=
  Finset.card_image_of_injective _ (fun x y h=>by
    have hh:= (div_left_inj' (delta_pos m).ne').mp h
    linarith)

theorem normalizedDirections_grid {m:ℕ}{E:Finset ℝ}{θ₀:ℝ}
    (hE:onGrid (delta (2*m)) E)(hθ₀:θ₀∈E):onGrid (delta m) (normalizedDirections m θ₀ E):=by
  intro c hc
  obtain ⟨θ,hθ,rfl⟩:=Finset.mem_image.mp hc
  obtain ⟨i,hi⟩:=hE θ hθ
  obtain ⟨j,hj⟩:=hE θ₀ hθ₀
  refine ⟨i-j,?_⟩
  rw [hi,hj,delta_double,pow_two]
  push_cast
  field_simp [(delta_pos m).ne'] <;> ring

theorem normalizedDirections_box {m:ℕ}{E:Finset ℝ}{θ₀:ℝ}(h:∀θ∈E,|θ-θ₀|≤delta m):
    ∀c∈normalizedDirections m θ₀ E,c∈Icc (-1:ℝ) 1:=by
  intro c hc
  obtain ⟨θ,hθ,rfl⟩:=Finset.mem_image.mp hc
  have hh:=h θ hθ
  have hA:|(θ-θ₀)/delta m|≤1:=by rw [abs_div,abs_of_pos (delta_pos m)];exact (div_le_one (delta_pos m)).mpr hh
  exact abs_le.mp hA

theorem lineNC_subset_real {d s A L:ℝ}{P Q:Finset ℝ}(hd:0 < d)(hA:0 ≤ A)
    (hQ:Q⊆P)(hMass:(P.card:ℝ) ≤ L*Q.card)(h:lineNC d s A P):lineNC d s (A*L) Q:=by
  intro z r hr
  calc
    _ ≤ ((P.filter (fun y=>|y-z|≤r)).card:ℝ):=by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hQ)
    _ ≤ A*r^s*P.card:=h z r hr
    _ ≤ A*r^s*(L*Q.card):=mul_le_mul_of_nonneg_left hMass (mul_nonneg hA (Real.rpow_nonneg (hd.le.trans hr) _))
    _ = _:=by ring

theorem lineNC_lower_exp {d β σ A:ℝ}{P:Finset ℝ}(hd:0 < d)(hβ:0 ≤ β)(hbs:β ≤ σ)(hA:1 ≤ A)
    (h:lineNC d σ A P):lineNC d β A P:=by
  intro z r hr
  have hr0:=hd.trans_le hr
  by_cases hr1:r ≤ 1
  · exact (h z r hr).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hbs) (by linarith)) (by positivity))
  · have h1:=Real.one_le_rpow (le_of_not_ge hr1) hβ
    exact (by exact_mod_cast Finset.card_filter_le _ _ : ((P.filter (fun y=>|y-z|≤r)).card:ℝ) ≤ P.card).trans
      (by simpa using mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hA h1) (Nat.cast_nonneg P.card))

/-- Exact finite real-grid interface to the strong ABC theorem.
The signed direction interval is necessary because the reference
direction is chosen from the actual overlap family. -/
def StrongABCAt (m:ℕ)(α β γ χ:ℝ):Prop:=
    ∀A:Finset ℝ,A.Nonempty→(A.card:ℝ) ≤ (delta m)^(-α)→
      (∀a∈A,∀b∈A,a≠b→delta m≤|a-b|)→
      ∀B C:Finset ℝ,B.Nonempty→C.Nonempty→
      onGrid (delta m) B→ onGrid (delta m) C→
      (∀b∈B,b∈Icc (0:ℝ) 1)→(∀c∈C,c∈Icc (-1:ℝ) 1)→
      lineNC (delta m) β ((delta m)^(-χ)) B→lineNC (delta m) γ ((delta m)^(-χ)) C→
      ∃c∈C,∀G:Finset (ℝ×ℝ),G⊆A.product B→
        (delta m)^χ*A.card*B.card ≤ G.card→
        (delta m)^(-χ)*A.card < R532.spN (delta m) (G.image (fun z=>z.1+c*z.2))

end
end R532.OS23
