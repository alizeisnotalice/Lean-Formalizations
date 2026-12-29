module
public import R532.ActualCFJLZNormalizedFrost

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

/-- The literal numerical conclusion (2.8) of CFJLZ Lemma 2.3.
This is an intermediate theorem obligation for the independently
formalized Wang--Wu incidence argument, NOT an axiom or a proved
claim. The 2.5 receiver will quantify over this exact interface until
its actual producer is integrated. -/
def CFJLZIncidenceAt (d η V δ cInc:ℝ):Prop :=
  ∀ {α:Type} (μ:Measure Plane)(P:Set Plane)(hP:MeasurableSet P)
    (hSub:P⊆Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    (C u B F:ℝ),0<C → 0<u → 0<B → 1 ≤ F → 
    (∀ (y:Plane) (r:ℝ), δ ≤  r → r ≤ 1 → μ (physicalEuclideanBall y r) ≤ ENNReal.ofReal (C*r^d)) → 
    ∀ (v b:α → ℝ) (L:Plane → Finset α) (A:Finset α),
    (∀ z ∈ P, L z⊆A ∧ u ≤ (L z).card) → 
    (∀ z ∈ P, ∀ t ∈ L z, |v t| ≤ V ∧ |z.1-z.2*v t-b t| ≤ F*δ) → 
    (∀ z ∈ P, ∀ t ∈ L z, ∀ s ∈ L z, t≠s → 10*δ ≤ |v t-v s|) → 
    (∀ z ∈ P, ∀ (x y:ℝ), δ ≤  y-x → y-x ≤ 1 → 
      (((L z).filter (fun t=>v t∈Icc x y)).card:ℝ) ≤ B*((y-x)/δ)^(min d (2-d))) → 
    (∀ z ∈ P, ∀ (x y:ℝ), δ ≤  y-x → y-x ≤ 1 → 
      (((L z).filter (fun t=>v t∈Icc x y)).card:ℝ) ≤ ((L z).card:ℝ)*δ^(-η^3)*(y-x)^η) → 
    cInc*δ^(2*η-d/2)*B^(-1/2:ℝ)*u^(3/2:ℝ)*(μ.real P)/C ≤ F*(A.card:ℝ)

/-- A slope window satisfying β ≤ min(d,2-d) gives the precise two
bounds of Lemma2.3. Both bounds hold at every real interval scale. -/
theorem slope_window_incidence_bounds {β d η δ A u:ℝ}
    (hδ:0<δ)(hβ:0≤β)(hβd:β≤min d (2-d))(hηβ:η≤β)
    (hA:0≤A)(hu:0≤u)(hTwo:A≤u*δ^(-η^3))
    {N m:ℝ}(hNu:u≤m){r:ℝ}(hr:δ≤ r)(hr1:r≤1)(hN:N≤A*r^β):
    N≤(A*δ^β)*(r/δ)^(min d (2-d)) ∧
      N≤m*δ^(-η^3)*r^η :=by
  have hr0:=hδ.trans_le hr
  have hd:1≤ r/δ:=(le_div_iff₀ hδ).mpr (by simpa using hr)
  have hEq:r^β=δ^β*(r/δ)^β:=by
    rw [←Real.mul_rpow hδ.le (div_nonneg hr0.le hδ.le)]
    congr 1
    field_simp [hδ.ne']
  constructor
  · apply hN.trans
    rw [hEq,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd hβd) (by positivity)
  · calc
      _≤A*r^β:=hN
      _≤u*δ^(-η^3)*r^β:=mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hr0.le _)
      _≤m*δ^(-η^3)*r^β:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hNu (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg hr0.le _)
      _≤_:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hηβ) (by positivity [hu.trans hNu])

end R532.CFJLZSelection
