module
public import R551.ActualImplantBudget
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set MeasureTheory
open scoped ENNReal

def placementCount {d : ℕ} (hd : 0<d) (j : ℕ) : ℕ :=
  Classical.choose (actual_finite_placement hd (j+1) (1/(j+1:ℝ)) (by positivity) (by positivity))

def placementProperty {d N : ℕ} (j : ℕ) (X : Fin N→Space d) : Prop :=
  ∀ (A : (Fin (2*d)→ℝ) ≃L[ℝ] (Space d × Space d)),
    ‖A.toContinuousLinearMap‖≤(j+1:ℝ) →
    ∀ (b : Space d × Space d) (x ξ : Space d),
      ‖x‖≤(j+1:ℝ) → FullRankAffinePoint A b (x,ξ) →
      ∃ i z, FullRankAffinePoint A b z ∧ ‖z.1-X i‖<1/(j+1:ℝ) ∧ ‖z.2-ξ‖<1/(j+1:ℝ)

theorem placementCount_spec {d : ℕ} (hd : 0<d) (j : ℕ) (L : ℝ) (hL : 0≤L) :
    ∃ X : Fin (placementCount hd j)→Space d,
      (∀ i, L<‖X i‖) ∧ (∀ i k, i≠k→L<‖X i-X k‖) ∧ placementProperty j X :=
  Classical.choose_spec (actual_finite_placement hd (j+1) (1/(j+1:ℝ))
    (by positivity) (by positivity)) L hL

def implantStage {d N : ℕ} (α : ℝ) (U : Space d→ℂ) (X : Fin N→Space d) : Space d→ℂ :=
  fun t => (α:ℂ)*∑ l, U (t+X l)

theorem implantStage_memLp {d N : ℕ} {U : Space d→ℂ} (hU : MemLp U 2 volume)
    (α : ℝ) (X : Fin N→Space d) : MemLp (implantStage α U X) 2 volume := by
  apply MemLp.const_mul
  exact memLp_finsetSum _ (fun i _ => by
    simpa [Function.comp_def] using hU.comp_measurePreserving (measurePreserving_add_right volume (X i)))

theorem implantStage_norm {d N : ℕ} {U : Space d→ℂ} (hU : MemLp U 2 volume)
    {α : ℝ} (hα : 0≤α) (X : Fin N→Space d) :
    eL2 (implantStage α U X) volume ≤ ENNReal.ofReal (α*N)*eL2 U volume := by
  have hs : implantStage α U X=(α:ℂ) • ∑ i : Fin N,(fun t=>U (t+X i)) := by
    funext t
    simp [implantStage,Finset.sum_apply]
  unfold eL2
  rw [hs,eLpNorm_const_smul,ENNReal.ofReal_mul hα]
  have hn : ‖(α:ℂ)‖ₑ=ENNReal.ofReal α := by
    rw [←ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hα]
  rw [hn,mul_assoc]
  gcongr
  calc
    _ ≤ ∑ i : Fin N, eLpNorm (fun t=>U (t+X i)) 2 volume := eLpNorm_sum_le (by norm_num)
    _ = _ := by
      have he (i : Fin N) : eLpNorm (fun t=>U (t+X i)) 2 volume=eLpNorm U 2 volume :=
        eLpNorm_comp_measurePreserving hU.aestronglyMeasurable (measurePreserving_add_right volume (X i))
      simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num

theorem isolation_radius {d : ℕ} {U V : Space d→ℂ} (hU : MemLp U 2 volume)
    (hV : MemLp V 2 volume) (j N R : ℕ) {α : ℝ} (hα : 0<α) :
    ∃ L : ℝ, (R+j+2:ℝ)≤L ∧
    (∀ x : Space d, L-1<‖x‖ →
      eL2 (fun t=>V (t-x)) (volume.restrict (inside R))≤ENNReal.ofReal (α/(2*(j+1)))) ∧
    (∀ x : Space d, L-1<‖x‖ →
      eL2 (fun t=>U (t-x)) (volume.restrict (inside R))≤ENNReal.ofReal (1/(2*(j+1)*(N+1)))) := by
  have h1 := tail_eL2_tendsto hV
  have h2 := tail_eL2_tendsto hU
  have hv : (0:ℝ≥0∞)<ENNReal.ofReal (α/(2*(j+1:ℝ))) := by positivity
  have hu : (0:ℝ≥0∞)<ENNReal.ofReal (1/(2*(j+1:ℝ)*(N+1))) := by positivity
  obtain ⟨K,hK1,hK2⟩ := ((h1.eventually (eventually_lt_nhds hv)).and
    (h2.eventually (eventually_lt_nhds hu))).exists
  let L : ℝ := R+(K:ℝ)+j+2
  refine ⟨L,by dsimp [L]; linarith [Nat.cast_nonneg (α:=ℝ) K],?_ ,?_⟩
  · intro x hx
    exact (eL2_inside_shift_le hV.aestronglyMeasurable (R:=R) (L:=K) (x:=x)
      (by dsimp [L] at hx; linarith [Nat.cast_nonneg (α:=ℝ) j])).trans hK1.le
  · intro x hx
    exact (eL2_inside_shift_le hU.aestronglyMeasurable (R:=R) (L:=K) (x:=x)
      (by dsimp [L] at hx; linarith [Nat.cast_nonneg (α:=ℝ) j])).trans hK2.le

theorem actual_stage_isolation {d : ℕ} (hd : 0<d) {U V : Space d→ℂ}
    (hU : MemLp U 2 volume) (hV : MemLp V 2 volume) (j R : ℕ) {α : ℝ} (hα : 0<α) :
    ∃ X : Fin (placementCount hd j)→Space d, (∀ i, (j+1:ℝ)<‖X i‖) ∧ placementProperty j X ∧
      ∀ (i : Fin (placementCount hd j)) (x : Space d), ‖x-X i‖<1/(j+1:ℝ) →
        eL2 (fun t=> V (t-x)+implantStage α U X (t-x)-(α:ℂ)*U (t-x+X i))
          (volume.restrict (inside R)) ≤ENNReal.ofReal (α/(j+1:ℝ)) := by
  classical
  let N := placementCount hd j
  obtain ⟨L,hL,hV',hU'⟩ := isolation_radius hU hV j N R hα
  obtain ⟨X,hfar,hsep,hprop⟩ := placementCount_spec hd j L
    (by linarith [Nat.cast_nonneg (α:=ℝ) R,Nat.cast_nonneg (α:=ℝ) j])
  refine ⟨X,fun i=>(by linarith [hfar i,Nat.cast_nonneg (α:=ℝ) R]),hprop,?_⟩
  intro i x hx
  have hδ : 1/(j+1:ℝ)≤1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hx' : L-1<‖x‖ := by
    have htr := norm_sub_norm_le (X i) x
    rw [norm_sub_rev] at htr
    linarith [hfar i]
  have hxsep (l : Fin N) (hl : l≠i) : L-1<‖x-X l‖ := by
    have htr := norm_sub_norm_le (X i-X l) (x-X l)
    rw [sub_sub_sub_cancel_right,norm_sub_rev] at htr
    rw [norm_sub_rev (X i) x] at htr
    linarith [hsep l i hl]
  let s : Finset (Fin N) := Finset.univ.erase i
  have hsum (t : Space d) : V (t-x)+implantStage α U X (t-x)-(α:ℂ)*U (t-x+X i)=
    V (t-x)+(α:ℂ)*∑ l∈s, U (t-x+X l) := by
    unfold implantStage
    have hs := Finset.sum_erase_add (s:=Finset.univ) (a:=i) (f:=fun l=>U (t-x+X l)) (Finset.mem_univ i)
    change (∑ l∈s,U (t-x+X l))+U (t-x+X i)=_ at hs
    rw [←hs]
    ring
  let μ := volume.restrict (inside (d:=d) R)
  let f (l : Fin N) (t : Space d) := U (t-(x-X l))
  have hEq : (fun t=> V (t-x)+implantStage α U X (t-x)-(α:ℂ)*U (t-x+X i)) =
      (fun t=>V (t-x))+(α:ℂ) • ∑ l∈s,f l := by
    funext t
    rw [hsum,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    congr 2
    apply Finset.sum_congr rfl
    intro l hl
    dsimp [f]
    congr 1
    abel
  rw [hEq]
  calc
    _ ≤ eL2 (fun t=>V (t-x)) μ+eL2 ((α:ℂ) • ∑ l∈s,f l) μ :=
      eLpNorm_add_le (by norm_num)
    _ ≤ ENNReal.ofReal (α/(2*(j+1:ℝ))) +
        ENNReal.ofReal α * (∑ l∈s, eL2 (f l) μ) := by
      unfold eL2
      rw [eLpNorm_const_smul,←ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hα]
      gcongr
      · exact hV' x hx'
      · exact eLpNorm_sum_le (by norm_num)
    _ ≤ ENNReal.ofReal (α/(2*(j+1:ℝ))) +
        ENNReal.ofReal α * (∑ l∈s, ENNReal.ofReal (1/(2*(j+1:ℝ)*(N+1)))) := by
      gcongr with l hl
      exact hU' (x-X l) (hxsep l (Finset.mem_erase.mp hl).1)
    _ ≤ ENNReal.ofReal (α/(j+1:ℝ)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have hc : (s.card:ℝ)≤(N:ℝ) := by
        exact_mod_cast (show s.card≤N from (Finset.card_le_univ s).trans_eq (Fintype.card_fin N))
      rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul hα.le,
        ←ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h0 : 0<(j+1:ℝ) := by positivity
      have hN : 0<(N+1:ℝ) := by positivity
      field_simp
      nlinarith

end R551
