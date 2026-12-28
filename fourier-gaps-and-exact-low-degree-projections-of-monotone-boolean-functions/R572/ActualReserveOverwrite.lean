module
public import R572.ActualRandomSelection
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def reserveOverwrite {n:ℕ} (P:Finset (Cube n)) (p:Cube n→Bool) (H:Cube n→ℝ) (x:Cube n) : ℝ :=
  if x∈P then boolVal (p x) else if (∃ y∈P,x<y) then 0 else if (∃ y∈P,y<x) then 1 else H x

theorem mem_comparableRegion {n:ℕ} (P:Finset (Cube n)) (x:Cube n) :
    x∈comparableRegion P ↔ ∃y∈P,x≤y∨y≤x := by simp [comparableRegion]

theorem reserveOverwrite_outside {n:ℕ} (P:Finset (Cube n)) (p:Cube n→Bool) (H:Cube n→ℝ)
    {x:Cube n} (hx:x∉comparableRegion P) : reserveOverwrite P p H x=H x := by
  have h1:x∉P:=fun h=>hx ((mem_comparableRegion P x).mpr ⟨x,h,Or.inl le_rfl⟩)
  have h2:¬∃y∈P,x<y :=fun ⟨y,hy,h⟩=>hx ((mem_comparableRegion P x).mpr ⟨y,hy,Or.inl h.le⟩)
  have h3:¬∃y∈P,y<x :=fun ⟨y,hy,h⟩=>hx ((mem_comparableRegion P x).mpr ⟨y,hy,Or.inr h.le⟩)
  simp [reserveOverwrite,h1,h2,h3]

theorem reserveOverwrite_range {n:ℕ} (P:Finset (Cube n)) (p:Cube n→Bool) {H:Cube n→ℝ}
    (hH:∀x,H x∈Icc (0:ℝ) 1) (x:Cube n) : reserveOverwrite P p H x∈Icc (0:ℝ) 1 := by
  unfold reserveOverwrite
  split_ifs
  · cases p x <;> norm_num [boolVal]
  · exact ⟨le_rfl,by norm_num⟩
  · exact ⟨by norm_num,le_rfl⟩
  · exact hH x

theorem reserveOverwrite_preset {n:ℕ} (P:Finset (Cube n)) (p:Cube n→Bool) (H:Cube n→ℝ)
    {x:Cube n} (hx:x∈P) : reserveOverwrite P p H x=boolVal (p x) := by simp [reserveOverwrite,hx]

theorem reserveOverwrite_lower {n:ℕ} {P:Finset (Cube n)} (hP:isAntichain P) (p:Cube n→Bool)
    (H:Cube n→ℝ) {x y:Cube n} (hy:y∈P) (h:x<y) : reserveOverwrite P p H x=0 := by
  have hx:x∉P:=fun hx=>(hP x hx y hy h.ne).1 h.le
  simp [reserveOverwrite,hx,show ∃z∈P,x<z from ⟨y,hy,h⟩]

theorem reserveOverwrite_upper {n:ℕ} {P:Finset (Cube n)} (hP:isAntichain P) (p:Cube n→Bool)
    (H:Cube n→ℝ) {x y:Cube n} (hy:y∈P) (h:y<x) : reserveOverwrite P p H x=1 := by
  have hx:x∉P:=fun hx=>(hP x hx y hy h.ne.symm).2 h.le
  have hno:¬∃ z∈P,x<z := by
    rintro ⟨z,hz,hz'⟩
    have H':y<z:=h.trans hz'
    exact (hP y hy z hz H'.ne).1 H'.le
  simp [reserveOverwrite,hx,hno,show ∃z∈P,z<x from ⟨y,hy,h⟩]

theorem reserveOverwrite_monotone {n:ℕ} {P:Finset (Cube n)} (hP:isAntichain P) (p:Cube n→Bool)
    {H:Cube n→ℝ} (hH:Monotone H) (hRange:∀x,H x∈Icc (0:ℝ) 1) :
    Monotone (reserveOverwrite P p H) := by
  intro x y hxy
  by_cases he:x=y
  · subst y;exact le_rfl
  let hlt:=lt_of_le_of_ne hxy he
  have hX:=reserveOverwrite_range P p hRange x
  have hY:=reserveOverwrite_range P p hRange y
  by_cases hx:x∈comparableRegion P
  · obtain ⟨z,hz,hxz|hzx⟩:=(mem_comparableRegion P x).mp hx
    · by_cases e:x=z
      · subst z
        rw [reserveOverwrite_upper hP p H hz hlt];exact hX.2
      · rw [reserveOverwrite_lower hP p H hz (lt_of_le_of_ne hxz e)];exact hY.1
    · rw [reserveOverwrite_upper hP p H hz (lt_of_le_of_lt hzx hlt)];exact hX.2
  · rw [reserveOverwrite_outside P p H hx]
    by_cases hy:y∈comparableRegion P
    · obtain ⟨z,hz,hyz|hzy⟩:=(mem_comparableRegion P y).mp hy
      · exact False.elim (hx ((mem_comparableRegion P x).mpr ⟨z,hz,Or.inl (hxy.trans hyz)⟩))
      · by_cases e:z=y
        · subst z;exact False.elim (hx ((mem_comparableRegion P x).mpr ⟨y,hz,Or.inl hxy⟩))
        · rw [reserveOverwrite_upper hP p H hz (lt_of_le_of_ne hzy e)];exact (hRange x).2
    · rw [reserveOverwrite_outside P p H hy];exact hH hxy

theorem reserveFree_incomparable {n:ℕ} (P A:Finset (Cube n)) :
    incomparableFamilies (A\comparableRegion P) P := by
  intro x hx y hy
  have h:= (Finset.mem_sdiff.mp hx).2
  exact ⟨fun a=>h ((mem_comparableRegion P x).mpr ⟨y,hy,Or.inl a⟩),
    fun a=>h ((mem_comparableRegion P x).mpr ⟨y,hy,Or.inr a⟩)⟩

theorem reserveOverwrite_fillable {n:ℕ} {P A:Finset (Cube n)} (hP:isAntichain P) (p:Cube n→Bool)
    {H:Cube n→ℝ} (hRange:∀x,H x∈Icc (0:ℝ) 1) (hFill:freelyFillable H A) :
    freelyFillable (reserveOverwrite P p H) (A\comparableRegion P) := by
  intro f hf hg
  let g:=fun x=>if x∈A\comparableRegion P then f x else H x
  have hG:∀x,g x∈Icc (0:ℝ) 1 := by intro x;unfold g;split_ifs with h;exact hf x h;exact hRange x
  have hGmono:Monotone g := by
    apply hFill
    · exact fun x _=>hG x
    · intro x hx;unfold g;rw [if_neg (fun h=>hx (Finset.mem_sdiff.mp h).1)]
  have he:reserveOverwrite P p g=f := by
    funext x
    by_cases hx:x∈A\comparableRegion P
    · rw [reserveOverwrite_outside P p g (Finset.mem_sdiff.mp hx).2];unfold g;rw [if_pos hx]
    · rw [hg x hx];unfold reserveOverwrite g;simp only [if_neg hx]
  rw [←he]
  exact reserveOverwrite_monotone hP p hGmono hG

theorem reserveOverwrite_boolean_outside {n:ℕ} {P A:Finset (Cube n)} (p:Cube n→Bool)
    {H:Cube n→ℝ} (hBool:∀x∉A,H x=0∨H x=1)
    {x:Cube n} (hx:x∉A\comparableRegion P) : reserveOverwrite P p H x=0∨reserveOverwrite P p H x=1 := by
  unfold reserveOverwrite
  split_ifs with hp hlo hhi
  · cases p x <;> simp [boolVal]
  · exact Or.inl rfl
  · exact Or.inr rfl
  · apply hBool x
    intro hA
    apply hx
    apply Finset.mem_sdiff.mpr
    refine ⟨hA,?_⟩
    intro hc
    obtain ⟨z,hz,h|h⟩:=(mem_comparableRegion P x).mp hc
    · by_cases e:x=z
      · subst z;exact hp hz
      · exact hlo ⟨z,hz,lt_of_le_of_ne h e⟩
    · by_cases e:z=x
      · subst z;exact hp hz
      · exact hhi ⟨z,hz,lt_of_le_of_ne h e⟩

theorem regionFraction_eq_probability {n:ℕ} (P:Finset (Cube n)) :
    regionFraction P=bandProbability (n:=n) (↑P) := by
  unfold regionFraction bandProbability cubeMean mask
  congr 1
  symm
  trans (∑ x:Cube n,if x∈P then (1:ℝ) else 0)
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx:x∈P <;> simp [hx]
  · rw [Finset.sum_ite]
    simp

theorem reserveOverwrite_L2 {n:ℕ} (P:Finset (Cube n)) (p:Cube n→Bool) {H:Cube n→ℝ}
    (hRange:∀x,H x∈Icc (0:ℝ) 1) :
    cubeL2 (fun x=>reserveOverwrite P p H x-H x)≤Real.sqrt (regionFraction (comparableRegion P)) := by
  have h: cubeMean (fun x=>(reserveOverwrite P p H x-H x)^2) ≤ bandProbability (n:=n) (↑(comparableRegion P)) := by
    apply mean_mono
    intro x
    by_cases hx:x∈comparableRegion P
    · have h1:=reserveOverwrite_range P p hRange x
      have h2:=hRange x
      unfold mask
      rw [if_pos (show x∈(↑(comparableRegion P):Set (Cube n)) from hx)]
      nlinarith [mul_nonneg (show 0≤1-(reserveOverwrite P p H x-H x) by linarith [h1.2,h2.1])
        (show 0≤1+(reserveOverwrite P p H x-H x) by linarith [h1.1,h2.2])]
    · rw [reserveOverwrite_outside P p H hx];simp [mask,hx]
  unfold cubeL2
  rw [regionFraction_eq_probability]
  exact Real.sqrt_le_sqrt h

end R572
