module

public import R466.ActualCDQuiltLiteralBox

@[expose] public section

/-! Local dyadic window packing for the actual rectangles, including windows
that cross dyadic grid boundaries. The proof groups precisely by the
appropriate dyadic ancestors and uses actual Lebesgue measure of their
disjoint union; no assertion of arbitrary open-set Carleson is used. -/
namespace R466.CD
noncomputable section
open Classical Set MeasureTheory
open scoped ENNReal BigOperators

lemma bitCenter_mem_interval (a : List Bool) : bitCenter a∈bitInterval a := by
  rw [bitInterval_center]
  have := bitLength_pos a
  constructor <;> linarith

lemma bitInterval_within_of_mem {a : List Bool} {x y : ℝ} (hx : x∈bitInterval a)
    (hy : y∈bitInterval a) : |x-y|≤bitLength a := by
  rw [bitInterval_center] at hx hy
  exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

lemma bitLength_depth_mono {a : List Bool} {k : ℕ}
    (h : bitLength a≤(2:ℝ)⁻¹^k) : k≤a.length := by
  by_contra h'
  unfold bitLength at h
  exact (not_lt_of_ge h) (pow_lt_pow_right_of_lt_one₀ (by norm_num : (0:ℝ)<2⁻¹)
    (by norm_num : (2:ℝ)⁻¹<1) (lt_of_not_ge h'))

def ancestorIndex (n k j : ℕ) (l : QuiltLabel n) : List Bool×List Bool :=
  ((bitCell n l).1.take k,(bitCell n l).2.take j)

def ancestorBox (q : List Bool×List Bool) : Set (ℝ×ℝ) :=
  bitInterval q.1 ×ˢ bitInterval q.2

lemma ancestor_contains (n k j : ℕ) (l : QuiltLabel n) :
    realQuiltCell n l ⊆ ancestorBox (ancestorIndex n k j l) :=
  (realCell_subset_iff n l _ _).mpr ⟨List.take_prefix _ _,List.take_prefix _ _⟩

lemma ancestorBox_disjoint {p q : List Bool×List Bool} (h : p≠q)
    (hx : p.1.length=q.1.length) (hy : p.2.length=q.2.length) :
    Disjoint (ancestorBox p) (ancestorBox q) := by
  have hd : p.1≠q.1 ∨ p.2≠q.2 := by
    by_contra hn; push_neg at hn; exact h (Prod.ext hn.1 hn.2)
  rw [Set.disjoint_left]
  intro z hz hz'
  rcases hd with h'|h'
  · exact Set.disjoint_left.mp (bitInterval_disjoint hx h') hz.1 hz'.1
  · exact Set.disjoint_left.mp (bitInterval_disjoint hy h') hz.2 hz'.2

theorem realQuilt_local_mass (n k j : ℕ) (A : Finset (QuiltLabel n)) (x y : ℝ)
    (hA : ∀ l∈A,bitLength (bitCell n l).1 ≤ (2:ℝ)⁻¹^k ∧
      bitLength (bitCell n l).2 ≤ (2:ℝ)⁻¹^j ∧
      |bitCenter (bitCell n l).1-x|≤(2:ℝ)⁻¹^k ∧
      |bitCenter (bitCell n l).2-y|≤(2:ℝ)⁻¹^j) :
    (∑l∈A,volume (realQuiltCell n l)) ≤
      ENNReal.ofReal (16*(2:ℝ)⁻¹^k*(2:ℝ)⁻¹^j) := by
  let u := (2:ℝ)⁻¹^k
  let v := (2:ℝ)⁻¹^j
  let f := ancestorIndex n k j
  let I := A.image f
  have hm : (A:Set (QuiltLabel n)).MapsTo f I := fun l hl=>Finset.mem_image_of_mem f hl
  have hLen : ∀q∈I,q.1.length=k ∧ q.2.length=j := by
    intro q hq
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hq
    have h1:=bitLength_depth_mono (hA l hl).1
    have h2:=bitLength_depth_mono (hA l hl).2.1
    simp [f,ancestorIndex,Nat.min_eq_left h1,Nat.min_eq_left h2]
  have hBound : ∀q∈I,ancestorBox q⊆Icc (x-2*u) (x+2*u) ×ˢ Icc (y-2*v) (y+2*v) := by
    intro q hq z hz
    obtain ⟨l,hl,he⟩ := Finset.mem_image.mp hq
    have h := hA l hl
    have hP : (bitCenter (bitCell n l).1,bitCenter (bitCell n l).2)∈ancestorBox q := by
      rw [←he]
      exact ancestor_contains n k j l ⟨bitCenter_mem_interval _,bitCenter_mem_interval _⟩
    have hx := bitInterval_within_of_mem hz.1 hP.1
    have hy := bitInterval_within_of_mem hz.2 hP.2
    rw [bitLength,(hLen q hq).1] at hx
    rw [bitLength,(hLen q hq).2] at hy
    have hDistx : |z.1-x|≤2*u := calc
      _ ≤ |z.1-bitCenter (bitCell n l).1|+|bitCenter (bitCell n l).1-x| := by
        rw [show z.1-x=(z.1-bitCenter (bitCell n l).1)+(bitCenter (bitCell n l).1-x) by ring]
        exact abs_add_le _ _
      _ ≤ _ := by change _≤2*((2:ℝ)⁻¹^k); linarith [hx,h.2.2.1]
    have hDisty : |z.2-y|≤2*v := calc
      _ ≤ |z.2-bitCenter (bitCell n l).2|+|bitCenter (bitCell n l).2-y| := by
        rw [show z.2-y=(z.2-bitCenter (bitCell n l).2)+(bitCenter (bitCell n l).2-y) by ring]
        exact abs_add_le _ _
      _ ≤ _ := by change _≤2*((2:ℝ)⁻¹^j); linarith [hy,h.2.2.2]
    exact ⟨⟨by linarith [(abs_le.mp hDistx).1],by linarith [(abs_le.mp hDistx).2]⟩,
      ⟨by linarith [(abs_le.mp hDisty).1],by linarith [(abs_le.mp hDisty).2]⟩⟩
  calc
    _ = ∑q∈I,∑l∈A.filter (fun l=>f l=q),volume (realQuiltCell n l) :=
      (Finset.sum_fiberwise_of_maps_to hm (fun l=>volume (realQuiltCell n l))).symm
    _ ≤ ∑q∈I,volume (ancestorBox q) := by
      apply Finset.sum_le_sum
      intro q hq
      calc
        _ ≤ ∑l∈Finset.univ.filter (fun l=>realQuiltCell n l⊆ancestorBox q),volume (realQuiltCell n l) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>zero_le)
          intro l hl
          have he := (Finset.mem_filter.mp hl).2
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _,he ▸ ancestor_contains n k j l⟩
        _ = ∑l : {l:QuiltLabel n // realQuiltCell n l⊆ancestorBox q},volume (realQuiltCell n l.val) := by
          rw [←Finset.sum_subtype_eq_sum_filter]; simp
        _ ≤ _ := realQuilt_box_packing n q.1 q.2
    _ = volume (⋃q∈I,ancestorBox q) := by
      symm
      apply measure_biUnion_finset
      · intro p hp q hq hpq
        exact ancestorBox_disjoint hpq ((hLen p hp).1.trans (hLen q hq).1.symm)
          ((hLen p hp).2.trans (hLen q hq).2.symm)
      · exact fun q hq=>(bitInterval_measurable _).prod (bitInterval_measurable _)
    _ ≤ volume (Icc (x-2*u) (x+2*u) ×ˢ Icc (y-2*v) (y+2*v)) :=
      measure_mono (by
        intro z hz
        obtain ⟨q,hq,hz⟩ := mem_iUnion₂.mp hz
        exact hBound q hq hz)
    _ = _ := by
      change ((volume:Measure ℝ).prod volume) _=_
      have hu : 0≤u := by unfold u; positivity
      rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
          ←ENNReal.ofReal_mul (by linarith : 0≤x+2*u-(x-2*u))]
      congr 1
      unfold u v
      ring

end
end R466.CD
