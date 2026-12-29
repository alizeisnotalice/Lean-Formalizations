module
public import R532.ActualCFJLZQuadtree

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def cfjlzGridCell (k i:ℕ):Set (ℝ×ℝ):=
  Ico ((cfjlzGridX k i:ℝ)/2^k) ((cfjlzGridX k i+1:ℝ)/2^k) ×ˢ
  Ico ((cfjlzGridY k i:ℝ)/2^k) ((cfjlzGridY k i+1:ℝ)/2^k)

theorem cfjlzGridCell_measurable (k i:ℕ):MeasurableSet (cfjlzGridCell k i):=
  measurableSet_Ico.prod measurableSet_Ico

theorem cfjlzGridCell_subset (k i:ℕ):
    cfjlzGridCell k i⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1:=by
  obtain ⟨hx,hy⟩:=cfjlzGrid_bounds k i
  have hx':(cfjlzGridX k i+1:ℝ)≤2^k:=by exact_mod_cast (show cfjlzGridX k i+1≤2^k by omega)
  have hy':(cfjlzGridY k i+1:ℝ)≤2^k:=by exact_mod_cast (show cfjlzGridY k i+1≤2^k by omega)
  have hD:0<(2:ℝ)^k:=by positivity
  rintro z ⟨hzx,hzy⟩
  exact ⟨⟨(by positivity : 0≤(cfjlzGridX k i:ℝ)/2^k).trans hzx.1,hzx.2.trans_le ((div_le_one hD).2 hx')⟩,
         ⟨(by positivity : 0≤(cfjlzGridY k i:ℝ)/2^k).trans hzy.1,hzy.2.trans_le ((div_le_one hD).2 hy')⟩⟩

theorem cfjlzGridCell_coord_unique {k i j:ℕ}{z:ℝ×ℝ}
    (hi:z∈cfjlzGridCell k i)(hj:z∈cfjlzGridCell k j):
    cfjlzGridX k i=cfjlzGridX k j ∧ cfjlzGridY k i=cfjlzGridY k j:=by
  have hD:0<(2:ℝ)^k:=by positivity
  have H {u v:ℕ}{x:ℝ}(h1:x∈Ico ((u:ℝ)/2^k) ((u+1:ℝ)/2^k))
      (h2:x∈Ico ((v:ℝ)/2^k) ((v+1:ℝ)/2^k)):u=v:=by
    have ha: (u:ℝ)≤x*2^k:=(div_le_iff₀ hD).mp h1.1
    have hb:x*2^k<(u+1:ℝ):=(lt_div_iff₀ hD).mp h1.2
    have hc:(v:ℝ)≤x*2^k:=(div_le_iff₀ hD).mp h2.1
    have hd:x*2^k<(v+1:ℝ):=(lt_div_iff₀ hD).mp h2.2
    have hU:u<v+1:=by exact_mod_cast ha.trans_lt hd
    have hV:v<u+1:=by exact_mod_cast hc.trans_lt hb
    omega
  exact ⟨H hi.1 hj.1,H hi.2 hj.2⟩

theorem cfjlzGridCell_disjoint {k i j:ℕ}(hi:i<4^k)(hj:j<4^k)(hij:i≠j):
    Disjoint (cfjlzGridCell k i) (cfjlzGridCell k j):=by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨hx,hy⟩:=cfjlzGridCell_coord_unique hz hz'
  exact hij (cfjlzGrid_injective k hi hj hx hy)

theorem cfjlzGridCell_cover (k:ℕ):
    (⋃ i∈Finset.range (4^k),cfjlzGridCell k i)=Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1:=by
  ext z
  simp only [Set.mem_iUnion,Finset.mem_range]
  constructor
  · rintro ⟨i,hi,hz⟩
    exact cfjlzGridCell_subset k i hz
  · rintro ⟨hx,hy⟩
    let X:=⌊z.1*2^k⌋₊
    let Y:=⌊z.2*2^k⌋₊
    have hD:0<(2:ℝ)^k:=by positivity
    have hX:X<2^k:=by
      apply (Nat.floor_lt (mul_nonneg hx.1 hD.le)).2
      push_cast
      nlinarith only [mul_lt_mul_of_pos_right hx.2 hD]
    have hY:Y<2^k:=by
      apply (Nat.floor_lt (mul_nonneg hy.1 hD.le)).2
      push_cast
      nlinarith only [mul_lt_mul_of_pos_right hy.2 hD]
    obtain ⟨i,hi,hix,hiy⟩:=cfjlzGrid_surjective k hX hY
    refine ⟨i,hi,?_,?_⟩
    · change z.1∈Ico ((cfjlzGridX k i:ℝ)/2^k) ((cfjlzGridX k i+1:ℝ)/2^k)
      rw [hix]
      exact ⟨(div_le_iff₀ hD).2 (Nat.floor_le (mul_nonneg hx.1 hD.le)),
        (lt_div_iff₀ hD).2 (Nat.lt_floor_add_one _)⟩
    · change z.2∈Ico ((cfjlzGridY k i:ℝ)/2^k) ((cfjlzGridY k i+1:ℝ)/2^k)
      rw [hiy]
      exact ⟨(div_le_iff₀ hD).2 (Nat.floor_le (mul_nonneg hy.1 hD.le)),
        (lt_div_iff₀ hD).2 (Nat.lt_floor_add_one _)⟩

/-- Each true half-open fine square lies in its actual Morton ancestor.
This is a geometric containment in the physical line×time plane. -/
theorem cfjlzGridCell_ancestor_subset (k l i:ℕ):
    cfjlzGridCell (k+l) i ⊆ cfjlzGridCell k (i/4^l):=by
  obtain ⟨hx,hy⟩:=cfjlzGrid_ancestor k l i
  have hD:0<(2:ℝ)^k:=by positivity
  have hL:0<(2:ℝ)^l:=by positivity
  have H {u v:ℕ}(hu:u/2^l=v): Ico ((u:ℝ)/2^(k+l)) ((u+1:ℝ)/2^(k+l))⊆
      Ico ((v:ℝ)/2^k) ((v+1:ℝ)/2^k):=by
    have hV:v*2^l≤u:=by rw [←hu];exact Nat.div_mul_le_self _ _
    have hU:u<(v+1)*2^l:=by apply (Nat.div_lt_iff_lt_mul (by positivity)).mp;omega
    have hV':(v:ℝ)*2^l≤u:=by exact_mod_cast hV
    have hU':(u+1:ℝ)≤(v+1:ℝ)*2^l:=by exact_mod_cast (show u+1≤(v+1)*2^l by omega)
    intro z hz
    have ha:=hz.1
    have hb:=hz.2
    rw [pow_add,div_le_iff₀ (mul_pos hD hL)] at ha
    rw [pow_add,lt_div_iff₀ (mul_pos hD hL)] at hb
    exact ⟨(div_le_iff₀ hD).2 (le_of_mul_le_mul_right (by simpa only [mul_assoc] using hV'.trans ha) hL),
      (lt_div_iff₀ hD).2 (lt_of_mul_lt_mul_right (by simpa only [mul_assoc] using hb.trans_le hU') hL.le)⟩
  intro z hz
  exact ⟨H hx hz.1,H hy hz.2⟩

end
end R532
