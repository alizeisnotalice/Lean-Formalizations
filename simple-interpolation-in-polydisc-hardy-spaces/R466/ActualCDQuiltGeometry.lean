module

public import R466.ActualCDQuiltPrefix

@[expose] public section

/-! Real dyadic cells of the classical equal-area quilt.  Every cell is
half-open, so the finest pixel decomposition is an exact set identity,
including grid boundary points. -/
namespace R466.CD
noncomputable section
open Classical Set MeasureTheory
open scoped ENNReal BigOperators

def bitsCode : List Bool → ℕ
  | [] => 0
  | b::w => (if b then 2^w.length else 0) + bitsCode w

lemma bitsCode_lt (w : List Bool) : bitsCode w < 2^w.length := by
  induction w with
  | nil => simp [bitsCode]
  | cons b w IH =>
    simp only [bitsCode,List.length_cons,pow_succ]
    cases b <;> simp <;> omega

lemma bitsCode_append (a b : List Bool) :
    bitsCode (a++b) = bitsCode a * 2^b.length + bitsCode b := by
  induction a with
  | nil => simp [bitsCode]
  | cons c a IH =>
    simp only [List.cons_append,bitsCode,List.length_append,pow_add,IH]
    cases c <;> simp <;> ring

lemma bitsCode_injective_length (a b : List Bool) (h : a.length=b.length)
    (he : bitsCode a=bitsCode b) : a=b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons c a IH =>
    cases b with
    | nil => simp at h
    | cons d b =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      have ha := bitsCode_lt a
      have hb := bitsCode_lt b
      have hp : 2^a.length = (2:ℕ)^b.length := congrArg (fun k:ℕ=>(2:ℕ)^k) h
      have hcd : c=d := by
        cases c <;> cases d <;> simp [bitsCode,hp] at he ⊢ <;> omega
      subst d
      have hab : bitsCode a=bitsCode b := by
        cases c <;> simp [bitsCode,hp] at he <;> omega
      rw [IH b h hab]

def bitInterval (a : List Bool) : Set ℝ :=
  Ico ((bitsCode a:ℝ)/2^a.length) (((bitsCode a:ℝ)+1)/2^a.length)

lemma bitInterval_measurable (a : List Bool) : MeasurableSet (bitInterval a) :=
  measurableSet_Ico

lemma bitInterval_length (a : List Bool) :
    volume (bitInterval a) = ENNReal.ofReal ((2:ℝ)⁻¹^a.length) := by
  rw [bitInterval,Real.volume_Ico]
  congr 1
  rw [inv_pow]
  ring

lemma bitInterval_mono {a b : List Bool} (h : a <+: b) :
    bitInterval b ⊆ bitInterval a := by
  rcases h with ⟨c,rfl⟩
  intro x hx
  have hc : (bitsCode c:ℝ)+1 ≤ 2^c.length := by
    exact_mod_cast (bitsCode_lt c)
  have h0 : 0 ≤ (bitsCode c:ℝ) := by positivity
  have hp : 0 < (2:ℝ)^a.length := by positivity
  have hq : 0 < (2:ℝ)^c.length := by positivity
  simp only [bitInterval,mem_Ico,bitsCode_append,List.length_append,pow_add,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hx ⊢
  constructor
  · apply (div_le_iff₀ hp).mpr
    have ht := (div_le_iff₀ (mul_pos hp hq)).mp hx.1
    have hh : (bitsCode a:ℝ)*2^c.length ≤ (x*2^a.length)*2^c.length := by
      calc
        _ ≤ (bitsCode a:ℝ)*2^c.length+bitsCode c := le_add_of_nonneg_right h0
        _ ≤ x*(2^a.length*2^c.length) := ht
        _ = _ := by ring
    exact le_of_mul_le_mul_right hh hq
  · apply (lt_div_iff₀ hp).mpr
    have ht := (lt_div_iff₀ (mul_pos hp hq)).mp hx.2
    have ht' : x*2^a.length*2^c.length < ((bitsCode a:ℝ)+1)*2^c.length := by
      calc
        _ = x*(2^a.length*2^c.length) := by ring
        _ < (bitsCode a:ℝ)*2^c.length+bitsCode c+1 := ht
        _ ≤ _ := by linarith
    exact lt_of_mul_lt_mul_right ht' hq.le

lemma bitInterval_disjoint {a b : List Bool} (h : a.length=b.length) (hne : a≠b) :
    Disjoint (bitInterval a) (bitInterval b) := by
  have hc : bitsCode a ≠ bitsCode b := fun he => hne (bitsCode_injective_length a b h he)
  rw [Set.disjoint_left]
  intro x hx hy
  simp only [bitInterval,mem_Ico,h] at hx hy
  have hp : 0 < (2:ℝ)^b.length := by positivity
  rcases lt_or_gt_of_ne hc with hh|hh
  · have hh' : (bitsCode a:ℝ)+1 ≤ bitsCode b := by exact_mod_cast hh
    exact (not_lt_of_ge ((div_le_div_of_nonneg_right hh' hp.le).trans hy.1)) hx.2
  · have hh' : (bitsCode b:ℝ)+1 ≤ bitsCode a := by exact_mod_cast hh
    exact (not_lt_of_ge ((div_le_div_of_nonneg_right hh' hp.le).trans hx.1)) hy.2

lemma bitInterval_split (a : List Bool) :
    bitInterval a = bitInterval (a++[false]) ∪ bitInterval (a++[true]) := by
  ext x
  have hp : 0 < (2:ℝ)^a.length := by positivity
  simp only [bitInterval,mem_Ico,mem_union,bitsCode_append,bitsCode,
    List.length_append,List.length_singleton,List.length_nil,pow_add,pow_one,pow_zero,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Bool.false_eq_true,if_false,if_true,
    Nat.add_zero,Nat.zero_add]
  rw [div_le_iff₀ hp,lt_div_iff₀ hp,
      div_le_iff₀ (mul_pos hp (by norm_num)),lt_div_iff₀ (mul_pos hp (by norm_num)),
      div_le_iff₀ (mul_pos hp (by norm_num)),lt_div_iff₀ (mul_pos hp (by norm_num))]
  norm_num at *
  constructor
  · rintro ⟨hl,hu⟩
    by_cases hx : x*2^a.length < (bitsCode a:ℝ)+1/2
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  · rintro (⟨hl,hu⟩|⟨hl,hu⟩) <;> constructor <;> nlinarith

lemma bitInterval_extend (a : List Bool) (k : ℕ) {x : ℝ} (hx : x∈bitInterval a) :
    ∃ b : List Bool, a <+: b ∧ b.length=a.length+k ∧ x∈bitInterval b := by
  induction k generalizing a with
  | zero => exact ⟨a,List.prefix_rfl,by simp,hx⟩
  | succ k IH =>
    rw [bitInterval_split] at hx
    rcases hx with hf|ht
    · obtain ⟨b,hp,hl,hb⟩ := IH (a++[false]) hf
      exact ⟨b,(List.prefix_append a [false]).trans hp,by simp at hl; omega,hb⟩
    · obtain ⟨b,hp,hl,hb⟩ := IH (a++[true]) ht
      exact ⟨b,(List.prefix_append a [true]).trans hp,by simp at hl; omega,hb⟩

def realQuiltCell (n : ℕ) (l : QuiltLabel n) : Set (ℝ×ℝ) :=
  bitInterval (bitCell n l).1 ×ˢ bitInterval (bitCell n l).2

def realPixel (n : ℕ) (z : DigitSquare n) : Set (ℝ×ℝ) :=
  bitInterval (List.ofFn z.1) ×ˢ bitInterval (List.ofFn z.2)

lemma realPixel_measurable (n : ℕ) (z : DigitSquare n) : MeasurableSet (realPixel n z) :=
  (bitInterval_measurable _).prod (bitInterval_measurable _)

lemma realPixel_disjoint (n : ℕ) :
    Pairwise (fun x y : DigitSquare n => Disjoint (realPixel n x) (realPixel n y)) := by
  intro x y hxy
  rw [Set.disjoint_left]
  intro z hx hy
  have h : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
    by_contra hn
    push_neg at hn
    exact hxy (Prod.ext hn.1 hn.2)
  rcases h with h|h
  · exact (Set.disjoint_left.mp (bitInterval_disjoint (by simp)
      (fun he=>h (List.ofFn_injective he)))) hx.1 hy.1
  · exact (Set.disjoint_left.mp (bitInterval_disjoint (by simp)
      (fun he=>h (List.ofFn_injective he)))) hx.2 hy.2

lemma listFullWord (n : ℕ) (a : List Bool) (ha : a.length=remainingDepth n) :
    ∃ z : DigitWord n, List.ofFn z=a := by
  refine ⟨fun i=>a[i.val]'(by rw [ha]; exact i.isLt),?_⟩
  apply List.ext_getElem
  · simpa using ha.symm
  · intro i h₁ h₂
    simp

/-- The actual geometric union equals the union of precisely the surviving
finest pixels. -/
theorem realQuilt_union_pixels (n : ℕ) :
    (⋃l : QuiltLabel n, realQuiltCell n l) =
    ⋃z : {z : DigitSquare n // digitAlive n z=true}, realPixel n z.val := by
  ext t
  constructor
  · intro h
    obtain ⟨l,hl⟩ := mem_iUnion.mp h
    have hd := bitCell_depth_le n l
    obtain ⟨a,hpa,ha,hta⟩ := bitInterval_extend (bitCell n l).1
      (remainingDepth n-(bitCell n l).1.length) hl.1
    obtain ⟨b,hpb,hb,htb⟩ := bitInterval_extend (bitCell n l).2
      (remainingDepth n-(bitCell n l).2.length) hl.2
    obtain ⟨x,hx⟩ := listFullWord n a (by omega)
    obtain ⟨y,hy⟩ := listFullWord n b (by omega)
    have hz : digitAlive n (x,y)=true := (digitAlive_iff_union n (x,y)).mpr
      ⟨l,by change (bitCell n l).1 <+: List.ofFn x; rw [hx]; exact hpa,
         by change (bitCell n l).2 <+: List.ofFn y; rw [hy]; exact hpb⟩
    apply mem_iUnion.mpr
    refine ⟨⟨(x,y),hz⟩,?_⟩
    change t.1∈bitInterval (List.ofFn x) ∧ t.2∈bitInterval (List.ofFn y)
    rw [hx,hy]
    exact ⟨hta,htb⟩
  · intro h
    obtain ⟨z,hz⟩ := mem_iUnion.mp h
    obtain ⟨l,hp,hq⟩ := (digitAlive_iff_union n z.val).mp z.property
    exact mem_iUnion.mpr ⟨l,⟨bitInterval_mono hp hz.1,bitInterval_mono hq hz.2⟩⟩

end
end R466.CD


/-! Exact Lebesgue areas and small union of genuine half-open rectangles. -/
namespace R466.CD
noncomputable section
open Classical Set MeasureTheory
open scoped ENNReal BigOperators

lemma cellArea (a b : List Bool) :
    volume (bitInterval a ×ˢ bitInterval b) =
      ENNReal.ofReal ((2:ℝ)⁻¹^(a.length+b.length)) := by
  change ((volume:Measure ℝ).prod volume) _ = _
  rw [Measure.prod_prod,bitInterval_length,bitInterval_length,pow_add,
      ENNReal.ofReal_mul (by positivity)]

theorem realQuiltCell_area (n : ℕ) (l : QuiltLabel n) :
    volume (realQuiltCell n l) = ENNReal.ofReal ((2:ℝ)⁻¹^remainingDepth n) := by
  rw [realQuiltCell,cellArea,bitCell_totalLength]

theorem realQuilt_sum_area (n : ℕ) :
    ∑ l : QuiltLabel n, volume (realQuiltCell n l) = 1 := by
  simp only [realQuiltCell_area,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,quiltLabel_card]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  push_cast
  rw [inv_pow,mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one]

lemma realPixel_area (n : ℕ) (z : DigitSquare n) :
    volume (realPixel n z) = ENNReal.ofReal ((2:ℝ)⁻¹^(2*remainingDepth n)) := by
  rw [realPixel,cellArea]
  congr 2
  simp [two_mul]

theorem realQuilt_union_area (n : ℕ) :
    volume (⋃ l : QuiltLabel n,realQuiltCell n l) =
      ENNReal.ofReal (survival n) := by
  rw [realQuilt_union_pixels,
      measure_iUnion (fun a b hab => realPixel_disjoint n (fun he => hab (Subtype.ext he)))
        (fun z => realPixel_measurable n z.val),tsum_fintype]
  simp only [realPixel_area,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h := digitAlive_probability n
  unfold goodProbability at h
  change (goodCount (digitAlive n):ℝ) / Fintype.card (DigitSquare n) = survival n at h
  rw [←h]
  simp only [goodCount,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [show 2*remainingDepth n=remainingDepth n*2 by omega]
  have he : (2:ℝ)^remainingDepth n * 2^remainingDepth n = 2^(remainingDepth n*2) := by rw [←pow_add]; congr 1; omega
  rw [he,div_eq_mul_inv,inv_pow]

theorem realQuilt_small_union (n : ℕ) :
    volume (⋃ l : QuiltLabel n,realQuiltCell n l) ≤ ENNReal.ofReal (4/(n+4):ℝ) := by
  rw [realQuilt_union_area]
  exact ENNReal.ofReal_le_ofReal (survival_le n)

end
end R466.CD


/-! A genuine recursive box condition on the labelled half-open quilt.
The mass tested in a box counts *only* cells contained in the box. -/
namespace R466.CD
noncomputable section
open Classical

lemma goodProbability_nonneg {A : Type} [Fintype A] (f : A → Bool) :
    0 ≤ goodProbability f := by unfold goodProbability; positivity

lemma goodProbability_mono {A : Type} [Fintype A] (f g : A→Bool)
    (h : ∀ a, f a=true → g a=true) : goodProbability f ≤ goodProbability g := by
  unfold goodProbability goodCount
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Fintype.card_le_of_injective
    (fun x : {a : A // f a=true} => (⟨x.val,h x.val x.property⟩ : {a : A // g a=true}))
    (fun _ _ he=>Subtype.ext (congrArg (fun z : {a:A // g a=true}=>z.val) he)))

lemma goodProbability_zero {A : Type} [Fintype A] (f : A→Bool)
    (h : ∀ a, f a≠true) : goodProbability f=0 := by
  haveI : IsEmpty {a:A // f a=true} := ⟨fun a=>h a.val a.property⟩
  simp [goodProbability,goodCount,Fintype.card_of_isEmpty]

lemma wordPrefix_probability (s : ℕ) (a : List Bool) (ha : a.length ≤ s) :
    goodProbability (fun w : Fin s→Bool => decide (a <+: List.ofFn w)) ≤
      (2:ℝ)⁻¹^a.length := by
  let A := {w : Fin s→Bool // decide (a <+: List.ofFn w)=true}
  let f : A → Fin (2^(s-a.length)) := fun w =>
    ⟨bitsCode ((List.ofFn w.val).drop a.length),by
      simpa only [List.length_drop,List.length_ofFn] using
        bitsCode_lt ((List.ofFn w.val).drop a.length)⟩
  have hi : Function.Injective f := by
    intro u v huv
    have hc := congrArg Fin.val huv
    have h' : (List.ofFn u.val).drop a.length = (List.ofFn v.val).drop a.length :=
      bitsCode_injective_length _ _ (by simp) hc
    have hu : a <+: List.ofFn u.val := of_decide_eq_true u.property
    have hv : a <+: List.ofFn v.val := of_decide_eq_true v.property
    apply Subtype.ext
    apply List.ofFn_injective
    calc
      List.ofFn u.val = a ++ (List.ofFn u.val).drop a.length := List.prefix_append_drop hu
      _ = a ++ (List.ofFn v.val).drop a.length := by rw [h']
      _ = List.ofFn v.val := (List.prefix_append_drop hv).symm
  have hcard : Fintype.card A ≤ 2^(s-a.length) := by
    simpa using Fintype.card_le_of_injective f hi
  unfold goodProbability goodCount
  change (Fintype.card A:ℝ) / Fintype.card (Fin s→Bool) ≤ _
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  have hp : (0:ℝ)<2^s := by positivity
  apply (div_le_iff₀ hp).mpr
  calc
    (Fintype.card A:ℝ) ≤ (2:ℝ)^(s-a.length) := by exact_mod_cast hcard
    _ = (2:ℝ)⁻¹^a.length * 2^s := by
      rw [← Nat.sub_add_cancel ha,pow_add,inv_pow]
      rw [show s-a.length+a.length-a.length=s-a.length by omega]
      field_simp

lemma fixedWord_probability (n : ℕ) (a : List Bool) (ha : 2^n ≤ a.length) :
    goodProbability (fun w : DigitWord n => decide ((List.ofFn w++[true]) <+: a)) ≤
      (2:ℝ)⁻¹^remainingDepth n := by
  let A := {w : DigitWord n // decide ((List.ofFn w++[true]) <+: a)=true}
  have hcard : Fintype.card A ≤ 1 := by
    haveI : Subsingleton A := ⟨fun u v => by
      apply Subtype.ext
      apply List.ofFn_injective
      have hu : List.ofFn u.val++[true] <+: a := of_decide_eq_true u.property
      have hv : List.ofFn v.val++[true] <+: a := of_decide_eq_true v.property
      have he : List.ofFn u.val++[true] = List.ofFn v.val++[true] := by
        have hp := List.prefix_of_prefix_length_le hu hv (by rw [prefixWord_length,prefixWord_length])
        obtain ⟨t,ht⟩ := hp
        have hh := congrArg List.length ht
        rw [List.length_append,prefixWord_length,prefixWord_length] at hh
        have ht' : t=[] := List.length_eq_zero_iff.mp (by omega)
        simpa [ht'] using ht
      exact (List.append_inj he (by simp)).1⟩
    exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  unfold goodProbability goodCount
  change (Fintype.card A:ℝ)/Fintype.card (DigitWord n) ≤ _
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  rw [inv_pow]
  simpa [one_div] using (div_le_div_of_nonneg_right (show (Fintype.card A:ℝ)≤1 by exact_mod_cast hcard)
    (show 0≤(2:ℝ)^remainingDepth n by positivity))

def boxLabelTest (n : ℕ) (a b : List Bool) (l : QuiltLabel n) : Bool :=
  decide (a <+: (bitCell n l).1 ∧ b <+: (bitCell n l).2)

def boxMass (n : ℕ) (a b : List Bool) : ℝ :=
  goodProbability (boxLabelTest n a b)

def xBranchTest (n : ℕ) (a b : List Bool) (l : DigitWord n × QuiltLabel n) : Bool :=
  decide (a <+: List.ofFn l.1++[true]++(bitCell n l.2).1 ∧ b <+: (bitCell n l.2).2)

def yBranchTest (n : ℕ) (a b : List Bool) (l : DigitWord n × QuiltLabel n) : Bool :=
  decide (a <+: (bitCell n l.2).1 ∧ b <+: List.ofFn l.1++[true]++(bitCell n l.2).2)

lemma boolBranchProbability {A : Type} [Fintype A] (f g : A→Bool) :
    goodProbability (fun z : Bool×A => if z.1 then f z.2 else g z.2) =
      (goodProbability f + goodProbability g)/2 := by
  unfold goodProbability goodCount
  let e : {z : Bool×A // (if z.1 then f z.2 else g z.2)=true} ≃
      ({a : A // f a=true} ⊕ {a : A // g a=true}) :=
    { toFun := fun z => if h : z.val.1=true then Sum.inl ⟨z.val.2,by simpa [h] using z.property⟩
        else Sum.inr ⟨z.val.2,by simpa [h] using z.property⟩
      invFun := Sum.elim (fun a=>⟨(true,a.val),by simpa using a.property⟩)
        (fun a=>⟨(false,a.val),by simpa using a.property⟩)
      left_inv := by rintro ⟨⟨b,a⟩,h⟩; cases b <;> rfl
      right_inv := by intro z; cases z <;> rfl }
  rw [Fintype.card_congr e,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Nat.cast_add,Nat.cast_mul]
  push_cast
  ring

lemma boxMass_split (n : ℕ) (a b : List Bool) :
    boxMass (n+1) a b =
      (goodProbability (xBranchTest n a b)+goodProbability (yBranchTest n a b))/2 := by
  change goodProbability (boxLabelTest (n+1) a b) = _
  change goodProbability (fun z : Bool × (DigitWord n × QuiltLabel n) => boxLabelTest (n+1) a b z) = _
  have h : (fun z : Bool×(DigitWord n×QuiltLabel n)=>boxLabelTest (n+1) a b z) =
      fun z=>if z.1 then xBranchTest n a b z.2 else yBranchTest n a b z.2 := by
    funext z
    rcases z with ⟨o,u,c⟩
    cases o <;> rfl
  rw [h,boolBranchProbability]

lemma branchX_zero (n : ℕ) (a b : List Bool) (h : remainingDepth n < b.length) :
    goodProbability (xBranchTest n a b)=0 := by
  apply goodProbability_zero
  intro l hl
  have hq := (of_decide_eq_true hl).2
  exact (not_le_of_gt h) (hq.length_le.trans (bitCell_depth_le n l.2).2)

lemma branchY_zero (n : ℕ) (a b : List Bool) (h : remainingDepth n < a.length) :
    goodProbability (yBranchTest n a b)=0 := by
  apply goodProbability_zero
  intro l hl
  have hq := (of_decide_eq_true hl).1
  exact (not_le_of_gt h) (hq.length_le.trans (bitCell_depth_le n l.2).1)

lemma branchX_short (n : ℕ) (a b : List Bool) (h : a.length ≤ remainingDepth n) :
    goodProbability (xBranchTest n a b) ≤ (2:ℝ)⁻¹^a.length * boxMass n [] b := by
  let f (w:DigitWord n) := decide (a <+: List.ofFn w)
  let g := boxLabelTest n [] b
  calc
    _ ≤ goodProbability (fun z : DigitWord n×QuiltLabel n => f z.1 && g z.2) := by
      apply goodProbability_mono
      intro l hl
      have hp := of_decide_eq_true hl
      apply Bool.and_eq_true_iff.mpr
      constructor
      · exact decide_eq_true ((prefix_iff_prefix_left (show a.length≤(List.ofFn l.1).length by simpa using h)).mp
          (by simpa only [List.append_assoc] using hp.1))
      · exact decide_eq_true ⟨List.nil_prefix,hp.2⟩
    _ = goodProbability f * boxMass n [] b := probGood_and f g
    _ ≤ _ := mul_le_mul_of_nonneg_right (wordPrefix_probability _ a h) (goodProbability_nonneg _)

lemma branchY_short (n : ℕ) (a b : List Bool) (h : b.length ≤ remainingDepth n) :
    goodProbability (yBranchTest n a b) ≤ (2:ℝ)⁻¹^b.length * boxMass n a [] := by
  let f (w:DigitWord n) := decide (b <+: List.ofFn w)
  let g := boxLabelTest n a []
  calc
    _ ≤ goodProbability (fun z : DigitWord n×QuiltLabel n => f z.1 && g z.2) := by
      apply goodProbability_mono
      intro l hl
      have hp := of_decide_eq_true hl
      exact Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true ((prefix_iff_prefix_left (show b.length≤(List.ofFn l.1).length by simpa using h)).mp
          (by simpa only [List.append_assoc] using hp.2)),decide_eq_true ⟨hp.1,List.nil_prefix⟩⟩
    _ = goodProbability f * boxMass n a [] := probGood_and f g
    _ ≤ _ := mul_le_mul_of_nonneg_right (wordPrefix_probability _ b h) (goodProbability_nonneg _)

lemma branchX_long (n : ℕ) (a b : List Bool) (h : 2^n ≤ a.length) :
    goodProbability (xBranchTest n a b) ≤ (2:ℝ)⁻¹^remainingDepth n * boxMass n (a.drop (2^n)) b := by
  let f (w : DigitWord n) := decide (List.ofFn w++[true] <+: a)
  let g := boxLabelTest n (a.drop (2^n)) b
  calc
    _ ≤ goodProbability (fun z : DigitWord n×QuiltLabel n => f z.1 && g z.2) := by
      apply goodProbability_mono
      intro l hl
      have hp := of_decide_eq_true hl
      have hpre : List.ofFn l.1++[true] <+: a :=
        List.prefix_of_prefix_length_le (List.prefix_append _ _) hp.1
          (by rw [prefixWord_length]; exact h)
      have he := List.prefix_append_drop hpre
      rw [prefixWord_length] at he
      have hh : (List.ofFn l.1++[true])++a.drop (2^n) <+: (List.ofFn l.1++[true])++(bitCell n l.2).1 := by
        rw [←he]; exact hp.1
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hpre,decide_eq_true
        ⟨(List.prefix_append_right_inj _).mp hh,hp.2⟩⟩
    _ = goodProbability f * boxMass n (a.drop (2^n)) b := probGood_and f g
    _ ≤ _ := mul_le_mul_of_nonneg_right (fixedWord_probability n a h) (goodProbability_nonneg _)

lemma branchY_long (n : ℕ) (a b : List Bool) (h : 2^n ≤ b.length) :
    goodProbability (yBranchTest n a b) ≤ (2:ℝ)⁻¹^remainingDepth n * boxMass n a (b.drop (2^n)) := by
  let f (w : DigitWord n) := decide (List.ofFn w++[true] <+: b)
  let g := boxLabelTest n a (b.drop (2^n))
  calc
    _ ≤ goodProbability (fun z : DigitWord n×QuiltLabel n => f z.1 && g z.2) := by
      apply goodProbability_mono
      intro l hl
      have hp := of_decide_eq_true hl
      have hpre : List.ofFn l.1++[true] <+: b :=
        List.prefix_of_prefix_length_le (List.prefix_append _ _) hp.2
          (by rw [prefixWord_length]; exact h)
      have he := List.prefix_append_drop hpre
      rw [prefixWord_length] at he
      have hh : (List.ofFn l.1++[true])++b.drop (2^n) <+: (List.ofFn l.1++[true])++(bitCell n l.2).2 := by
        rw [←he]; exact hp.2
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hpre,decide_eq_true
        ⟨hp.1,(List.prefix_append_right_inj _).mp hh⟩⟩
    _ = goodProbability f * boxMass n a (b.drop (2^n)) := probGood_and f g
    _ ≤ _ := mul_le_mul_of_nonneg_right (fixedWord_probability n b h) (goodProbability_nonneg _)

/-- The true (normalized labelled area) box constant is one. -/
theorem boxMass_le (n : ℕ) (a b : List Bool) :
    boxMass n a b ≤ (2:ℝ)⁻¹^(a.length+b.length) := by
  induction n generalizing a b with
  | zero =>
    by_cases ha : a=[]
    · by_cases hb : b=[]
      · subst a; subst b
        change goodProbability (fun _ : QuiltLabel 0=>true) ≤ 1
        unfold goodProbability goodCount
        change (Fintype.card {x : QuiltLabel 0 // true=true}:ℝ)/Fintype.card (QuiltLabel 0) ≤ 1
        have h := Fintype.card_le_of_injective (fun x : {x : QuiltLabel 0 // true=true}=>x.val) Subtype.val_injective
        exact (div_le_iff₀ (by exact_mod_cast (show 0<Fintype.card (QuiltLabel 0) by rw [quiltLabel_card]; positivity))).mpr
          (by simpa using (show (Fintype.card {x : QuiltLabel 0 // true=true}:ℝ)≤_ by exact_mod_cast h))
      · rw [boxMass,goodProbability_zero _ (by intro l hl; exact hb (List.prefix_nil.mp (of_decide_eq_true hl).2))]
        positivity
    · rw [boxMass,goodProbability_zero _ (by intro l hl; exact ha (List.prefix_nil.mp (of_decide_eq_true hl).1))]
      positivity
  | succ n IH =>
    have hs : 2^n=remainingDepth n+1 := by
      unfold remainingDepth
      have hp : 0 < (2:ℕ)^n := pow_pos (by decide) _
      omega
    rw [boxMass_split]
    by_cases ha : a.length≤remainingDepth n
    · by_cases hb : b.length≤remainingDepth n
      · have hx := (branchX_short n a b ha).trans
          (mul_le_mul_of_nonneg_left (IH [] b) (by positivity))
        have hy := (branchY_short n a b hb).trans
          (mul_le_mul_of_nonneg_left (IH a []) (by positivity))
        simp only [List.length_nil,zero_add,add_zero] at hx hy
        rw [←pow_add] at hx hy
        rw [add_comm b.length a.length] at hy
        linarith
      · have hX := branchX_zero n a b (by omega)
        have hy := (branchY_long n a b (by omega)).trans
          (mul_le_mul_of_nonneg_left (IH a (b.drop (2^n))) (by positivity))
        rw [←pow_add] at hy
        simp only [List.length_drop] at hy
        have he : remainingDepth n+(a.length+(b.length-2^n))+1=a.length+b.length := by omega
        rw [←he,pow_succ,hX,zero_add]
        linarith
    · have hY := branchY_zero n a b (by omega)
      have hx := (branchX_long n a b (by omega)).trans
        (mul_le_mul_of_nonneg_left (IH (a.drop (2^n)) b) (by positivity))
      rw [←pow_add] at hx
      simp only [List.length_drop] at hx
      have he : remainingDepth n+(a.length-2^n+b.length)+1=a.length+b.length := by omega
      rw [←he,pow_succ,hY,add_zero]
      linarith

end
end R466.CD
