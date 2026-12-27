module

public import R466.ActualCDQuiltNodes
public import R466.ActualCDQuiltLocalMass

@[expose] public section

/-! Uniform actual normalized Szegő Gram square-sum and weak separation
for the equal-weight quilt nodes. -/
namespace R466.CD
noncomputable section
open Classical Complex Set MeasureTheory
open scoped BigOperators ENNReal ComplexConjugate

def coordGramSq (ε θ : ℝ) (a b : List Bool) : ℝ :=
  coordDelta ε a*coordDelta ε b / ‖1-conj (quiltCoord ε θ a)*quiltCoord ε θ b‖^2

def quiltGramSq (ε θ : ℝ) (n : ℕ) (l m : QuiltLabel n) : ℝ :=
  coordGramSq ε θ (bitCell n l).1 (bitCell n m).1 *
  coordGramSq ε θ (bitCell n l).2 (bitCell n m).2

lemma coordGramSq_nonneg {ε:ℝ} (hε:0<ε) (θ:ℝ) (a b:List Bool) :
    0≤coordGramSq ε θ a b := by unfold coordGramSq; positivity [coordDelta_pos hε a,coordDelta_pos hε b]

lemma coordGramSq_le_one {ε:ℝ} (hε:0<ε) (hε1:ε≤1/4) (θ:ℝ) (a b:List Bool) :
    coordGramSq ε θ a b≤1 := by
  have h := coord_denom_radial hε hε1 θ a b
  have ha:=coordDelta_pos hε a
  have hb:=coordDelta_pos hε b
  unfold coordGramSq
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0<‖1-conj (quiltCoord ε θ a)*quiltCoord ε θ b‖))).mpr
  nlinarith [sq_nonneg (coordDelta ε a-coordDelta ε b),
    mul_self_le_mul_self (by positivity : 0≤(coordDelta ε a+coordDelta ε b)/2) h]

lemma length_delta_ratio {ε:ℝ} (hε:0<ε) {a b:List Bool} (h:a.length<b.length) :
    2*coordDelta ε b≤coordDelta ε a := by
  have h' : bitLength b≤bitLength a/2 := by
    unfold bitLength
    have he:=(pow_le_pow_iff_right_of_lt_one₀ (show (0:ℝ)<2⁻¹ by norm_num) (show (2:ℝ)⁻¹<1 by norm_num)).mpr (show a.length+1≤b.length by omega)
    rw [pow_succ] at he
    simpa [div_eq_mul_inv] using he
  unfold coordDelta
  nlinarith [mul_le_mul_of_nonneg_left h' hε.le]

lemma coordGramSq_sep_differentDepth {ε:ℝ} (hε:0<ε) (hε1:ε≤1/4) (θ:ℝ)
    (a b:List Bool) (h:a.length≠b.length) : coordGramSq ε θ a b≤8/9 := by
  have hd:=coord_denom_radial hε hε1 θ a b
  have ha:=coordDelta_pos hε a
  have hb:=coordDelta_pos hε b
  have H : 9*coordDelta ε a*coordDelta ε b ≤ 2*(coordDelta ε a+coordDelta ε b)^2 := by
    rcases lt_or_gt_of_ne h with hab|hba
    · have hh := length_delta_ratio hε hab
      nlinarith [mul_nonneg (show 0≤2*coordDelta ε a-coordDelta ε b by linarith)
        (show 0≤coordDelta ε a-2*coordDelta ε b by linarith)]
    · have hh := length_delta_ratio hε hba
      nlinarith [mul_nonneg (show 0≤2*coordDelta ε b-coordDelta ε a by linarith)
        (show 0≤coordDelta ε b-2*coordDelta ε a by linarith)]
  unfold coordGramSq
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0<‖1-conj (quiltCoord ε θ a)*quiltCoord ε θ b‖))).mpr
  nlinarith [mul_self_le_mul_self (by positivity : 0≤(coordDelta ε a+coordDelta ε b)/2) hd]

lemma coordGramSq_sep_sameDepth {ε:ℝ} (hε:0<ε) (hε1:ε≤1/4) (θ:ℝ)
    (a b:List Bool) (h:a.length=b.length) (hne:a≠b) : coordGramSq ε θ a b≤8/9 := by
  have hd:=coord_denom_angle hε hε1 θ a b
  have hc:=bitCenter_sep_of_equal_depth h hne
  have hD : 4*coordDelta ε a≤‖1-conj (quiltCoord ε θ a)*quiltCoord ε θ b‖ := by
    unfold coordDelta
    nlinarith [mul_le_mul_of_nonneg_left hc hε.le]
  have ha:=coordDelta_pos hε a
  have he : coordDelta ε b=coordDelta ε a := by simp [coordDelta,bitLength,h]
  unfold coordGramSq
  rw [he]
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0<‖1-conj (quiltCoord ε θ a)*quiltCoord ε θ b‖))).mpr
  nlinarith [mul_self_le_mul_self (by positivity : 0≤4*coordDelta ε a) hD]

theorem actual_quilt_weak_separation {ε:ℝ} (hε:0<ε) (hε1:ε≤1/4) (θ:ℝ) (n:ℕ)
    {l m:QuiltLabel n} (hne:l≠m) : quiltGramSq ε θ n l m≤8/9 := by
  have hneq : (bitCell n l).1≠(bitCell n m).1 ∨ (bitCell n l).2≠(bitCell n m).2 := by
    by_contra h
    push_neg at h
    exact hne (bitCell_injective n (Prod.ext h.1 h.2))
  have hsep : ∀ a b:List Bool,a≠b→coordGramSq ε θ a b≤8/9 := by
    intro a b h
    by_cases hd:a.length=b.length
    · exact coordGramSq_sep_sameDepth hε hε1 θ a b hd h
    · exact coordGramSq_sep_differentDepth hε hε1 θ a b hd
  unfold quiltGramSq
  rcases hneq with h|h
  · calc
      _ ≤ (8/9)*1 := mul_le_mul (hsep _ _ h) (coordGramSq_le_one hε hε1 θ _ _)
          (coordGramSq_nonneg hε θ _ _) (by norm_num)
      _ = _ := by ring
  · calc
      _ ≤ 1*(8/9) := mul_le_mul (coordGramSq_le_one hε hε1 θ _ _) (hsep _ _ h)
          (coordGramSq_nonneg hε θ _ _) zero_le_one
      _ = _ := by ring

def coordGap (a b : List Bool) : ℝ :=
  max (bitLength a) (max (bitLength b) |bitCenter a-bitCenter b|)

lemma coordGap_le_one (a b : List Bool) : coordGap a b≤1 := by
  unfold coordGap
  apply max_le (bitLength_le_one a)
  apply max_le (bitLength_le_one b)
  exact abs_le.mpr ⟨by linarith [(bitCenter_in a).1,(bitCenter_in b).2],
    by linarith [(bitCenter_in a).2,(bitCenter_in b).1]⟩

def coordBand (a b : List Bool) : ℕ :=
  Nat.findGreatest (fun k=>coordGap a b≤(2:ℝ)⁻¹^k) a.length

lemma coordBand_le (a b : List Bool) : coordBand a b≤a.length := Nat.findGreatest_le _
lemma coordBand_upper (a b : List Bool) : coordGap a b≤(2:ℝ)⁻¹^coordBand a b := by
  exact Nat.findGreatest_spec (P:=fun k=>coordGap a b≤(2:ℝ)⁻¹^k) (m:=0) (Nat.zero_le _) (by simpa using coordGap_le_one a b)

lemma coordBand_lower (a b : List Bool) : (2:ℝ)⁻¹^coordBand a b/2 ≤ coordGap a b := by
  by_cases h:coordBand a b=a.length
  · rw [h]
    have hp : 0≤(2:ℝ)⁻¹^a.length := by positivity
    exact (show (2:ℝ)⁻¹^a.length/2≤bitLength a by unfold bitLength; linarith).trans (le_max_left _ _)
  · have h' : coordBand a b+1≤a.length := by have := coordBand_le a b; omega
    have hh := Nat.findGreatest_is_greatest
      (P:=fun k=>coordGap a b≤(2:ℝ)⁻¹^k) (n:=a.length)
      (k:=coordBand a b+1) (Nat.lt_succ_self _) h'
    exact (by
      rw [pow_succ,←div_eq_mul_inv] at hh
      exact le_of_lt (lt_of_not_ge hh))

lemma coord_denom_band {ε:ℝ} (hε:0<ε) (hε1:ε≤1/4) (θ:ℝ) (a b:List Bool) :
    ε*(2:ℝ)⁻¹^coordBand a b/8 ≤ ‖1-conj (quiltCoord ε θ a)*quiltCoord ε θ b‖ := by
  have hR:=coord_denom_radial hε hε1 θ a b
  have hA:=coord_denom_angle hε hε1 θ a b
  have hd:=coordBand_lower a b
  have H : ε*coordGap a b/4≤‖1-conj (quiltCoord ε θ a)*quiltCoord ε θ b‖ := by
    unfold coordGap
    rcases le_total (bitLength a) (max (bitLength b) |bitCenter a-bitCenter b|) with h|h
    · rw [max_eq_right h]
      rcases le_total (bitLength b) |bitCenter a-bitCenter b| with h'|h'
      · rw [max_eq_right h']; nlinarith [mul_nonneg hε.le (abs_nonneg (bitCenter a-bitCenter b))]
      · rw [max_eq_left h']; unfold coordDelta at hR
        nlinarith [mul_nonneg hε.le (bitLength_pos a).le]
    · rw [max_eq_left h]; unfold coordDelta at hR
      nlinarith [mul_nonneg hε.le (bitLength_pos b).le]
  exact (by nlinarith [mul_le_mul_of_nonneg_left hd hε.le] :
    ε*(2:ℝ)⁻¹^coordBand a b/8≤ε*coordGap a b/4).trans H

def quiltCellMass (n:ℕ) (l:QuiltLabel n) : ℝ :=
  bitLength (bitCell n l).1*bitLength (bitCell n l).2

lemma quiltCellMass_area (n:ℕ) (l:QuiltLabel n) :
    ENNReal.ofReal (quiltCellMass n l)=volume (realQuiltCell n l) := by
  rw [realQuiltCell,cellArea]
  unfold quiltCellMass bitLength
  rw [pow_add]

lemma quiltLocal_real (n k j:ℕ) (A:Finset (QuiltLabel n)) (x y:ℝ)
    (hA : ∀ l∈A,bitLength (bitCell n l).1 ≤ (2:ℝ)⁻¹^k ∧
      bitLength (bitCell n l).2 ≤ (2:ℝ)⁻¹^j ∧
      |bitCenter (bitCell n l).1-x|≤(2:ℝ)⁻¹^k ∧
      |bitCenter (bitCell n l).2-y|≤(2:ℝ)⁻¹^j) :
    (∑l∈A,quiltCellMass n l)≤16*(2:ℝ)⁻¹^k*(2:ℝ)⁻¹^j := by
  have h:=realQuilt_local_mass n k j A x y hA
  simp_rw [←quiltCellMass_area] at h
  rw [←ENNReal.ofReal_sum_of_nonneg (fun l _=>by unfold quiltCellMass; positivity [bitLength_pos (bitCell n l).1,bitLength_pos (bitCell n l).2])] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

lemma quiltGram_band_bound {ε:ℝ} (hε:0<ε) (hε1:ε≤1/4) (θ:ℝ) (n:ℕ) (l m:QuiltLabel n) :
    quiltGramSq ε θ n l m ≤ 256*quiltCellMass n l*quiltCellMass n m*
      (2:ℝ)^(2*coordBand (bitCell n l).1 (bitCell n m).1)*
      (2:ℝ)^(2*coordBand (bitCell n l).2 (bitCell n m).2) := by
  have coord (a b:List Bool) : coordGramSq ε θ a b ≤
      16*bitLength a*bitLength b*(2:ℝ)^(2*coordBand a b) := by
    have h:=coord_denom_band hε hε1 θ a b
    have h0 : 0<ε*(2:ℝ)⁻¹^coordBand a b/8 := by positivity
    have hb : 0≤coordDelta ε a*coordDelta ε b := by positivity [coordDelta_pos hε a,coordDelta_pos hε b]
    calc
      _ ≤ (coordDelta ε a*coordDelta ε b)/(ε*(2:ℝ)⁻¹^coordBand a b/8)^2 :=
        div_le_div_of_nonneg_left hb (sq_pos_of_pos h0) (by simpa [pow_two] using mul_self_le_mul_self h0.le h)
      _ = _ := by
        unfold coordDelta
        rw [inv_pow,show 2*coordBand a b=coordBand a b+coordBand a b by omega,pow_add]
        field_simp [hε.ne'] <;> ring
  unfold quiltGramSq quiltCellMass
  calc
    _ ≤ (16*bitLength (bitCell n l).1*bitLength (bitCell n m).1*
        (2:ℝ)^(2*coordBand (bitCell n l).1 (bitCell n m).1))*
       (16*bitLength (bitCell n l).2*bitLength (bitCell n m).2*
        (2:ℝ)^(2*coordBand (bitCell n l).2 (bitCell n m).2)) :=
      mul_le_mul (coord _ _) (coord _ _) (coordGramSq_nonneg hε θ _ _) (by positivity [bitLength_pos (bitCell n l).1,bitLength_pos (bitCell n m).1])
    _ = _ := by ring

/-- Uniform genuine square-Gram row bound, derived from the actual dyadic
window masses. The constant is independent of all quilt depths and scaling. -/
theorem quilt_gram_rows_from_band_bound (n:ℕ) (l:QuiltLabel n) (G : QuiltLabel n→ℝ)
    (hBand : ∀m,G m≤256*quiltCellMass n l*quiltCellMass n m*
      (2:ℝ)^(2*coordBand (bitCell n l).1 (bitCell n m).1)*
      (2:ℝ)^(2*coordBand (bitCell n l).2 (bitCell n m).2)) :
    (∑m:QuiltLabel n,G m)≤16384 := by
  let a:List Bool:=(bitCell n l).1
  let b:List Bool:=(bitCell n l).2
  let f (m:QuiltLabel n) := (coordBand a (bitCell n m).1,coordBand b (bitCell n m).2)
  let I := (Finset.range (a.length+1)) ×ˢ (Finset.range (b.length+1))
  have hf : ((Finset.univ:Finset (QuiltLabel n)):Set (QuiltLabel n)).MapsTo f I := by
    intro m hm
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by change coordBand a (bitCell n m).1<a.length+1; have :=coordBand_le a (bitCell n m).1;omega),
      Finset.mem_range.mpr (by change coordBand b (bitCell n m).2<b.length+1; have:=coordBand_le b (bitCell n m).2;omega)⟩
  have hrow : ∀q∈I, (∑m∈Finset.univ.filter (fun m=>f m=q),G m) ≤
      4096*quiltCellMass n l*(2:ℝ)^q.1*2^q.2 := by
    intro q hq
    let A:=Finset.univ.filter (fun m:QuiltLabel n=>f m=q)
    have hA : ∀m∈A,bitLength (bitCell n m).1≤(2:ℝ)⁻¹^q.1 ∧
        bitLength (bitCell n m).2≤(2:ℝ)⁻¹^q.2 ∧
        |bitCenter (bitCell n m).1-bitCenter a|≤(2:ℝ)⁻¹^q.1 ∧
        |bitCenter (bitCell n m).2-bitCenter b|≤(2:ℝ)⁻¹^q.2 := by
      intro m hm
      have he := (Finset.mem_filter.mp hm).2
      have h1 := coordBand_upper a (bitCell n m).1
      have h2 := coordBand_upper b (bitCell n m).2
      have hek := congrArg Prod.fst he
      have hej := congrArg Prod.snd he
      change coordBand a (bitCell n m).1=q.1 at hek
      change coordBand b (bitCell n m).2=q.2 at hej
      rw [hek,coordGap] at h1
      rw [hej,coordGap] at h2
      exact ⟨(le_max_left _ _).trans ((le_max_right _ _).trans h1),
        (le_max_left _ _).trans ((le_max_right _ _).trans h2),
        by rw [abs_sub_comm]; exact (le_max_right _ _).trans ((le_max_right _ _).trans h1),
        by rw [abs_sub_comm]; exact (le_max_right _ _).trans ((le_max_right _ _).trans h2)⟩
    have hmass := quiltLocal_real n q.1 q.2 A (bitCenter a) (bitCenter b) hA
    have hcoef : 0≤256*quiltCellMass n l*(2:ℝ)^(2*q.1)*2^(2*q.2) := by
      unfold quiltCellMass; positivity [bitLength_pos (bitCell n l).1,bitLength_pos (bitCell n l).2]
    calc
      _ ≤ ∑m∈A,(256*quiltCellMass n l*(2:ℝ)^(2*q.1)*2^(2*q.2))*quiltCellMass n m := by
        apply Finset.sum_le_sum
        intro m hm
        have he := (Finset.mem_filter.mp hm).2
        have h := hBand m
        have h1:=congrArg Prod.fst he
        have h2:=congrArg Prod.snd he
        change coordBand (bitCell n l).1 (bitCell n m).1=q.1 at h1
        change coordBand (bitCell n l).2 (bitCell n m).2=q.2 at h2
        rw [h1,h2] at h
        convert h using 1; ring
      _ ≤ _ := by
        rw [←Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left hmass hcoef).trans_eq ?_
        rw [show 2*q.1=q.1+q.1 by omega,show 2*q.2=q.2+q.2 by omega,pow_add,pow_add,inv_pow,inv_pow]
        field_simp <;> ring
  have geom : ∀d:ℕ,∑i∈Finset.range (d+1),(2:ℝ)^i≤2^(d+1) := by
    intro d
    induction d with
    | zero=>norm_num
    | succ d IH=>rw [Finset.sum_range_succ,pow_succ (2:ℝ) (d+1)]; linarith
  calc
    _ = ∑q∈I,∑m∈Finset.univ.filter (fun m=>f m=q),G m :=
      (Finset.sum_fiberwise_of_maps_to hf G).symm
    _ ≤ ∑q∈I,4096*quiltCellMass n l*(2:ℝ)^q.1*2^q.2 := Finset.sum_le_sum hrow
    _ = 4096*quiltCellMass n l*(∑i∈Finset.range (a.length+1),(2:ℝ)^i)*
        (∑j∈Finset.range (b.length+1),(2:ℝ)^j) := by
      unfold I
      rw [Finset.sum_product]
      simp only [Prod.fst,Prod.snd]
      calc
        _ = ∑i∈Finset.range (a.length+1),(4096*quiltCellMass n l*(2:ℝ)^i)*
            (∑j∈Finset.range (b.length+1),(2:ℝ)^j) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
        _ = _ := by rw [←Finset.sum_mul,←Finset.mul_sum]
    _ ≤ 4096*quiltCellMass n l*2^(a.length+1)*2^(b.length+1) := by
      have hC : 0≤4096*quiltCellMass n l := by unfold quiltCellMass; positivity [bitLength_pos (bitCell n l).1,bitLength_pos (bitCell n l).2]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (geom a.length) hC) (geom b.length)
        (Finset.sum_nonneg fun _ _=>by positivity) (by positivity)
    _ = _ := by
      unfold quiltCellMass bitLength a b
      rw [inv_pow,inv_pow,pow_succ,pow_succ]
      field_simp
      <;> ring

theorem actual_quilt_gram_row {ε:ℝ} (hε:0<ε) (hε1:ε≤1/4) (θ:ℝ) (n:ℕ) (l:QuiltLabel n) :
    (∑m:QuiltLabel n,quiltGramSq ε θ n l m)≤16384 :=
  quilt_gram_rows_from_band_bound n l (quiltGramSq ε θ n l) (quiltGram_band_bound hε hε1 θ n l)

end
end R466.CD
