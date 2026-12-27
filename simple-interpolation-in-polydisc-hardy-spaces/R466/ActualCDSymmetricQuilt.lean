module

public import R466.ActualCDQuiltGram
public import R466.ActualCDPolydiscAtoms

@[expose] public section

/-! Actual four reflected copies of a small quilt. Including reflections is
essential when using the four analytic orthants of a separately harmonic
test function. -/
namespace R466.CD
noncomputable section
open Classical Complex
open scoped BigOperators ComplexConjugate

abbrev SymQuiltLabel (n:ℕ) := QuiltLabel n × (Fin 2→Bool)
def reflectedCoord (z:ℂ) (b:Bool) : ℂ := if b then conj z else z
def symmetricQuiltNode (ε:ℝ) (n:ℕ) (l:SymQuiltLabel n) (j:Fin 2) : ℂ :=
  reflectedCoord (quiltNode ε (1/4) n l.1 j) (l.2 j)

lemma reflectedCoord_norm (z:ℂ) (b:Bool) : ‖reflectedCoord z b‖=‖z‖ := by cases b <;> simp [reflectedCoord]

lemma symmetricQuilt_disk {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16) (n:ℕ) (l:SymQuiltLabel n) :
    cdDisk (symmetricQuiltNode ε n l) := by
  intro j
  rw [symmetricQuiltNode,reflectedCoord_norm,quiltNode,quiltCoord_norm]
  exact (coordRadius_range hε (by linarith) _).2

lemma symmetricQuilt_weight {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16) (n:ℕ) (l:SymQuiltLabel n) :
    cdWeight (symmetricQuiltNode ε n l)=(ε/2)^2*(2:ℝ)⁻¹^remainingDepth n := by
  unfold cdWeight
  simp_rw [symmetricQuiltNode,reflectedCoord_norm]
  exact quiltNode_equal_weight hε (by linarith) _ n l.1

lemma nodePhase_neg (t:ℝ) : nodePhase (-t)=conj (nodePhase t) := by
  unfold nodePhase
  rw [←Complex.exp_conj]
  congr 1
  simp [map_mul,Complex.conj_I,Complex.conj_ofReal,map_ofNat]

lemma nodePhase_add_one (t:ℝ) : nodePhase (t+1)=nodePhase t := by
  unfold nodePhase
  rw [show Complex.I*((2*Real.pi*(t+1):ℝ):ℂ)=Complex.I*((2*Real.pi*t:ℝ):ℂ)+2*Real.pi*Complex.I by push_cast; ring,
    Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

lemma opposite_phase_chord {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16) (a b:List Bool) :
    1≤‖nodePhase (coordAngle ε (1/4) a)-nodePhase (-(coordAngle ε (1/4) b))‖ := by
  rw [←nodePhase_add_one (-(coordAngle ε (1/4) b))]
  have h : |coordAngle ε (1/4) a-(-(coordAngle ε (1/4) b)+1)|≤1/2 := by
    unfold coordAngle
    apply abs_le.mpr
    constructor
    · nlinarith [mul_nonneg hε.le (bitCenter_in a).1.le,mul_nonneg hε.le (bitCenter_in b).1.le]
    · nlinarith [mul_le_mul_of_nonneg_left (bitCenter_in a).2.le hε.le,
        mul_le_mul_of_nonneg_left (bitCenter_in b).2.le hε.le]
  have hh:=nodePhase_chord_lower h
  apply le_trans _ hh
  unfold coordAngle
  rw [abs_of_nonpos (by
    nlinarith [mul_le_mul_of_nonneg_left (bitCenter_in a).2.le hε.le,
      mul_le_mul_of_nonneg_left (bitCenter_in b).2.le hε.le])]
  nlinarith [mul_le_mul_of_nonneg_left (bitCenter_in a).2.le hε.le,
      mul_le_mul_of_nonneg_left (bitCenter_in b).2.le hε.le]

lemma opposite_coord_denom {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16) (a b:List Bool) :
    1/2≤‖1-conj (quiltCoord ε (1/4) a)*conj (quiltCoord ε (1/4) b)‖ := by
  have hr:=coordRadius_range hε (by linarith) a
  have hs:=coordRadius_range hε (by linarith) b
  have h := unitPhase_denom_sq (r:=coordRadius ε a) (s:=coordRadius ε b)
    (nodePhase_norm (coordAngle ε (1/4) a)) (nodePhase_norm (-(coordAngle ε (1/4) b)))
  rw [nodePhase_neg] at h
  have h' : ‖1-conj (quiltCoord ε (1/4) a)*conj (quiltCoord ε (1/4) b)‖^2 =
      (1-coordRadius ε a*coordRadius ε b)^2+
        coordRadius ε a*coordRadius ε b*‖nodePhase (coordAngle ε (1/4) a)-conj (nodePhase (coordAngle ε (1/4) b))‖^2 := by
    simpa [quiltCoord,map_mul,Complex.conj_ofReal] using h
  have hc := opposite_phase_chord hε hε1 a b
  rw [nodePhase_neg] at hc
  have hrs:1/4≤coordRadius ε a*coordRadius ε b :=
    by nlinarith [mul_le_mul hr.1 hs.1 (by norm_num) (by linarith [hr.1])]
  have hh : (1/2:ℝ)^2≤‖1-conj (quiltCoord ε (1/4) a)*conj (quiltCoord ε (1/4) b)‖^2 := by
    rw [h']
    nlinarith [sq_nonneg (1-coordRadius ε a*coordRadius ε b),
      mul_le_mul hrs (mul_self_le_mul_self (by norm_num) hc) (by norm_num) (mul_nonneg (by linarith [hr.1]) (by linarith [hs.1]))]
  exact le_of_sq_le_sq hh (norm_nonneg _)

def mixedCoordGram (ε:ℝ) (a b:List Bool) (s t:Bool) : ℝ :=
    coordDelta ε a*coordDelta ε b /
      ‖1-conj (reflectedCoord (quiltCoord ε (1/4) a) s)*
        reflectedCoord (quiltCoord ε (1/4) b) t‖^2

lemma mixed_same (ε:ℝ) (a b:List Bool) (s:Bool) :
    mixedCoordGram ε a b s s=coordGramSq ε (1/4) a b := by
  cases s
  · rfl
  · unfold mixedCoordGram coordGramSq reflectedCoord
    simp only [if_true,Complex.conj_conj]
    rw [←norm_conj]
    simp

lemma mixed_denom_band {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16) (a b:List Bool) (s t:Bool) :
    ε*(2:ℝ)⁻¹^coordBand a b/8 ≤
      ‖1-conj (reflectedCoord (quiltCoord ε (1/4) a) s)*reflectedCoord (quiltCoord ε (1/4) b) t‖ := by
  have hsmall : ε*(2:ℝ)⁻¹^coordBand a b/8≤1/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show (2:ℝ)⁻¹^coordBand a b≤1 from pow_le_one₀ (by norm_num) (by norm_num)) hε.le]
  cases s <;> cases t
  · exact coord_denom_band hε (by linarith) _ a b
  · exact hsmall.trans (opposite_coord_denom hε hε1 a b)
  · unfold reflectedCoord
    simp only [if_true,Bool.false_eq_true,if_false,Complex.conj_conj]
    rw [←norm_conj]
    simpa using hsmall.trans (opposite_coord_denom hε hε1 a b)
  · unfold reflectedCoord
    simp only [if_true,Complex.conj_conj]
    rw [←norm_conj]
    simpa using coord_denom_band hε (by linarith) _ a b

lemma mixedCoord_sep {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16) (a b:List Bool) (s t:Bool)
    (hne : a≠b ∨ s≠t) : mixedCoordGram ε a b s t≤8/9 := by
  by_cases h:s=t
  · subst t
    rw [mixed_same]
    have ha : a≠b := hne.resolve_right (fun he=>he rfl)
    by_cases he:a.length=b.length
    · exact coordGramSq_sep_sameDepth hε (by linarith) _ a b he ha
    · exact coordGramSq_sep_differentDepth hε (by linarith) _ a b he
  · have hden : 1/2≤‖1-conj (reflectedCoord (quiltCoord ε (1/4) a) s)*
          reflectedCoord (quiltCoord ε (1/4) b) t‖ := by
      cases s <;> cases t
      · contradiction
      · exact opposite_coord_denom hε hε1 a b
      · unfold reflectedCoord
        simp only [if_true,Bool.false_eq_true,if_false,Complex.conj_conj]
        rw [←norm_conj]
        simpa using opposite_coord_denom hε hε1 a b
      · contradiction
    have ha:=coordDelta_le hε (by linarith) a
    have hb:=coordDelta_le hε (by linarith) b
    unfold mixedCoordGram
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith))).mpr
    nlinarith [mul_le_mul ha hb (coordDelta_pos hε b).le (by norm_num),
      mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2) hden]

lemma mixedCoord_band_bound {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16) (a b:List Bool) (s t:Bool) :
    mixedCoordGram ε a b s t≤16*bitLength a*bitLength b*(2:ℝ)^(2*coordBand a b) := by
  have h:=mixed_denom_band hε hε1 a b s t
  have h0 : 0<ε*(2:ℝ)⁻¹^coordBand a b/8 := by positivity
  have hb : 0≤coordDelta ε a*coordDelta ε b := by positivity [coordDelta_pos hε a,coordDelta_pos hε b]
  calc
    _ ≤ (coordDelta ε a*coordDelta ε b)/(ε*(2:ℝ)⁻¹^coordBand a b/8)^2 :=
      div_le_div_of_nonneg_left hb (sq_pos_of_pos h0) (pow_le_pow_left₀ h0.le h 2)
    _ = _ := by
      unfold coordDelta
      rw [pow_mul,inv_pow]
      field_simp [hε.ne']
      ring_nf
      rw [mul_comm (coordBand a b) 2,pow_mul]
      norm_num

lemma symGram_factor {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16) (n:ℕ) (l m:SymQuiltLabel n) :
    cdGramSq (symmetricQuiltNode ε n l) (symmetricQuiltNode ε n m) =
      mixedCoordGram ε (bitCell n l.1).1 (bitCell n m.1).1 (l.2 0) (m.2 0) *
      mixedCoordGram ε (bitCell n l.1).2 (bitCell n m.1).2 (l.2 1) (m.2 1) := by
  unfold cdGramSq cdWeight cdDenom
  simp only [Fin.prod_univ_two,symmetricQuiltNode,reflectedCoord_norm,quiltNode,quiltWord,if_true,
    show (1:Fin 2)≠0 by decide,if_false,
    quiltCoord_weight hε (by linarith : ε≤1/4)]
  unfold mixedCoordGram
  rw [mul_pow]
  ring

theorem symmetricQuilt_gram_row {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16) (n:ℕ) (l:SymQuiltLabel n) :
    (∑m:SymQuiltLabel n,cdGramSq (symmetricQuiltNode ε n l) (symmetricQuiltNode ε n m))≤65536 := by
  rw [Fintype.sum_prod_type_right]
  have h := fun s : Fin 2→Bool => quilt_gram_rows_from_band_bound n l.1
    (fun m=>cdGramSq (symmetricQuiltNode ε n l) (symmetricQuiltNode ε n (m,s))) (by
      intro m
      rw [symGram_factor hε hε1]
      unfold quiltCellMass
      apply (mul_le_mul (mixedCoord_band_bound hε hε1 _ _ _ _)
        (mixedCoord_band_bound hε hε1 _ _ _ _)
        (by unfold mixedCoordGram; positivity [coordDelta_pos hε (bitCell n l.1).2,coordDelta_pos hε (bitCell n m).2])
        (by positivity [bitLength_pos (bitCell n l.1).1,bitLength_pos (bitCell n m).1])).trans_eq
      ring)
  calc
    _ ≤ ∑s:Fin 2→Bool,(16384:ℝ) := Finset.sum_le_sum fun s _=>h s
    _ = _ := by norm_num [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

set_option maxHeartbeats 1500000 in
theorem symmetricQuilt_sep {ε:ℝ} (hε:0<ε) (hε1:ε≤1/16) (n:ℕ)
    {l m:SymQuiltLabel n} (hne:l≠m) :
    cdGramSq (symmetricQuiltNode ε n l) (symmetricQuiltNode ε n m)≤8/9 := by
  have h : (bitCell n l.1).1≠(bitCell n m.1).1 ∨ l.2 0≠m.2 0 ∨
      (bitCell n l.1).2≠(bitCell n m.1).2 ∨ l.2 1≠m.2 1 := by
    by_contra hh
    push_neg at hh
    have h1:=bitCell_injective n (Prod.ext hh.1 hh.2.2.1)
    have h2:l.2=m.2:=by
      funext j
      fin_cases j
      · change l.2 0=m.2 0
        exact hh.2.1
      · change l.2 1=m.2 1
        exact hh.2.2.2
    exact hne (Prod.ext h1 h2)
  have hle : ∀ a b s t,mixedCoordGram ε a b s t≤1 := by
    intro a b s t
    by_cases he:s=t
    · subst t; rw [mixed_same]; exact coordGramSq_le_one hε (by linarith) _ a b
    · exact (mixedCoord_sep hε hε1 a b s t (Or.inr he)).trans (by norm_num)
  have hn : ∀a b s t,0≤ mixedCoordGram ε a b s t := by
    intro a b s t; unfold mixedCoordGram; positivity [coordDelta_pos hε a,coordDelta_pos hε b]
  rw [symGram_factor hε hε1]
  rcases h with h|h|h|h
  · have hh:=mul_le_mul (mixedCoord_sep hε hε1 (bitCell n l.1).1 (bitCell n m.1).1 (l.2 0) (m.2 0) (Or.inl h)) (hle (bitCell n l.1).2 (bitCell n m.1).2 (l.2 1) (m.2 1))
        (hn (bitCell n l.1).2 (bitCell n m.1).2 (l.2 1) (m.2 1)) (by norm_num : 0≤(8:ℝ)/9)
    simpa using hh
  · have hh:=mul_le_mul (mixedCoord_sep hε hε1 (bitCell n l.1).1 (bitCell n m.1).1 (l.2 0) (m.2 0) (Or.inr h)) (hle (bitCell n l.1).2 (bitCell n m.1).2 (l.2 1) (m.2 1))
        (hn (bitCell n l.1).2 (bitCell n m.1).2 (l.2 1) (m.2 1)) (by norm_num : 0≤(8:ℝ)/9)
    simpa using hh
  · have hh:=mul_le_mul (hle (bitCell n l.1).1 (bitCell n m.1).1 (l.2 0) (m.2 0)) (mixedCoord_sep hε hε1 (bitCell n l.1).2 (bitCell n m.1).2 (l.2 1) (m.2 1) (Or.inl h))
        (hn (bitCell n l.1).2 (bitCell n m.1).2 (l.2 1) (m.2 1)) (by norm_num : 0≤(1:ℝ))
    simpa using hh
  · have hh:=mul_le_mul (hle (bitCell n l.1).1 (bitCell n m.1).1 (l.2 0) (m.2 0)) (mixedCoord_sep hε hε1 (bitCell n l.1).2 (bitCell n m.1).2 (l.2 1) (m.2 1) (Or.inr h))
        (hn (bitCell n l.1).2 (bitCell n m.1).2 (l.2 1) (m.2 1)) (by norm_num : 0≤(1:ℝ))
    simpa using hh

end
end R466.CD
