module

public import R466.ActualCDQuiltLiteralBox

@[expose] public section

/-! Actual complex nodes with exactly equal products of the two Hardy
weights. Their angular centers are those of the genuine dyadic quilt.
The radial normalization is sqrt(1-ε|I|/2), not 1-ε|I|. -/
namespace R466.CD
noncomputable section
open Classical Complex Set
open scoped BigOperators ComplexConjugate

def nodePhase (t : ℝ) : ℂ := Complex.exp (Complex.I*((2*Real.pi*t:ℝ):ℂ))

lemma nodePhase_norm (t:ℝ) : ‖nodePhase t‖=1 := by unfold nodePhase; exact Complex.norm_exp_I_mul_ofReal _

lemma nodePhase_eq_circle (t : ℝ) :
    nodePhase t=(AddCircle.toCircle (t:AddCircle (1:ℝ)):ℂ) := by
  rw [←AddCircle.fourier_one,AddCircle.fourier_coe_apply]
  unfold nodePhase
  congr 1
  push_cast
  ring

lemma nodePhase_chord (x y : ℝ) :
    ‖nodePhase x-nodePhase y‖=2*|Real.sin (Real.pi*(x-y))| := by
  have he : nodePhase x=nodePhase y*nodePhase (x-y) := by
    unfold nodePhase
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he,show nodePhase y*nodePhase (x-y)-nodePhase y=nodePhase y*(nodePhase (x-y)-1) by ring,
    norm_mul,nodePhase_norm,one_mul,nodePhase,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  ring_nf

lemma nodePhase_chord_lower {x y : ℝ} (hxy : |x-y|≤1/2) :
    4*|x-y|≤‖nodePhase x-nodePhase y‖ := by
  rw [nodePhase_chord]
  have h := Real.mul_abs_le_abs_sin (x:=Real.pi*(x-y)) (by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos])
  rw [abs_mul,abs_of_pos Real.pi_pos] at h
  have he : 2/Real.pi*(Real.pi*|x-y|)=2*|x-y| := by field_simp [Real.pi_pos.ne']
  rw [he] at h
  linarith

def coordDelta (ε : ℝ) (a : List Bool) : ℝ := ε*bitLength a/2

def coordRadius (ε : ℝ) (a : List Bool) : ℝ := Real.sqrt (1-coordDelta ε a)

def coordAngle (ε θ : ℝ) (a : List Bool) : ℝ := θ+ε*bitCenter a

def quiltCoord (ε θ : ℝ) (a : List Bool) : ℂ :=
  (coordRadius ε a:ℂ)*nodePhase (coordAngle ε θ a)

lemma coordDelta_pos {ε:ℝ} (hε:0<ε) (a:List Bool) : 0<coordDelta ε a := by
  unfold coordDelta
  have := bitLength_pos a
  positivity

lemma coordDelta_le {ε:ℝ} (hε:0<ε) (hε1:ε≤1/4) (a:List Bool) :
    coordDelta ε a≤1/8 := by
  unfold coordDelta
  have h := bitLength_le_one a
  nlinarith [mul_le_mul_of_nonneg_left h hε.le]

lemma coordRadius_sq {ε:ℝ} (hε:0<ε) (hε1:ε≤1/4) (a:List Bool) :
    coordRadius ε a^2=1-coordDelta ε a := by
  exact Real.sq_sqrt (by linarith [coordDelta_le hε hε1 a])

lemma coordRadius_range {ε:ℝ} (hε:0<ε) (hε1:ε≤1/4) (a:List Bool) :
    (1:ℝ)/2≤coordRadius ε a ∧ coordRadius ε a<1 := by
  have h0 : 0≤coordRadius ε a := Real.sqrt_nonneg _
  have hs := coordRadius_sq hε hε1 a
  have hp := coordDelta_pos hε a
  have hl := coordDelta_le hε hε1 a
  constructor <;> nlinarith

lemma quiltCoord_norm (ε θ : ℝ) (a : List Bool) :
    ‖quiltCoord ε θ a‖=coordRadius ε a := by
  rw [quiltCoord,norm_mul,nodePhase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (Real.sqrt_nonneg _)

lemma quiltCoord_weight {ε:ℝ} (hε:0<ε) (hε1:ε≤1/4) (θ:ℝ) (a:List Bool) :
    1-‖quiltCoord ε θ a‖^2=coordDelta ε a := by
  rw [quiltCoord_norm,coordRadius_sq hε hε1]
  ring

def quiltWord (n : ℕ) (l : QuiltLabel n) (j : Fin 2) : List Bool :=
  if j=0 then (bitCell n l).1 else (bitCell n l).2

def quiltNode (ε θ : ℝ) (n : ℕ) (l : QuiltLabel n) (j : Fin 2) : ℂ :=
  quiltCoord ε θ (quiltWord n l j)

theorem quiltNode_equal_weight {ε:ℝ} (hε:0<ε) (hε1:ε≤1/4) (θ:ℝ) (n:ℕ) (l:QuiltLabel n) :
    (∏j:Fin 2,(1-‖quiltNode ε θ n l j‖^2)) = (ε/2)^2*(2:ℝ)⁻¹^remainingDepth n := by
  rw [Fin.prod_univ_two]
  simp only [quiltNode,quiltWord,if_true,show (1:Fin 2)≠0 by decide,if_false]
  rw [quiltCoord_weight hε hε1,quiltCoord_weight hε hε1]
  unfold coordDelta bitLength
  rw [←bitCell_totalLength n l,pow_add]
  ring

lemma unitPhase_denom_sq {r s:ℝ} {u v:ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖1-conj ((r:ℂ)*u)*((s:ℂ)*v)‖^2 =
      (1-r*s)^2+r*s*‖u-v‖^2 := by
  have hu' : u.re^2+u.im^2=1 := by
    rw [pow_two,pow_two,←Complex.normSq_apply,Complex.normSq_eq_norm_sq,hu]; norm_num
  have hv' : v.re^2+v.im^2=1 := by
    rw [pow_two,pow_two,←Complex.normSq_apply,Complex.normSq_eq_norm_sq,hv]; norm_num
  simp_rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_re,Complex.conj_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  linear_combination
    ((r*s)^2*(v.re^2+v.im^2)-r*s)*(hu') +
    ((r*s)^2-r*s)*(hv')

lemma coord_denom_radial {ε:ℝ} (hε:0<ε) (hε1:ε≤1/4) (θ:ℝ) (a b:List Bool) :
    (coordDelta ε a+coordDelta ε b)/2 ≤
      ‖1-conj (quiltCoord ε θ a)*quiltCoord ε θ b‖ := by
  let r := coordRadius ε a
  let s := coordRadius ε b
  have hr := coordRadius_range hε hε1 a
  have hs := coordRadius_range hε hε1 b
  have hR := coordRadius_sq hε hε1 a
  have hS := coordRadius_sq hε hε1 b
  have h := unitPhase_denom_sq (r:=r) (s:=s)
    (nodePhase_norm (coordAngle ε θ a)) (nodePhase_norm (coordAngle ε θ b))
  change ‖1-conj (quiltCoord ε θ a)*quiltCoord ε θ b‖^2 =
    (1-r*s)^2+r*s*‖nodePhase (coordAngle ε θ a)-nodePhase (coordAngle ε θ b)‖^2 at h
  have hr' : 0 ≤ r := by dsimp [r]; linarith [hr.1]
  have hs' : 0 ≤ s := by dsimp [s]; linarith [hs.1]
  have hrs : r*s≤1 := by
    exact (mul_le_mul hr.2.le hs.2.le hs' zero_le_one).trans_eq (by ring)
  have H : (coordDelta ε a+coordDelta ε b)/2≤1-r*s := by
    dsimp [r,s]
    nlinarith [sq_nonneg (coordRadius ε a-coordRadius ε b)]
  have H' : (1-r*s)^2≤‖1-conj (quiltCoord ε θ a)*quiltCoord ε θ b‖^2 := by
    rw [h]
    exact le_add_of_nonneg_right (by positivity)
  exact H.trans (le_of_sq_le_sq H' (norm_nonneg _))

lemma coord_denom_angle {ε:ℝ} (hε:0<ε) (hε1:ε≤1/4) (θ:ℝ) (a b:List Bool) :
    2*ε*|bitCenter a-bitCenter b| ≤
      ‖1-conj (quiltCoord ε θ a)*quiltCoord ε θ b‖ := by
  let r := coordRadius ε a
  let s := coordRadius ε b
  have hr := coordRadius_range hε hε1 a
  have hs := coordRadius_range hε hε1 b
  have h := unitPhase_denom_sq (r:=r) (s:=s)
    (nodePhase_norm (coordAngle ε θ a)) (nodePhase_norm (coordAngle ε θ b))
  change ‖1-conj (quiltCoord ε θ a)*quiltCoord ε θ b‖^2 =
    (1-r*s)^2+r*s*‖nodePhase (coordAngle ε θ a)-nodePhase (coordAngle ε θ b)‖^2 at h
  have hdist : |coordAngle ε θ a-coordAngle ε θ b|=ε*|bitCenter a-bitCenter b| := by
    unfold coordAngle
    rw [show θ+ε*bitCenter a-(θ+ε*bitCenter b)=ε*(bitCenter a-bitCenter b) by ring,
        abs_mul,abs_of_pos hε]
  have hd : |bitCenter a-bitCenter b|≤1 := abs_le.mpr
    ⟨by linarith [(bitCenter_in a).1,(bitCenter_in b).2],
      by linarith [(bitCenter_in b).1,(bitCenter_in a).2]⟩
  have hphase := nodePhase_chord_lower (x:=coordAngle ε θ a) (y:=coordAngle ε θ b)
    (by rw [hdist]; nlinarith [mul_le_mul_of_nonneg_left hd hε.le])
  rw [hdist] at hphase
  have hrs : 1/4≤r*s := by
    dsimp [r,s]
    nlinarith [mul_le_mul hr.1 hs.1 (by norm_num) (by linarith [hr.1])]
  have hsq : (2*ε*|bitCenter a-bitCenter b|)^2 ≤
      ‖1-conj (quiltCoord ε θ a)*quiltCoord ε θ b‖^2 := by
    calc
      _ ≤ (1/4)*‖nodePhase (coordAngle ε θ a)-nodePhase (coordAngle ε θ b)‖^2 := by
        nlinarith [mul_self_le_mul_self (by positivity : 0≤4*(ε*|bitCenter a-bitCenter b|)) hphase]
      _ ≤ r*s*‖nodePhase (coordAngle ε θ a)-nodePhase (coordAngle ε θ b)‖^2 :=
        mul_le_mul_of_nonneg_right hrs (sq_nonneg _)
      _ ≤ _ := by rw [h]; linarith [sq_nonneg (1-r*s)]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

end
end R466.CD
