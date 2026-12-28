module

public import R533.SignCharacters
public import R533.PhaseOperators

@[expose] public section

/-! The real sign upper bound for the two spectra in version 2, Section 10. -/

noncomputable section
namespace R533.Phase

open ComplexConjugate

private def coordinate (ε : ℝ) (z : ℂ) : ℝ := z.re - ε * z.im

private theorem average_power (ε : ℝ) (z : ℂ) (n : ℕ) :
    let u : ℂ := ⟨1, ε⟩
    (u * z ^ n + conj u * (conj z) ^ n) / 2 = (coordinate ε (z ^ n) : ℂ) := by
  dsimp only
  rw [← map_pow, ← map_mul, Complex.add_conj, Complex.ofReal_mul]
  simp only [coordinate, Complex.mul_re, one_mul]
  push_cast
  ring

private theorem mean_eval (k : ℕ) (a b c d : ℂ) (ε : ℝ) (z : ℂ) :
    realSymmetricCombo (eval k a b c d) ⟨1, ε⟩ z =
      a + (coordinate ε (z ^ k) : ℂ) * b + (coordinate ε (z ^ 3) : ℂ) * c +
        (coordinate ε (z ^ 6) : ℂ) * d := by
  rw [← average_power ε z k, ← average_power ε z 3, ← average_power ε z 6]
  have h0 := average_power ε z 0
  simp only [pow_zero, mul_one, coordinate, Complex.one_re, Complex.one_im,
    mul_zero, sub_zero, Complex.ofReal_one] at h0
  simp only [realSymmetricCombo, eval]
  linear_combination a * h0

private theorem modified_eval_bound (k : ℕ) (a b c d : ℂ) (M : ℝ)
    (hP : CircleBound (eval k a b c d) M) (ε : ℝ) (hε : ε ^ 2 = 1)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖a + (coordinate ε (z ^ k) : ℂ) * b + (coordinate ε (z ^ 3) : ℂ) * c +
        (coordinate ε (z ^ 6) : ℂ) * d‖ ≤ Real.sqrt 2 * M := by
  have hnorm : ‖(⟨1, ε⟩ : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (1 * 1 + ε * ε) = _
    congr 1
    nlinarith
  rw [← mean_eval]
  simpa only [hnorm] using realSymmetricCombo_bound _ M hP ⟨1, ε⟩ z hz

private def omega : ℂ := ⟨Real.sqrt 3 / 2, 1 / 2⟩

private theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem omega_unit : ‖omega‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  change Real.sqrt (Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) + 1 / 2 * (1 / 2)) = 1
  rw [show Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) + 1 / 2 * (1 / 2) = 1 by
    nlinarith [sqrt_three_sq], Real.sqrt_one]

private theorem omega_sq : omega ^ 2 = ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
  apply Complex.ext <;> simp only [pow_two, omega, Complex.mul_re, Complex.mul_im]
  · nlinarith [sqrt_three_sq]
  · ring

private theorem omega_cube : omega ^ 3 = Complex.I := by
  rw [show 3 = 2 + 1 by decide, pow_add, pow_one, omega_sq]
  apply Complex.ext <;> simp only [omega, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  · ring
  · nlinarith [sqrt_three_sq]

private theorem omega_four : omega ^ 4 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  rw [show 4 = 3 + 1 by decide, pow_add, pow_one, omega_cube]
  apply Complex.ext <;> simp only [omega, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im] <;> ring

private theorem omega_five : omega ^ 5 = ⟨-(Real.sqrt 3 / 2), 1 / 2⟩ := by
  rw [show 5 = 3 + 2 by decide, pow_add, omega_sq, omega_cube]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im] <;> ring

private theorem omega_six : omega ^ 6 = -1 := by
  rw [show 6 = 3 * 2 by decide, pow_mul, omega_cube, Complex.I_sq]

private theorem omega_eight : omega ^ 8 = -(omega ^ 2) := by
  rw [show 8 = 6 + 2 by decide, pow_add, omega_six, neg_one_mul]

private theorem omega_nine : omega ^ 9 = -Complex.I := by
  rw [show 9 = 6 + 3 by decide, pow_add, omega_six, omega_cube, neg_one_mul]

private theorem omega_ten : omega ^ 10 = -(omega ^ 4) := by
  rw [show 10 = 6 + 4 by decide, pow_add, omega_six, neg_one_mul]

private theorem omega_twelve : omega ^ 12 = 1 := by
  rw [show 12 = 6 * 2 by decide, pow_mul, omega_six]
  norm_num

private theorem omega_pow_mod (n : ℕ) : omega ^ n = omega ^ (n % 12) := by
  conv_lhs => rw [← Nat.mod_add_div n 12]
  rw [pow_add, pow_mul, omega_twelve, one_pow, mul_one]

private theorem coordinate_omega (j n : ℕ) (ε : ℝ) :
    coordinate ε ((omega ^ j) ^ n) = coordinate ε (omega ^ ((j * n) % 12)) := by
  rw [← pow_mul, omega_pow_mod]

/-- A circle point supplies the three signed real multipliers. -/
private def endpoint (k : ℕ) (s t : ℂ) (x : ℝ) : Prop :=
  ∃ j : ℕ, ∃ ε : ℝ, ε ^ 2 = 1 ∧ coordinate ε ((omega ^ j) ^ k) = x ∧
    (coordinate ε ((omega ^ j) ^ 3) : ℂ) = s ∧
    (coordinate ε ((omega ^ j) ^ 6) : ℂ) = t

local macro "check_coordinate" : tactic => `(tactic|
  (try simp only [coordinate_omega]) <;>
  (try norm_num only []) <;>
  (try simp only [pow_zero, pow_one, omega_eight, omega_ten, omega_sq, omega_cube,
    omega_four, omega_five, omega_six, omega_nine]) <;>
  norm_num [coordinate, omega, Complex.neg_re, Complex.neg_im] <;> linarith)

private theorem endpoint_bracket (k : ℕ) (hk : k = 1 ∨ k = 2)
    (s t : ℂ) (hs : realSign s) (ht : realSign t) :
    ∃ l r : ℝ, l ≤ -1 ∧ 1 ≤ r ∧ endpoint k s t l ∧ endpoint k s t r := by
  have hroot : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg (3 : ℝ), sqrt_three_sq]
  rcases hk with rfl | rfl <;> rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · refine ⟨_, _, ?_, ?_, ⟨4, 1, ?_, rfl, ?_, ?_⟩, ⟨0, 1, ?_, rfl, ?_, ?_⟩⟩ <;> check_coordinate
  · refine ⟨_, _, ?_, ?_, ⟨3, 1, ?_, rfl, ?_, ?_⟩, ⟨1, -1, ?_, rfl, ?_, ?_⟩⟩ <;> check_coordinate
  · refine ⟨_, _, ?_, ?_, ⟨6, 1, ?_, rfl, ?_, ?_⟩, ⟨2, -1, ?_, rfl, ?_, ?_⟩⟩ <;> check_coordinate
  · refine ⟨_, _, ?_, ?_, ⟨5, 1, ?_, rfl, ?_, ?_⟩, ⟨3, -1, ?_, rfl, ?_, ?_⟩⟩ <;> check_coordinate
  · refine ⟨_, _, ?_, ?_, ⟨4, -1, ?_, rfl, ?_, ?_⟩, ⟨0, 1, ?_, rfl, ?_, ?_⟩⟩ <;> check_coordinate
  · refine ⟨_, _, ?_, ?_, ⟨3, 1, ?_, rfl, ?_, ?_⟩, ⟨1, -1, ?_, rfl, ?_, ?_⟩⟩ <;> check_coordinate
  · refine ⟨_, _, ?_, ?_, ⟨2, 1, ?_, rfl, ?_, ?_⟩, ⟨6, 1, ?_, rfl, ?_, ?_⟩⟩ <;> check_coordinate
  · refine ⟨_, _, ?_, ?_, ⟨3, -1, ?_, rfl, ?_, ?_⟩, ⟨5, 1, ?_, rfl, ?_, ?_⟩⟩ <;> check_coordinate

private theorem endpoint_bound (k : ℕ) (a b c d : ℂ) (M : ℝ)
    (hP : CircleBound (eval k a b c d) M) (s t : ℂ) (x : ℝ) (hx : endpoint k s t x) :
    ‖a + (x : ℂ) * b + s * c + t * d‖ ≤ Real.sqrt 2 * M := by
  obtain ⟨j, ε, hε, h₁, h₃, h₆⟩ := hx
  have hz : ‖omega ^ j‖ = 1 := by simp [norm_pow, omega_unit]
  simpa only [h₁, h₃, h₆] using modified_eval_bound k a b c d M hP ε hε _ hz

private theorem norm_affine_le (A b : ℂ) (l x r B : ℝ)
    (hl : l ≤ x) (hr : x ≤ r) (hlr : l < r)
    (hL : ‖A + (l : ℂ) * b‖ ≤ B) (hR : ‖A + (r : ℂ) * b‖ ≤ B) :
    ‖A + (x : ℂ) * b‖ ≤ B := by
  let q : ℝ := (x - l) / (r - l)
  have hden : 0 < r - l := sub_pos.mpr hlr
  have hq₀ : 0 ≤ q := div_nonneg (sub_nonneg.mpr hl) hden.le
  have hq₁ : q ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hr l)
  have hqmul : q * (r - l) = x - l := div_mul_cancel₀ _ hden.ne'
  have hqavg : (1 - q) * l + q * r = x := by linear_combination hqmul
  have hqavg' : (1 - (q : ℂ)) * (l : ℂ) + (q : ℂ) * (r : ℂ) = (x : ℂ) := by
    exact_mod_cast hqavg
  have hcombine : A + (x : ℂ) * b =
      ((1 - q : ℝ) : ℂ) * (A + (l : ℂ) * b) + (q : ℂ) * (A + (r : ℂ) * b) := by
    push_cast
    linear_combination -b * hqavg'
  rw [hcombine]
  calc
    _ ≤ ‖((1 - q : ℝ) : ℂ) * (A + (l : ℂ) * b)‖ + ‖(q : ℂ) * (A + (r : ℂ) * b)‖ :=
      norm_add_le _ _
    _ = (1 - q) * ‖A + (l : ℂ) * b‖ + q * ‖A + (r : ℂ) * b‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hq₁), abs_of_nonneg hq₀]
    _ ≤ (1 - q) * B + q * B :=
      add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hq₁))
        (mul_le_mul_of_nonneg_left hR hq₀)
    _ = B := by ring

private theorem normalized_real_upper (k : ℕ) (hk : k = 1 ∨ k = 2)
    (a b c d : ℂ) (M : ℝ) (hP : CircleBound (eval k a b c d) M)
    (v s t : ℂ) (hv : realSign v) (hs : realSign s) (ht : realSign t) :
    ‖a + v * b + s * c + t * d‖ ≤ Real.sqrt 2 * M := by
  obtain ⟨l, r, hl, hr, hL, hR⟩ := endpoint_bracket k hk s t hs ht
  have hlr : l < r := by linarith
  have hx : ∃ x : ℝ, l ≤ x ∧ x ≤ r ∧ (x : ℂ) = v := by
    rcases hv with rfl | rfl
    · exact ⟨1, by linarith, hr, by norm_num⟩
    · exact ⟨-1, hl, by linarith, by norm_num⟩
  obtain ⟨x, hxl, hxr, rfl⟩ := hx
  have e (z : ℝ) : a + (z : ℂ) * b + s * c + t * d =
      (a + s * c + t * d) + (z : ℂ) * b := by ring
  rw [e]
  apply norm_affine_le _ _ l x r _ hxl hxr hlr
  · rw [← e]
    exact endpoint_bound k a b c d M hP s t l hL
  · rw [← e]
    exact endpoint_bound k a b c d M hP s t r hR

private theorem real_sign_mul (u v : ℂ) (hu : realSign u) (hv : realSign v) :
    realSign (u * v) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num [realSign]

/-- For complex coefficients, all real sign changes on the two spectra
    have operator norm at most `√2`. -/
theorem real_upper (k : ℕ) (hk : k = 1 ∨ k = 2) :
    operatorBound k realSign (Real.sqrt 2) := by
  intro a b c d M hP u v w y hu hv hw hy z hz
  have hRot : CircleBound (eval k a (b * z ^ k) (c * z ^ 3) (d * z ^ 6)) M := by
    intro x hx
    have hzx : ‖z * x‖ = 1 := by rw [norm_mul, hz, hx, one_mul]
    have heval : eval k a (b * z ^ k) (c * z ^ 3) (d * z ^ 6) x =
        eval k a b c d (z * x) := by simp only [eval, mul_pow]; ring
    rw [heval]
    exact hP _ hzx
  have huu : u * u = 1 := by rcases hu with rfl | rfl <;> norm_num
  have hnu : ‖u‖ = 1 := by rcases hu with rfl | rfl <;> simp
  have hval : eval k (u * a) (v * b) (w * c) (y * d) z =
      u * (a + (u * v) * (b * z ^ k) + (u * w) * (c * z ^ 3) + (u * y) * (d * z ^ 6)) := by
    unfold eval
    linear_combination -(v * b * z ^ k + w * c * z ^ 3 + y * d * z ^ 6) * huu
  rw [hval, norm_mul, hnu, one_mul]
  exact normalized_real_upper k hk a _ _ _ M hRot _ _ _
    (real_sign_mul _ _ hu hv) (real_sign_mul _ _ hu hw) (real_sign_mul _ _ hu hy)


/-- The two actual bracketing phase pairs give a finite translation
representation, not merely a uniform-norm estimate. -/
theorem real_sign_translation_representation (k:ℕ)(hk:k=1∨k=2)
    (u v w y:ℂ)(hu:realSign u)(hv:realSign v)(hw:realSign w)(hy:realSign y):
    ∃q:ℝ,0≤q∧q≤1∧∃zL zR uL uR:ℂ,‖zL‖=1∧‖zR‖=1∧
      ‖uL‖=Real.sqrt 2∧‖uR‖=Real.sqrt 2∧
      ∀a b c d z:ℂ,eval k (u*a) (v*b) (w*c) (y*d) z =
        u * (((1-q:ℝ):ℂ)*realSymmetricCombo (fun t=>eval k a b c d (z*t)) uL zL+
          (q:ℂ)*realSymmetricCombo (fun t=>eval k a b c d (z*t)) uR zR) := by
  obtain ⟨l,r,hl,hr,hL,hR⟩ := endpoint_bracket k hk (u*w) (u*y)
    (real_sign_mul _ _ hu hw) (real_sign_mul _ _ hu hy)
  have hx : ∃x:ℝ,l≤x∧x≤r∧(x:ℂ)=u*v:=by
    rcases real_sign_mul _ _ hu hv with h|h
    · exact ⟨1,by linarith,hr,by exact_mod_cast h.symm⟩
    · exact ⟨-1,hl,by linarith,by exact_mod_cast h.symm⟩
  obtain ⟨x,hxl,hxr,hx⟩:=hx
  obtain ⟨jL,eL,heL,hLk,hL3,hL6⟩:=hL
  obtain ⟨jR,eR,heR,hRk,hR3,hR6⟩:=hR
  let q:ℝ:=(x-l)/(r-l)
  have hden:0<r-l:=by linarith
  have hq0:0≤q:=div_nonneg (sub_nonneg.mpr hxl) hden.le
  have hq1:q≤1:=(div_le_one hden).mpr (sub_le_sub_right hxr l)
  have hqm:q*(r-l)=x-l:=div_mul_cancel₀ _ hden.ne'
  have hqa:(1-q)*l+q*r=x:=by linear_combination hqm
  have hqa':(1-(q:ℂ))*(l:ℂ)+(q:ℂ)*(r:ℂ)=u*v:=by
    rw[←hx];exact_mod_cast hqa
  have hn (e:ℝ)(he:e^2=1):‖(⟨1,e⟩:ℂ)‖=Real.sqrt 2:=by
    rw[Complex.norm_def,Complex.normSq_apply]
    change Real.sqrt (1*1+e*e)=_
    congr 1
    nlinarith
  refine ⟨q,hq0,hq1,omega^jL,omega^jR,⟨1,eL⟩,⟨1,eR⟩,?_,?_,hn eL heL,hn eR heR,?_⟩
  · simp[norm_pow,omega_unit]
  · simp[norm_pow,omega_unit]
  · intro a b c d z
    have H:(fun t=>eval k a b c d (z*t))=eval k a (b*z^k) (c*z^3) (d*z^6):=by
      funext t
      simp only[eval,mul_pow]
      ring
    rw[H,mean_eval,hLk,hL3,hL6,mean_eval,hRk,hR3,hR6]
    have huu:u*u=1:=by rcases hu with rfl|rfl <;> norm_num
    simp only[eval,Complex.ofReal_sub,Complex.ofReal_one]
    linear_combination -u*(b*z^k)*hqa' -
      (v*b*z^k+w*c*z^3+y*d*z^6)*huu

end R533.Phase
