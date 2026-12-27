module

public import R411.ThinPlaneFrames

/-! ## R411.ThinBoxes -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 500000

def splitBox {a b : ℕ} (l1 u1 : Fin a→ℝ) (l2 u2 : Fin b→ℝ) : Set (DVec (a+b)) :=
  eucBox (Fin.addCases l1 l2) (Fin.addCases u1 u2)
lemma splitBox_mem {a b : ℕ} {l1 u1 : Fin a→ℝ} {l2 u2 : Fin b→ℝ} {x : DVec (a+b)} :
    x∈splitBox l1 u1 l2 u2 ↔
      (∀ i, eucPre x i∈Icc (l1 i) (u1 i)) ∧ (∀ i,eucPost x i∈Icc (l2 i) (u2 i)) := by
  constructor
  · intro h
    constructor
    · intro i
      simpa [splitBox,eucBox] using! h (Fin.castAdd b i)
    · intro i
      simpa [splitBox,eucBox] using! h (Fin.natAdd a i)
  · rintro ⟨h1,h2⟩
    intro i
    induction i using Fin.addCases with
    | left i => simpa using! h1 i
    | right i => simpa using! h2 i

lemma splitBox_volume {a b : ℕ} (l1 u1 : Fin a→ℝ) (l2 u2 : Fin b→ℝ) :
    volume (splitBox l1 u1 l2 u2) =
      (∏ i,ENNReal.ofReal (u1 i-l1 i))*(∏ i,ENNReal.ofReal (u2 i-l2 i)) := by
  unfold splitBox
  rw [eucBox_volume,Fin.prod_univ_add]
  simp

lemma eucNorm_le_sum_norm {n : ℕ} (x : DVec n) : ‖x‖≤∑ i, |x i| := by
  have H : (∑ i,EuclideanSpace.single i (x i))=x := by
    apply (EuclideanSpace.equiv (Fin n) ℝ).injective
    funext j
    rw [map_sum,Finset.sum_apply]
    change (∑ i,EuclideanSpace.single i (x i) j)=x j
    simp [PiLp.single_apply,Pi.single_apply]
  calc
    ‖x‖ = ‖∑ i,EuclideanSpace.single i (x i)‖ := by rw [H]
    _ ≤ ∑ i,‖EuclideanSpace.single i (x i)‖ := norm_sum_le _ _
    _ = _ := by simp [PiLp.norm_single,Real.norm_eq_abs]

lemma euc_coord_abs_le_norm {n : ℕ} (x : DVec n) (i : Fin n) : |x i|≤‖x‖ := by
  have H : (x i)^2≤‖x‖^2 := by
    rw [eucNorm_sq_sum]
    exact Finset.single_le_sum (fun j _=> sq_nonneg (x j)) (Finset.mem_univ i)
  rw [← sq_abs (x i)] at H
  exact le_of_sq_le_sq H (norm_nonneg _)

def thinInputBox (a b : ℕ) (δ s : ℝ) : Set (DVec (a+b)) :=
  splitBox (fun _=>-(3*δ*s)) (fun _=>3*δ*s) (fun _=>-(2*s)) (fun _=>2*s)
def thinBoxTest (a b : ℕ) (δ s : ℝ) : DInput (a+b) :=
  (thinInputBox a b δ s).indicator (fun _=>1)

def thinCenter (a : ℕ) (ha : 0<a) (s : ℝ) : DVec a :=
  (s/3)•EuclideanSpace.single ⟨0,ha⟩ 1

def thinOutputBox (a b : ℕ) (ha : 0<a) (s : ℝ) : Set (DVec (a+b)) :=
  splitBox (fun i=>thinCenter a ha s i-s/(1024*a)) (fun i=>thinCenter a ha s i+s/(1024*a))
    (fun _=>-s) (fun _=>s)

def thinFiberBox (b : ℕ) (t0 δ s : ℝ) : Set (DVec (1+b)) :=
  splitBox (fun _=>t0-δ*s) (fun _=>t0+δ*s)
    (fun _=>-(s/(4*((b:ℝ)+1)))) (fun _=>s/(4*((b:ℝ)+1)))

lemma thinInputBox_volume (a b : ℕ) (δ s : ℝ) :
    volume (thinInputBox a b δ s)=ENNReal.ofReal (6*δ*s)^a*ENNReal.ofReal (4*s)^b := by
  unfold thinInputBox
  rw [splitBox_volume]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [show 3*δ*s- -(3*δ*s)=6*δ*s by ring,show 2*s- -(2*s)=4*s by ring]

lemma thinOutputBox_volume (a b : ℕ) (ha : 0<a) (s : ℝ) :
    volume (thinOutputBox a b ha s)=ENNReal.ofReal (s/(512*a))^a*ENNReal.ofReal (2*s)^b := by
  unfold thinOutputBox
  rw [splitBox_volume]
  have H (i : Fin a) : thinCenter a ha s i+s/(1024*a)-(thinCenter a ha s i-s/(1024*a))=s/(512*a) := by
    have h : (a:ℝ)≠0 := by exact_mod_cast ha.ne'
    field_simp [h] <;> ring
  simp only [H,
    show s- -s=2*s by ring,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma thinFiberBox_volume (b : ℕ) (t0 δ s : ℝ) :
    volume (thinFiberBox b t0 δ s)=ENNReal.ofReal (2*δ*s)*ENNReal.ofReal (s/(2*((b:ℝ)+1)))^b := by
  unfold thinFiberBox
  rw [splitBox_volume]
  simp only [show t0+δ*s-(t0-δ*s)=2*δ*s by ring,
    show s/(4*((b:ℝ)+1))- -(s/(4*((b:ℝ)+1)))=s/(2*((b:ℝ)+1)) by field_simp [show (b:ℝ)+1≠0 by positivity] <;> ring,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one]

lemma thinOutput_near {a b : ℕ} (ha : 0<a) {s : ℝ} (hs : 0<s)
    {x : DVec (a+b)} (hx : x∈thinOutputBox a b ha s) :
    ‖eucPre x-thinCenter a ha s‖≤ s/1024 := by
  have h1 := (splitBox_mem.mp hx).1
  apply (eucNorm_le_sum_norm _).trans
  calc
    _ ≤ ∑ _i : Fin a, s/(1024*a) := by
      apply Finset.sum_le_sum
      intro i _
      have H := h1 i
      change |(eucPre x) i-thinCenter a ha s i|≤ s/(1024*a)
      exact abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp [show (a:ℝ)≠0 by exact_mod_cast ha.ne'] <;> ring
lemma thinCenter_norm (a : ℕ) (ha : 0<a) {s : ℝ} (hs : 0<s) :
    ‖thinCenter a ha s‖=s/3 := by
  rw [thinCenter,norm_smul,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)]

lemma thinOutput_norm {a b : ℕ} (ha : 0<a) {s : ℝ} (hs : 0<s)
    {x : DVec (a+b)} (hx : x∈thinOutputBox a b ha s) :
    s/4≤‖eucPre x‖ ∧ ‖eucPre x‖≤ s/2 := by
  have H := (abs_norm_sub_norm_le (eucPre x) (thinCenter a ha s)).trans (thinOutput_near ha hs hx)
  rw [thinCenter_norm a ha hs] at H
  exact ⟨by linarith [(abs_le.mp H).1],by linarith [(abs_le.mp H).2]⟩

lemma thinOutput_small_near {a b : ℕ} (ha : 0<a) {s : ℝ} (hs : 0<s)
    {x : DVec (a+b)} (hx : x∈thinOutputBox a b ha s) :
    ‖(-EuclideanSpace.single ⟨0,ha⟩ (1:ℝ):DVec a)- ‖eucPre x‖⁻¹•(-eucPre x)‖≤1/32 := by
  let u : DVec a := EuclideanSpace.single ⟨0,ha⟩ (1:ℝ)
  have hu : ‖u‖=1 := by unfold u; rw [PiLp.norm_single,norm_one]
  have H0 := thinOutput_near ha hs hx
  obtain ⟨hx0,hx1⟩ := thinOutput_norm ha hs hx
  have hp : 0<‖eucPre x‖ := by linarith
  have H : |‖eucPre x‖-s/3|≤ s/1024 :=
    (by simpa [thinCenter_norm a ha hs] using! (abs_norm_sub_norm_le (eucPre x) (thinCenter a ha s)).trans H0)
  change ‖-u-‖eucPre x‖⁻¹•(-eucPre x)‖≤1/32
  rw [show -u-‖eucPre x‖⁻¹•(-eucPre x)=‖eucPre x‖⁻¹•(eucPre x-‖eucPre x‖•u) by
    rw [smul_neg,smul_sub,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]; abel,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),← div_eq_inv_mul]
  apply (div_le_iff₀ hp).2
  have HE : eucPre x-‖eucPre x‖•u = (eucPre x-thinCenter a ha s)+(s/3-‖eucPre x‖)•u := by
    unfold thinCenter u
    rw [sub_smul]; abel
  rw [HE]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,hu,mul_one,abs_sub_comm]
  linarith

lemma thinFiber_inside_ball {b : ℕ} {δ s t0 : ℝ} (hd : 0<δ) (hd1 : δ≤1/32)
    (hs : 0<s) (ht0 : s/4≤t0) (ht1 : t0≤ s/2) :
    thinFiberBox b t0 δ s⊆ball (0:DVec (1+b)) s := by
  intro y hy
  obtain ⟨h1,h2⟩ := splitBox_mem.mp hy
  have H : ∀ i : Fin 1, |y (Fin.castAdd b i)|≤ s/2+δ*s := by
    intro i
    have ht := h1 i
    change y (Fin.castAdd b i)∈Icc (t0-δ*s) (t0+δ*s) at ht
    exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have Hb : ∀ j : Fin b, |y (Fin.natAdd 1 j)|≤ s/(4*((b:ℝ)+1)) :=
    fun j=>abs_le.mpr (h2 j)
  have Hsum := eucNorm_le_sum_norm y
  rw [Fin.sum_univ_add,Fin.sum_univ_one] at Hsum
  have HbSum : (∑ j : Fin b, |y (Fin.natAdd 1 j)|)≤ s/4 := by
    calc
      _ ≤ ∑ _j : Fin b,s/(4*((b:ℝ)+1)) := Finset.sum_le_sum (fun j _=>Hb j)
      _ = (b:ℝ)*(s/(4*((b:ℝ)+1))) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith
  rw [mem_ball,dist_zero_right]
  have Hδ := mul_le_mul_of_nonneg_right hd1 hs.le
  linarith [H 0,HbSum,Hsum]

end
end R411

end

/-! ## R411.ThinPointwiseLower -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 500000

def thinAmp (b : ℕ) : ℝ := (2*(1/(2*((b:ℝ)+1)))^b)/unitBallVol (1+b)
lemma thinAmp_pos (b : ℕ) : 0<thinAmp b := by unfold thinAmp; exact div_pos (by positivity) (unitBallVol_pos _)

lemma thinRadial_scaled_dist {a : ℕ} {s δ : ℝ} {x v : DVec a} {t : ℝ}
    (hs : 0<s) (hd : 0<δ) (hx0 : 0<‖x‖) (hx1 : ‖x‖≤ s/2) (hv : ‖v‖=1)
    (hnear : ‖v-‖x‖⁻¹•x‖≤δ) (ht : |t-‖x‖|≤δ*s) :
    ‖x-t•v‖≤(3/2)*δ*s := by
  have h1 : x-t•v=(x-‖x‖•v)+(‖x‖-t)•v := by rw [sub_smul]; abel
  have h2 : x-‖x‖•v=(-‖x‖)•(v-‖x‖⁻¹•x) := by
    rw [smul_sub,neg_smul,smul_smul,neg_mul,mul_inv_cancel₀ hx0.ne',neg_smul,one_smul]
    abel
  rw [h1,h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,hv,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,abs_of_nonneg (norm_nonneg _),abs_sub_comm]
  have Hb := mul_le_mul_of_nonneg_left hnear (norm_nonneg x)
  have Hx := mul_le_mul_of_nonneg_right hx1 hd.le
  linarith

lemma actualThinBox_hit {a b : ℕ} (ha : 0<a) {s δ : ℝ} (hs : 0<s) (hd : 0<δ)
    {x : DVec (a+b)} (hx : x∈thinOutputBox a b ha s)
    {v : DVec a} (hv : ‖v‖=1)
    (hnear : ‖v-‖eucPre x‖⁻¹•(-eucPre x)‖≤δ)
    {y : DVec (1+b)} (hy : y∈thinFiberBox b ‖eucPre x‖ δ s) :
    x+eucLineFrame (b:=b) v hv y ∈ thinInputBox a b δ s := by
  obtain ⟨hx0,hx1⟩ := thinOutput_norm ha hs hx
  have hp : 0<‖eucPre x‖ := by linarith
  obtain ⟨hy1,hy2⟩ := splitBox_mem.mp hy
  obtain ⟨hxA,hxB⟩ := splitBox_mem.mp hx
  let t := y (Fin.castAdd b ⟨0,by omega⟩)
  have ht : |t-‖eucPre x‖|≤δ*s := by
    have H := hy1 ⟨0,by omega⟩
    change t∈Icc (‖eucPre x‖-δ*s) (‖eucPre x‖+δ*s) at H
    exact abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩
  have H := thinRadial_scaled_dist hs hd (x:= -eucPre x) (v:=v)
    (by simpa using! hp) (by simpa using! hx1) hv
    (by simpa only [norm_neg] using! hnear) (t:=t) (by simpa only [norm_neg] using! ht)
  have H' : ‖eucPre x+t•v‖≤3*δ*s := by
    rw [show -eucPre x-t•v=-(eucPre x+t•v) by abel,norm_neg] at H
    linarith [mul_pos hd hs]
  apply splitBox_mem.mpr
  constructor
  · intro i
    have HC : |(eucPre x+t•v) i|≤3*δ*s := (euc_coord_abs_le_norm _ i).trans H'
    have Hcc : eucPre (x+eucLineFrame (b:=b) v hv y) i=(eucPre x+t•v) i := by
      simp [eucLineFrameFun,t]
    rw [Hcc]
    exact abs_le.mp HC
  · intro i
    have Hcc : eucPost (x+eucLineFrame (b:=b) v hv y) i=eucPost x i+eucPost y i := by
      simp [eucLineFrameFun]
    rw [Hcc]
    have hb : s/(4*((b:ℝ)+1))≤ s := (div_le_iff₀ (by positivity)).mpr (by
      have H : 0≤(b:ℝ)*s := by positivity
      nlinarith)
    exact ⟨by linarith [(hxB i).1,(hy2 i).1,hb],by linarith [(hxB i).2,(hy2 i).2,hb]⟩

lemma thinFiber_mass_ratio (b : ℕ) (t0 δ s : ℝ) (hd : 0<δ) (hs : 0<s) :
    ENNReal.ofReal (thinAmp b*δ)*volume (ball (0:DVec (1+b)) s) =
      volume (thinFiberBox b t0 δ s) := by
  rw [thinFiberBox_volume,actualThin_volume_normalizer hs]
  have HV : volume (ball (0:DVec (1+b)) 1)=ENNReal.ofReal (unitBallVol (1+b)) :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  rw [HV,← ENNReal.ofReal_pow (by positivity : 0≤ s/(2*((b:ℝ)+1))),
    ← ENNReal.ofReal_mul (by positivity : (0:ℝ)≤2*δ*s),
    ← ENNReal.ofReal_mul (by positivity : 0≤ s^(1+b)),
    ← ENNReal.ofReal_mul (mul_nonneg (thinAmp_pos b).le hd.le)]
  congr 1
  unfold thinAmp
  rw [pow_add,pow_one,div_pow,one_pow,div_pow]
  field_simp [ne_of_gt (unitBallVol_pos (1+b)),show (2*((b:ℝ)+1))≠0 by positivity] <;> ring
/-- Genuine one-plane lower at the prescribed positive radius s, not an
all-scale or unreconciled coordinate proxy. -/
theorem actualThinBox_pointwise {a b : ℕ} (ha : 0<a) {s δ : ℝ} (hs : 0<s) (hd : 0<δ) (hd1 : δ≤1/32)
    {x : DVec (a+b)} (hx : x∈thinOutputBox a b ha s)
    {v : DVec a} (hv : ‖v‖=1) (hnear : ‖v-‖eucPre x‖⁻¹•(-eucPre x)‖≤δ) :
    ENNReal.ofReal (thinAmp b*δ)≤actualThinAverage (actualLinePlusPlane (b:=b) v hv) s (thinBoxTest a b δ s) x := by
  have hf : Measurable (thinBoxTest a b δ s) := measurable_const.indicator (eucBox_measurable _ _)
  rw [actualThinAverage_eq_isometric_frame (actualLinePlusPlane v hv) (eucLineFrame v hv) rfl s hf x]
  let B := thinFiberBox b ‖eucPre x‖ δ s
  obtain ⟨hx0,hx1⟩ := thinOutput_norm ha hs hx
  have hsub : B⊆ball (0:DVec (1+b)) s := thinFiber_inside_ball hd hd1 hs hx0 hx1
  have H : volume B≤∫⁻ y in ball (0:DVec (1+b)) s, ‖thinBoxTest a b δ s (x+eucLineFrame v hv y)‖ₑ := by
    calc
      _ = ∫⁻ y in B, (1:ℝ≥0∞) := by rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,one_mul]
      _ = ∫⁻ y in B, ‖thinBoxTest a b δ s (x+eucLineFrame v hv y)‖ₑ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (eucBox_measurable _ _ : MeasurableSet B)] with y hy
        rw [thinBoxTest,indicator_of_mem (actualThinBox_hit ha hs hd hx hv hnear hy),enorm_one]
      _ ≤ _ := lintegral_mono_set hsub
  rw [← thinFiber_mass_ratio b ‖eucPre x‖ δ s hd hs] at H
  rw [mul_comm (volume (ball (0:DVec (1+b)) s))⁻¹,← div_eq_mul_inv]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (Metric.measure_ball_pos volume (0:DVec (1+b)) hs).ne')
    (Or.inl measure_ball_lt_top.ne)).mpr H

end
end R411

end

/-! ## R411.ThinLowerRatios -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 500000

def thinInputConst (a b : ℕ) : ℝ := 6^a*4^b
def thinOutputConst (a b : ℕ) : ℝ := (1/(512*(a:ℝ)))^a*2^b
def thinStrongBase (a b : ℕ) (p : ℝ) : ℝ :=
  thinAmp b*(thinOutputConst a b)^(1/p)/(thinInputConst a b)^(1/p)

lemma thinInputConst_pos (a b : ℕ) : 0<thinInputConst a b := by unfold thinInputConst; positivity
lemma thinOutputConst_pos {a : ℕ} (ha : 0<a) (b : ℕ) : 0<thinOutputConst a b := by
  unfold thinOutputConst
  have h : 0<(a:ℝ) := by exact_mod_cast ha
  positivity
lemma thinStrongBase_pos {a : ℕ} (ha : 0<a) (b : ℕ) (p : ℝ) : 0<thinStrongBase a b p := by
  unfold thinStrongBase
  exact div_pos (mul_pos (thinAmp_pos b) (Real.rpow_pos_of_pos (thinOutputConst_pos ha b) _))
    (Real.rpow_pos_of_pos (thinInputConst_pos a b) _)

lemma thinInputBox_volume_real (a b : ℕ) {δ s : ℝ} (hd : 0<δ) (hs : 0<s) :
    volume (thinInputBox a b δ s)=ENNReal.ofReal (thinInputConst a b*δ^a*s^(a+b)) := by
  rw [thinInputBox_volume,← ENNReal.ofReal_pow (by positivity : (0:ℝ)≤6*δ*s),
    ← ENNReal.ofReal_pow (by positivity : (0:ℝ)≤4*s),← ENNReal.ofReal_mul (by positivity : (0:ℝ)≤(6*δ*s)^a)]
  congr 1
  unfold thinInputConst
  simp only [mul_pow,pow_add]
  ring

lemma thinOutputBox_volume_real (a b : ℕ) (ha : 0<a) {s : ℝ} (hs : 0<s) :
    volume (thinOutputBox a b ha s)=ENNReal.ofReal (thinOutputConst a b*s^(a+b)) := by
  have ha' : 0<(a:ℝ) := by exact_mod_cast ha
  rw [thinOutputBox_volume,← ENNReal.ofReal_pow (by positivity : (0:ℝ)≤ s/(512*a)),
    ← ENNReal.ofReal_pow (by positivity : (0:ℝ)≤2*s),← ENNReal.ofReal_mul (by positivity : (0:ℝ)≤(s/(512*a))^a)]
  congr 1
  unfold thinOutputConst
  rw [show s/(512*(a:ℝ))=(1/(512*a))*s by ring,mul_pow,mul_pow,pow_add]
  ring

lemma thinBoxTest_input (a b : ℕ) {δ s p : ℝ} (hd : 0<δ) (hs : 0<s) (hp : 0<p) :
    actualInputLp p (thinBoxTest a b δ s)=ENNReal.ofReal ((thinInputConst a b*δ^a*s^(a+b))^(1/p:ℝ)) := by
  have H : (fun x=>‖thinBoxTest a b δ s x‖ₑ^p)=
      (thinInputBox a b δ s).indicator (fun _=>1) := by
    funext x
    by_cases hx : x∈thinInputBox a b δ s
    · rw [thinBoxTest,indicator_of_mem hx,indicator_of_mem hx,enorm_one,ENNReal.one_rpow]
    · rw [thinBoxTest,indicator_of_notMem hx,indicator_of_notMem hx,enorm_zero,ENNReal.zero_rpow_of_pos hp]
  unfold actualInputLp actualOutputLp
  change (∫⁻ x, ‖thinBoxTest a b δ s x‖ₑ^p)^(1/p)=_
  have hB : MeasurableSet (thinInputBox a b δ s) := eucBox_measurable _ _
  rw [H,lintegral_indicator hB,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,one_mul,thinInputBox_volume_real a b hd hs,ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg (thinInputConst_pos a b).le (by positivity)) (by positivity)) (by positivity)]

lemma thinBoxTest_nonzero_finite (a b : ℕ) {δ s p : ℝ} (hd : 0<δ) (hs : 0<s) (hp : 0<p) :
    0<actualInputLp p (thinBoxTest a b δ s) ∧ actualInputLp p (thinBoxTest a b δ s)<⊤ := by
  rw [thinBoxTest_input a b hd hs hp]
  exact ⟨ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos
    (mul_pos (mul_pos (thinInputConst_pos _ _) (pow_pos hd _)) (pow_pos hs _)) _),ENNReal.ofReal_lt_top⟩

lemma thinRatio_identity {a : ℕ} (ha : 0<a) (b : ℕ) {δ s p : ℝ} (hd : 0<δ) (hs : 0<s) (hp : 0<p) :
    thinStrongBase a b p*δ^(1-(a:ℝ)/p)*(thinInputConst a b*δ^a*s^(a+b))^(1/p:ℝ)=
      thinAmp b*δ*(thinOutputConst a b*s^(a+b))^(1/p:ℝ) := by
  have hA := thinInputConst_pos a b
  have hB := thinOutputConst_pos ha b
  unfold thinStrongBase
  rw [Real.mul_rpow (by positivity : 0≤thinInputConst a b*δ^a) (by positivity),
    Real.mul_rpow hA.le (by positivity : 0≤δ^a),Real.mul_rpow hB.le (by positivity)]
  have HE : (δ^a)^(1/p:ℝ)=δ^((a:ℝ)/p) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hd.le]
    congr 1
    ring
  rw [HE]
  have hδprod : δ^(1-(a:ℝ)/p)*δ^((a:ℝ)/p)=δ := by
    rw [← Real.rpow_add hd,show 1-(a:ℝ)/p+(a:ℝ)/p=1 by ring,Real.rpow_one]
  let A := (thinInputConst a b)^(1/p:ℝ)
  let B := (thinOutputConst a b)^(1/p:ℝ)
  let C := (s^(a+b))^(1/p:ℝ)
  change thinAmp b*B/A*δ^(1-(a:ℝ)/p)*(A*δ^((a:ℝ)/p)*C)=thinAmp b*δ*(B*C)
  calc
    _ = (thinAmp b*B)*(A/A)*(δ^(1-(a:ℝ)/p)*δ^((a:ℝ)/p))*C := by ring
    _ = _ := by rw [hδprod,div_self (ne_of_gt (Real.rpow_pos_of_pos hA _)),mul_one]; ring

/-- Transfer of the true positive pointwise disk bound to actual strong and
weak norms with exact scale cancellation; no asymptotic-volume assumption. -/
lemma thinRatio_from_level {a : ℕ} (ha : 0<a) (b : ℕ) {δ s p : ℝ} (hd : 0<δ) (hs : 0<s) (hp : 0<p)
    (g : DVec (a+b)→ℝ≥0∞) (hlevel : ∀ x∈thinOutputBox a b ha s, ENNReal.ofReal (thinAmp b*δ)≤g x) :
    ENNReal.ofReal (thinStrongBase a b p*δ^(1-(a:ℝ)/p))*actualInputLp p (thinBoxTest a b δ s)≤
      actualOutputLp p g ∧
    ENNReal.ofReal ((thinStrongBase a b 1/2)*δ^(1-(a:ℝ)))*actualInputLp 1 (thinBoxTest a b δ s)≤actualWeakL1 g := by
  constructor
  · have H := actualOutput_level_strong hp (mul_pos (thinAmp_pos b) hd) (eucBox_measurable _ _) hlevel
    change ENNReal.ofReal (thinAmp b*δ)*(volume (thinOutputBox a b ha s))^(1/p)≤actualOutputLp p g at H
    rw [thinOutputBox_volume_real a b ha hs,ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (thinOutputConst_pos ha b).le (by positivity)) (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (thinAmp_pos b).le hd.le)] at H
    rw [thinBoxTest_input a b hd hs hp,← ENNReal.ofReal_mul (by
      exact mul_nonneg (thinStrongBase_pos ha b p).le (Real.rpow_nonneg hd.le _)),
      thinRatio_identity ha b hd hs hp]
    exact H
  · have H := actualOutput_level_weak (mul_pos (thinAmp_pos b) hd) hlevel
    rw [thinOutputBox_volume_real a b ha hs,← ENNReal.ofReal_mul (by have := thinAmp_pos b; positivity)] at H
    rw [thinBoxTest_input a b hd hs (by norm_num : 0<(1:ℝ)), ← ENNReal.ofReal_mul (by
      have := thinStrongBase_pos ha b 1; positivity)]
    have HR := thinRatio_identity ha b hd hs (by norm_num : 0<(1:ℝ))
    simp only [div_one,Real.rpow_one,one_div,inv_one] at HR
    apply (ENNReal.ofReal_le_ofReal ?_).trans H
    simp only [div_one,Real.rpow_one]
    nlinarith only [HR]

end
end R411

end

/-! ## R411.ThinFullLower -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric Finset
open scoped ENNReal RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 500000

def thinLowerDelta (a N : ℕ) : ℝ := if netThreshold a≤N then netDelta a N else 1/32
lemma thinLowerDelta_pos {a N : ℕ} (ha : 3≤a) (hN : 1≤N) : 0<thinLowerDelta a N := by
  unfold thinLowerDelta
  split_ifs
  · exact netDelta_pos (by omega) hN
  · norm_num
lemma thinLowerDelta_small {a N : ℕ} (ha : 3≤a) (hN : 1≤N) : thinLowerDelta a N≤1/32 := by
  unfold thinLowerDelta
  split_ifs with h
  · exact netDelta_small (by omega) hN h
  · rfl

lemma thinScaleWitness {a N : ℕ} (ha : 3≤a) (hN : 1≤N) (b : ℕ)
    {s : ℝ} (hs : 0<s) {S : Set ℝ} (hsS : s∈S) :
    ∃ V : Finset (ActualGrassmannian (1+b) (a+b)), V.card≤N ∧
      ∀ x∈thinOutputBox a b (show 0<a by omega) s,
        ENNReal.ofReal (thinAmp b*thinLowerDelta a N)≤
          actualThinMax V S (thinBoxTest a b (thinLowerDelta a N) s) x := by
  classical
  let δ := thinLowerDelta a N
  have hd : 0<δ := thinLowerDelta_pos ha hN
  have hd1 : δ≤1/32 := thinLowerDelta_small ha hN
  by_cases hbig : netThreshold a≤N
  · have hδ : δ=netDelta a N := if_pos hbig
    obtain ⟨V,hV,hcard,hcover⟩ := exists_sphere_net (show 1≤a by omega) hd (by linarith : δ≤1)
    have hc : V.card≤N := by
      have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
      rw [hδ,netDelta_pow (by omega : 2≤a) hN] at hcard
      have H := mul_le_mul_of_nonneg_right hcard hN0.le
      rw [mul_assoc,div_mul_cancel₀ _ (ne_of_gt hN0)] at H
      have Hreal : (V.card:ℝ)≤(N:ℝ) := (mul_le_mul_iff_left₀ (netConst_pos (show 1≤a by omega))).mp (by simpa [netConst,mul_comm] using! H)
      exact_mod_cast Hreal
    let planes : Finset (ActualGrassmannian (1+b) (a+b)) := V.attach.image (fun v : {v // v∈V}=>actualLinePlusPlane (b:=b) v.val (hV.1 v.val v.property))
    have hplanes : planes.card≤N := (Finset.card_image_le.trans_eq Finset.card_attach).trans hc
    refine ⟨planes,hplanes,?_⟩
    intro x hx
    obtain ⟨hx0,hx1⟩ := thinOutput_norm (show 0<a by omega) hs hx
    have hp : 0<‖eucPre x‖ := by linarith
    have hw : ‖‖eucPre x‖⁻¹•(-eucPre x)‖=1 := by
      rw [norm_smul,norm_neg,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
    obtain ⟨v,hv,hnear⟩ := hcover _ hw
    have hnear' : ‖v-‖eucPre x‖⁻¹•(-eucPre x)‖≤δ := by rw [← norm_sub_rev,← dist_eq_norm]; exact hnear.le
    let W := actualLinePlusPlane (b:=b) v (hV.1 v hv)
    have hW : W∈planes := Finset.mem_image.mpr ⟨⟨v,hv⟩,Finset.mem_attach _ _,rfl⟩
    have H := actualThinBox_pointwise (show 0<a by omega) hs hd hd1 hx (hV.1 v hv) hnear'
    change _≤actualThinMax planes S (thinBoxTest a b δ s) x
    exact H.trans ((le_iSup (fun r : S=>actualThinAverage W r.val (thinBoxTest a b δ s) x) ⟨s,hsS⟩).trans
      (le_iSup (fun W : {W // W∈planes}=>⨆ r : S,actualThinAverage W.val r.val (thinBoxTest a b δ s) x) ⟨W,hW⟩))
  · have hδ : δ=1/32 := if_neg hbig
    let v : DVec a := -EuclideanSpace.single ⟨0,by omega⟩ 1
    have hv : ‖v‖=1 := by unfold v; rw [norm_neg,PiLp.norm_single,norm_one]
    let W := actualLinePlusPlane (b:=b) v hv
    let planes : Finset (ActualGrassmannian (1+b) (a+b)) := {W}
    refine ⟨planes,by simpa [planes] using! hN,?_⟩
    intro x hx
    have hnear : ‖v-‖eucPre x‖⁻¹•(-eucPre x)‖≤δ := by
      rw [hδ]
      exact thinOutput_small_near (show 0<a by omega) hs hx
    have H := actualThinBox_pointwise (show 0<a by omega) hs hd hd1 hx hv hnear
    change _≤actualThinMax planes S (thinBoxTest a b δ s) x
    exact H.trans ((le_iSup (fun r : S=>actualThinAverage W r.val (thinBoxTest a b δ s) x) ⟨s,hsS⟩).trans
      (le_iSup (fun W : {W // W∈planes}=>⨆ r : S,actualThinAverage W.val r.val (thinBoxTest a b δ s) x) ⟨W,by simp [planes]⟩))

def thinLowerConst (a b : ℕ) (p : ℝ) : ℝ :=
  min (thinStrongBase a b p*(netConst a)^(-lineExponent a p))
      (thinStrongBase a b p*(1/32:ℝ)^(1-(a:ℝ)/p)/(netThreshold a)^(lineExponent a p))
lemma thinLowerConst_pos {a : ℕ} (ha : 3≤a) (b : ℕ) (p : ℝ) : 0<thinLowerConst a b p := by
  unfold thinLowerConst
  refine lt_min (mul_pos (thinStrongBase_pos (by omega) b p) (Real.rpow_pos_of_pos (netConst_pos (by omega)) _)) ?_
  exact div_pos (mul_pos (thinStrongBase_pos (by omega) b p) (Real.rpow_pos_of_pos (by norm_num) _))
    (Real.rpow_pos_of_pos (netThreshold_pos (by omega)) _)

lemma thinLowerConst_scaling {a N : ℕ} (ha : 3≤a) (hN : 1≤N) (b : ℕ)
    {p : ℝ} (hp : 1≤p) (hp2 : p≤2) :
    thinLowerConst a b p*(N:ℝ)^(lineExponent a p) ≤
      thinStrongBase a b p*(thinLowerDelta a N)^(1-(a:ℝ)/p) := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  unfold thinLowerDelta
  split_ifs with hbig
  · rw [netDelta_scaling (by omega : 2≤a) hN p]
    unfold thinLowerConst
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hN0.le _)).trans_eq (by ring)
  · have he : 0≤lineExponent a p := by
      have ha' : (3:ℝ)≤a := by exact_mod_cast ha
      unfold lineExponent
      refine div_nonneg ?_ (by linarith)
      have H : 1≤(a:ℝ)/p := (le_div_iff₀ (by linarith : 0<p)).mpr (by linarith)
      nlinarith
    have HN : (N:ℝ)^(lineExponent a p)≤(netThreshold a)^(lineExponent a p) :=
      Real.rpow_le_rpow hN0.le (lt_of_not_ge hbig).le he
    unfold thinLowerConst
    exact (mul_le_mul (min_le_right _ _) HN (Real.rpow_nonneg hN0.le _)
      (div_nonneg (mul_nonneg (thinStrongBase_pos (by omega : 0<a) b p).le (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (netThreshold_pos (by omega)).le _))).trans_eq
        (div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (netThreshold_pos (by omega)) _)))

theorem thin_strong_lower_fixed {a : ℕ} (ha : 3≤a) (b : ℕ) (p : ℝ) (hp : 1<p) (hp2 : p≤2) :
    ∃ c : ℝ, 0<c ∧ ∀ N : ℕ,1 ≤ N → ∀ S : Set ℝ,S.Nonempty → S⊆Ioi 0 → 
      ∃ V : Finset (ActualGrassmannian (1+b) (a+b)),V.card≤N ∧
        ∃ f : DInput (a+b),Measurable f ∧ 0<actualInputLp p f ∧ actualInputLp p f<⊤ ∧
          ENNReal.ofReal (c*(N:ℝ)^(lineExponent a p))*actualInputLp p f≤actualOutputLp p (actualThinMax V S f) := by
  refine ⟨thinLowerConst a b p,thinLowerConst_pos ha b p,?_⟩
  intro N hN S hS hSpos
  obtain ⟨s,hs⟩ := hS
  have hspos : 0< s := hSpos hs
  let δ := thinLowerDelta a N
  have hd : 0<δ := thinLowerDelta_pos ha hN
  obtain ⟨V,hV,hlevel⟩ := thinScaleWitness ha hN b hspos hs
  let f := thinBoxTest a b δ s
  obtain ⟨hfpos,hffin⟩ := thinBoxTest_nonzero_finite a b hd hspos (by linarith : 0<p)
  refine ⟨V,hV,f,measurable_const.indicator (eucBox_measurable _ _),hfpos,hffin,?_⟩
  have H := (thinRatio_from_level (show 0<a by omega) b hd hspos (by linarith : 0<p) (actualThinMax V S f) hlevel).1
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal (thinLowerConst_scaling ha hN b hp.le hp2)) _).trans H

theorem thin_weak_lower_fixed {a : ℕ} (ha : 3≤a) (b : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ N : ℕ,1 ≤ N → ∀ S : Set ℝ,S.Nonempty → S⊆Ioi 0 → 
      ∃ V : Finset (ActualGrassmannian (1+b) (a+b)),V.card≤N ∧
        ∃ f : DInput (a+b),Measurable f ∧ 0<actualInputLp 1 f ∧ actualInputLp 1 f<⊤ ∧
          ENNReal.ofReal (c*N)*actualInputLp 1 f≤actualWeakL1 (actualThinMax V S f) := by
  refine ⟨thinLowerConst a b 1/2,div_pos (thinLowerConst_pos ha b 1) (by norm_num),?_⟩
  intro N hN S hS hSpos
  obtain ⟨s,hs⟩ := hS
  have hspos : 0< s := hSpos hs
  let δ := thinLowerDelta a N
  have hd : 0<δ := thinLowerDelta_pos ha hN
  obtain ⟨V,hV,hlevel⟩ := thinScaleWitness ha hN b hspos hs
  let f := thinBoxTest a b δ s
  obtain ⟨hfpos,hffin⟩ := thinBoxTest_nonzero_finite a b hd hspos (by norm_num : 0<(1:ℝ))
  refine ⟨V,hV,f,measurable_const.indicator (eucBox_measurable _ _),hfpos,hffin,?_⟩
  have H := (thinRatio_from_level (show 0<a by omega) b hd hspos (by norm_num : 0<(1:ℝ)) (actualThinMax V S f) hlevel).2
  have HL := thinLowerConst_scaling ha hN b (p:=1) (by norm_num) (by norm_num)
  rw [lineExponent_one (by omega : 2≤a),Real.rpow_one,div_one] at HL
  have H' : thinLowerConst a b 1/2*(N:ℝ)≤thinStrongBase a b 1/2*δ^(1-(a:ℝ)) := by
    calc
      _ = thinLowerConst a b 1*(N:ℝ)/2 := by ring
      _ ≤ thinStrongBase a b 1*δ^(1-(a:ℝ))/2 := div_le_div_of_nonneg_right HL (by norm_num)
      _ = _ := by ring
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal H') _).trans H

/-- Actual full sharp strong lower branch of paper Theorem 1.3,
including every prescribed nonempty subset of positive scales. -/
theorem paper_thin_strong_lower : ∀ m k : ℕ, 1 ≤ k → k+2 ≤ m → ∀ p : ℝ,1 < p → p ≤ 2 → 
    ∃ c : ℝ,0<c ∧ ∀ N:ℕ,1 ≤ N → ∀ S:Set ℝ,S.Nonempty → S⊆Ioi 0 → 
      ∃ V : Finset (ActualGrassmannian k m),V.card≤N ∧
        ∃ f : DInput m,Measurable f ∧ 0<actualInputLp p f ∧ actualInputLp p f<⊤ ∧
          ENNReal.ofReal (c*(N:ℝ)^(((m-k+1:ℕ)/p-1)/(m-k:ℕ)))*actualInputLp p f≤
          actualOutputLp p (actualThinMax V S f) := by
  intro m k hk hm p hp hp2
  let a := m-k+1
  let b := k-1
  have ha : 3≤a := by omega
  have Hm : m=a+b := by omega
  have Hk : k=1+b := by omega
  rw [Hm,Hk]
  rw [show a+b-(1+b)+1=a by omega,show a+b-(1+b)=a-1 by omega,Nat.cast_sub (by omega : 1≤a)]
  simpa [lineExponent] using! thin_strong_lower_fixed ha b p hp hp2

/-- Actual full sharp weak lower branch of paper Theorem 1.3. Together with
paper_thin_weak_upper this closes the entirety of its weak endpoint. -/
theorem paper_thin_weak_lower : ∀ m k : ℕ, 1 ≤ k → k+2 ≤ m → 
    ∃ c : ℝ,0<c ∧ ∀ N:ℕ,1 ≤ N → ∀ S:Set ℝ,S.Nonempty → S⊆Ioi 0 → 
      ∃ V : Finset (ActualGrassmannian k m),V.card≤N ∧
        ∃ f : DInput m,Measurable f ∧ 0<actualInputLp 1 f ∧ actualInputLp 1 f<⊤ ∧
          ENNReal.ofReal (c*N)*actualInputLp 1 f≤actualWeakL1 (actualThinMax V S f) := by
  intro m k hk hm
  let a := m-k+1
  let b := k-1
  have ha : 3≤a := by omega
  have Hm : m=a+b := by omega
  have Hk : k=1+b := by omega
  rw [Hm,Hk]
  exact thin_weak_lower_fixed ha b

/-- Entire weak endpoint clause of the actual Theorem 1.3, both bounds and
constants uniform over all N and all nonempty positive scale sets. -/
theorem paper_thin_weak_sharp : ∀ m k : ℕ, 1 ≤ k → k+2 ≤ m →
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ N : ℕ,1 ≤ N →
      ∀ S : Set ℝ,S.Nonempty → S⊆Ioi 0 →
      (∀ V : Finset (ActualGrassmannian k m),V.card≤N →
        ∀ f : DInput m,Measurable f → actualInputLp 1 f<⊤ →
          actualWeakL1 (actualThinMax V S f)≤ENNReal.ofReal (C*N)*actualInputLp 1 f) ∧
      (∃ V : Finset (ActualGrassmannian k m),V.card≤N ∧
        ∃ f : DInput m,Measurable f ∧ 0<actualInputLp 1 f ∧ actualInputLp 1 f<⊤ ∧
          ENNReal.ofReal (c*N)*actualInputLp 1 f≤actualWeakL1 (actualThinMax V S f)) := by
  intro m k hk hm
  obtain ⟨c,hc,hL⟩ := paper_thin_weak_lower m k hk hm
  refine ⟨c,(10:ℝ)^k,hc,by positivity,?_⟩
  intro N hN S hS hSpos
  exact ⟨fun V hV f hf _=>paper_thin_weak_upper k m N (by omega) V hV S hSpos f hf,hL N hN S hS hSpos⟩

/-- Entire weak endpoint clause for the positive line family in Theorem 1.1. -/
theorem paper_line_positive_weak_sharp : ∀ n : ℕ,3 ≤ n →
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ N : ℕ,1 ≤ N →
      (∀ V : Finset (DVec n),AdmissibleDirections V N →
        ∀ f : DInput n,Measurable f → actualInputLp 1 f<⊤ →
          actualWeakL1 (actualFiniteMax .positive V f)≤ENNReal.ofReal (C*N)*actualInputLp 1 f) ∧
      (∃ V : Finset (DVec n),AdmissibleDirections V N ∧
        ∃ f : DInput n,Measurable f ∧ 0<actualInputLp 1 f ∧ actualInputLp 1 f<⊤ ∧
          ENNReal.ofReal (c*N)*actualInputLp 1 f≤actualWeakL1 (actualFiniteMax .positive V f)) := by
  intro n hn
  obtain ⟨c,hc,hL⟩ := paper_line_weak_lower n hn DirectionalKind.positive
  refine ⟨c,10,hc,by norm_num,?_⟩
  intro N hN
  exact ⟨fun V hV f hf _=>paper_line_positive_weak_upper n N V hV f hf,hL N hN⟩

end
end R411

end

/-! ## R411.PositiveL2 -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000

lemma actualLineMax_eq_ratSup {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) :
    actualLineMax v f x=⨆ j : ℕ,actualRatLineMaxBounded v ((j:ℝ)+1) f x := by
  apply le_antisymm
  · by_contra! H
    obtain ⟨a,ha,hA,hB⟩ := ENNReal.lt_iff_exists_real_btwn.mp H
    have ha' : 0<a := ENNReal.ofReal_pos.mp ((zero_le).trans_lt hA)
    have hx : x ∈ {x | ENNReal.ofReal a<actualLineMax v f x} := hB
    rw [actualLineMax_level_eq_rat_union v f a ha'] at hx
    rcases mem_iUnion.mp hx with ⟨j,hj⟩
    exact not_lt_of_ge ((le_iSup (fun j : ℕ=>actualRatLineMaxBounded v ((j:ℝ)+1) f x) j).trans hA.le) hj
  · apply iSup_le
    intro j
    apply iSup_le
    intro q
    exact le_iSup (fun r : {r : ℝ // 0<r}=>actualLineAverage v r.val f x) ⟨q.val,q.property.1⟩

lemma actualLineMax_measurable {n : ℕ} (v : DVec n) {f : DInput n} (hf : Measurable f) :
    Measurable (actualLineMax v f) := by
  have H : actualLineMax v f=fun x=>⨆ j : ℕ,actualRatLineMaxBounded v ((j:ℝ)+1) f x :=
    funext (actualLineMax_eq_ratSup v f)
  rw [H]
  exact Measurable.iSup (fun j=>actualRatLineMaxBounded_measurable v _ hf)

lemma lintegral_twice_Ioo (R : ℝ) (hR : 0≤R) :
    (∫⁻ t in Ioo (0:ℝ) R, ENNReal.ofReal (2*t))=ENNReal.ofReal (R^2) := by
  have hg : IntegrableOn (fun t : ℝ=>2*t) (Ioo 0 R) :=
    (show Continuous (fun t : ℝ=>2*t) by fun_prop).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hg (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    have ht' : 0<t := ht.1; positivity)]
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hR,intervalIntegral.integral_const_mul]
  rw [show (fun t : ℝ=>t)=fun t=>t^1 from funext (fun _=>by simp),integral_pow 1]
  congr 1
  norm_num
  ring

lemma ennreal_square_layer_point (z : ℝ≥0∞) :
    (∫⁻ t in Ioi (0:ℝ), ({t : ℝ | ENNReal.ofReal t<z}).indicator (fun t=>ENNReal.ofReal (2*t)) t)=z^2 := by
  rw [lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const), Measure.restrict_restrict
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
  by_cases hz : z=⊤
  · rw [hz,show (⊤:ℝ≥0∞)^2=⊤ by norm_num]
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    have hsub : Ioo (0:ℝ) ((r:ℝ)+1)⊆{t : ℝ | ENNReal.ofReal t<⊤}∩Ioi 0 :=
      fun t ht=>⟨ENNReal.ofReal_lt_top,ht.1⟩
    refine (show (r:ℝ≥0∞)≤ENNReal.ofReal (((r:ℝ)+1)^2) by
      rw [← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [show 0≤(r:ℝ) by positivity]).trans ?_
    rw [← lintegral_twice_Ioo _ (by positivity)]
    exact lintegral_mono_set hsub
  · have HH : {t : ℝ | ENNReal.ofReal t<z}∩Ioi 0 = Ioo (0:ℝ) z.toReal := by
      ext t
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨h2,(ENNReal.ofReal_lt_iff_lt_toReal h2.le hz).mp h1⟩
      · rintro ⟨h1,h2⟩
        exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le hz).mpr h2,h1⟩
    rw [HH,lintegral_twice_Ioo _ ENNReal.toReal_nonneg,ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hz]

/-- Layer cake for squared arbitrary extended-nonnegative measurable
functions, with no finiteness or integrability assumption. -/
theorem ennreal_square_layer {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    (g : α→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, (g x)^2 ∂μ)=
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*t)*μ {x | ENNReal.ofReal t<g x} := by
  let F : α→ℝ→ℝ≥0∞ := fun x t=>({u : ℝ | ENNReal.ofReal u<g x}).indicator (fun u=>ENNReal.ofReal (2*u)) t
  have hF : Measurable (Function.uncurry F) := by
    have H : MeasurableSet {z : α×ℝ | ENNReal.ofReal z.2<g z.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hg.comp measurable_fst)
    have HE : Function.uncurry F = ({z : α×ℝ | ENNReal.ofReal z.2<g z.1}).indicator
        (fun z=>ENNReal.ofReal (2*z.2)) := by
      funext z
      by_cases hz : ENNReal.ofReal z.2<g z.1 <;> simp [F,Function.uncurry,Set.indicator,hz]
    rw [HE]
    exact (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_snd)).indicator H
  have HE (x : α) : (g x)^2=∫⁻ t in Ioi (0:ℝ),F x t := (ennreal_square_layer_point (g x)).symm
  simp_rw [HE]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards with t
  have H : (fun x=>F x t) = ({x | ENNReal.ofReal t<g x}).indicator (fun _=>ENNReal.ofReal (2*t)) := by
    funext x
    by_cases hx : ENNReal.ofReal t<g x <;> simp [F,Set.indicator,hx]
  rw [H,lintegral_indicator (measurableSet_lt measurable_const hg),lintegral_const,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,mul_comm]

def lineHigh {n : ℕ} (f : DInput n) (a : ℝ) : DInput n :=
  {x | a/2<‖f x‖}.indicator f

lemma lineHigh_measurable {n : ℕ} {f : DInput n} (hf : Measurable f) (a : ℝ) :
    Measurable (lineHigh f a) :=
  hf.indicator (measurableSet_lt measurable_const hf.norm)

lemma lineHigh_point_bound {n : ℕ} (f : DInput n) {a : ℝ} (ha : 0<a) (x : DVec n) :
    ‖f x‖ₑ≤‖lineHigh f a x‖ₑ+ENNReal.ofReal (a/2) := by
  by_cases h : a/2<‖f x‖
  · rw [lineHigh,indicator_of_mem (show x∈{y | a/2<‖f y‖} from h)]
    exact le_self_add
  · rw [lineHigh,indicator_of_notMem (show x∉{y | a/2<‖f y‖} from h),enorm_zero,zero_add,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_of_not_gt h)

lemma actualLineMax_high_bound {n : ℕ} (v : DVec n) {f : DInput n} (hf : Measurable f)
    {a : ℝ} (ha : 0<a) (x : DVec n) :
    actualLineMax v f x≤actualLineMax v (lineHigh f a) x+ENNReal.ofReal (a/2) := by
  apply iSup_le
  intro r
  have hr : 0<r.val := r.property
  have H := lintegral_mono (μ:=(volume:Measure ℝ).restrict (Icc (-r.val) r.val))
    (fun t=>lineHigh_point_bound f ha (x-t•v))
  have HM : Measurable (fun t : ℝ=>‖lineHigh f a (x-t•v)‖ₑ) := (lineHigh_measurable hf a).enorm.comp (by fun_prop)
  rw [lintegral_add_left HM,lintegral_const,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,show r.val-(-r.val)=2*r.val by ring] at H
  unfold actualLineAverage
  refine (mul_le_mul_right H _).trans ?_
  rw [mul_add,mul_left_comm _ (ENNReal.ofReal (a/2)),
    ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,one_div,
    ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,mul_one]
  have Hmax := le_iSup (fun r : {r : ℝ //0<r}=>actualLineAverage v r.val (lineHigh f a) x) r
  change actualLineAverage v r.val (lineHigh f a) x≤actualLineMax v (lineHigh f a) x at Hmax
  unfold actualLineAverage at Hmax
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,one_div] at Hmax
  exact add_le_add_left Hmax _

lemma actualLineMax_level_high_subset {n : ℕ} (v : DVec n) {f : DInput n} (hf : Measurable f)
    {a : ℝ} (ha : 0<a) :
    {x | ENNReal.ofReal a < actualLineMax v f x} ⊆
      {x | ENNReal.ofReal (a/2)<actualLineMax v (lineHigh f a) x} := by
  intro x hx
  change ENNReal.ofReal (a/2)<actualLineMax v (lineHigh f a) x
  by_contra! H
  have HH := (actualLineMax_high_bound v hf ha x).trans (add_le_add_left H _)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),show a/2+a/2=a by ring] at HH
  exact not_lt_of_ge HH hx

lemma actualLineMax_square_distribution_bound {n : ℕ} (v : DVec n) {f : DInput n}
    (hf : Measurable f) (a : ℝ) (ha : 0<a) :
    ENNReal.ofReal (2*a)*volume {x | ENNReal.ofReal a<actualLineMax v f x}≤
      40*∫⁻ x,‖lineHigh f a x‖ₑ := by
  have H := actualLineMax_weak1 v (lineHigh_measurable hf a) (a/2) (by positivity)
  have H' := mul_le_mul_right ((mul_le_mul_right (measure_mono (actualLineMax_level_high_subset v hf ha)) _).trans H) 4
  rw [← mul_assoc,← mul_assoc,
    show (4:ℝ≥0∞)*ENNReal.ofReal (a/2)=ENNReal.ofReal (2*a) by
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
      congr 1
      ring,
    show (4:ℝ≥0∞)*10=40 by norm_num] at H'
  exact H'

lemma lineHigh_orbit_mass {n : ℕ} {f : DInput n} (hf : Measurable f) :
    (∫⁻ a in Ioi (0:ℝ),∫⁻ x,‖lineHigh f a x‖ₑ)=2*∫⁻ x,‖f x‖ₑ^2 := by
  have H : Measurable (Function.uncurry (fun (a : ℝ) (x : DVec n)=>‖lineHigh f a x‖ₑ)) := by
    have HM : MeasurableSet {z : ℝ×DVec n | z.1/2<‖f z.2‖} :=
      measurableSet_lt (measurable_fst.div_const _) (hf.norm.comp measurable_snd)
    have HE : Function.uncurry (fun (a : ℝ) (x : DVec n)=>‖lineHigh f a x‖ₑ) =
      ({z : ℝ×DVec n | z.1/2<‖f z.2‖}).indicator (fun z=>‖f z.2‖ₑ) := by
      funext z
      by_cases h : z.1/2<‖f z.2‖ <;> simp [lineHigh,Function.uncurry,Set.indicator,h]
    rw [HE]
    exact (hf.enorm.comp measurable_snd).indicator HM
  rw [lintegral_lintegral_swap H.aemeasurable,← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_congr_ae
  filter_upwards with x
  have He : (fun a=>‖lineHigh f a x‖ₑ) = (Iio (2*‖f x‖)).indicator (fun _=>‖f x‖ₑ) := by
    funext a
    have Ht : a/2<‖f x‖ ↔ a<2*‖f x‖ := by constructor <;> intro h <;> linarith
    by_cases h : a∈Iio (2*‖f x‖)
    · rw [indicator_of_mem h,lineHigh,indicator_of_mem (show x∈{y | a/2<‖f y‖} from Ht.mpr h)]
    · rw [indicator_of_notMem h,lineHigh,indicator_of_notMem
        (show x∉{y | a/2<‖f y‖} from mt Ht.mp h),enorm_zero]
  rw [He,lintegral_indicator measurableSet_Iio,lintegral_const,Measure.restrict_restrict measurableSet_Iio,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,
    show Iio (2*‖f x‖)∩Ioi 0=Ioo 0 (2*‖f x‖) by ext t; simp [and_comm],
    Real.volume_Ioo,sub_zero,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),← ofReal_norm]
  norm_num
  ring

/-- Genuine all-radius one-direction L² bound in the original physical
model, derived from the actual weak bound by real distribution/layer cake. -/
theorem actualLineMax_square_bound {n : ℕ} (v : DVec n) {f : DInput n} (hf : Measurable f) :
    (∫⁻ x, (actualLineMax v f x)^2)≤80*∫⁻ x,‖f x‖ₑ^2 := by
  rw [ennreal_square_layer (actualLineMax v f) (actualLineMax_measurable v hf)]
  calc
    _ ≤ ∫⁻ a in Ioi (0:ℝ), 40*∫⁻ x,‖lineHigh f a x‖ₑ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with a ha
      exact actualLineMax_square_distribution_bound v hf a ha
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by norm_num),lineHigh_orbit_mass hf,← mul_assoc]
      norm_num

end
end R411

end

/-! ## R411.PoissonFourier -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

def poissonFreq (r : ℝ) (s : ℝ) : ℂ := (Real.exp (-2*Real.pi*r*|s|):ℂ)
def conjugatePoissonFreq (r : ℝ) (s : ℝ) : ℂ := actualSign1D s*poissonFreq r s

def poissonKernel (r t : ℝ) : ℂ := (r/(Real.pi*(r^2+t^2)):ℝ)
def conjugatePoissonKernel (r t : ℝ) : ℂ := (t/(Real.pi*(r^2+t^2)):ℝ)

lemma poissonFreq_integrable (r : ℝ) (hr : 0<r) : Integrable (poissonFreq r) := by
  apply (abelExpAbs_integrable (2*Real.pi*r) (by positivity)).mono'
    (by unfold poissonFreq; fun_prop)
  filter_upwards with t
  unfold poissonFreq
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply le_of_eq
  congr 1
  ring

lemma conjugatePoissonFreq_integrable (r : ℝ) (hr : 0<r) : Integrable (conjugatePoissonFreq r) := by
  apply (poissonFreq_integrable r hr).norm.mono' ((actualSign1D_mikhlin 1).1.mul (by unfold poissonFreq; fun_prop)).aestronglyMeasurable
  filter_upwards with t
  change ‖actualSign1D t * poissonFreq r t‖ ≤ ‖poissonFreq r t‖
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans_eq (one_mul _)
  by_cases h : t=0
  · simp [h,actualSign1D]
  · have H := (actualSign1D_mikhlin 1).2.2.2 0 (by norm_num) t h
    simpa using! H

lemma poissonKernel_integrable (r : ℝ) (hr : 0<r) : Integrable (poissonKernel r) := by
  let c := min (r^2) 1
  have hc : 0<c := lt_min (by positivity) (by norm_num)
  have h1 : ∀ t : ℝ,c*(1+t^2)≤r^2+t^2 := by
    intro t
    have H := mul_le_mul_of_nonneg_right (min_le_right (r^2) (1:ℝ)) (sq_nonneg t)
    have H' := min_le_left (r^2) (1:ℝ)
    unfold c
    nlinarith
  apply (integrable_inv_one_add_sq.const_mul (r/(Real.pi*c))).mono'
    (by unfold poissonKernel; exact (Complex.continuous_ofReal.measurable.comp (measurable_const.div (by fun_prop))).aestronglyMeasurable)
  filter_upwards with t
  unfold poissonKernel
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [← div_eq_mul_inv,div_div]
  apply div_le_div_of_nonneg_left hr.le (by positivity)
  calc
    _ = Real.pi*(c*(1+t^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1 t) Real.pi_pos.le

lemma conjugatePoissonDiff_integrable (r R : ℝ) (hr : 0<r) (hR : 0<R) :
    Integrable (fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t) := by
  let c := min (r^2) 1
  let C := min (R^2) 1
  have hc : 0<c := lt_min (by positivity) (by norm_num)
  have hC : 0<C := lt_min (by positivity) (by norm_num)
  have h1 : ∀ t : ℝ,c*(1+t^2)≤r^2+t^2 := by
    intro t
    have H := mul_le_mul_of_nonneg_right (min_le_right (r^2) (1:ℝ)) (sq_nonneg t)
    have H' := min_le_left (r^2) (1:ℝ)
    unfold c
    nlinarith
  have h2 : ∀ t : ℝ,C*(1+t^2)≤R^2+t^2 := by
    intro t
    have H := mul_le_mul_of_nonneg_right (min_le_right (R^2) (1:ℝ)) (sq_nonneg t)
    have H' := min_le_left (R^2) (1:ℝ)
    unfold C
    nlinarith
  have hmeas (r : ℝ) : Measurable (conjugatePoissonKernel r) :=
    Complex.continuous_ofReal.measurable.comp (measurable_id.div (by fun_prop))
  apply (integrable_inv_one_add_sq.const_mul (|R^2-r^2|/(Real.pi*c*C))).mono' ((hmeas r).sub (hmeas R)).aestronglyMeasurable
  filter_upwards with t
  change ‖conjugatePoissonKernel r t - conjugatePoissonKernel R t‖ ≤ _
  simp only [conjugatePoissonKernel]
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    show t/(Real.pi*(r^2+t^2))-t/(Real.pi*(R^2+t^2))=t*(R^2-r^2)/(Real.pi*((r^2+t^2)*(R^2+t^2))) by
      field_simp [Real.pi_ne_zero,show r^2+t^2≠0 by positivity,show R^2+t^2≠0 by positivity] <;> ring,
    abs_div,abs_mul,abs_of_pos (show 0<Real.pi*((r^2+t^2)*(R^2+t^2)) by positivity)]
  have hden : Real.pi*(c*(1+t^2)*(C*(1+t^2)))≤Real.pi*((r^2+t^2)*(R^2+t^2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (h1 t) (h2 t) (by positivity : 0≤C*(1+t^2)) (by positivity : 0≤r^2+t^2)) Real.pi_pos.le
  have HT : |t|≤1+t^2 := by
    nlinarith [sq_nonneg (|t|-1),sq_abs t,abs_nonneg t]
  calc
    _ ≤ |t| *|R^2-r^2|/(Real.pi*(c*(1+t^2)*(C*(1+t^2)))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ ≤ (1+t^2)*|R^2-r^2|/(Real.pi*(c*(1+t^2)*(C*(1+t^2)))) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right HT (abs_nonneg _)) (by positivity)
    _ = _ := by field_simp [Real.pi_ne_zero,hc.ne',hC.ne',show 1+t^2≠0 by positivity] <;> ring

def halfExp (r : ℝ) (c₁ c₂ : ℂ) (s : ℝ) : ℂ :=
  (Ioi (0:ℝ)).indicator (fun s=>c₁*(Real.exp (-2*Real.pi*r*s):ℂ)) s +
  (Iio (0:ℝ)).indicator (fun s=>c₂*(Real.exp (2*Real.pi*r*s):ℂ)) s

lemma halfExp_inverse (r t : ℝ) (hr : 0<r) (c₁ c₂ : ℂ) :
    𝓕⁻ (halfExp r c₁ c₂) t =
      c₁ / (2*(Real.pi:ℂ)*(↑r-Complex.I*↑t)) +
      c₂ / (2*(Real.pi:ℂ)*(↑r+Complex.I*↑t)) := by
  let a : ℂ := -2*(Real.pi:ℂ)*(↑r-Complex.I*↑t)
  let b : ℂ := -2*(Real.pi:ℂ)*(↑r+Complex.I*↑t)
  have ha : a.re<0 := by simp [a,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]; positivity
  have hb : b.re<0 := by simp [b,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]; positivity
  let g : ℝ→ℂ := (Ioi (0:ℝ)).indicator (fun s=>c₁*Complex.exp (a*s))
  let h : ℝ→ℂ := (Iio (0:ℝ)).indicator (fun s=>c₂*Complex.exp (b*(-s)))
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr ((integrableOn_exp_mul_complex_Ioi ha 0).const_mul _)
  have hh : Integrable h := (integrable_indicator_iff measurableSet_Iio).mpr (by
    have H : IntegrableOn (fun s : ℝ=>c₂*Complex.exp (b*↑s)) (Ioi (-(0:ℝ))) := by simpa using! (integrableOn_exp_mul_complex_Ioi hb 0).const_mul c₂
    simpa using! H.comp_neg_Iio (c:=0))
  rw [Real.fourierInv_eq']
  have Hfun : (fun s : ℝ=>Complex.exp (↑(2*Real.pi*inner ℝ s t)*Complex.I) • halfExp r c₁ c₂ s)=g+h := by
    funext s
    unfold halfExp g h
    rw [smul_eq_mul,RCLike.inner_apply,starRingEnd_apply,star_trivial]
    simp only [Pi.add_apply]
    by_cases hs : 0<s
    · rw [indicator_of_mem (show s∈Ioi (0:ℝ) from hs),indicator_of_notMem (show s∉Iio (0:ℝ) from not_lt_of_ge hs.le),
        indicator_of_mem (show s∈Ioi (0:ℝ) from hs),indicator_of_notMem (show s∉Iio (0:ℝ) from not_lt_of_ge hs.le),add_zero,add_zero]
      rw [mul_left_comm,Complex.ofReal_exp,← Complex.exp_add]
      congr 2
      unfold a
      push_cast
      ring
    · by_cases hs' : s<0
      · rw [indicator_of_notMem (show s∉Ioi (0:ℝ) from hs),indicator_of_mem (show s∈Iio (0:ℝ) from hs'),
          indicator_of_notMem (show s∉Ioi (0:ℝ) from hs),indicator_of_mem (show s∈Iio (0:ℝ) from hs'),zero_add,zero_add]
        rw [mul_left_comm,Complex.ofReal_exp,← Complex.exp_add]
        congr 2
        unfold b
        push_cast
        ring
      · have h0 : s=0 := by linarith
        simp [h0]
  rw [Hfun]
  change (∫ s,g s+h s)=_
  rw [integral_add hg hh]
  have Hpos : (∫ s,g s)=c₁*(-1/a) := by
    unfold g
    rw [integral_indicator measurableSet_Ioi,integral_const_mul,integral_exp_mul_complex_Ioi ha 0]
    simp
  have Hneg : (∫ s,h s)=c₂*(-1/b) := by
    unfold h
    rw [integral_indicator measurableSet_Iio,← integral_Iic_eq_integral_Iio]
    have HC := integral_comp_neg_Ioi (0:ℝ) (fun s=>c₂*Complex.exp (b*(-s:ℝ)))
    simp only [neg_zero,neg_neg,Complex.ofReal_neg] at HC
    rw [← HC]
    rw [integral_const_mul,integral_exp_mul_complex_Ioi hb 0]
    simp
  rw [Hpos,Hneg]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hA : 2*(Real.pi:ℂ)*(↑r-Complex.I*↑t)≠0 := by
    apply mul_ne_zero (mul_ne_zero (by norm_num) hπ)
    intro H
    have hR := congrArg Complex.re H
    simp [Complex.mul_re,Complex.mul_im,Complex.sub_re] at hR
    exact hr.ne' hR
  have hB : 2*(Real.pi:ℂ)*(↑r+Complex.I*↑t)≠0 := by
    apply mul_ne_zero (mul_ne_zero (by norm_num) hπ)
    intro H
    have hR := congrArg Complex.re H
    simp [Complex.mul_re,Complex.mul_im,Complex.add_re] at hR
    exact hr.ne' hR
  unfold a b
  field_simp [hA,hB]

lemma halfLap_pair_formula (r t : ℝ) (hr : 0<r) :
    ((1:ℂ)/(2*(Real.pi:ℂ)*(↑r-Complex.I*↑t))+
      1/(2*(Real.pi:ℂ)*(↑r+Complex.I*↑t)))=poissonKernel r t := by
  have hm : (↑r-Complex.I*↑t:ℂ)≠0 := by
    intro H
    exact hr.ne' (by simpa [Complex.mul_re] using! congrArg Complex.re H)
  have hp : (↑r+Complex.I*↑t:ℂ)≠0 := by
    intro H
    exact hr.ne' (by simpa [Complex.mul_re] using! congrArg Complex.re H)
  have hd : (↑r^2+↑t^2:ℂ)≠0 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  unfold poissonKernel
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,hm,hp,hd]
  ring_nf
  simp [Complex.I_sq]

lemma halfLap_odd_formula (r t : ℝ) (hr : 0<r) :
    ((-Complex.I)/(2*(Real.pi:ℂ)*(↑r-Complex.I*↑t))+
      Complex.I/(2*(Real.pi:ℂ)*(↑r+Complex.I*↑t)))=conjugatePoissonKernel r t := by
  have hm : (↑r-Complex.I*↑t:ℂ)≠0 := by
    intro H
    exact hr.ne' (by simpa [Complex.mul_re] using! congrArg Complex.re H)
  have hp : (↑r+Complex.I*↑t:ℂ)≠0 := by
    intro H
    exact hr.ne' (by simpa [Complex.mul_re] using! congrArg Complex.re H)
  have hd : (↑r^2+↑t^2:ℂ)≠0 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  unfold conjugatePoissonKernel
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,hm,hp,hd]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma poissonFreq_inverse (r : ℝ) (hr : 0<r) :
    𝓕⁻ (poissonFreq r)=poissonKernel r := by
  funext t
  have H : 𝓕⁻ (poissonFreq r) t=𝓕⁻ (halfExp r 1 1) t := by
    rw [Real.fourierInv_eq',Real.fourierInv_eq']
    apply integral_congr_ae
    have H0 : ∀ᵐ s : ℝ ∂volume, s≠0 := by rw [ae_iff]; simp
    filter_upwards [H0] with s hs
    congr 1
    rcases lt_or_gt_of_ne hs with h|h
    · rw [poissonFreq,abs_of_neg h,halfExp,indicator_of_notMem (show s∉Ioi (0:ℝ) from not_lt_of_ge h.le),
        indicator_of_mem (show s∈Iio (0:ℝ) from h),zero_add,one_mul]
      congr 2
      ring
    · rw [poissonFreq,abs_of_pos h,halfExp,indicator_of_mem (show s∈Ioi (0:ℝ) from h),
        indicator_of_notMem (show s∉Iio (0:ℝ) from not_lt_of_ge h.le),add_zero,one_mul]
  rw [H,halfExp_inverse r t hr,halfLap_pair_formula r t hr]

lemma conjugatePoissonFreq_inverse (r : ℝ) (hr : 0<r) :
    𝓕⁻ (conjugatePoissonFreq r)=conjugatePoissonKernel r := by
  have HE : conjugatePoissonFreq r=halfExp r (-Complex.I) Complex.I := by
    funext s
    by_cases hs : s=0
    · simp [hs,conjugatePoissonFreq,actualSign1D,halfExp]
    · rcases lt_or_gt_of_ne hs with h|h
      · rw [conjugatePoissonFreq,actualSign1D_neg h,poissonFreq,abs_of_neg h,halfExp,
          indicator_of_notMem (show s∉Ioi (0:ℝ) from not_lt_of_ge h.le),
          indicator_of_mem (show s∈Iio (0:ℝ) from h),zero_add]
        congr 2
        ring
      · rw [conjugatePoissonFreq,actualSign1D_pos h,poissonFreq,abs_of_pos h,halfExp,
          indicator_of_mem (show s∈Ioi (0:ℝ) from h),indicator_of_notMem (show s∉Iio (0:ℝ) from not_lt_of_ge h.le),add_zero]
  rw [HE]
  funext t
  rw [halfExp_inverse r t hr,halfLap_odd_formula r t hr]

lemma fourier_integrable_of_inverse_integrable {f : ℝ→ℂ} (h : Integrable (𝓕⁻ f)) :
    Integrable (𝓕 f) := by
  have H := ((LinearIsometryEquiv.neg ℝ : ℝ≃ₗᵢ[ℝ] ℝ).measurePreserving.integrable_comp h.aestronglyMeasurable).mpr h
  have HE : (𝓕⁻ f) ∘ (LinearIsometryEquiv.neg ℝ : ℝ≃ₗᵢ[ℝ] ℝ)=𝓕 f := by
    funext t
    change 𝓕⁻ f (-t)=𝓕 f t
    rw [Real.fourierInv_eq_fourier_neg,neg_neg]
  rwa [HE] at H

lemma poissonKernel_fourier (r : ℝ) (hr : 0<r) :
    𝓕 (poissonKernel r)=poissonFreq r := by
  have H := poissonFreq_inverse r hr
  have Hi : Integrable (𝓕⁻ (poissonFreq r)) := by rw [H]; exact poissonKernel_integrable r hr
  have hc : Continuous (poissonFreq r) := by unfold poissonFreq; fun_prop
  have HF := hc.fourier_fourierInv_eq (poissonFreq_integrable r hr) (fourier_integrable_of_inverse_integrable Hi)
  rwa [H] at HF

lemma conjugatePoissonDiff_inverse (r R : ℝ) (hr : 0<r) (hR : 0<R) :
    𝓕⁻ (fun s=>conjugatePoissonFreq r s-conjugatePoissonFreq R s) =
      fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t := by
  funext t
  rw [← congrFun (conjugatePoissonFreq_inverse r hr) t,← congrFun (conjugatePoissonFreq_inverse R hR) t]
  simp only [Real.fourierInv_eq',smul_eq_mul,mul_sub]
  apply integral_sub
  · exact (conjugatePoissonFreq_integrable r hr).bdd_mul (c := 1) (by fun_prop)
      (ae_of_all _ fun s=>by rw [Complex.norm_exp]; simp)
  · exact (conjugatePoissonFreq_integrable R hR).bdd_mul (c := 1) (by fun_prop)
      (ae_of_all _ fun s=>by rw [Complex.norm_exp]; simp)

lemma conjugatePoissonDiff_continuous (r R : ℝ) :
    Continuous (fun s=>conjugatePoissonFreq r s-conjugatePoissonFreq R s) := by
  rw [← continuousOn_univ,← Iic_union_Ici (a:=(0:ℝ))]
  apply ContinuousOn.union_of_isClosed _ _ isClosed_Iic isClosed_Ici
  · apply (show ContinuousOn (fun s=>Complex.I*(poissonFreq r s-poissonFreq R s)) (Iic (0:ℝ)) by unfold poissonFreq; fun_prop).congr
    intro s hs
    change s≤0 at hs
    rcases lt_or_eq_of_le hs with h|h
    · simp [conjugatePoissonFreq,actualSign1D_neg h,mul_sub]
    · simp [h,conjugatePoissonFreq,actualSign1D,poissonFreq]
  · apply (show ContinuousOn (fun s=>-Complex.I*(poissonFreq r s-poissonFreq R s)) (Ici (0:ℝ)) by unfold poissonFreq; fun_prop).congr
    intro s hs
    change 0≤ s at hs
    rcases lt_or_eq_of_le hs with h|h
    · simp [conjugatePoissonFreq,actualSign1D_pos h,mul_sub]
    · simp [← h,conjugatePoissonFreq,actualSign1D,poissonFreq]

/-- Actual ordinary Fourier transforms of each positive Poisson kernel and
of each integrable conjugate-Poisson difference. No distributional premise. -/
theorem conjugatePoissonDiff_fourier (r R : ℝ) (hr : 0<r) (hR : 0<R) :
    𝓕 (fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t)=
      fun s=>conjugatePoissonFreq r s-conjugatePoissonFreq R s := by
  have H := conjugatePoissonDiff_inverse r R hr hR
  have Hi : Integrable (𝓕⁻ (fun s=>conjugatePoissonFreq r s-conjugatePoissonFreq R s)) := by
    rw [H]; exact conjugatePoissonDiff_integrable r R hr hR
  have HF := (conjugatePoissonDiff_continuous r R).fourier_fourierInv_eq
    ((conjugatePoissonFreq_integrable r hr).sub (conjugatePoissonFreq_integrable R hR))
    (fourier_integrable_of_inverse_integrable Hi)
  rwa [H] at HF

end
end R411

end

/-! ## R411.PoissonMaxControl -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal SchwartzMap
noncomputable section
set_option maxHeartbeats 500000

def poissonEnvelope (r t : ℝ) : ℝ := r/(r^2+t^2)
def dyadicRadius (r : ℝ) (j : ℕ) : ℝ := (2:ℝ)^j*r
def dyadicWeight (r : ℝ) (j : ℕ) : ℝ := (4/r)*(1/4:ℝ)^j

lemma dyadicRadius_pos {r : ℝ} (hr : 0<r) (j : ℕ) : 0<dyadicRadius r j := by
  unfold dyadicRadius; positivity

lemma poissonEnvelope_dyadic (r t : ℝ) (hr : 0<r) :
    ∃ j : ℕ, |t|≤dyadicRadius r j ∧ poissonEnvelope r t≤dyadicWeight r j := by
  have he : ∃ j : ℕ,|t|≤dyadicRadius r j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (|t|/r) (show 1<(2:ℝ) by norm_num)
    exact ⟨j,((div_lt_iff₀ hr).mp hj).le⟩
  let j := Nat.find he
  have hj := Nat.find_spec he
  refine ⟨j,hj,?_⟩
  by_cases h0 : j=0
  · rw [h0,dyadicWeight,pow_zero,mul_one,poissonEnvelope]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hr).mpr
    nlinarith [sq_nonneg t]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hmin : dyadicRadius r k < |t| := lt_of_not_ge (Nat.find_min he (show k < j by rw [hk]; omega))
    have Hsq : (dyadicRadius r k)^2≤t^2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (dyadicRadius_pos hr k).le hmin.le _
    have H : r/(r^2+t^2)≤1/((4:ℝ)^k*r) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      unfold dyadicRadius at Hsq
      rw [mul_pow,← pow_mul,show k*2=2*k by omega,pow_mul] at Hsq
      norm_num at Hsq
      nlinarith [sq_nonneg r]
    have HE : dyadicWeight r j=1/((4:ℝ)^k*r) := by
      rw [hk,dyadicWeight,pow_succ,div_pow,one_pow]
      field_simp [hr.ne',show (4:ℝ)^k≠0 by positivity] <;> ring
    rw [HE,poissonEnvelope]
    exact H

lemma poissonEnvelope_le_dyadic_sum (r t : ℝ) (hr : 0<r) :
    ENNReal.ofReal (poissonEnvelope r t) ≤
      ∑' j : ℕ, (Icc (-(dyadicRadius r j)) (dyadicRadius r j)).indicator
        (fun _=>ENNReal.ofReal (dyadicWeight r j)) t := by
  obtain ⟨j,hj,hbd⟩ := poissonEnvelope_dyadic r t hr
  have H := ENNReal.ofReal_le_ofReal hbd
  have hm : t∈Icc (-(dyadicRadius r j)) (dyadicRadius r j) := abs_le.mp hj
  rw [← indicator_of_mem hm (fun _=>ENNReal.ofReal (dyadicWeight r j))] at H
  exact H.trans (ENNReal.le_tsum (f := fun l : ℕ =>
    (Icc (-(dyadicRadius r l)) (dyadicRadius r l)).indicator
      (fun _=>ENNReal.ofReal (dyadicWeight r l)) t) j)

lemma line_mass_le_max {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r) (f : DInput n) (x : DVec n) :
    (∫⁻ t in Icc (-r) r, ‖f (x-t•v)‖ₑ)≤ENNReal.ofReal (2*r)*actualLineMax v f x := by
  have H := le_iSup (fun r : {r : ℝ //0<r}=>actualLineAverage v r.val f x) ⟨r,hr⟩
  unfold actualLineAverage at H
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,one_div] at H
  have H' := mul_le_mul_right H (ENNReal.ofReal (2*r))
  rw [← mul_assoc,ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top,one_mul] at H'
  exact H'

lemma dyadic_weight_radius (r : ℝ) (hr : 0<r) (j : ℕ) :
    ENNReal.ofReal (dyadicWeight r j)*ENNReal.ofReal (2*dyadicRadius r j)=8*(1/2:ℝ≥0∞)^j := by
  rw [← ENNReal.ofReal_mul (by unfold dyadicWeight; positivity)]
  have H : dyadicWeight r j*(2*dyadicRadius r j)=8*(1/2:ℝ)^j := by
    unfold dyadicWeight dyadicRadius
    calc _ = 8*((1/4:ℝ)^j*(2:ℝ)^j) := by field_simp [hr.ne'] <;> ring
         _ = _ := by rw [← mul_pow]; norm_num
  rw [H,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/2)]
  rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
  norm_num

/-- Positive Poisson-type envelope controlled by the actual all-radius
centered maximal along the same real direction, constant 16. -/
theorem poissonEnvelope_line_bound {n : ℕ} (v : DVec n) (r : ℝ) (hr : 0<r)
    {f : DInput n} (hf : Measurable f) (x : DVec n) :
    (∫⁻ t,ENNReal.ofReal (poissonEnvelope r t)*‖f (x-t•v)‖ₑ)≤16*actualLineMax v f x := by
  let G (j : ℕ) (t : ℝ) := (Icc (-(dyadicRadius r j)) (dyadicRadius r j)).indicator
    (fun _=>ENNReal.ofReal (dyadicWeight r j)) t * ‖f (x-t•v)‖ₑ
  have H : (∫⁻ t,ENNReal.ofReal (poissonEnvelope r t)*‖f (x-t•v)‖ₑ) ≤∫⁻ t, ∑' j,G j t := by
    apply lintegral_mono
    intro t
    refine (mul_le_mul_left (poissonEnvelope_le_dyadic_sum r t hr) _).trans_eq ?_
    rw [← ENNReal.tsum_mul_right]
  have HG : ∀ j, AEMeasurable (G j) volume := by
    intro j
    exact ((measurable_const.indicator measurableSet_Icc).mul (hf.enorm.comp (by fun_prop))).aemeasurable
  rw [lintegral_tsum HG] at H
  refine H.trans ?_
  have HS (j : ℕ) : (∫⁻ t,G j t) ≤ 8*(1/2:ℝ≥0∞)^j*actualLineMax v f x := by
    rw [show G j = (Icc (-(dyadicRadius r j)) (dyadicRadius r j)).indicator
      (fun t=>ENNReal.ofReal (dyadicWeight r j)*‖f (x-t•v)‖ₑ) from by
        funext t; unfold G; by_cases h : t∈Icc (-(dyadicRadius r j)) (dyadicRadius r j)
        · rw [indicator_of_mem h,indicator_of_mem h]
        · rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul],
      lintegral_indicator measurableSet_Icc,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_right (line_mass_le_max v (dyadicRadius_pos hr j) f x) _).trans_eq (by
      rw [← mul_assoc,dyadic_weight_radius r hr])
  refine (ENNReal.tsum_le_tsum HS).trans_eq ?_
  simp_rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  norm_num

lemma poissonKernel_norm_le_envelope (r t : ℝ) (hr : 0<r) :
    ‖poissonKernel r t‖≤poissonEnvelope r t := by
  unfold poissonKernel poissonEnvelope
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_left hr.le (by positivity)
  have HP : 1≤Real.pi := by linarith [Real.pi_gt_three]
  simpa only [one_mul] using! mul_le_mul_of_nonneg_right HP (show 0≤r^2+t^2 by positivity)

def sharpTailKernel (r : ℝ) (t : ℝ) : ℂ :=
  (symmetricTail r).indicator (fun t=>((Real.pi:ℂ)⁻¹)*(t:ℂ)⁻¹) t

/-- Exact elementary comparison of original sharp truncation kernel with
the conjugate-Poisson kernel by a positive Poisson envelope. -/
lemma sharpTail_conjugate_compare (r t : ℝ) (hr : 0<r) :
    ‖sharpTailKernel r t-conjugatePoissonKernel r t‖≤poissonEnvelope r t := by
  have Hπ : 1≤Real.pi := by linarith [Real.pi_gt_three]
  by_cases ht : t∈symmetricTail r
  · have ht' : r < |t| := ht
    have ht0 : t≠0 := by intro H; simp [H] at ht'; linarith
    rw [sharpTailKernel,indicator_of_mem ht,← Complex.ofReal_inv,← Complex.ofReal_inv,
      ← Complex.ofReal_mul,conjugatePoissonKernel,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [show Real.pi⁻¹*t⁻¹-t/(Real.pi*(r^2+t^2))=
      (r^2)/(Real.pi*t*(r^2+t^2)) by field_simp [Real.pi_ne_zero,ht0,show r^2+t^2≠0 by positivity] <;> ring,
      abs_div,abs_mul,abs_mul,abs_of_pos (by positivity : 0<Real.pi),
      abs_of_pos (by positivity : 0<r^2+t^2),abs_of_nonneg (sq_nonneg r)]
    unfold poissonEnvelope
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_left ht'.le hr.le
    have H' := mul_le_mul_of_nonneg_right Hπ (abs_nonneg t)
    have H'' : r*|t| ≤ r*(Real.pi*|t|) := by simpa only [one_mul] using! mul_le_mul_of_nonneg_left H' hr.le
    nlinarith [mul_le_mul_of_nonneg_right (H.trans H'') (show 0≤r^2+t^2 by positivity)]
  · have ht' : |t|≤r := le_of_not_gt ht
    rw [sharpTailKernel,indicator_of_notMem ht,zero_sub,norm_neg,conjugatePoissonKernel,Complex.norm_real,
      Real.norm_eq_abs,abs_div,abs_of_pos (show 0<Real.pi*(r^2+t^2) by positivity)]
    unfold poissonEnvelope
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_right Hπ hr.le
    nlinarith [mul_le_mul_of_nonneg_right (ht'.trans (by linarith : r≤r*Real.pi)) (show 0≤r^2+t^2 by positivity)]

end
end R411

end

/-! ## R411.PoissonL2Convolution -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

lemma ae_line_congr {n : ℕ} (v : DVec n) {f g : DInput n}
    (hf : Measurable f) (hg : Measurable g) (h : f=ᵐ[volume]g) :
    ∀ᵐ x : DVec n ∂volume, ∀ᵐ t : ℝ ∂volume, f (x-t•v)=g (x-t•v) := by
  have he : MeasurableSet {z : ℝ×DVec n | f (z.2-z.1•v)=g (z.2-z.1•v)} :=
    measurableSet_eq_fun (hf.comp (by fun_prop)) (hg.comp (by fun_prop))
  apply (Measure.ae_ae_comm he).mp
  filter_upwards with t
  let T : DVec n→DVec n := fun x=>x-t•v
  have hT : MeasurePreserving T volume volume := measurePreserving_sub_right volume (t•v)
  exact ae_eq_comp hT.measurable.aemeasurable (by rw [hT.map_eq]; exact h)

lemma actualLineConv_congr_ae {n : ℕ} (v : DVec n) (k : ℝ→ℂ)
    {f g : DInput n} (hf : Measurable f) (hg : Measurable g) (h : f=ᵐ[volume]g) :
    actualLineConv v k f=ᵐ[volume]actualLineConv v k g := by
  filter_upwards [ae_line_congr v hf hg h] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with t ht
  rw [ht]

lemma actualLineConv_measurable {n : ℕ} (v : DVec n) {k : ℝ→ℂ} (hk : Measurable k)
    {f : DInput n} (hf : Measurable f) : Measurable (actualLineConv v k f) := by
  have H : StronglyMeasurable (fun z : DVec n×ℝ=>k z.2*f (z.1-z.2•v)) :=
    ((hk.comp measurable_snd).mul (hf.comp (by fun_prop))).stronglyMeasurable
  exact H.integral_prod_right.measurable

/-- On arbitrary functions the integral formula is Mathlib's raw seminorm.
The full seminorm agrees on every a.e. strongly measurable representative. -/
lemma raw_two_eq {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε] [ENorm ε]
    {μ : Measure α} {f : α → ε} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = eLpNorm' f 2 μ := by
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf, ENNReal.toReal_ofNat]

lemma eLpNorm_two_square_eq {n : ℕ} (f : DInput n) :
    (eLpNorm' f 2 volume)^2 = ∫⁻ x, ‖f x‖ₑ^2 := by
  unfold eLpNorm'
  norm_num [ENNReal.rpow_ofNat]
  rw [← ENNReal.rpow_ofNat,← ENNReal.rpow_mul]
  norm_num

lemma line_max_finite_ae {n : ℕ} (v : DVec n) {f : DInput n} (hf : Measurable f)
    (hL : MemLp f 2 volume) : ∀ᵐ x ∂volume, actualLineMax v f x<⊤ := by
  have H := actualLineMax_square_bound v hf
  have H' : (∫⁻ x, (actualLineMax v f x)^2)<⊤ :=
    H.trans_lt (by rw [← eLpNorm_two_square_eq, ← raw_two_eq hL.aestronglyMeasurable]; exact ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top hL.eLpNorm_lt_top))
  filter_upwards [ae_lt_top ((actualLineMax_measurable v hf).pow_const 2) H'.ne] with x hx
  by_contra hn
  rw [not_lt,top_le_iff] at hn
  simp [hn] at hx

lemma lineConv_envelope_bound {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    {f : DInput n} (hf : Measurable f) (x : DVec n) :
    ‖actualLineConv v k f x‖ₑ≤16*actualLineMax v f x := by
  unfold actualLineConv
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  exact (lintegral_mono (fun t=>by
    rw [enorm_mul,← ofReal_norm]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hk t)) _)).trans
    (poissonEnvelope_line_bound v r hr hf x)

lemma lineConv_envelope_integrable_ae {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    {f : DInput n} (hf : Measurable f) (hL : MemLp f 2 volume) :
    ∀ᵐ x ∂volume, Integrable (fun t : ℝ=> k t*f (x-t•v)) := by
  filter_upwards [line_max_finite_ae v hf hL] with x hx
  refine ⟨(hkM.mul (hf.comp (by fun_prop))).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine ((lintegral_mono (fun t=>by
    rw [enorm_mul,← ofReal_norm]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hk t)) _)).trans
    (poissonEnvelope_line_bound v r hr hf x)).trans_lt (ENNReal.mul_lt_top (by norm_num) hx)

lemma lineConv_envelope_sq_bound {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    {f : DInput n} (hf : Measurable f) :
    (eLpNorm' (actualLineConv v k f) 2 volume)^2 ≤144^2*(eLpNorm' f 2 volume)^2 := by
  rw [eLpNorm_two_square_eq,eLpNorm_two_square_eq]
  calc
    _ ≤ ∫⁻ x, (16*actualLineMax v f x)^2 := lintegral_mono (fun x=>by gcongr; exact lineConv_envelope_bound v hr hk hf x)
    _ = 256*∫⁻ x,(actualLineMax v f x)^2 := by
      simp_rw [mul_pow,show (16:ℝ≥0∞)^2=256 by norm_num]
      rw [lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 256*(80*∫⁻ x,‖f x‖ₑ^2) := mul_le_mul_right (actualLineMax_square_bound v hf) _
    _ ≤ _ := by rw [← mul_assoc]; gcongr; norm_num

lemma lineConv_envelope_eLpNorm_bound {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    {f : DInput n} (hf : Measurable f) :
    eLpNorm' (actualLineConv v k f) 2 volume ≤144*eLpNorm' f 2 volume := by
  have H := ENNReal.rpow_le_rpow (lineConv_envelope_sq_bound v hr hk hf) (show 0≤(1/2:ℝ) by norm_num)
  rw [← mul_pow] at H
  have Hhalf (a : ℝ≥0∞) : (a^2)^(1/2:ℝ)=a := by
    rw [← ENNReal.rpow_natCast a 2,← ENNReal.rpow_mul]
    norm_num
  simpa only [Hhalf] using! H

lemma lineConv_envelope_memLp {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    {f : DInput n} (hf : Measurable f) (hL : MemLp f 2 volume) :
    MemLp (actualLineConv v k f) 2 volume := by
  apply (memLp_iff_eLpNorm_of_pos (by norm_num : (0:ℝ≥0∞) < 2)).mpr
  rw [raw_two_eq (actualLineConv_measurable v hkM hf).aestronglyMeasurable]
  have hraw := hL.eLpNorm_lt_top
  rw [raw_two_eq hL.aestronglyMeasurable] at hraw
  exact (lineConv_envelope_eLpNorm_bound v hr hk hf).trans_lt
     (ENNReal.mul_lt_top (by norm_num) hraw)

def envelopeConvLp {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    (f : ActualL2 n) : ActualL2 n :=
  (lineConv_envelope_memLp v hr hkM hk (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).toLp
    (actualLineConv v k f)

lemma envelopeConvLp_ae {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    (f : ActualL2 n) : (envelopeConvLp v hr hkM hk f : DVec n→ℂ)=ᵐ[volume] actualLineConv v k f :=
  (lineConv_envelope_memLp v hr hkM hk (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).coeFn_toLp

lemma envelopeConvLp_norm {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    (f : ActualL2 n) : ‖envelopeConvLp v hr hkM hk f‖≤144*‖f‖ := by
  rw [envelopeConvLp,Lp.norm_toLp,Lp.norm_def]
  have hraw := lineConv_envelope_eLpNorm_bound v hr hk (Lp.stronglyMeasurable f).measurable
  rw [← raw_two_eq (actualLineConv_measurable v hkM (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable,
    ← raw_two_eq (Lp.aestronglyMeasurable f)] at hraw
  have H := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by norm_num) (Lp.eLpNorm_lt_top f).ne)
    hraw
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] using! H

lemma envelopeConvLp_sub {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hk : ∀ t, ‖k t‖≤poissonEnvelope r t)
    (f g : ActualL2 n) : envelopeConvLp v hr hkM hk (f-g) =
      envelopeConvLp v hr hkM hk f-envelopeConvLp v hr hkM hk g := by
  apply Lp.ext
  have hfg := actualLineConv_congr_ae v k (Lp.stronglyMeasurable (f-g)).measurable
    ((Lp.stronglyMeasurable f).measurable.sub (Lp.stronglyMeasurable g).measurable) (Lp.coeFn_sub f g)
  filter_upwards [envelopeConvLp_ae v hr hkM hk (f-g), envelopeConvLp_ae v hr hkM hk f,
    envelopeConvLp_ae v hr hkM hk g, Lp.coeFn_sub (envelopeConvLp v hr hkM hk f) (envelopeConvLp v hr hkM hk g),
    hfg, lineConv_envelope_integrable_ae v hr hkM hk (Lp.stronglyMeasurable f).measurable (Lp.memLp f),
    lineConv_envelope_integrable_ae v hr hkM hk (Lp.stronglyMeasurable g).measurable (Lp.memLp g)]
    with x h1 h2 h3 h4 h5 hi hj
  rw [h1,h5,h4,Pi.sub_apply,h2,h3,actualLineConv,actualLineConv,actualLineConv]
  simp only [Pi.sub_apply,mul_sub]
  exact integral_sub hi hj

lemma envelopeConvLp_continuous {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hk : ∀ t, ‖k t‖≤poissonEnvelope r t) :
    Continuous (envelopeConvLp (n:=n) v hr hkM hk) := by
  apply (show LipschitzWith (144:NNReal) (envelopeConvLp v hr hkM hk) from ?_).continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  rw [dist_eq_norm,dist_eq_norm,← envelopeConvLp_sub]
  exact envelopeConvLp_norm v hr hkM hk (f-g)

lemma actualFourierMultiplier_continuous {n : ℕ} (m : ActualSymbol n) :
    Continuous (actualFourierMultiplier m) :=
  ((actualFourierMultiplierLM m).mkContinuous m.C (actualFourierMultiplier_norm_le m)).continuous

lemma actualFourierMultiplier_congr {n : ℕ} {m m' : ActualSymbol n}
    (h : ∀ ξ,m.m ξ=m'.m ξ) (f : ActualL2 n) :
    actualFourierMultiplier m f=actualFourierMultiplier m' f := by
  apply (actualFourierL2 n).injective
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae m f,actualFourierMultiplier_freq_ae m' f] with ξ h1 h2
  rw [h1,h2,h ξ]

/-- True physical positive Poisson convolution of every actual L² input equals
its completed Fourier multiplier; no Schwartz-only density assumption left. -/
theorem envelopeConvLp_eq_multiplier {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hkI : Integrable k)
    (hk : ∀ t, ‖k t‖≤poissonEnvelope r t) (u : ActualL2 n) :
    envelopeConvLp v hr hkM hk u = actualFourierMultiplier (lineConvSymbol v k hkI) u := by
  refine (actualSchwartz_dense (n:=n)).induction_on (p:=fun u=>envelopeConvLp v hr hkM hk u=actualFourierMultiplier (lineConvSymbol v k hkI) u) u ?_ ?_
  · exact isClosed_eq (envelopeConvLp_continuous v hr hkM hk)
      (actualFourierMultiplier_continuous _)
  · intro f
    change envelopeConvLp v hr hkM hk (schwartzEmbed n f)=actualFourierMultiplier (lineConvSymbol v k hkI) (schwartzEmbed n f)
    rw [← actualLineConv_eq_multiplier v hkI hkM f]
    apply Lp.ext
    exact (envelopeConvLp_ae v hr hkM hk _).trans
      ((actualLineConv_congr_ae v k (Lp.stronglyMeasurable (schwartzEmbed n f)).measurable
      f.continuous.measurable (f.coeFn_toLp (p := 2) (by norm_num) volume)).trans
      (actualLineConv_memLp v hkI hkM f).coeFn_toLp.symm)

end
end R411

end

/-! ## R411.ConjugatePoissonBridge -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

def actualPoissonSymbol {n : ℕ} (v : DVec n) (r : ℝ) (hr : 0<r) : ActualSymbol n where
  m ξ := poissonFreq r (inner ℝ v ξ)
  C := 1
  measurable := by unfold poissonFreq; fun_prop
  bound ξ := by
    unfold poissonFreq
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by
      have H : 0 ≤ 2*Real.pi*r*|inner ℝ v ξ| := by positivity
      linarith)

def actualConjugatePoissonSymbol {n : ℕ} (v : DVec n) (r : ℝ) (hr : 0<r) : ActualSymbol n where
  m ξ := conjugatePoissonFreq r (inner ℝ v ξ)
  C := 1
  measurable := ((actualSign1D_mikhlin 1).1.comp (by fun_prop)).mul
    (actualPoissonSymbol v r hr).measurable
  bound ξ := by
    unfold conjugatePoissonFreq
    rw [norm_mul]
    have H := (actualHilbertSymbol v).bound ξ
    change ‖actualSign1D (inner ℝ ξ v)‖ ≤ 1 at H
    have H' : ‖actualSign1D (inner ℝ v ξ)‖≤1 := by rw [real_inner_comm ξ v]; exact H
    exact (mul_le_mul H' ((actualPoissonSymbol v r hr).bound ξ) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)

lemma poissonMultiplier_eq_physical {n : ℕ} (v : DVec n) (r : ℝ) (hr : 0<r)
    (u : ActualL2 n) :
    (actualFourierMultiplier (actualPoissonSymbol v r hr) u : DVec n→ℂ)=ᵐ[volume]
     actualLineConv v (poissonKernel r) u := by
  have hm : Measurable (poissonKernel r) := by unfold poissonKernel; fun_prop
  have hb := poissonKernel_norm_le_envelope r
  have hb' : ∀ t, ‖poissonKernel r t‖≤poissonEnvelope r t := fun t=>hb t hr
  have H := envelopeConvLp_eq_multiplier v hr hm (poissonKernel_integrable r hr) hb' u
  have H' : actualFourierMultiplier (lineConvSymbol v (poissonKernel r) (poissonKernel_integrable r hr)) u =
      actualFourierMultiplier (actualPoissonSymbol v r hr) u := by
    apply actualFourierMultiplier_congr
    intro ξ
    exact congrFun (poissonKernel_fourier r hr) (inner ℝ v ξ)
  rw [← H',← H]
  exact envelopeConvLp_ae v hr hm hb' u

lemma conjugatePoissonMultiplier_comp {n : ℕ} (v : DVec n) (r : ℝ) (hr : 0<r)
    (u : ActualL2 n) : actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) u =
    actualFourierMultiplier (actualPoissonSymbol v r hr) (actualFourierMultiplier (actualHilbertSymbol v) u) := by
  apply (actualFourierL2 n).injective
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae (actualConjugatePoissonSymbol v r hr) u,
    actualFourierMultiplier_freq_ae (actualPoissonSymbol v r hr) (actualFourierMultiplier (actualHilbertSymbol v) u),
    actualFourierMultiplier_freq_ae (actualHilbertSymbol v) u] with ξ h1 h2 h3
  rw [h1,h2,h3]
  change (actualSign1D (inner ℝ v ξ)*poissonFreq r (inner ℝ v ξ)) * _ =
    poissonFreq r (inner ℝ v ξ)*(actualSign1D (inner ℝ ξ v)*_)
  rw [real_inner_comm ξ v]
  ring

lemma multiplier_tendsto_zero {n : ℕ} (m : ℕ→ActualSymbol n)
    (hC : ∀ j,(m j).C≤1) (hlim : ∀ ξ,Tendsto (fun j=>(m j).m ξ) atTop (nhds 0))
    (u : ActualL2 n) : Tendsto (fun j=>actualFourierMultiplier (m j) u) atTop (nhds 0) := by
  let F := actualFourierL2 n u
  have hF : Integrable (fun ξ=>‖F ξ‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have H : Tendsto (fun j : ℕ=>∫ ξ,‖(m j).m ξ*F ξ‖^2) atTop (nhds (∫ _ : DVec n,(0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun ξ=>‖F ξ‖^2)
    · intro j
      exact ((m j).measurable.mul (Lp.stronglyMeasurable F).measurable).norm.pow_const 2 |>.aestronglyMeasurable
    · exact hF
    · intro j
      filter_upwards with ξ
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_mul]
      have H0 := ((m j).bound ξ).trans (hC j)
      gcongr
      exact (mul_le_mul_of_nonneg_right H0 (norm_nonneg (F ξ))).trans_eq (one_mul _)
    · filter_upwards with ξ
      simpa using! ((hlim ξ).mul (tendsto_const_nhds (x:=F ξ))).norm.pow 2
  have HE (j : ℕ) : ‖actualFourierMultiplier (m j) u‖^2= ∫ ξ,‖(m j).m ξ*F ξ‖^2 := by
    rw [← (actualFourierL2 n).norm_map,actualL2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [actualFourierMultiplier_freq_ae (m j) u] with ξ hx
    rw [hx]
  simp_rw [← HE,integral_zero] at H
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have HS := (Real.continuous_sqrt.tendsto (0:ℝ)).comp H
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using! HS

def bigRadius (j : ℕ) : ℝ := (j:ℝ)+1
lemma bigRadius_pos (j : ℕ) : 0<bigRadius j := by unfold bigRadius; positivity
lemma bigRadius_tendsto : Tendsto bigRadius atTop atTop := by
  exact ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)).congr
    (fun j=>by simp [bigRadius,Function.comp_def])
lemma bigRadius_inv_tendsto : Tendsto (fun j=>(bigRadius j)⁻¹) atTop (nhds 0) := by
  convert abelDelta_tendsto using 1
  funext j
  simp [bigRadius,abelDelta,one_div]

lemma conjugatePoissonFreq_tendsto (s : ℝ) :
    Tendsto (fun j=>conjugatePoissonFreq (bigRadius j) s) atTop (nhds 0) := by
  by_cases hs : s=0
  · simp [hs,conjugatePoissonFreq,actualSign1D,tendsto_const_nhds]
  · have hc : -2*Real.pi*|s|<0 := by
      have H := abs_pos.mpr hs
      nlinarith [Real.pi_pos]
    have H := (Real.tendsto_exp_atBot.comp (bigRadius_tendsto.atTop_mul_neg hc tendsto_const_nhds)).ofReal.const_mul (actualSign1D s)
    convert H using 1
    · funext j
      unfold conjugatePoissonFreq poissonFreq
      simp only [Function.comp_apply]
      congr 2
      ring
    · simp

lemma conjugatePoissonMultiplier_large_tendsto {n : ℕ} (v : DVec n) (u : ActualL2 n) :
    Tendsto (fun j=>actualFourierMultiplier (actualConjugatePoissonSymbol v (bigRadius j) (bigRadius_pos j)) u)
      atTop (nhds 0) :=
  multiplier_tendsto_zero _ (fun j=>le_rfl) (fun ξ=>conjugatePoissonFreq_tendsto (inner ℝ v ξ)) u

lemma conjugatePoissonKernel_norm_bound (r t : ℝ) (hr : 0<r) :
    ‖conjugatePoissonKernel r t‖≤r⁻¹ := by
  unfold conjugatePoissonKernel
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (show 0<Real.pi*(r^2+t^2) by positivity)]
  rw [← one_div]
  apply (div_le_div_iff₀ (by positivity) hr).mpr
  have H0 : |t| * r≤r^2+t^2 := by nlinarith [sq_abs t,sq_nonneg (r-|t|)]
  have Hπ : 1≤Real.pi := by linarith [Real.pi_gt_three]
  exact H0.trans (by simpa only [one_mul] using! mul_le_mul_of_nonneg_right Hπ (show 0≤r^2+t^2 by positivity))

lemma conjugatePoisson_conv_integrable {n : ℕ} (v : DVec n) (hv : v≠0) (r : ℝ) (hr : 0<r)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    Integrable (fun t : ℝ=>conjugatePoissonKernel r t*f (x-t•v)) := by
  have hf : Integrable (fun t : ℝ=>f (x-t•v)) := by
    simpa [sub_eq_add_neg,smul_neg] using! line_schwartz_integrable x (-v) (neg_ne_zero.mpr hv) f
  exact hf.bdd_mul ((show Measurable (conjugatePoissonKernel r) by unfold conjugatePoissonKernel; fun_prop).aestronglyMeasurable)
    (ae_of_all _ fun t=>conjugatePoissonKernel_norm_bound r t hr)

lemma conjugatePoisson_conv_large_tendsto {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    Tendsto (fun j=>actualLineConv v (conjugatePoissonKernel (bigRadius j)) f x) atTop (nhds 0) := by
  have hf : Integrable (fun t : ℝ=>f (x-t•v)) := by
    simpa [sub_eq_add_neg,smul_neg] using! line_schwartz_integrable x (-v) (neg_ne_zero.mpr hv) f
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  apply squeeze_zero (fun j=>norm_nonneg _) (fun j=> show ‖actualLineConv v (conjugatePoissonKernel (bigRadius j)) f x‖ ≤
    (bigRadius j)⁻¹*(∫ t,‖f (x-t•v)‖) from by
    unfold actualLineConv
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hf.norm.const_mul _)
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (conjugatePoissonKernel_norm_bound _ _ (bigRadius_pos j)) (norm_nonneg _))
  simpa using! bigRadius_inv_tendsto.mul_const (∫ t,‖f (x-t•v)‖)

lemma conjugatePoissonDiffLp_eq_sub {n : ℕ} (v : DVec n) (r R : ℝ)
    (hr : 0<r) (hR : 0<R) (f : 𝓢(DVec n,ℂ)) :
    actualFourierMultiplier (lineConvSymbol v (fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t)
      (conjugatePoissonDiff_integrable r R hr hR)) (schwartzEmbed n f) =
    actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) (schwartzEmbed n f) -
    actualFourierMultiplier (actualConjugatePoissonSymbol v R hR) (schwartzEmbed n f) := by
  apply (actualFourierL2 n).injective
  rw [map_sub]
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae (lineConvSymbol v (fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t)
      (conjugatePoissonDiff_integrable r R hr hR)) (schwartzEmbed n f),
    actualFourierMultiplier_freq_ae (actualConjugatePoissonSymbol v r hr) (schwartzEmbed n f),
    actualFourierMultiplier_freq_ae (actualConjugatePoissonSymbol v R hR) (schwartzEmbed n f),
    Lp.coeFn_sub (actualFourierL2 n (actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) (schwartzEmbed n f)))
      (actualFourierL2 n (actualFourierMultiplier (actualConjugatePoissonSymbol v R hR) (schwartzEmbed n f)))] with ξ h1 h2 h3 h4
  rw [h1,h4,Pi.sub_apply,h2,h3]
  change 𝓕 (fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t) (inner ℝ v ξ)*_ =
    conjugatePoissonFreq r (inner ℝ v ξ)*_ - conjugatePoissonFreq R (inner ℝ v ξ)*_
  rw [conjugatePoissonDiff_fourier r R hr hR]
  simp only [sub_mul]

/-- Every true Schwartz-line conjugate Poisson integral is the original
completed L² sign multiplier followed by positive Poisson convolution. -/
theorem conjugatePoissonMultiplier_eq_physical_schwartz {n : ℕ} (v : DVec n) (hv : v≠0)
    (r : ℝ) (hr : 0<r) (f : 𝓢(DVec n,ℂ)) :
    (actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) (schwartzEmbed n f) : DVec n→ℂ)
      =ᵐ[volume] actualLineConv v (conjugatePoissonKernel r) f := by
  let A := actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) (schwartzEmbed n f)
  let F (j : ℕ) : ActualL2 n := A-actualFourierMultiplier
    (actualConjugatePoissonSymbol v (bigRadius j) (bigRadius_pos j)) (schwartzEmbed n f)
  have hF : Tendsto F atTop (nhds A) := by
    simpa only [F,sub_zero] using! (tendsto_const_nhds (x:=A)).sub (conjugatePoissonMultiplier_large_tendsto v (schwartzEmbed n f))
  have hAe (j : ℕ) : (F j : DVec n→ℂ)=ᵐ[volume] fun x=>actualLineConv v (conjugatePoissonKernel r) f x-
      actualLineConv v (conjugatePoissonKernel (bigRadius j)) f x := by
    let k := fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel (bigRadius j) t
    have hI : Integrable k := conjugatePoissonDiff_integrable r _ hr (bigRadius_pos j)
    have hM : Measurable k := by unfold k conjugatePoissonKernel; fun_prop
    have H := actualLineConv_eq_multiplier v hI hM f
    rw [conjugatePoissonDiffLp_eq_sub v r (bigRadius j) hr (bigRadius_pos j) f] at H
    change (actualLineConv_memLp v hI hM f).toLp (actualLineConv v k f)=F j at H
    rw [← H]
    filter_upwards [(actualLineConv_memLp v hI hM f).coeFn_toLp] with x hx
    rw [hx]
    unfold actualLineConv k
    simp_rw [sub_mul]
    exact integral_sub (conjugatePoisson_conv_integrable v hv r hr f x)
      (conjugatePoisson_conv_integrable v hv _ (bigRadius_pos j) f x)
  obtain ⟨ns,hns,hconv⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  filter_upwards [hconv,ae_all_iff.mpr hAe] with x hx he
  have H := (tendsto_const_nhds (x:=actualLineConv v (conjugatePoissonKernel r) f x)).sub
    (conjugatePoisson_conv_large_tendsto v hv f x)
  have H' := H.comp hns.tendsto_atTop
  have HT := hx.congr (fun j=>he (ns j))
  simpa using! tendsto_nhds_unique HT H'

end
end R411

end

/-! ## R411.LineFiberL2 -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def lineSlab {n : ℕ} (v : DVec n) (R : ℝ) : Set (DVec n) :=
  {x | |inner ℝ x v|≤R}

lemma lineSlab_measurable {n : ℕ} (v : DVec n) (R : ℝ) : MeasurableSet (lineSlab v R) :=
  measurableSet_le (by fun_prop) measurable_const

lemma lineSlab_time_measure {n : ℕ} (v : DVec n) (hv : v≠0) (R : ℝ) (y : DVec n) :
    (volume:Measure ℝ) {t | y+t•v∈lineSlab v R}≤ENNReal.ofReal (2*R/‖v‖^2) := by
  have hQ : 0<‖v‖^2 := by positivity
  have H : {t : ℝ | y+t•v∈lineSlab v R} =
      Icc ((-R-inner ℝ y v)/‖v‖^2) ((R-inner ℝ y v)/‖v‖^2) := by
    ext t
    simp only [mem_setOf_eq,lineSlab,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,abs_le,mem_Icc,
      div_le_iff₀ hQ,le_div_iff₀ hQ]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rw [H,Real.volume_Icc]
  apply le_of_eq
  congr 1
  ring

lemma lineFiber_slab_bound {n : ℕ} (v : DVec n) (hv : v≠0) (R : ℝ)
    {f : DInput n} (hf : Measurable f) :
    (∫⁻ x in lineSlab v R, ∫⁻ t : ℝ,‖f (x-t•v)‖ₑ^2) ≤
    ENNReal.ofReal (2*R/‖v‖^2)*(∫⁻ y,‖f y‖ₑ^2) := by
  classical
  let g : DVec n→ℝ≥0∞ := fun y=>‖f y‖ₑ^2
  let S := lineSlab v R
  have hS : MeasurableSet S := lineSlab_measurable v R
  have hg : Measurable g := hf.enorm.pow_const 2
  rw [show (∫⁻ x in S,∫⁻ t : ℝ, g (x-t•v)) = ∫⁻ t : ℝ,∫⁻ x in S,g (x-t•v) from
    (lintegral_lintegral_swap (by exact (hg.comp (by fun_prop : Measurable (fun z : DVec n×ℝ=>z.1-z.2•v))).aemeasurable))]
  have ht (t : ℝ) : (∫⁻ x in S,g (x-t•v))=∫⁻ y, (fun x=>S.indicator (fun x=>g (x-t•v)) x) (y+t•v) := by
    rw [← lintegral_indicator hS,lintegral_add_right_eq_self]
  simp_rw [ht]
  have H : (fun t : ℝ=>∫⁻ y,(fun x=>S.indicator (fun x=>g (x-t•v)) x) (y+t•v)) =
      fun t=>∫⁻ y,(fun z : DVec n×ℝ=> if z.1+z.2•v∈S then g z.1 else 0) (y,t) := by
    funext t
    apply lintegral_congr
    intro y
    by_cases h : y+t•v∈S
    · simp [indicator_of_mem h,h]
    · simp [indicator_of_notMem h,h]
  have hm : Measurable (fun z : DVec n×ℝ=> if z.1+z.2•v∈S then g z.1 else 0) :=
    (hg.comp measurable_fst).piecewise (hS.preimage (by fun_prop)) measurable_const
  rw [H,lintegral_lintegral_swap (f:=fun (t : ℝ) (y : DVec n)=>if y+t•v∈S then g y else 0) (hm.comp measurable_swap).aemeasurable]
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (2*R/‖v‖^2)*g y := by
      apply lintegral_mono
      intro y
      let A : Set ℝ := {t | y+t•v∈S}
      have hA : MeasurableSet A := hS.preimage (by fun_prop)
      have HE : (fun t : ℝ=>if y+t•v∈S then g y else 0)=A.indicator (fun _=>g y) := by
        funext t; rfl
      change (∫⁻ t : ℝ, if y+t•v∈S then g y else 0)≤ENNReal.ofReal (2*R/‖v‖^2)*g y
      rw [HE,lintegral_indicator hA,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,mul_comm]
      exact mul_le_mul_left (lineSlab_time_measure v hv R y) _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- A true arbitrary real-direction L² slice theorem with the actual global
Lebesgue representative; no unstated disintegration assumption. -/
theorem lineFiber_memLp_ae {n : ℕ} (v : DVec n) (hv : v≠0)
    {f : DInput n} (hf : Measurable f) (hL : MemLp f 2 volume) :
    ∀ᵐ x : DVec n ∂volume, MemLp (fun t : ℝ=> f (x-t•v)) 2 volume := by
  let F : DVec n→ℝ≥0∞ := fun x=>∫⁻ t : ℝ,‖f (x-t•v)‖ₑ^2
  have hF : Measurable F := (hf.enorm.pow_const 2 |>.comp (by fun_prop : Measurable (fun z : DVec n×ℝ=>z.1-z.2•v))).lintegral_prod_right'
  have hR (j : ℕ) : ∀ᵐ x ∂volume, x∈lineSlab v (j:ℝ) → F x<⊤ := by
    apply (ae_restrict_iff' (lineSlab_measurable v _)).mp
    apply ae_lt_top hF
    exact ((lineFiber_slab_bound v hv (j:ℝ) hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [← eLpNorm_two_square_eq, ← raw_two_eq hL.aestronglyMeasurable]; exact ENNReal.pow_lt_top hL.eLpNorm_lt_top))).ne
  filter_upwards [ae_all_iff.mpr hR] with x hx
  obtain ⟨j,hj⟩ := exists_nat_ge (|inner ℝ x v|)
  apply (memLp_iff_eLpNorm_of_pos (by norm_num : (0:ℝ≥0∞) < 2)).mpr
  have hm : Measurable (fun t : ℝ => f (x - t • v)) := hf.comp (by fun_prop)
  rw [raw_two_eq hm.aestronglyMeasurable, eLpNorm']
  norm_num [ENNReal.rpow_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hx j hj).ne

end
end R411

end

/-! ## R411.HilbertSharpPhysical -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

lemma conjugatePoissonKernel_sq_le (r t : ℝ) (hr : 0<r) :
    ‖conjugatePoissonKernel r t‖^2 ≤ (Real.pi*r)⁻¹*‖poissonKernel r t‖ := by
  unfold conjugatePoissonKernel poissonKernel
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0≤r/(Real.pi*(r^2+t^2))),sq_abs,div_pow]
  have hp : Real.pi≠0 := Real.pi_ne_zero
  have hq : r^2+t^2≠0 := by positivity
  have H : (Real.pi*r)⁻¹*(r/(Real.pi*(r^2+t^2)))=1/(Real.pi^2*(r^2+t^2)) := by
    field_simp [hp,hr.ne',hq] <;> ring
  rw [H,mul_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (sq_nonneg r) (show 0≤Real.pi^2*(r^2+t^2) by positivity)]

lemma conjugatePoissonKernel_memLp (r : ℝ) (hr : 0<r) : MemLp (conjugatePoissonKernel r) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (show Measurable (conjugatePoissonKernel r) from by unfold conjugatePoissonKernel; fun_prop).aestronglyMeasurable]
  apply ((poissonKernel_integrable r hr).norm.const_mul ((Real.pi*r)⁻¹)).mono'
    ((show Measurable (conjugatePoissonKernel r) from by unfold conjugatePoissonKernel; fun_prop).norm.pow_const 2).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact conjugatePoissonKernel_sq_le r t hr

lemma sharpTailKernel_measurable (r : ℝ) : Measurable (sharpTailKernel r) :=
  (measurable_const.mul Complex.continuous_ofReal.measurable.inv).indicator (measurable_symmetricTail r)

lemma poissonEnvelope_sq_integrable (r : ℝ) (hr : 0<r) :
    Integrable (fun t=>poissonEnvelope r t^2) := by
  apply ((poissonKernel_integrable r hr).norm.const_mul (Real.pi/r)).mono'
    (by unfold poissonEnvelope; exact (show Measurable (fun t : ℝ=>r/(r^2+t^2)) by fun_prop).pow_const 2 |>.aestronglyMeasurable)
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),poissonEnvelope,poissonKernel,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have H : Real.pi/r*(r/(Real.pi*(r^2+t^2)))=1/(r^2+t^2) := by
    field_simp [hr.ne',Real.pi_ne_zero,show r^2+t^2≠0 by positivity]
  rw [H,div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (sq_nonneg t) (show 0≤r^2+t^2 by positivity)]

lemma sharpTailKernel_memLp (r : ℝ) (hr : 0<r) : MemLp (sharpTailKernel r) 2 volume := by
  have hE : MemLp (poissonEnvelope r) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (show Measurable (poissonEnvelope r) by unfold poissonEnvelope; fun_prop).aestronglyMeasurable]
    simpa only [Real.norm_eq_abs,sq_abs] using! poissonEnvelope_sq_integrable r hr
  have hD : MemLp (fun t=> sharpTailKernel r t-conjugatePoissonKernel r t) 2 volume := by
    apply hE.mono' ((sharpTailKernel_measurable r).sub
      (show Measurable (conjugatePoissonKernel r) from by unfold conjugatePoissonKernel; fun_prop)).aestronglyMeasurable
    filter_upwards with t
    exact sharpTail_conjugate_compare r t hr
  have H := hD.add (conjugatePoissonKernel_memLp r hr)
  exact H.ae_eq (Eventually.of_forall (fun t=> sub_add_cancel _ _))

lemma actualHilbertTrunc_eq_conv {n : ℕ} (v : DVec n) (r : ℝ) (f : DInput n) (x : DVec n) :
    actualHilbertTrunc v r f x=actualLineConv v (sharpTailKernel r) f x := by
  unfold actualHilbertTrunc actualLineConv
  rw [← integral_const_mul]
  change (∫ t in symmetricTail r, (Real.pi:ℂ)⁻¹*((t:ℂ)⁻¹*f (x-t•v)))=_
  rw [← integral_indicator (measurable_symmetricTail r)]
  congr 1
  funext t
  unfold sharpTailKernel
  by_cases h : t∈symmetricTail r
  · rw [indicator_of_mem h,indicator_of_mem h,mul_assoc]
  · rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]

lemma sharpTail_conjugate_pointwise {n : ℕ} (v : DVec n) (r : ℝ) (hr : 0<r)
    {f : DInput n} (hf : Measurable f) (x : DVec n)
    (hx : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume) :
    ‖actualHilbertTrunc v r f x - actualLineConv v (conjugatePoissonKernel r) f x‖ₑ
      ≤16*actualLineMax v f x := by
  rw [actualHilbertTrunc_eq_conv]
  have h1 : Integrable (fun t : ℝ=> sharpTailKernel r t*f (x-t•v)) := (sharpTailKernel_memLp r hr).integrable_mul hx
  have h2 : Integrable (fun t : ℝ=>conjugatePoissonKernel r t*f (x-t•v)) := (conjugatePoissonKernel_memLp r hr).integrable_mul hx
  unfold actualLineConv
  rw [← integral_sub h1 h2]
  simp_rw [← sub_mul]
  exact lineConv_envelope_bound v hr (sharpTail_conjugate_compare r · hr) hf x

lemma conjugatePoissonKernel_norm_antitone (r R t : ℝ) (hr : 0<r) (hR : r≤R) :
    ‖conjugatePoissonKernel R t‖ ≤ ‖conjugatePoissonKernel r t‖ := by
  unfold conjugatePoissonKernel
  have hRp : 0<R := hr.trans_le hR
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_div]
  rw [abs_of_pos (by positivity : 0<Real.pi*(R^2+t^2)),abs_of_pos (by positivity : 0<Real.pi*(r^2+t^2))]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  gcongr

lemma conjugatePoisson_conv_large_tendsto_fiber {n : ℕ} (v : DVec n)
    {f : DInput n} (hf : Measurable f) (x : DVec n)
    (hx : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume) :
    Tendsto (fun j=>actualLineConv v (conjugatePoissonKernel (bigRadius j)) f x) atTop (nhds 0) := by
  let g := fun t : ℝ=>‖conjugatePoissonKernel 1 t*f (x-t•v)‖
  have hg : Integrable g := ((conjugatePoissonKernel_memLp 1 (by norm_num)).integrable_mul hx).norm
  have H : Tendsto (fun j : ℕ=>∫ t,conjugatePoissonKernel (bigRadius j) t*f (x-t•v)) atTop
      (nhds (∫ _ : ℝ,(0:ℂ))) := by
    apply tendsto_integral_of_dominated_convergence g
    · intro j
      exact ((show Measurable (conjugatePoissonKernel (bigRadius j)) from by unfold conjugatePoissonKernel; fun_prop).mul
        (hf.comp (by fun_prop))).aestronglyMeasurable
    · exact hg
    · intro j
      filter_upwards with t
      unfold g
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (conjugatePoissonKernel_norm_antitone 1 _ t (by norm_num)
        (show 1≤bigRadius j by unfold bigRadius; linarith [show 0≤(j:ℝ) by positivity])) (norm_nonneg _)
    · filter_upwards with t
      have H0 : Tendsto (fun j=>conjugatePoissonKernel (bigRadius j) t) atTop (nhds 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        simp only [sub_zero]
        exact squeeze_zero (fun j=>norm_nonneg _) (fun j=>conjugatePoissonKernel_norm_bound _ t (bigRadius_pos j))
          bigRadius_inv_tendsto
      simpa using! H0.mul (tendsto_const_nhds (x:=f (x-t•v)))
  simpa [actualLineConv] using! H

def conjugateDiffScale (r R : ℝ) : ℝ := 1+|R^2-r^2|/(r*R)
lemma conjugateDiffScale_pos (r R : ℝ) (hr : 0<r) (hR : 0<R) : 0<conjugateDiffScale r R := by
  unfold conjugateDiffScale
  positivity

lemma conjugateDiffScale_bound (r R t : ℝ) (hr : 0<r) (hR : 0<R) :
    ‖conjugatePoissonKernel r t-conjugatePoissonKernel R t‖≤
      conjugateDiffScale r R*poissonEnvelope r t := by
  have H : conjugatePoissonKernel r t-conjugatePoissonKernel R t =
      (((R^2-r^2)/r:ℝ):ℂ) * conjugatePoissonKernel R t * (poissonEnvelope r t:ℂ) := by
    unfold conjugatePoissonKernel poissonEnvelope
    rw [← Complex.ofReal_sub,← Complex.ofReal_mul,← Complex.ofReal_mul]
    congr 1
    field_simp [Real.pi_ne_zero,hr.ne',show r^2+t^2≠0 by positivity,show R^2+t^2≠0 by positivity] <;> ring
  rw [H,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hr]
  rw [show ‖(poissonEnvelope r t:ℂ)‖=poissonEnvelope r t by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold poissonEnvelope; positivity)]]
  have hE : 0≤poissonEnvelope r t := by unfold poissonEnvelope; positivity
  calc
    _ ≤ (|R^2-r^2|/r*R⁻¹)*poissonEnvelope r t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (conjugatePoissonKernel_norm_bound R t hR) (by positivity)) hE
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hE
      unfold conjugateDiffScale
      rw [← div_eq_mul_inv,div_div]
      linarith

lemma lineConvSymbol_scaled_ae {n : ℕ} (v : DVec n) (r : ℝ) (hr : 0<r)
    {k : ℝ→ℂ} (hkM : Measurable k) (hkI : Integrable k) (c : ℝ) (hc : 0<c)
    (hk : ∀ t, ‖k t‖≤c*poissonEnvelope r t) (u : ActualL2 n) :
    (actualFourierMultiplier (lineConvSymbol v k hkI) u : DVec n→ℂ)=ᵐ[volume] actualLineConv v k u := by
  let K : ℝ→ℂ := fun t=>(c:ℂ)⁻¹*k t
  have hI : Integrable K := hkI.const_mul _
  have hM : Measurable K := measurable_const.mul hkM
  have hB (t : ℝ) : ‖K t‖≤poissonEnvelope r t := by
    unfold K
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left (hk t) (inv_nonneg.mpr hc.le)).trans_eq
      (by rw [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul])
  let A := envelopeConvLp v hr hM hB u
  have HA : A=actualFourierMultiplier (lineConvSymbol v K hI) u :=
    envelopeConvLp_eq_multiplier v hr hM hI hB u
  have H : actualFourierMultiplier (lineConvSymbol v k hkI) u=(c:ℂ)•A := by
    apply (actualFourierL2 n).injective
    rw [map_smul]
    apply Lp.ext
    rw [HA]
    filter_upwards [actualFourierMultiplier_freq_ae (lineConvSymbol v k hkI) u,
      actualFourierMultiplier_freq_ae (lineConvSymbol v K hI) u,
      Lp.coeFn_smul (c:ℂ) (actualFourierL2 n (actualFourierMultiplier (lineConvSymbol v K hI) u))]
      with ξ h1 h2 h3
    rw [h1,h3,Pi.smul_apply,h2,smul_eq_mul]
    change 𝓕 k (inner ℝ v ξ)*_ = (c:ℂ)*(𝓕 K (inner ℝ v ξ)*_)
    have HI : 𝓕 K (inner ℝ v ξ)=(c:ℂ)⁻¹*𝓕 k (inner ℝ v ξ) := by
      simp only [K,Real.fourier_eq',smul_eq_mul]
      rw [← integral_const_mul]
      congr 1
      funext t
      ring
    rw [HI,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'),one_mul]
  rw [H]
  filter_upwards [Lp.coeFn_smul (c:ℂ) A,envelopeConvLp_ae v hr hM hB u] with x hx hy
  change A x=actualLineConv v K u x at hy
  rw [hx,Pi.smul_apply,smul_eq_mul,hy]
  unfold actualLineConv K
  simp_rw [mul_assoc]
  rw [integral_const_mul,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'),one_mul]

lemma conjugatePoissonDiff_multiplier_sub_all {n : ℕ} (v : DVec n) (r R : ℝ)
    (hr : 0<r) (hR : 0<R) (u : ActualL2 n) :
    actualFourierMultiplier (lineConvSymbol v (fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t)
      (conjugatePoissonDiff_integrable r R hr hR)) u =
    actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) u -
    actualFourierMultiplier (actualConjugatePoissonSymbol v R hR) u := by
  apply (actualFourierL2 n).injective
  rw [map_sub]
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae (lineConvSymbol v (fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t)
      (conjugatePoissonDiff_integrable r R hr hR)) u,
    actualFourierMultiplier_freq_ae (actualConjugatePoissonSymbol v r hr) u,
    actualFourierMultiplier_freq_ae (actualConjugatePoissonSymbol v R hR) u,
    Lp.coeFn_sub (actualFourierL2 n (actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) u))
      (actualFourierL2 n (actualFourierMultiplier (actualConjugatePoissonSymbol v R hR) u))] with ξ h1 h2 h3 h4
  rw [h1,h4,Pi.sub_apply,h2,h3]
  change 𝓕 (fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t) (inner ℝ v ξ)*_ =
    conjugatePoissonFreq r (inner ℝ v ξ)*_ - conjugatePoissonFreq R (inner ℝ v ξ)*_
  rw [conjugatePoissonDiff_fourier r R hr hR]
  simp only [sub_mul]

/-- The genuine conjugate Poisson integral on an arbitrary completed L²
input equals the completed Fourier sign/Poisson multiplier a.e. -/
theorem conjugatePoissonMultiplier_eq_physical_all {n : ℕ} (v : DVec n) (hv : v≠0)
    (r : ℝ) (hr : 0<r) (u : ActualL2 n) :
    (actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) u : DVec n→ℂ)
      =ᵐ[volume] actualLineConv v (conjugatePoissonKernel r) u := by
  let A := actualFourierMultiplier (actualConjugatePoissonSymbol v r hr) u
  let F (j : ℕ) : ActualL2 n := A-actualFourierMultiplier
    (actualConjugatePoissonSymbol v (bigRadius j) (bigRadius_pos j)) u
  have hF : Tendsto F atTop (nhds A) := by
    simpa only [F,sub_zero] using! (tendsto_const_nhds (x:=A)).sub
      (conjugatePoissonMultiplier_large_tendsto v u)
  have hu : Measurable (u : DVec n→ℂ) := (Lp.stronglyMeasurable u).measurable
  have hFiber := lineFiber_memLp_ae v hv hu (Lp.memLp u)
  have hAe (j : ℕ) : (F j : DVec n→ℂ)=ᵐ[volume] fun x=>actualLineConv v (conjugatePoissonKernel r) u x-
      actualLineConv v (conjugatePoissonKernel (bigRadius j)) u x := by
    let k := fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel (bigRadius j) t
    have hI : Integrable k := conjugatePoissonDiff_integrable r _ hr (bigRadius_pos j)
    have hM : Measurable k := by unfold k conjugatePoissonKernel; fun_prop
    have hC := conjugateDiffScale_pos r (bigRadius j) hr (bigRadius_pos j)
    have H := lineConvSymbol_scaled_ae v r hr hM hI _ hC
      (fun t=>conjugateDiffScale_bound r (bigRadius j) t hr (bigRadius_pos j)) u
    rw [conjugatePoissonDiff_multiplier_sub_all v r (bigRadius j) hr (bigRadius_pos j) u] at H
    change (F j : DVec n→ℂ)=ᵐ[volume] actualLineConv v k u at H
    filter_upwards [H,hFiber] with x hx hfx
    rw [hx]
    unfold actualLineConv k
    simp_rw [sub_mul]
    have h1 : Integrable (fun t : ℝ=>conjugatePoissonKernel r t*u (x-t•v)) :=
      (conjugatePoissonKernel_memLp r hr).integrable_mul hfx
    have h2 : Integrable (fun t : ℝ=>conjugatePoissonKernel (bigRadius j) t*u (x-t•v)) :=
      (conjugatePoissonKernel_memLp _ (bigRadius_pos j)).integrable_mul hfx
    exact integral_sub h1 h2
  obtain ⟨ns,hns,hconv⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  filter_upwards [hconv,ae_all_iff.mpr hAe,hFiber] with x hx he hfx
  have H := (tendsto_const_nhds (x:=actualLineConv v (conjugatePoissonKernel r) u x)).sub
    (conjugatePoisson_conv_large_tendsto_fiber v hu x hfx)
  have H' := H.comp hns.tendsto_atTop
  have HT := hx.congr (fun j=>he (ns j))
  simpa using! tendsto_nhds_unique HT H'

end
end R411

end

/-! ## R411.HilbertMaxL2 -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

lemma sharpTailKernel_norm_antitone (r R t : ℝ) (hR : r≤R) :
    ‖sharpTailKernel R t‖≤‖sharpTailKernel r t‖ := by
  by_cases h : t∈symmetricTail R
  · have h' : t∈symmetricTail r := hR.trans_lt h
    rw [sharpTailKernel,indicator_of_mem h,sharpTailKernel,indicator_of_mem h']
  · rw [sharpTailKernel,indicator_of_notMem h,norm_zero]
    exact norm_nonneg _

lemma sharpTailKernel_continuous_radius (r t : ℝ) (ht : |t|≠r) :
    ContinuousAt (fun R=> sharpTailKernel R t) r := by
  rcases lt_or_gt_of_ne ht with h|h
  · apply (continuousAt_const (y:=(0:ℂ))).congr
    filter_upwards [Ioi_mem_nhds h] with R hR
    rw [sharpTailKernel,indicator_of_notMem (show t∉symmetricTail R from not_lt_of_ge (show |t|≤R from le_of_lt hR))]
  · apply (continuousAt_const (y:=(Real.pi:ℂ)⁻¹*(t:ℂ)⁻¹)).congr
    filter_upwards [Iio_mem_nhds h] with R hR
    rw [sharpTailKernel,indicator_of_mem (show t∈symmetricTail R from hR)]

lemma ae_abs_ne (r : ℝ) (hr : 0≤r) : ∀ᵐ t : ℝ ∂volume, |t|≠r := by
  rw [ae_iff]
  simp only [not_ne_iff,abs_eq hr,setOf_or]
  exact measure_union_null (measure_singleton r) (measure_singleton (-r))

lemma actualHilbertTrunc_continuous_radius {n : ℕ} (v : DVec n)
    {f : DInput n} (hf : Measurable f) (x : DVec n)
    (hx : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume) (r : ℝ) (hr : 0<r) :
    ContinuousAt (fun R=>actualHilbertTrunc v R f x) r := by
  simp_rw [actualHilbertTrunc_eq_conv,actualLineConv]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t=>‖sharpTailKernel (r/2) t*f (x-t•v)‖)
  · filter_upwards with R
    exact ((sharpTailKernel_measurable R).mul (hf.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (show r/2<r by linarith)] with R hR
    filter_upwards with t
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (sharpTailKernel_norm_antitone _ _ _ hR.le) (norm_nonneg _)
  · exact ((sharpTailKernel_memLp (r/2) (by positivity)).integrable_mul hx).norm
  · filter_upwards [ae_abs_ne r hr.le] with t ht
    exact (sharpTailKernel_continuous_radius r t ht).mul continuousAt_const

lemma actualHilbertMaxTrunc_eq_ratSup_pointwise {n : ℕ} (v : DVec n)
    {f : DInput n} (hf : Measurable f) (x : DVec n)
    (hx : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume) :
    actualHilbertMaxTrunc v f x=
      ⨆ q : {q : ℚ //0<q}, ‖actualHilbertTrunc v (q.val:ℝ) f x‖ₑ := by
  let B := ⨆ q : {q : ℚ //0<q}, ‖actualHilbertTrunc v (q.val:ℝ) f x‖ₑ
  apply le_antisymm
  · apply iSup_le
    intro r
    by_contra! hbad
    have hc := continuous_enorm.continuousAt.comp (actualHilbertTrunc_continuous_radius v hf x hx r.val r.property)
    have hU : ∀ᶠ R in nhds (r.val), B<‖actualHilbertTrunc v R f x‖ₑ :=
      hc.eventually (Ioi_mem_nhds hbad)
    have hV := hU.and (Ioi_mem_nhds r.property)
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨q,hq⟩ := (Rat.denseRange_cast (𝕜:=ℝ)).exists_dist_lt r.val hδ
    have hh := hball (show (q:ℝ)∈Metric.ball r.val δ by simpa [Metric.mem_ball,dist_comm] using! hq)
    have hq' : 0<q := by exact_mod_cast hh.2
    exact not_lt_of_ge (le_iSup (fun q : {q : ℚ //0<q}=>‖actualHilbertTrunc v (q.val:ℝ) f x‖ₑ) ⟨q,hq'⟩) hh.1
  · apply iSup_le
    intro q
    exact le_iSup (fun r : {r : ℝ //0<r}=>‖actualHilbertTrunc v r.val f x‖ₑ)
      ⟨(q.val:ℝ), by exact_mod_cast q.property⟩

lemma actualHilbertTrunc_measurable {n : ℕ} (v : DVec n) (r : ℝ)
    {f : DInput n} (hf : Measurable f) : Measurable (actualHilbertTrunc v r f) := by
  rw [show actualHilbertTrunc v r f=actualLineConv v (sharpTailKernel r) f from funext (actualHilbertTrunc_eq_conv v r f)]
  exact actualLineConv_measurable v (sharpTailKernel_measurable r) hf

lemma actualHilbertMaxTrunc_aemeasurable {n : ℕ} (v : DVec n) (hv : v≠0)
    {f : DInput n} (hf : Measurable f) (hL : MemLp f 2 volume) :
    AEMeasurable (actualHilbertMaxTrunc v f) volume := by
  have H : Measurable (fun x : DVec n=>⨆ q : {q : ℚ //0<q}, ‖actualHilbertTrunc v (q.val:ℝ) f x‖ₑ) :=
    Measurable.iSup (fun q=>(actualHilbertTrunc_measurable v q.val hf).enorm)
  apply H.aemeasurable.congr
  filter_upwards [lineFiber_memLp_ae v hv hf hL] with x hx
  exact (actualHilbertMaxTrunc_eq_ratSup_pointwise v hf x hx).symm

/-- Directional maximal sharp truncation on true L² functions is bounded
pointwise a.e. by two actual centered line maximal functions, one applied
to the genuine completed sign multiplier. All positive real truncation
radii are retained. -/
theorem actualHilbertMaxTrunc_cotlar {n : ℕ} (v : DVec n) (hv : v≠0)
    (u : ActualL2 n) :
    ∀ᵐ x : DVec n ∂volume,
    actualHilbertMaxTrunc v u x≤16*actualLineMax v u x+
      16*actualLineMax v (actualFourierMultiplier (actualHilbertSymbol v) u) x := by
  let H := actualFourierMultiplier (actualHilbertSymbol v) u
  let hu : Measurable (u : DVec n→ℂ) := (Lp.stronglyMeasurable u).measurable
  have hH : Measurable (H : DVec n→ℂ) := (Lp.stronglyMeasurable H).measurable
  have hq (q : {q : ℚ //0<q}) :
      ∀ᵐ x : DVec n ∂volume, actualLineConv v (conjugatePoissonKernel (q.val:ℝ)) u x =
        actualLineConv v (poissonKernel (q.val:ℝ)) H x := by
    have hq' : 0<(q.val:ℝ) := by exact_mod_cast q.property
    have HA := conjugatePoissonMultiplier_eq_physical_all v hv _ hq' u
    rw [conjugatePoissonMultiplier_comp] at HA
    exact HA.symm.trans (poissonMultiplier_eq_physical v _ hq' H)
  filter_upwards [ae_all_iff.mpr hq,lineFiber_memLp_ae v hv hu (Lp.memLp u)] with x hEq hx
  rw [actualHilbertMaxTrunc_eq_ratSup_pointwise v hu x hx]
  apply iSup_le
  intro q
  have hq' : 0<(q.val:ℝ) := by exact_mod_cast q.property
  let a := actualHilbertTrunc v (q.val:ℝ) u x
  let b := actualLineConv v (conjugatePoissonKernel (q.val:ℝ)) u x
  calc
    ‖a‖ₑ = ‖(a-b)+b‖ₑ := by rw [sub_add_cancel]
    _ ≤ ‖a-b‖ₑ+‖b‖ₑ := enorm_add_le _ _
    _ ≤ _ := add_le_add (sharpTail_conjugate_pointwise v _ hq' hu x hx) (by
      unfold b
      rw [hEq q]
      exact lineConv_envelope_bound v hq' (fun t=>poissonKernel_norm_le_envelope _ t hq') hH x)

lemma ennreal_add_sq_le_four (a b : ℝ≥0∞) :
    (a+b)^2≤4*(a^2+b^2) := by
  calc
    _ ≤ (2*max a b)^2 := by gcongr; simpa only [two_mul] using! add_le_add (le_max_left a b) (le_max_right a b)
    _ = 4*(max a b)^2 := by rw [mul_pow]; norm_num
    _ ≤ _ := by
      gcongr
      rcases le_total a b with h|h
      · rw [max_eq_right h]; exact le_add_left le_rfl
      · rw [max_eq_left h]; exact le_add_right le_rfl

/-- Actual one-direction all-positive-radius maximal Hilbert truncation L²
inequality; independent of direction, dimension and input. -/
theorem actualHilbertMaxTrunc_square_bound {n : ℕ} (v : DVec n) (hv : v≠0) (u : ActualL2 n) :
    (∫⁻ x,(actualHilbertMaxTrunc v u x)^2)≤163840*(∫⁻ x,‖u x‖ₑ^2) := by
  let H := actualFourierMultiplier (actualHilbertSymbol v) u
  let hu : Measurable (u : DVec n→ℂ) := (Lp.stronglyMeasurable u).measurable
  have hH : Measurable (H : DVec n→ℂ) := (Lp.stronglyMeasurable H).measurable
  have hHL : ‖H‖≤‖u‖ := (actualFourierMultiplier_norm_le (actualHilbertSymbol v) u).trans_eq (one_mul _)
  have hHnorm : eLpNorm H 2 volume≤ eLpNorm u 2 volume := by
    rw [← Lp.enorm_def,← Lp.enorm_def,← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hHL
  have hHs : (∫⁻ x,‖H x‖ₑ^2)≤∫⁻ x,‖u x‖ₑ^2 := by
    rw [← eLpNorm_two_square_eq,← eLpNorm_two_square_eq, ← raw_two_eq (Lp.aestronglyMeasurable H),
      ← raw_two_eq (Lp.aestronglyMeasurable u)]
    gcongr
  have hb : ∀ᵐ x : DVec n ∂volume, (actualHilbertMaxTrunc v u x)^2 ≤
      1024*((actualLineMax v u x)^2+(actualLineMax v H x)^2) := by
    filter_upwards [actualHilbertMaxTrunc_cotlar v hv u] with x hx
    calc
      _ ≤ (16*actualLineMax v u x+16*actualLineMax v H x)^2 := by gcongr
      _ = 256*(actualLineMax v u x+actualLineMax v H x)^2 := by rw [← mul_add,mul_pow]; norm_num
      _ ≤ _ := by
        have H := mul_le_mul_right (ennreal_add_sq_le_four (actualLineMax v u x) (actualLineMax v H x)) 256
        rwa [← mul_assoc,show (256:ℝ≥0∞)*4=1024 by norm_num] at H
  refine (lintegral_mono_ae hb).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left ((actualLineMax_measurable v hu).pow_const 2)]
  calc
    _ ≤ 1024*(80*(∫⁻ x,‖u x‖ₑ^2)+80*(∫⁻ x,‖H x‖ₑ^2)) :=
      mul_le_mul_right (add_le_add (actualLineMax_square_bound v hu) (actualLineMax_square_bound v hH)) _
    _ ≤ 1024*(80*(∫⁻ x,‖u x‖ₑ^2)+80*(∫⁻ x,‖u x‖ₑ^2)) := by gcongr
    _ = _ := by rw [← mul_add,← two_mul,← mul_assoc,← mul_assoc]; norm_num

end
end R411

end
