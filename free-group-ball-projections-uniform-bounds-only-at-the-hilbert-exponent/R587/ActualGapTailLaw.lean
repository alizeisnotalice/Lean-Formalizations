module
public import R587.PublicPaperVocabulary
public import R587.ActualGapLaws
@[expose] public section
noncomputable section
namespace R587
open Set Filter
open scoped Topology
variable {k:ℕ}

-- R587.gapRoot is defined in the literal public mathematical vocabulary.

theorem gapRoot_pos (D:SmallRadialProjection k):0<gapRoot k:=Real.rpow_pos_of_pos D.k_pos _

theorem gapRoot_cube (D:SmallRadialProjection k):(gapRoot k)^3=k:=by
  unfold gapRoot
  rw [←Real.rpow_mul_natCast D.k_pos.le]
  norm_num

theorem gapRoot_one_le (D:SmallRadialProjection k):1≤gapRoot k:=by
  have h:(1:ℝ)≤k:=by exact_mod_cast (show 1 ≤ k by have:=D.k_ge;omega)
  exact Real.one_le_rpow h (by norm_num)

theorem gapAngle_scale_sq (D:SmallRadialProjection k):
    (k:ℝ)*D.angle^2≤16*gapRoot k:=by
  obtain ⟨_,h⟩:=radialAngleMass_quantile_scale D.k_ge D.angle_mem D.angle_mass
  have h₁:(D.angle*gapRoot k)^3≤64:=by
    rw [mul_pow,gapRoot_cube D]
    calc
      _≤(8*Real.pi/k)*k:=mul_le_mul_of_nonneg_right h D.k_pos.le
      _=8*Real.pi:=by field_simp [D.k_pos.ne']
      _≤64:=by linarith [Real.pi_lt_four]
  have hpos:0≤D.angle*gapRoot k:=mul_nonneg D.angle_mem.1 (gapRoot_pos D).le
  have h₂:D.angle*gapRoot k≤4:=by
    apply (pow_le_pow_iff_left₀ hpos (by norm_num : (0:ℝ)≤4) (by norm_num : (3:ℕ)≠0)).mp
    norm_num;exact h₁
  have hsq:(D.angle*gapRoot k)^2≤16:=by
    have H:=pow_le_pow_left₀ hpos h₂ 2
    norm_num at H
    exact H
  have he:(k:ℝ)*D.angle^2=gapRoot k*(D.angle*gapRoot k)^2:=by
    rw [←gapRoot_cube D]
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left hsq (gapRoot_pos D).le).trans_eq (by ring)

-- R587.gapTailConst is defined in the literal public mathematical vocabulary.

theorem gapNuReal_integer_tail (D:SmallRadialProjection k)(N:ℕ)(hN:0 < N):
    (∑' g:FreeRankTwo,if N < g.norm then gapNuReal D g else 0)≤gapTailConst*gapRoot k/N:=by
  have H:=gapWordLength_tail ⟨D.angle_mem.1,D.angle_mem.2.trans (by linarith [Real.pi_pos])⟩
    D.Q D.strong N hN
  have he:(fun g:FreeRankTwo=>if N < g.norm then gapNuReal D g else 0)=
      (fun g=> (k:ℝ)*(if N < g.norm then ‖(D.Q deltaIdentity) g‖^2 else 0)):=by
    funext g
    unfold gapNuReal
    split <;> simp
  rw [he,tsum_mul_left]
  calc
    _≤(k:ℝ)*((144/Real.pi)^2*D.angle^2/N):=mul_le_mul_of_nonneg_left H D.k_pos.le
    _=(144/Real.pi)^2*((k:ℝ)*D.angle^2)/N:=by ring
    _≤(144/Real.pi)^2*(16*gapRoot k)/N:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (gapAngle_scale_sq D) (by positivity)) (by positivity)
    _=_:=by unfold gapTailConst;ring

theorem gapCenterNormalizer_half (D:SmallRadialProjection k):1/2≤1-1/(k:ℝ):=by
  have hk:(2:ℝ)≤k:=by exact_mod_cast D.k_ge
  have H:1/(k:ℝ)≤1/2:=(div_le_div_iff₀ D.k_pos (by norm_num)).mpr (by linarith)
  linarith

theorem gapNuCenteredReal_integer_tail (D:SmallRadialProjection k)(N:ℕ)(hN:0 < N):
    (∑' g:FreeRankTwo,if N < g.norm then gapNuCenteredReal D g else 0)≤2*gapTailConst*gapRoot k/N:=by
  let q:ℝ:=1-1/(k:ℝ)
  have hq:0<q:=gapCenteredNormalizer_pos D
  have he:(fun g:FreeRankTwo=>if N < g.norm then gapNuCenteredReal D g else 0)=
      (fun g=>(if N < g.norm then gapNuReal D g else 0)/q):=by
    funext g
    by_cases h:N < g.norm
    · have hne:g≠1:=by intro hg;rw [hg,FreeGroup.norm_one] at h;omega
      rw [if_pos h,if_pos h,gapNuCenteredReal_ratio D hne]
    · simp [h]
  rw [he,tsum_div_const]
  have H:=gapNuReal_integer_tail D N hN
  calc
    _≤(gapTailConst*gapRoot k/N)/q:=div_le_div_of_nonneg_right H hq.le
    _≤(gapTailConst*gapRoot k/N)/(1/2):=
      div_le_div_of_nonneg_left (by unfold gapTailConst;positivity [gapRoot_pos D])
        (by norm_num) (gapCenterNormalizer_half D)
    _=_:=by ring

/-- A real threshold for any length-like observable bounded by C₀
times actual standard word length, as in (7.1). -/
def gapLengthTail (w:FreeRankTwo→ℝ)(ell:FreeRankTwo→ℝ)(T:ℝ):ℝ:=
  ∑' g:FreeRankTwo,if T < ell g then w g else 0

theorem gapLengthTail_le_one (w:FreeRankTwo→ℝ)(hw:∀g,0≤w g)(hs:Summable w)
    (hOne:(∑' g,w g)=1)(ell:FreeRankTwo→ℝ)(T:ℝ):
    gapLengthTail w ell T≤1:=by
  unfold gapLengthTail
  have hp:∀g:FreeRankTwo,0≤(if T < ell g then w g else 0):=by intro g;split <;> simp [hw]
  have hb:∀g:FreeRankTwo,(if T < ell g then w g else 0)≤w g:=by intro g;split <;> simp [hw]
  rw [←hOne]
  exact (hs.of_nonneg_of_le hp hb).tsum_le_tsum hb hs

theorem gapLengthTail_compare (w:FreeRankTwo→ℝ)(hw:∀g,0≤w g)(hs:Summable w)
    (ell:FreeRankTwo→ℝ)(T:ℝ)(N:ℕ)(himp:∀g,T < ell g→N < g.norm):
    gapLengthTail w ell T≤∑'g:FreeRankTwo,if N < g.norm then w g else 0:=by
  unfold gapLengthTail
  have hp (P:FreeRankTwo→Prop)[DecidablePred P]:∀g,0≤(if P g then w g else 0):=by
    intro g;split <;> simp [hw]
  have hb (P:FreeRankTwo→Prop)[DecidablePred P]:∀g,(if P g then w g else 0)≤w g:=by
    intro g;split <;> simp [hw]
  apply (hs.of_nonneg_of_le (hp _) (hb _)).tsum_le_tsum _ (hs.of_nonneg_of_le (hp _) (hb _))
  intro g
  by_cases h:T < ell g
  · simp [h,himp g h]
  · simp only [if_neg h];exact hp (fun g:FreeRankTwo=>N < g.norm) g

/-- Literal uniform bound (7.1), for both original squared-coefficient
laws, arbitrary nonnegative real lengths and all positive thresholds. -/
theorem actual_gap_length_tail {C₀:ℝ}(hC₀:0≤C₀)(D:SmallRadialProjection k)
    (ell:FreeRankTwo→ℝ)(hell:∀g,ell g≤C₀*g.norm)(T:ℝ)(hT:0 < T):
    gapLengthTail (gapNuReal D) ell T+gapLengthTail (gapNuCenteredReal D) ell T≤
      (2+4*C₀+6*gapTailConst*C₀)*min 1 (gapRoot k/T):=by
  have hq:=gapCenteredNormalizer_pos D
  have hν:∀g,0≤gapNuReal D g:=fun _=>by unfold gapNuReal;positivity
  have hνc:∀g,0≤gapNuCenteredReal D g:=fun _=>by unfold gapNuCenteredReal;positivity
  have hA:=gapLengthTail_le_one _ hν (gapNuReal_summable D) (gapNuReal_sum D) ell T
  have hB:=gapLengthTail_le_one _ hνc (gapNuCenteredReal_summable D) (gapNuCenteredReal_sum D) ell T
  let C:=2+4*C₀+6*gapTailConst*C₀
  have hK:0≤gapTailConst:=by unfold gapTailConst;positivity
  have hC:0≤C:=by dsimp [C];positivity
  change _≤C*_
  rw [mul_min_of_nonneg _ _ hC,le_min_iff]
  refine ⟨by dsimp [C];nlinarith,?_⟩
  by_cases hz:C₀=0
  · subst C₀
    have he:∀g,¬T < ell g:=by intro g;have h:=hell g; simp at h;linarith
    simp [gapLengthTail,he,C]
    positivity [gapRoot_pos D]
  have hCp:0<C₀:=lt_of_le_of_ne hC₀ (Ne.symm hz)
  by_cases hsmall:T ≤ 2*C₀
  · have hr:=gapRoot_one_le D
    have hh:2≤C*(gapRoot k/T):=by
      rw [←mul_div_assoc]
      apply (le_div_iff₀ hT).mpr
      dsimp [C]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0≤4*C₀ by positivity),
        mul_nonneg (show 0≤6*gapTailConst*C₀ by positivity) (gapRoot_pos D).le]
    linarith
  · let N:=⌊T/C₀⌋₊
    have htc:2 < T/C₀:=(lt_div_iff₀ hCp).mpr (by linarith)
    have hN:0 < N:=by
      have H:1 ≤ ⌊T/C₀⌋₊:=Nat.le_floor (show ((1:ℕ):ℝ)≤T/C₀ by norm_num;linarith)
      exact H
    have hN' : T/(2*C₀)≤(N:ℝ):=by
      have H:=Nat.lt_floor_add_one (T/C₀)
      dsimp [N]
      rw [show T/(2*C₀)=T/C₀/2 by ring]
      linarith
    have himp:∀g,T < ell g→N < g.norm:=by
      intro g hg
      have H:T/C₀<(g.norm:ℝ):=(div_lt_iff₀ hCp).mpr (by linarith [hell g])
      exact (Nat.floor_lt (by positivity : 0≤T/C₀)).mpr H
    have h₁:gapLengthTail (gapNuReal D) ell T≤gapTailConst*gapRoot k/N:=
      (gapLengthTail_compare _ hν (gapNuReal_summable D) ell T N himp).trans
        (gapNuReal_integer_tail D N hN)
    have h₂:gapLengthTail (gapNuCenteredReal D) ell T≤2*gapTailConst*gapRoot k/N:=
      (gapLengthTail_compare _ hνc (gapNuCenteredReal_summable D) ell T N himp).trans
        (gapNuCenteredReal_integer_tail D N hN)
    have hcomp:3*gapTailConst*gapRoot k/(N:ℝ)≤6*gapTailConst*C₀*(gapRoot k/T):=by
      have hNp:(0:ℝ)<N:=by exact_mod_cast hN
      calc
        _≤3*gapTailConst*gapRoot k/(T/(2*C₀)):=
          div_le_div_of_nonneg_left (by positivity [gapRoot_pos D]) (by positivity) hN'
        _=_:=by field_simp [hCp.ne',hT.ne'];ring
    calc
      _≤gapTailConst*gapRoot k/N+(2*gapTailConst*gapRoot k/N):=add_le_add h₁ h₂
      _=3*gapTailConst*gapRoot k/N:=by ring
      _≤_:=hcomp
      _≤_:=mul_le_mul_of_nonneg_right (by dsimp [C];nlinarith) (by positivity [gapRoot_pos D])

end R587
