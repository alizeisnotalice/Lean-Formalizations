module
public import R532.Gliding.AmplitudeDeriv
public import R532.Gliding.StationarySequence

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section

theorem glideLogWeight_uniform (γ κ:ℝ)(ε:ℝ)(hε:0<ε):
    ∀ᶠ N:ℝ in atTop,∀M:ℝ,N^(1/2:ℝ)≤M→M≤N^2→
      |actualLogWeight 0 γ κ M/actualLogWeight 0 γ κ N-1| <ε:=by
  by_contra! h
  have hFr:∃ᶠ N:ℝ in atTop,∃M:ℝ,N^(1/2:ℝ)≤M ∧ M≤N^2 ∧
      ε≤ |actualLogWeight 0 γ κ M/actualLogWeight 0 γ κ N-1|:=by
    simpa only [Filter.Frequently,not_forall,not_lt,not_imp] using h
  have hSeq:∀i:ℕ,∃N M:ℝ,(i:ℝ)≤N ∧ N^(1/2:ℝ)≤M ∧ M≤N^2 ∧
      ε≤ |actualLogWeight 0 γ κ M/actualLogWeight 0 γ κ N-1|:=by
    intro i
    obtain ⟨N,hN,hP⟩:=(frequently_atTop.mp hFr) i
    obtain ⟨M,hL,hU,hE⟩:=hP
    exact ⟨N,M,hN,hL,hU,hE⟩
  choose N M hN hL hU hE using hSeq
  have hNt:Tendsto N atTop atTop:=tendsto_atTop_mono hN tendsto_natCast_atTop_atTop
  have H:=glideLogWeight_ratio hNt (Eventually.of_forall (fun i=>⟨hL i,hU i⟩)) γ κ
  have H':∀ᶠ i:ℕ in atTop,dist (actualLogWeight 0 γ κ (M i)/actualLogWeight 0 γ κ (N i)) 1<ε:=Metric.tendsto_nhds.mp H ε hε
  obtain ⟨i,hi⟩:=H'.exists
  exact (not_lt_of_ge (hE i)) (by simpa only [Real.dist_eq] using hi)

theorem glideLogWeight_uniform_inverse_bound (γ κ:ℝ):
    ∀ᶠ N:ℝ in atTop,∀M:ℝ,N^(1/2:ℝ)≤M→M≤N^2→
      actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ M≤2:=by
  filter_upwards [glideLogWeight_uniform γ κ (1/2) (by norm_num)] with N hN
  intro M hL hU
  have hM:=abs_lt.mp (hN M hL hU)
  have hP:=actualLogWeight_pos 0 γ κ N
  have hQ:=actualLogWeight_pos 0 γ κ M
  have h:= (lt_div_iff₀ hP).mp (show 1/2<actualLogWeight 0 γ κ M/actualLogWeight 0 γ κ N by linarith [hM.1])
  exact (div_le_iff₀ hQ).mpr (by linarith)

theorem glidePowerAmplitude_eq (s γ κ x:ℝ):
    glidePowerAmplitude s γ κ x=actualJapanese x^(-s)/(actualLogWeight 0 γ κ x):=by
  unfold glidePowerAmplitude actualLogWeight
  simp only [Real.rpow_zero,one_mul,Real.rpow_neg (actualLogLevel_pos _ _).le]
  field_simp [(Real.rpow_pos_of_pos (actualLogLevel_pos 2 x) γ).ne',(Real.rpow_pos_of_pos (actualLogLevel_pos 3 x) κ).ne']

def glideNormalizedAmplitude (s γ κ N M x:ℝ):ℂ:=
  (M^s*actualLogWeight 0 γ κ N*glidePowerAmplitude s γ κ (M*(1+x)):ℝ)

theorem glideNormalizedAmplitude_smooth (s γ κ N M:ℝ):ContDiff ℝ 1 (glideNormalizedAmplitude s γ κ N M):=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ((glidePowerAmplitude_smooth s γ κ).of_le (by norm_num) |>.comp (by fun_prop)))

theorem glideNormalizedAmplitude_bound {s γ κ N M:ℝ}(hs:0≤s)(hM:0<M)
    (hW:∀x∈Icc (-1/4:ℝ) (1/4),actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ (M*(1+x))≤2)
    {x:ℝ}(hx:x∈Icc (-1/4:ℝ) (1/4)):
    ‖glideNormalizedAmplitude s γ κ N M x‖≤2*(3/4:ℝ)^(-s):=by
  have hx₀:0<1+x:=by linarith [hx.1]
  have hx₁:3/4≤1+x:=by linarith [hx.1]
  unfold glideNormalizedAmplitude
  rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hM.le _) (actualLogWeight_pos _ _ _ _).le) (glidePowerAmplitude_pos _ _ _ _).le),glidePowerAmplitude_eq]
  have hJ:0<actualJapanese (M*(1+x)):=zero_lt_one.trans_le (actualJapanese_ge_one _)
  have hJ':M*(1+x)≤actualJapanese (M*(1+x)):=(le_abs_self _).trans (actualJapanese_abs_le _)
  have hE: M^s*(actualJapanese (M*(1+x)))^(-s)≤(3/4:ℝ)^(-s):=by
    calc
      _≤M^s*(M*(1+x))^(-s):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hM hx₀) hJ' (by linarith)) (Real.rpow_nonneg hM.le _)
      _=(1+x)^(-s):=by
        rw [Real.mul_rpow hM.le hx₀.le,← mul_assoc,← Real.rpow_add hM,add_neg_cancel,Real.rpow_zero,one_mul]
      _≤_:=Real.rpow_le_rpow_of_nonpos (by norm_num) hx₁ (by linarith)
  calc
    _=(M^s*actualJapanese (M*(1+x))^(-s))*(actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ (M*(1+x))):=by ring
    _≤(3/4:ℝ)^(-s)*2:=mul_le_mul hE (hW x hx) (div_nonneg (actualLogWeight_pos _ _ _ _).le (actualLogWeight_pos _ _ _ _).le) (Real.rpow_nonneg (by norm_num) _)
    _=_:=mul_comm _ _

theorem glideNormalizedAmplitude_derivative (s γ κ N M x:ℝ):
    deriv (glideNormalizedAmplitude s γ κ N M) x=
      (M^s*actualLogWeight 0 γ κ N*deriv (glidePowerAmplitude s γ κ) (M*(1+x))*M:ℝ):=by
  have hM:HasDerivAt (fun x:ℝ=>M*(1+x)) M x:=by
    simpa using ((hasDerivAt_id x).const_add 1).const_mul M
  have hA:=((glidePowerAmplitude_smooth s γ κ).differentiable (by norm_num) (M*(1+x))).hasDerivAt.comp x hM
  have H:HasDerivAt (glideNormalizedAmplitude s γ κ N M) _ x:=(hA.const_mul (M^s*actualLogWeight 0 γ κ N)).ofReal_comp
  rw [H.deriv];push_cast;ring

theorem glideNormalizedAmplitude_deriv_bound {s γ κ N M:ℝ}(hs:0≤s)(hM:0<M)
    (hW:∀x∈Icc (-1/4:ℝ) (1/4),actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ (M*(1+x))≤2)
    {x:ℝ}(hx:x∈Icc (-1/4:ℝ) (1/4)):
    ‖deriv (glideNormalizedAmplitude s γ κ N M) x‖≤
      (4/3)*(|s|+|γ|+|κ|)*(2*(3/4:ℝ)^(-s)):=by
  have hx₀:0<1+x:=by linarith [hx.1]
  have hx₁:3/4≤1+x:=by linarith [hx.1]
  have hD:=glidePowerAmplitude_deriv_bound (x:=M*(1+x)) (mul_pos hM hx₀) s γ κ
  have hN:=glideNormalizedAmplitude_bound hs hM hW hx
  rw [glideNormalizedAmplitude_derivative,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg hM.le _),
    abs_of_pos (actualLogWeight_pos _ _ _ _),abs_of_pos hM]
  have hE:M*|deriv (glidePowerAmplitude s γ κ) (M*(1+x))|≤
      (4/3)*(|s|+|γ|+|κ|)*glidePowerAmplitude s γ κ (M*(1+x)):=by
    have H:0≤M*|deriv (glidePowerAmplitude s γ κ) (M*(1+x))|:=mul_nonneg hM.le (abs_nonneg _)
    nlinarith only [hD,mul_le_mul_of_nonneg_right hx₁ H]
  have hB: M^s*actualLogWeight 0 γ κ N*glidePowerAmplitude s γ κ (M*(1+x))≤2*(3/4:ℝ)^(-s):=by
    unfold glideNormalizedAmplitude at hN
    simpa only [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hM.le _) (actualLogWeight_pos _ _ _ _).le) (glidePowerAmplitude_pos _ _ _ _).le)] using hN
  calc
    _ = (M^s*actualLogWeight 0 γ κ N)*(M*|deriv (glidePowerAmplitude s γ κ) (M*(1+x))|):=by ring
    _ ≤ _:= (mul_le_mul_of_nonneg_left hE (mul_nonneg (Real.rpow_nonneg hM.le _) (actualLogWeight_pos _ _ _ _).le)).trans
      (by calc
        _=(4/3)*(|s|+|γ|+|κ|)*(M^s*actualLogWeight 0 γ κ N*glidePowerAmplitude s γ κ (M*(1+x))):=by ring
        _≤_:=mul_le_mul_of_nonneg_left hB (by positivity))

end
end R532
