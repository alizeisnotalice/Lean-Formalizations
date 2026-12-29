module
public import R532.OS23.ProjectionStructured

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

/-- The actual stable prefix contact used in Proposition 4.32.
The minimum over a genuine compact interval is rounded inward
at bounded additive (not multiplicative) branching loss. -/
theorem direction_contact_strong {s ζ ρ:ℝ}{m:ℕ}
    (hs:0 < s)(hs1:s ≤ 1)(hζ:0 < ζ)(hζs:ζ ≤ s)(hρ:ρ ≤ ζ/12)(hm:0 < m)
    (hmLarge:1/(m:ℝ) ≤ ζ/24)(f:ℝ→ℝ)(hLip:LipschitzWith 2 f)(hf0:f 0=0)
    (hLow:∀x∈Icc (0:ℝ) 1,s*x-ρ ≤ f x):
    ∃k:ℕ,0 < k∧8*k ≤ 3*m∧2*k ≤ m∧ζ/24*m ≤ (k:ℝ)∧
      ∀x∈Icc ((k:ℝ)/m) 1,
        f ((k:ℝ)/m)+(s-ζ)*(x-(k:ℝ)/m)-3/(m:ℝ) ≤ f x:=by
  let c:=ζ/24
  let g:=fun x:ℝ=>f x-(s-ζ)*x
  have hc:0 < c:=by dsimp [c];positivity
  have hc1:c ≤ 1:=by dsimp [c];linarith
  have hg:Continuous g:=hLip.continuous.sub (continuous_const.mul continuous_id)
  obtain ⟨a,ha,hMin⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hc1) hg.continuousOn
  have hgc:g c ≤ 2*c:=by
    have hh:=hLip.dist_le_mul c 0
    rw [Real.dist_eq,Real.dist_eq,hf0,sub_zero,sub_zero,abs_of_nonneg hc.le] at hh
    simp only [NNReal.coe_ofNat] at hh
    have hh':f c ≤ 2*c:=(le_abs_self _).trans hh
    dsimp [g]
    linarith [mul_nonneg (sub_nonneg.mpr hζs) hc.le]
  have haSmall:a < 1/3:=by
    have hga:g a ≤ g c:=hMin ⟨le_rfl,hc1⟩
    have hfa:=hLow a ⟨hc.le.trans ha.1,ha.2⟩
    by_contra! hbad
    have hh:=mul_le_mul_of_nonneg_left hbad hζ.le
    dsimp [g,c] at *
    nlinarith only [hga,hfa,hgc,hh,hρ,hζ]
  let k:=roundedLeft m a
  have hm':0 < (m:ℝ):=by exact_mod_cast hm
  have hkBounds:=rounded_left_bounds hm (hc.le.trans ha.1)
  change a ≤ (k:ℝ)/m∧(k:ℝ)/m ≤ a+1/m at hkBounds
  have hk0:0 < k:=by
    have h:0 < (k:ℝ)/m:=hc.trans_le (ha.1.trans hkBounds.1)
    by_contra! hkzero
    have he:k=0:=by omega
    rw [he,Nat.cast_zero,zero_div] at h;exact (lt_irrefl _ h)
  have hk2:2*k ≤ m:=by
    have h:(k:ℝ)/m ≤ 1/2:=by linarith
    have hh:= (div_le_iff₀ hm').mp h
    exact_mod_cast (show (2:ℝ)*k ≤ m by linarith)
  have hkStrong:8*k ≤ 3*m:=by
    have h:(k:ℝ)/m ≤ 3/8:=by linarith
    have hh:=(div_le_iff₀ hm').mp h
    exact_mod_cast (show (8:ℝ)*k ≤ 3*m by linarith)
  have hk3:ζ/24*m ≤ (k:ℝ):=(le_div_iff₀ hm').mp (ha.1.trans hkBounds.1)
  refine ⟨k,hk0,hkStrong,hk2,hk3,?_⟩
  intro x hx
  have hmin:g a ≤ g x:=hMin ⟨ha.1.trans (hkBounds.1.trans hx.1),hx.2⟩
  have hDist:=hLip.dist_le_mul ((k:ℝ)/m) a
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hkBounds.1)] at hDist
  simp only [NNReal.coe_ofNat] at hDist
  have hDiff:f ((k:ℝ)/m)-f a ≤ 2*((k:ℝ)/m-a):=(le_abs_self _).trans hDist
  have hGdiff:g ((k:ℝ)/m)-g a ≤ 3/m:=by
    have hn:=mul_nonneg (sub_nonneg.mpr hζs) (sub_nonneg.mpr hkBounds.1)
    calc
      _ = f ((k:ℝ)/m)-f a-(s-ζ)*((k:ℝ)/m-a):=by dsimp [g];ring
      _ ≤ f ((k:ℝ)/m)-f a:=sub_le_self _ hn
      _ ≤ 2*((k:ℝ)/m-a):=hDiff
      _ ≤ 2*(1/m):=mul_le_mul_of_nonneg_left (by linarith only [hkBounds.2]) (by norm_num)
      _ = 2/m:=by ring
      _ ≤ 3/m:=div_le_div_of_nonneg_right (by norm_num) hm'.le
  dsimp [g] at hmin hGdiff
  linarith

theorem actual_direction_contact_profile_strong {w m:ℕ}{s ζ ρ B:ℝ}
    (hw:0 < w)(hm:0 < m)(hs:0 < s)(hs1:s ≤ 1)(hζ:0 < ζ)(hζs:ζ ≤ s)
    (hρ:ρ ≤ ζ/12)(hmLarge:1/(m:ℝ) ≤ ζ/24){P:Finset GridPoint}(hP:P.Nonempty)
    (hBox:∀p∈P,inBox (w*m) p)(hU:∀j ≤ m,branchUniformAt P (w*j))
    (hB:0 < B)(hBexp:B ≤ (delta (w*m))^(-ρ))(hNC:pointNC (delta (w*m)) s B P):
    ∃k:ℕ,0 < k∧8*k ≤ 3*m∧2*k ≤ m∧ζ/24*m ≤ (k:ℝ)∧
      ∀q∈branchNodes w m P k,
        pointNC (delta (w*k)) (s-ζ) (25*((2:ℝ)^w)^2*(2:ℝ)^(3*w))
          (branchLocal w m P k (2*k) q):=by
  let f:=branchNormalizedProfile w m hm P
  have hp:=branch_profile_actual hw hm hP hBox hU hB hBexp hNC
  change LipschitzWith 2 f∧f 0=0∧(∀x∈Icc (0:ℝ) 1,s*x-ρ ≤ f x) at hp
  obtain ⟨hLip,hf0,hLow⟩:=hp
  obtain ⟨k,hk0,hkStrong,hk2,hk3,hCon⟩:=direction_contact_strong hs hs1 hζ hζs hρ hm hmLarge f hLip hf0 hLow
  refine ⟨k,hk0,hkStrong,hk2,hk3,?_⟩
  intro q hq
  have hkR:0 < (k:ℝ):=by exact_mod_cast hk0
  have hmR:0 < (m:ℝ):=by exact_mod_cast hm
  have hLower:∀x∈Icc ((k:ℝ)/m) (((2*k:ℕ):ℝ)/m),
      f ((k:ℝ)/m)+(s-ζ)*(x-(k:ℝ)/m)-(3/(k:ℝ))*(((2*k:ℕ):ℝ)/m-(k:ℝ)/m) ≤ f x:=by
    intro x hx
    have hX:x ≤ 1:=hx.2.trans (by apply (div_le_one hmR).mpr;exact_mod_cast hk2)
    have hh:=hCon x ⟨hx.1,hX⟩
    have he:(3/(k:ℝ))*(((2*k:ℕ):ℝ)/m-(k:ℝ)/m)=3/(m:ℝ):=by push_cast;field_simp [hkR.ne',hmR.ne'];ring
    rw [he];exact hh
  have h:=branch_local_density_from_lower hw hm (show k < 2*k by omega) hk2 hP hU hq
    (sub_nonneg.mpr hζs) (show s-ζ ≤ 2 by linarith) (show 0 ≤ 3/(k:ℝ) by positivity) hLower
  rw [show 2*k-k=k by omega] at h
  have he:(delta (w*k))^(-(3/(k:ℝ)))=(2:ℝ)^(3*w):=by
    rw [delta_rpow,←Real.rpow_natCast]
    congr 1
    push_cast
    field_simp [hkR.ne'] <;> ring
  rwa [he] at h

end
end R532.OS23
