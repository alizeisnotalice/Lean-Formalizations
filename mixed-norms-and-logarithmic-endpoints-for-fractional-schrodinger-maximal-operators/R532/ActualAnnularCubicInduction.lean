module
public import R532.ActualAnnularCubicStep

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal FourierTransform BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 2000000

theorem cubic_local_mono (C:ℕ→ℝ)(c W Q D B H ε:ℝ){A A' M M':ℝ}
    (hA:A≤A')(hM:M'≤M)(hRec:CubicLocalBound C c W Q D B H ε A M):
    CubicLocalBound C c W Q D B H ε A' M':=by
  intro E hE hVol hm G hGW φ hφ hφM hComp χ f hf X Y hX hSupp
  have H1:=hRec E hE hVol (hm.trans hM) G hGW φ hφ hφM hComp χ f hf X Y hX hSupp
  exact H1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg measureReal_nonneg _))
    (Real.rpow_nonneg (by linarith[G.hR]) _)) (Real.rpow_nonneg (cubicInputMass_nonneg f) _))

/-- Local cubic mass estimate, with the recursive constant eliminated by
genuine induction on the dyadic mass bound. The sole external input is the
sharp broad theorem for the stated physical phase class. -/
theorem cubic_local_mass_of_broad (C:ℕ→ℝ)(c W Q D B H d b Cb ζ ε K₀:ℝ)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)(hc:0<c)
    (hW:1≤W)(hQ:1≤Q)(hQL:cubicRetainFactor C≤Q)(hD:0<D)(hB:0≤B)(hH:0≤H)
    (hd:0≤d)(hdε:d≤ε/4)(hb:0<b)(hCb:0<Cb)(hζ:0<ζ)(hζε:ζ≤ε/10000)
    (hε:0<ε)(hε1:ε<1/20)
    (χ₀:CubicCutoff D B H)(hχ₀:χ₀.χ=localFrequencyCutoff)
    (hAt:∀K≥K₀,AnnularGraph.SharpBroadAt C d b Cb c ζ K):
    ∃A>0,∀M:ℝ,CubicLocalBound C c W Q D B H ε A M:=by
  obtain ⟨M,hM,J,hJ,hStep⟩:=cubic_recursive_step C c W Q D B H d b Cb ζ ε K₀
    hC hC₀ hC₁ hc hW hQ hQL hD hB hH hd hdε hb hCb hζ hζε hε hε1 χ₀ hχ₀ hAt
  let A:=max 1 (max (2*J) (D*(2*Q)^(1/6:ℝ)*M))
  have hA:0<A:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA1:2*J≤A:=(le_max_left _ _).trans (le_max_right _ _)
  have hA2:D*(2*Q)^(1/6:ℝ)*M≤A:=(le_max_right _ _).trans (le_max_right _ _)
  have hall:∀n:ℕ,CubicLocalBound C c W Q D B H ε A (M*2^n):=by
    intro n
    induction n with
    | zero=>
      simp only[pow_zero,mul_one]
      exact cubic_local_mono C c W Q D B H ε hA2 le_rfl (cubic_local_base C c W Q D B H ε M hc hQ hD hε hε1 hM)
    | succ n ih=>
      have hn:1≤(2:ℝ)^n:=one_le_pow₀ (by norm_num)
      have hMn:M≤M*2^n:=le_mul_of_one_le_right (by linarith) hn
      have H1:=hStep A hA.le (M*2^n) hMn ih
      have H2:J+A/2≤A:=by linarith
      apply cubic_local_mono C c W Q D B H ε H2 _ H1
      rw[pow_succ]
      ring_nf
      exact le_rfl
  refine ⟨A,hA,?_⟩
  intro V
  obtain ⟨n,hn⟩:=exists_nat_gt (V/M)
  have htwo:∀n:ℕ,(n:ℝ)≤(2:ℝ)^n:=by
    intro n
    induction n with
    | zero=>norm_num
    | succ n ih=>
      rw[Nat.cast_succ,pow_succ]
      linarith[one_le_pow₀ (by norm_num:1≤(2:ℝ)) (n:=n)]
  have hV:V≤M*2^n:=by
    have H1:V≤(n:ℝ)*M:=(div_le_iff₀ (by linarith:0<M)).mp hn.le
    exact H1.trans (by rw[mul_comm M];exact mul_le_mul_of_nonneg_right (htwo n) (by linarith))
  exact cubic_local_mono C c W Q D B H ε le_rfl hV (hall n)

end
end R532
