module
public import R587.ActualGapOscillation
@[expose] public section
noncomputable section
namespace R587
open scoped InnerProductSpace Topology
open Set Filter MeasureTheory intervalIntegral

/-- Exact normalization cancels the exponential shell size. -/
theorem gapShell_square_exact {a:ℝ}(ha:a∈Icc 0 Real.pi)(Q:GPPWOp)
    (hQ:∀x,Tendsto (fun n=>radialCutoffOp (2*gppwSqrt*Real.cos a) n x) atTop (𝓝 (Q x)))
    (m:ℕ)(hm:1 ≤ m):
    (∑ g∈wordShell m,‖(Q deltaIdentity) g‖^2)=
      (3/4:ℝ)*((∫ θ in (0:ℝ)..a,gppwP m (Real.cos θ)*gppwWeight θ)/gppwWeightMass)^2:=by
  obtain ⟨n,rfl⟩:∃n,m=n+1:=⟨m-1,by omega⟩
  have hc:(wordShell (n+1)).Nonempty:=by
    apply Finset.card_pos.mp
    rw [wordShell_card_succ]
    positivity
  rw [radialProjection_shell_square _ Q hQ _ hc,
    radialProjectionMoment_angle ha Q hQ,Complex.norm_real,Real.norm_eq_abs,sq_abs,wordShell_card_succ]
  have he : (fun θ=>(gppwQ (n+1)).eval (2*gppwSqrt*Real.cos θ)*gppwWeight θ)=
      (fun θ=>gppwSqrt^(n+1)*(gppwP (n+1) (Real.cos θ)*gppwWeight θ)):=by
    funext θ
    unfold gppwP
    field_simp [gppwSqrt_pos.ne']
  rw [he,intervalIntegral.integral_const_mul]
  push_cast
  rw [show (gppwSqrt^(n+1)* (∫ θ in (0:ℝ)..a,gppwP (n+1) (Real.cos θ)*gppwWeight θ)/gppwWeightMass)^2=
      (gppwSqrt^(n+1))^2*((∫ θ in (0:ℝ)..a,gppwP (n+1) (Real.cos θ)*gppwWeight θ)/gppwWeightMass)^2 by ring,
    ←pow_mul,show (n+1)*2=2*(n+1) by omega,pow_mul,gppwSqrt_sq,pow_succ]
  field_simp [show (3:ℝ)^n≠0 by positivity]

/-- Quantitative unnormalized radial tail per shell, in the original
word metric, with a uniform explicit constant. -/
theorem gapShell_square_bound {a:ℝ}(ha:a∈Icc 0 Real.pi)(Q:GPPWOp)
    (hQ:∀x,Tendsto (fun n=>radialCutoffOp (2*gppwSqrt*Real.cos a) n x) atTop (𝓝 (Q x)))
    (m:ℕ)(hm:1 ≤ m):
    (∑ g∈wordShell m,‖(Q deltaIdentity) g‖^2)≤
      (144/Real.pi)^2*a^2/(m:ℝ)^2:=by
  rw [gapShell_square_exact ha Q hQ m hm]
  have hh:=gapRadial_integral_bound hm ha.1
  have hh':|((∫ θ in (0:ℝ)..a,gppwP m (Real.cos θ)*gppwWeight θ)/gppwWeightMass)|≤
      144/Real.pi*a/m:=by
    rw [abs_div,abs_of_pos gppwWeightMass_pos,gppwWeightMass_exact]
    calc
      _≤(24*a/m)/(Real.pi/6):=div_le_div_of_nonneg_right hh (by positivity)
      _=_:=by ring
  have ha0:0≤a:=ha.1
  have hm0:0<(m:ℝ):=by exact_mod_cast (show 0 < m by omega)
  have hsq:=sq_le_sq₀ (abs_nonneg _) (show 0≤144/Real.pi*a/m by positivity) |>.mpr hh'
  rw [sq_abs] at hsq
  have hnon:0≤((∫ θ in (0:ℝ)..a,gppwP m (Real.cos θ)*gppwWeight θ)/gppwWeightMass)^2:=sq_nonneg _
  calc
    _≤((∫ θ in (0:ℝ)..a,gppwP m (Real.cos θ)*gppwWeight θ)/gppwWeightMass)^2:=by nlinarith
    _≤_:=hsq
    _=_:=by ring

end R587
