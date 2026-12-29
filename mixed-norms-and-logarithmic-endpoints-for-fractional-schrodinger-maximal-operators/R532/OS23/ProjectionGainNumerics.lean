module
public import R532.OS23.ProjectionGainAssembly

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 7000000

/-- Numerical hierarchy independent of the previous projection loss:
the step ξ is ζ·ζdir/48; ε only controls losses and sparse pruning. -/
theorem projection_gain_numeric {n u l:ℕ}{ζ ζdir ε σ t W:ℝ}
    (hζ:0<ζ)(hζ1:ζ ≤ 1)(hDir:0<ζdir)(hDir1:ζdir ≤ 1)(hε:0<ε)
    (hu:ζdir/24*n ≤ u)(huUpper:8*u ≤ 3*n)
    (hεsmall:ε ≤ ζ*ζdir/384)
    (hlLow:ζ*ζdir/1000*n ≤ l)(hlHigh:(l:ℝ) ≤ ζ*ζdir/1000*n+1)
    (hLarge:2 ≤ ζ*ζdir/384*n)
    (hConst:81 ≤ (delta n)^(-ε))(hW:1 ≤ W)(hBadConst:2*(2*(2*W+3)+1) ≤ (delta n)^(-ε))
    :
    2*u+l ≤ n ∧ l ≤ u ∧ 
    (delta n)^(-ε) ≤ (delta u)^(-ζ) ∧ 
    81*(2:ℝ)^(2*l) ≤ (delta u)^(-ζ) ∧ 
    16*(delta (n-2*u))^(-σ) ≤ (delta n)^(-σ+ζ*ζdir/48)/(2*(delta u)^(-2*σ+2*ζ)) ∧ 
    (2*(2*W+3)+1)*(delta n)^(-t+8*ε) ≤ (delta n)^(-t+ε)/2 ∧ 
    (delta u)^(-2*t+ζ)*(delta n)^(-ε)*((delta n)^(-ε)*(delta (n-2*u))^(-t)) ≤ (delta n)^(-t+ε)/2:=by
  let D:=delta n
  let d:=delta u
  let ξ:=ζ*ζdir/48
  have hD:0<D:=delta_pos _
  have hD1:D ≤ 1:=delta_le_one _
  have hd:0<d:=delta_pos _
  have hPow (x y:ℝ)(h:x ≤ y):D^y ≤ D^x:=Real.rpow_le_rpow_of_exponent_ge hD hD1 h
  have hn0:0 ≤ (n:ℝ):=by positivity
  have hZ:0<ζ*ζdir:=mul_pos hζ hDir
  have hZ1:ζ*ζdir ≤ 1:=by nlinarith [mul_le_mul_of_nonneg_right hζ1 hDir.le]
  have hZ_n:ζ*ζdir*(n:ℝ) ≤ (n:ℝ):=by simpa using mul_le_mul_of_nonneg_right hZ1 hn0
  have huR:ζdir/24*(n:ℝ) ≤ u:=hu
  have hUpperR:(8:ℝ)*u ≤ 3*n:=by exact_mod_cast huUpper
  have hζu:ζ*ζdir/24*(n:ℝ) ≤ ζ*u:=by nlinarith only [mul_le_mul_of_nonneg_left huR hζ.le]
  have hεn:ε*(n:ℝ) ≤ ζ*ζdir/384*n:=mul_le_mul_of_nonneg_right hεsmall hn0
  have hOne:1 ≤ ζ*ζdir/768*(n:ℝ):=by linarith
  have hLn:(l:ℝ) ≤ (n:ℝ)/4:=by linarith only [hlHigh,hZ_n,hOne]
  have hLn':l ≤ u:=by
    have hZdirn:ζ*ζdir*(n:ℝ) ≤ ζdir*n:=by exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right hζ1 hDir.le) hn0
    exact_mod_cast (show (l:ℝ) ≤ u by linarith only [hlHigh,hOne,hZdirn,huR])
  have hDepth:2*u+l ≤ n:=by exact_mod_cast (show (2:ℝ)*u+l ≤ n by linarith only [hUpperR,hLn])
  have hK:d^(-ζ) ≥ D^(-ε):=delta_rpow_depth_compare (by linarith only [hεn,hζu,hOne])
  have hShort:81*(2:ℝ)^(2*l) ≤ d^(-ζ):=by
    calc
      _  ≤  D^(-ε)*(2:ℝ)^(2*l):=mul_le_mul_of_nonneg_right hConst (by positivity)
      _ = (2:ℝ)^(ε*n+(2:ℝ)*l):=by
        dsimp [D];rw [delta_rpow,←Real.rpow_natCast,←Real.rpow_add (by norm_num : 0<(2:ℝ))]
        push_cast;congr 1;ring
      _  ≤  _:=by
        dsimp [d];rw [delta_rpow]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith only [hζu,hεn,hlHigh,hOne]
  have hn2:2*u ≤ n:=by omega
  have hΔ:∀a:ℝ,(delta (n-2*u))^a*d^(2*a)=D^a:=by
    intro a
    have hh:d^(2*a)=(delta (2*u))^a:=by
      dsimp [d];rw [delta_double,←Real.rpow_natCast,←Real.rpow_mul (delta_pos _).le];norm_num
    rw [hh,←Real.mul_rpow (delta_pos _).le (delta_pos _).le,←delta_add,show n-2*u+2*u=n by omega]
  have hξ4:4*ξ*(n:ℝ) ≤ 2*ζ*u:=by dsimp [ξ];linarith only [hζu]
  have hξ2:2*ξ*(n:ℝ) ≤ ζ*u:=by dsimp [ξ];linarith only [hζu]
  have hθ:d^(2*ζ) ≤ D^(4*ξ):=delta_rpow_depth_compare hξ4
  have hMass:d^ζ ≤ D^(2*ξ):=delta_rpow_depth_compare hξ2
  have hεξ:ε ≤ ξ/8:=by dsimp [ξ];linarith
  have h32:32 ≤ D^(-ε):=(by norm_num : (32:ℝ) ≤ 81).trans hConst
  have h2:2 ≤ D^(-ε):=(by norm_num : (2:ℝ) ≤ 81).trans hConst
  have hTh:16*(delta (n-2*u))^(-σ) ≤ D^(-σ+ξ)/(2*d^(-2*σ+2*ζ)):=by
    apply (le_div_iff₀ (mul_pos (by norm_num) (Real.rpow_pos_of_pos hd _))).mpr
    calc
      _ = 32*(delta (n-2*u))^(-σ)*d^(2*(-σ))*d^(2*ζ):=by
        rw [show -2*σ+2*ζ=2*(-σ)+2*ζ by ring,Real.rpow_add hd];ring
      _ = 32*D^(-σ)*d^(2*ζ):=by rw [mul_assoc 32, hΔ]
      _  ≤  D^(-ε)*D^(-σ)*D^(4*ξ):=mul_le_mul
        (mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg hD.le _)) hθ
        (Real.rpow_nonneg hd.le _) (mul_nonneg (Real.rpow_nonneg hD.le _) (Real.rpow_nonneg hD.le _))
      _ = D^(-σ+4*ξ-ε):=by rw [←Real.rpow_add hD,←Real.rpow_add hD];congr 1;ring
      _  ≤  _:=hPow _ _ (by linarith)
  have hBad:(2*(2*W+3)+1)*D^(-t+8*ε) ≤ D^(-t+ε)/2:=by
    apply (le_div_iff₀ (by norm_num : 0<(2:ℝ))).mpr
    calc
      _ = (2*(2*(2*W+3)+1))*D^(-t+8*ε):=by ring
      _  ≤  D^(-ε)*D^(-t+8*ε):=mul_le_mul_of_nonneg_right hBadConst (Real.rpow_nonneg hD.le _)
      _ = D^(-t+7*ε):=by rw [←Real.rpow_add hD];congr 1;ring
      _  ≤  _:=hPow _ _ (by linarith)
  have hRet:d^(-2*t+ζ)*D^(-ε)*(D^(-ε)*(delta (n-2*u))^(-t)) ≤ D^(-t+ε)/2:=by
    apply (le_div_iff₀ (by norm_num : 0<(2:ℝ))).mpr
    calc
      _ = 2*((delta (n-2*u))^(-t)*d^(2*(-t)))*d^ζ*(D^(-ε)*D^(-ε)):=by
        rw [show -2*t+ζ=2*(-t)+ζ by ring,Real.rpow_add hd];ring
      _ = 2*D^(-t)*d^ζ*(D^(-ε)*D^(-ε)):=by rw [hΔ]
      _  ≤  D^(-ε)*D^(-t)*D^(2*ξ)*(D^(-ε)*D^(-ε)):=mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hD.le _)) hMass
          (Real.rpow_nonneg hd.le _) (mul_nonneg (Real.rpow_nonneg hD.le _) (Real.rpow_nonneg hD.le _)))
        (mul_nonneg (Real.rpow_nonneg hD.le _) (Real.rpow_nonneg hD.le _))
      _ = D^(-t+2*ξ-3*ε):=by
        rw [←Real.rpow_add hD,←Real.rpow_add hD,←Real.rpow_add hD,←Real.rpow_add hD]
        congr 1;ring
      _  ≤  _:=hPow _ _ (by linarith)
  exact ⟨hDepth,hLn',hK,hShort,hTh,hBad,hRet⟩

end
end R532.OS23
