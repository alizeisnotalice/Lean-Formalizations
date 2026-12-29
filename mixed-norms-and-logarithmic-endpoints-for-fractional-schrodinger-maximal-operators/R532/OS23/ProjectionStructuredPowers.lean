module
public import R532.OS23.ProjectionStructuredContradiction

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- The explicit exponent ledger of the structured gain, with all
constant losses absorbed in one fixed positive power. This is
uniform in the fixed incidence tolerance W. -/
theorem actual_structured_powers {m:ℕ}{α β γ χ t σ W ζ:ℝ}
    (hABC:StrongABCAt m α β γ χ)(hβ:0 ≤ β)(hβσ:β ≤ σ)
    (hW:1 ≤ W)(hζ:0 < ζ)(hχ:40*ζ ≤ χ)(hα:t-σ+6*ζ ≤ α)
    (hConst:1000*(2*W+3)^2 ≤ (delta m)^(-ζ))
    (P:Finset GridPoint)(hP:P.Nonempty)(hBox:∀p∈P,inBox (2*m) p)
    (hReg:regularCover (2*m) t ((delta m)^(-ζ)) P)
    (hPmass:(delta m)^(-2*t+ζ) ≤ P.card)
    (E:Finset ℝ)(hE:E.Nonempty)(hEbox:∀θ∈E,|θ|≤1)(hGrid:onGrid (delta (2*m)) E)
    (hShort:∀θ₀∈E,∀θ∈E,|θ-θ₀|≤delta m)
    (hDirNC:∀θ₀∈E,lineNC (delta m) γ ((delta m)^(-ζ)) (normalizedDirections m θ₀ E))
    (F:ℝ→Finset GridPoint)
    (hF:∀θ∈E,F θ⊆projectionHigh (2*m) θ W ((delta m)^(-2*σ+2*ζ)) P)
    (hMass:∀θ∈E,(delta m)^ζ*P.card ≤ (F θ).card)
    (hLocal:∀θ∈E,∀p∈F θ,((localTubeNear (2*m) θ 1 (2*delta m) P p).card:ℝ) ≤ (delta m)^(-σ-ζ))
    (hCoarse:∀θ∈E,∀p∈F θ,((coarseTubeStrip m θ (W+4) P p).card:ℝ) ≤ (delta m)^(-σ-ζ))
    (hRange:∀θ∈E,∀p∈F θ,∀r ≥ delta m,
      ((coarseTubeRange m θ (W+4) (3*r) P p).card:ℝ) ≤ (delta m)^(-ζ)*(r/delta m)^σ):
    False:=by
  let d:=delta m
  have hd:0 < d:=delta_pos m
  have hd1:d ≤ 1:=delta_le_one m
  let K:=d^(-ζ)
  let η:=d^ζ
  let M:=d^(-2*σ+2*ζ)
  let R:=d^(-σ-ζ)
  let H:=R
  let L:=d^(-t+8*ζ)
  let C:=2*W+3
  let U:=H*K*d^(-t)
  let Aglobal:=C*P.card/M
  let Alocal:=C*U/M
  let mass:=η^2/2*P.card*L/(4*Aglobal*R)
  let dir:=η^2/2*mass/U
  let blo:=mass/(7*K*d^(-t))
  have hχ0:0 ≤ χ:=by linarith
  have hPp:0 < (P.card:ℝ):=by exact_mod_cast hP.card_pos
  have hC:1 ≤ C:=by dsimp [C];linarith
  have hCp:0 < C:=by linarith
  have hKp:0 < K:=Real.rpow_pos_of_pos hd _
  have hηp:0 < η:=Real.rpow_pos_of_pos hd _
  have hMp:0 < M:=Real.rpow_pos_of_pos hd _
  have hRp:0 < R:=Real.rpow_pos_of_pos hd _
  have hLp:0 < L:=Real.rpow_pos_of_pos hd _
  have hUp:0 < U:=by dsimp [U,H];positivity [Real.rpow_pos_of_pos hd (-t)]
  have hAgp:0 < Aglobal:=by dsimp [Aglobal];positivity
  have hAlp:0 < Alocal:=by dsimp [Alocal];positivity
  have hmpos:0 < mass:=by dsimp [mass];positivity
  have hDirp:0 < dir:=by dsimp [dir];positivity
  have hBlop:0 < blo:=by dsimp [blo];positivity [Real.rpow_pos_of_pos hd (-t)]
  have hK1:1 ≤ K:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith)
  have hPow (a b:ℝ)(h:a ≤ b):d^b ≤ d^a:=Real.rpow_le_rpow_of_exponent_ge hd hd1 h
  have hConst':1000*C^2 ≤ K:=hConst
  have hC2: C ≤ C^2:=by nlinarith [mul_le_mul_of_nonneg_right hC hCp.le]
  have h24:24 ≤ K:=by nlinarith only [hConst',hC2,hC]
  have h7C:7*C ≤ K:=by nlinarith only [hConst',hC2,hC]
  have h8C:8*C ≤ K:=by nlinarith only [hConst',hC2,hC]
  have h16C:16*C ≤ K:=by nlinarith only [hConst',hC2,hC]
  have h56C:56*C ≤ K:=by nlinarith only [hConst',hC2,hC]
  have hUeq:U=d^(-t-σ-2*ζ):=by
    dsimp [U,H,R,K]
    rw [←Real.rpow_add hd,←Real.rpow_add hd];congr 1;ring
  have hAleq:Alocal=C*d^(σ-t-4*ζ):=by
    dsimp only [Alocal,M]
    rw [hUeq,mul_div_assoc,←Real.rpow_sub hd];congr 2;ring
  have hMassEq:mass=d^(-t-σ+13*ζ)/(8*C):=by
    have hCancel:mass=(η^2*L*M/R)/(8*C):=by
      dsimp [mass,Aglobal]
      field_simp [hPp.ne',hMp.ne',hRp.ne',hCp.ne'] <;> ring
    rw [hCancel]
    dsimp [η,L,M,R]
    rw [←Real.rpow_natCast (d^ζ) 2,←Real.rpow_mul hd.le,←Real.rpow_add hd,←Real.rpow_add hd,←Real.rpow_sub hd]
    congr 2;ring
  have hDireq:dir=d^(17*ζ)/(16*C):=by
    dsimp only [dir,η]
    rw [hMassEq,hUeq]
    have he:(d^ζ)^2/2*(d^(-t-σ+13*ζ)/(8*C))/d^(-t-σ-2*ζ)=
        ((d^ζ)^2*d^(-t-σ+13*ζ)/d^(-t-σ-2*ζ))/(16*C):=by ring
    rw [he,←Real.rpow_natCast (d^ζ) 2,←Real.rpow_mul hd.le,←Real.rpow_add hd,←Real.rpow_sub hd]
    congr 2;ring
  have hBloeq:blo=d^(-σ+14*ζ)/(56*C):=by
    dsimp only [blo,K]
    rw [hMassEq]
    have he:(d^(-t-σ+13*ζ)/(8*C))/(7*d^(-ζ)*d^(-t))=
        (d^(-t-σ+13*ζ)/(d^(-ζ)*d^(-t)))/(56*C):=by ring
    rw [he,←Real.rpow_add hd,←Real.rpow_sub hd]
    congr 2;ring
  have hαBound:Alocal ≤ d^(-α):=by
    rw [hAleq]
    calc
      _ ≤ K*d^(σ-t-4*ζ):=mul_le_mul_of_nonneg_right (by linarith [h7C]) (Real.rpow_nonneg hd.le _)
      _ = d^(σ-t-5*ζ):=by dsimp [K];rw [←Real.rpow_add hd];congr 1;ring
      _ ≤ _:=hPow _ _ (by linarith)
  have hLight:6*K*d^(-t)*L ≤ (η^2/2)*P.card/2:=by
    have hh:24 ≤ d^(-4*ζ):=h24.trans (hPow _ _ (by linarith))
    have hh':24*d^(4*ζ) ≤ 1:=by
      have h:=mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hd.le (4*ζ))
      rw [←Real.rpow_add hd,show -4*ζ+4*ζ=0 by ring,Real.rpow_zero] at h
      exact h
    have h1:6*K*d^(-t)*L=6*d^(-2*t+7*ζ):=by dsimp [K,L];rw [mul_assoc,mul_assoc,←Real.rpow_add hd,←Real.rpow_add hd];congr 2;ring
    have h2:η^2*(d^(-2*t+ζ))/4=d^(-2*t+3*ζ)/4:=by dsimp [η];rw [←Real.rpow_natCast,←Real.rpow_mul hd.le,←Real.rpow_add hd];congr 2;ring
    calc
      _ = 6*d^(4*ζ)*d^(-2*t+3*ζ):=by rw [h1,mul_assoc,←Real.rpow_add hd];congr 2;ring
      _ ≤ d^(-2*t+3*ζ)/4:=by nlinarith only [mul_le_mul_of_nonneg_right hh' (Real.rpow_nonneg hd.le (-2*t+3*ζ))]
      _ = η^2*(d^(-2*t+ζ))/4:=h2.symm
      _ ≤ _:=by nlinarith only [mul_le_mul_of_nonneg_left hPmass (sq_nonneg η)]
  have hMassLower:d^(-t-σ+14*ζ) ≤ mass:=by
    rw [hMassEq]
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ ≤ d^(-t-σ+14*ζ)*K:=mul_le_mul_of_nonneg_left h8C (Real.rpow_nonneg hd.le _)
      _ = _:=by dsimp [K];rw [←Real.rpow_add hd];congr 1;ring
  have hGraphBound:d^χ*Alocal*H ≤ mass/R:=by
    have hAlK:Alocal ≤ d^(σ-t-5*ζ):=by
      rw [hAleq]
      calc
        _ ≤ K*d^(σ-t-4*ζ):=mul_le_mul_of_nonneg_right (by linarith [h7C]) (Real.rpow_nonneg hd.le _)
        _ = _:=by dsimp [K];rw [←Real.rpow_add hd];congr 1;ring
    calc
      _ ≤ d^χ*d^(σ-t-5*ζ)*H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAlK (Real.rpow_nonneg hd.le _)) hRp.le
      _ = d^(χ-t-6*ζ):=by dsimp [H,R];rw [←Real.rpow_add hd,←Real.rpow_add hd];congr 1;ring
      _ ≤ d^(-t+15*ζ):=hPow _ _ (by linarith)
      _ = d^(-t-σ+14*ζ)/R:=by dsimp [R];rw [←Real.rpow_sub hd];congr 1;ring
      _ ≤ _:=div_le_div_of_nonneg_right hMassLower hRp.le
  have hProjBound:7*Alocal ≤ d^(-χ)*(mass/(R*H)):=by
    calc
      _ = 7*C*d^(σ-t-4*ζ):=by rw [hAleq];ring
      _ ≤ K*d^(σ-t-4*ζ):=mul_le_mul_of_nonneg_right h7C (Real.rpow_nonneg hd.le _)
      _ = d^(σ-t-5*ζ):=by dsimp [K];rw [←Real.rpow_add hd];congr 1;ring
      _ ≤ d^(σ-t+16*ζ-χ):=hPow _ _ (by linarith)
      _ = d^(-χ)*(d^(-t-σ+14*ζ)/(R*H)):=by
        dsimp [R,H]
        rw [←Real.rpow_add hd,←Real.rpow_sub hd,←Real.rpow_add hd];congr 1;ring
      _ ≤ _:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMassLower (by positivity)) (Real.rpow_nonneg hd.le _)
  have hBNC:K*(d^(-σ)/blo) ≤ d^(-χ):=by
    rw [hBloeq]
    have he:K*(d^(-σ)/(d^(-σ+14*ζ)/(56*C)))=56*C*(K*(d^(-σ)/d^(-σ+14*ζ))):=by field_simp [(Real.rpow_pos_of_pos hd (-σ+14*ζ)).ne',hCp.ne'] <;> ring
    rw [he]
    calc
      _ ≤ K*(K*(d^(-σ)/d^(-σ+14*ζ))):=mul_le_mul_of_nonneg_right h56C (by positivity [Real.rpow_pos_of_pos hd (-σ),Real.rpow_pos_of_pos hd (-σ+14*ζ)])
      _ = d^(-16*ζ):=by dsimp [K];rw [←Real.rpow_sub hd,←Real.rpow_add hd,←Real.rpow_add hd];congr 1;ring
      _ ≤ _:=hPow _ _ (by linarith)
  have hCNC:K*(1/dir) ≤ d^(-χ):=by
    rw [hDireq]
    have he:K*(1/(d^(17*ζ)/(16*C)))=16*C*(K/d^(17*ζ)):=by field_simp [(Real.rpow_pos_of_pos hd (17*ζ)).ne',hCp.ne'] <;> ring
    rw [he]
    calc
      _ ≤ K*(K/d^(17*ζ)):=mul_le_mul_of_nonneg_right h16C (by positivity [Real.rpow_pos_of_pos hd (17*ζ)])
      _ = d^(-19*ζ):=by dsimp [K];rw [←Real.rpow_sub hd,←Real.rpow_add hd];congr 1;ring
      _ ≤ _:=hPow _ _ (by linarith)
  exact actual_structured_projection_contradiction hABC hχ0 hβ hβσ hW hKp hMp hRp hRp hLp hηp hKp.le hKp.le
    P hP hBox hReg E hE hEbox hGrid hShort hDirNC F hF hMass hLocal hCoarse hRange hLight Aglobal Alocal U mass dir blo
    rfl rfl rfl rfl rfl rfl hαBound hGraphBound hProjBound hBNC hCNC

end
end R532.OS23
