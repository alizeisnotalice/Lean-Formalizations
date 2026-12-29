module
public import R532.ActualCFJLZPairCount

@[expose] public section
namespace R532
open Set Finset MeasureTheory Filter
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 4500000

/-- Actual separated-pair count supplied by the original relative
directional two-ends assumption at interval length delta^eta. -/
theorem cfjlz_actual_twoEnds_pairs {A:Type*}[DecidableEq A]{δ η:ℝ}
    (hδ:0 < δ)(hδ1:δ ≤ 1)(hη:0 < η)(hη1:η < 1)
    (hδsmall:δ^(η^2-η^3) ≤ 1/2)
    (L:Finset A)(v:A → ℝ)
    (hEnds:∀a b:ℝ,δ ≤ b-a → b-a ≤ 1 → 
      (((L.filter (fun l=> v l∈Set.Icc a b)).card):ℝ) ≤ (L.card:ℝ)*δ^(-η^3)*(b-a)^η):
    ∀a∈L,(((L.filter (fun b=> |v a-v b| ≤ δ^η/2)).card):ℝ) ≤ (L.card:ℝ)/2:=by
  intro a ha
  let R:=δ^η/2
  let u:=v a-R
  let w:=v a+R
  have hR:0 < R:=by dsimp[R];positivity
  have hEq:w-u=δ^η:=by dsimp[u,w,R];ring
  have hd:δ ≤ δ^η:=by
    have H:=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hη1.le
    simpa only [Real.rpow_one] using H
  have hd1:δ^η ≤ 1:=Real.rpow_le_one hδ.le hδ1 hη.le
  have H:=hEnds u w (hEq.symm ▸ hd) (hEq.symm ▸ hd1)
  have hSet:L.filter (fun b=> |v a-v b| ≤ R)=L.filter (fun b=> v b∈Set.Icc u w):=by
    ext b
    simp only [Finset.mem_filter,Set.mem_Icc,abs_le]
    dsimp[u,w];constructor
    · rintro ⟨hb,h1,h2⟩;exact ⟨hb,by linarith,by linarith⟩
    · rintro ⟨hb,h1,h2⟩;exact ⟨hb,by linarith,by linarith⟩
  rw [hEq,←hSet] at H
  -- reorder the positive card multiplier to combine the two powers
  have he: (L.card:ℝ)*δ^(-η^3)*(δ^η)^η=(L.card:ℝ)*δ^(η^2-η^3):=by
    rw [←Real.rpow_mul hδ.le,mul_assoc,←Real.rpow_add hδ];congr 1;ring
  rw [he] at H
  exact H.trans ((mul_le_mul_of_nonneg_left hδsmall (Nat.cast_nonneg _)).trans_eq (by ring))

/-- Algebraic endpoint of the genuine pair argument. The small-row
range u <=B delta^(-2 eta) is exactly sufficient for the original
coefficient power 3/2, even when F is arbitrarily large. -/
theorem cfjlz_small_row_algebra {δ d η F B u P U C:ℝ}
    (hδ:0 < δ)(hδ1:δ ≤ 1)(hd:0 < d)(hd2:d < 2)(hη:0 < η)(hF:1 ≤ F)
    (hB:0 < B)(hu:0 < u)(hP:0 ≤ P)(hU:0 ≤ U)(hC:0 < C)
    (hSmall:u ≤ B*δ^(-2*η))(hCount:P ≤ 35*δ^(-d))
    (hPair:P*u^2 ≤ 70*C^d*F^d*δ^(-d*η)*U^2):
    (1/Real.sqrt (2450*C^d))*δ^(2*η+d/2)*B^(-1/2:ℝ)*u^(3/2:ℝ)*P ≤ F*U:=by
  let X:=δ^(2*η+d/2)*B^(-1/2:ℝ)*u^(3/2:ℝ)*P
  let W:=2450*C^d
  have hW:0 < W:=by dsimp[W];positivity
  have hX:0 ≤ X:=by dsimp[X];positivity
  have hY:0 ≤ Real.sqrt W*(F*U):=by positivity
  have hFactor:P*u*B⁻¹*δ^(4*η+d) ≤ 35*δ^(2*η):=by
    calc
      _ ≤ (35*δ^(-d))*(B*δ^(-2*η))*B⁻¹*δ^(4*η+d):=by gcongr
      _=35*δ^(2*η):=by
        rw [show (35*δ^(-d))*(B*δ^(-2*η))*B⁻¹*δ^(4*η+d)=
          35*(B*B⁻¹)*(δ^(-d)*δ^(-2*η)*δ^(4*η+d)) by ring,
          mul_inv_cancel₀ hB.ne',mul_one,←Real.rpow_add hδ,←Real.rpow_add hδ]
        congr 1;ring
  have hXsq:X^2=(P*u^2)*(P*u*B⁻¹*δ^(4*η+d)):=by
    dsimp[X]
    rw [mul_pow,mul_pow,mul_pow,←Real.rpow_natCast (δ^(2*η+d/2)) 2,←Real.rpow_mul hδ.le,
      ←Real.rpow_natCast (B^(-1/2:ℝ)) 2,←Real.rpow_mul hB.le,
      ←Real.rpow_natCast (u^(3/2:ℝ)) 2,←Real.rpow_mul hu.le]
    norm_num
    rw [show (2*η+d/2)*2=4*η+d by ring,Real.rpow_neg_one]
    ring
  have hProd:X^2 ≤ W*F^d*δ^((2-d)*η)*U^2:=by
    rw [hXsq]
    calc
      _ ≤ (70*C^d*F^d*δ^(-d*η)*U^2)*(35*δ^(2*η)):=mul_le_mul hPair hFactor (by positivity) (by positivity)
      _=W*F^d*δ^((2-d)*η)*U^2:=by
        rw [show (70*C^d*F^d*δ^(-d*η)*U^2)*(35*δ^(2*η))=
          (2450*C^d)*F^d*(δ^(-d*η)*δ^(2*η))*U^2 by ring,←Real.rpow_add hδ]
        congr 2;ring
  have hLim:δ^((2-d)*η) ≤ 1:=Real.rpow_le_one hδ.le hδ1 (by positivity)
  have hFpow:F^d ≤ F^2:=(Real.rpow_le_rpow_of_exponent_le hF hd2.le).trans_eq (Real.rpow_two F)
  have hSq:X^2 ≤ (Real.sqrt W*(F*U))^2:=by
    calc
      _ ≤ W*F^d*δ^((2-d)*η)*U^2:=hProd
      _ ≤ W*F^2*1*U^2:=by gcongr
      _=_:=by rw [mul_pow,Real.sq_sqrt hW.le];ring
  have hXY:X ≤ Real.sqrt W*(F*U):=(sq_le_sq₀ hX hY).1 hSq
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.2 hW)
  change Real.sqrt W*((1/Real.sqrt W)*δ^(2*η+d/2)*B^(-1/2:ℝ)*u^(3/2:ℝ)*P) ≤ _
  have he:Real.sqrt W*((1/Real.sqrt W)*δ^(2*η+d/2)*B^(-1/2:ℝ)*u^(3/2:ℝ)*P)=X:=by
    dsimp[X];field_simp [(Real.sqrt_pos.2 hW).ne'] <;> ring
  rwa [he]

end
end R532
