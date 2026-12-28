module
public import R533.ActualSecondLocalTaylor

@[expose] public section
namespace R533.Actual
open Real Finset
open scoped BigOperators
noncomputable section

def secondLocalRow (R:Fin 4→Fin 4→ℂ)(δ:Fin 4→ℝ)(j:Fin 4):ℂ:=∑i,R j i*cis (δ i)

theorem secondLocal_row_remainder (R:Fin 4→Fin 4→ℂ)(δ:Fin 4→ℝ)(j:Fin 4)
    (hR:∑i,R j i=1):
    ‖secondLocalRow R δ j-1-(∑i,R j i*(δ i:ℂ))*Complex.I‖≤
      (∑i,‖R j i‖*(δ i)^2)/2:=by
  have he:secondLocalRow R δ j-1-(∑i,R j i*(δ i:ℂ))*Complex.I=
      ∑i,R j i*(cis (δ i)-1-(δ i:ℂ)*Complex.I):=by
    unfold secondLocalRow
    rw[←hR,Finset.sum_mul,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw[hR]
    ring
  rw[he]
  calc
    _≤∑i,‖R j i*(cis (δ i)-1-(δ i:ℂ)*Complex.I)‖:=norm_sum_le _ _
    _≤∑i,‖R j i‖*((δ i)^2/2):=by
      apply Finset.sum_le_sum
      intro i _
      rw[norm_mul]
      exact mul_le_mul_of_nonneg_left (cis_linear_remainder_bound _) (norm_nonneg _)
    _=_:=by rw[Finset.sum_div];apply Finset.sum_congr rfl;intro i hi;ring

theorem secondLocal_row_bounds (R:Fin 4→Fin 4→ℂ)(δ:Fin 4→ℝ)(j:Fin 4)
    {t:ℝ}(ht:0≤t)(ht1:t≤1/2)(hR:∑i,R j i=1)
    (hLinIm:|∑i,(R j i).im*δ i|≤(63/100:ℝ)*t)
    (hLinRe:|∑i,(R j i).re*δ i|≤(1/100:ℝ)*t)
    (hQuad:∑i,‖R j i‖*(δ i)^2≤(54/100:ℝ)*t^2):
    (61/100:ℝ)<(secondLocalRow R δ j).re∧
      |(secondLocalRow R δ j).im|≤(145/1000:ℝ)*t:=by
  let x:=secondLocalRow R δ j
  let u:=x-1-(∑i,R j i*(δ i:ℂ))*Complex.I
  have hU:‖u‖≤(27/100:ℝ)*t^2:=by
    have H:=secondLocal_row_remainder R δ j hR
    change ‖u‖≤_ at H
    linarith
  have huR:|u.re|≤(27/100:ℝ)*t^2:=(Complex.abs_re_le_norm _).trans hU
  have huI:|u.im|≤(27/100:ℝ)*t^2:=(Complex.abs_im_le_norm _).trans hU
  have hRe:u.re=x.re-1+(∑i,(R j i).im*δ i):=by
    unfold u
    simp[Complex.mul_re,Complex.mul_im,Complex.re_sum,Complex.im_sum]
  have hIm:u.im=x.im-(∑i,(R j i).re*δ i):=by
    unfold u
    simp[Complex.mul_re,Complex.mul_im,Complex.re_sum,Complex.im_sum]
  have hRe':x.re≥1-(63/100:ℝ)*t-(27/100:ℝ)*t^2:=by
    rw[hRe] at huR
    linarith[(abs_le.mp huR).1,(abs_le.mp hLinIm).2]
  have hIm':|x.im|≤(1/100:ℝ)*t+(27/100:ℝ)*t^2:=by
    rw[hIm] at huI
    have H:=abs_add_le (x.im-(∑i,(R j i).re*δ i)) (∑i,(R j i).re*δ i)
    rw[sub_add_cancel] at H
    linarith
  have htSq:t^2≤t/2:=by nlinarith[mul_nonneg ht (sub_nonneg.mpr ht1)]
  exact ⟨by change _<x.re;linarith,by change |x.im|≤_;linarith⟩

theorem secondLocal_weighted_re (R:Fin 4→Fin 4→ℂ)(δ lam d:Fin 4→ℝ)
    (hRe:∀i,∑j,lam j*(R j i).re=d i)(hIm:∀i,∑j,lam j*(R j i).im=0):
    ∑j,lam j*(secondLocalRow R δ j).re=∑i,d i*Real.cos (δ i):=by
  unfold secondLocalRow
  simp_rw[Complex.re_sum,Complex.mul_re,cis_re]
  have hSin(i:Fin 4):(cis (δ i)).im=Real.sin (δ i):=by
    unfold cis
    rw[Circle.coe_exp,Complex.exp_mul_I]
    simp[←Complex.ofReal_sin]
  simp_rw[hSin,Finset.sum_sub_distrib,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
  rw[Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun j i=>lam j*((R j i).re*Real.cos (δ i))),
     Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun j i=>lam j*((R j i).im*Real.sin (δ i)))]
  have h1(i:Fin 4):∑j,lam j*((R j i).re*Real.cos (δ i))=d i*Real.cos (δ i):=by
    simp_rw[←mul_assoc,←Finset.sum_mul,hRe]
  have h2(i:Fin 4):∑j,lam j*((R j i).im*Real.sin (δ i))=0:=by
    simp_rw[←mul_assoc,←Finset.sum_mul,hIm,zero_mul]
  simp_rw[h1,h2]
  simp

/-- The quantitative neighborhood estimate, using the actual row and Gram
bounds of the manuscript. Every assumption is an explicit first/second
moment or numerical matrix inequality, not a dual norm bound. -/
theorem secondLocal_weighted_norm_bound (R:Fin 4→Fin 4→ℂ)(δ lam d:Fin 4→ℝ)
    (C t:ℝ)(ht:0≤t)(ht1:t≤1/2)(hC:C≤1655/1000)
    (hlam:∀j,0≤lam j)(hlamsum:∑j,lam j=C)(hd:∀i,0≤d i)(hdsum:∑i,d i=C)
    (hδ:∀i,|δ i|≤17/100)
    (hR:∀j,∑i,R j i=1)
    (hLinIm:∀j,|∑i,(R j i).im*δ i|≤(63/100:ℝ)*t)
    (hLinRe:∀j,|∑i,(R j i).re*δ i|≤(1/100:ℝ)*t)
    (hQuad:∀j,∑i,‖R j i‖*(δ i)^2≤(54/100:ℝ)*t^2)
    (hRe:∀i,∑j,lam j*(R j i).re=d i)(hIm:∀i,∑j,lam j*(R j i).im=0)
    (hGram:(7/100:ℝ)*t^2≤∑i,d i*(δ i)^2):
    ∑j,lam j*‖secondLocalRow R δ j‖≤C:=by
  have hRow(j:Fin 4):=(secondLocal_row_bounds R δ j ht ht1 (hR j) (hLinIm j) (hLinRe j) (hQuad j))
  have hReSum:∑j,lam j*(secondLocalRow R δ j).re≤C-(49/100:ℝ)*(7/100)*t^2:=by
    rw[secondLocal_weighted_re _ _ _ _ hRe hIm]
    have H:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mul_le_mul_of_nonneg_left (cos_local_quad (hδ i)) (hd i))
    simp only[mul_sub,mul_one,Finset.sum_sub_distrib] at H
    have H':∑i,d i*((49/100:ℝ)*(δ i)^2)=(49/100:ℝ)*∑i,d i*(δ i)^2:=by
      rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi;ring
    rw[H',hdsum] at H
    linarith
  let e:ℝ:=(145/1000)^2*t^2/(122/100)
  have he0:0≤e:=by unfold e;positivity
  have hEach(j:Fin 4):‖secondLocalRow R δ j‖≤(secondLocalRow R δ j).re+e:=by
    let z:=secondLocalRow R δ j
    have h1:0<z.re:=(by norm_num:(0:ℝ)<61/100).trans (hRow j).1
    have h2:z.im^2≤((145/1000:ℝ)*t)^2:=by rw[←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (hRow j).2 2
    apply (complex_norm_le_re_plus_im_sq h1).trans
    change z.re+z.im^2/(2*z.re)≤z.re+e
    apply add_le_add_right
    unfold e
    calc
      _≤((145/1000:ℝ)*t)^2/(2*z.re):=div_le_div_of_nonneg_right h2 (by positivity)
      _≤((145/1000:ℝ)*t)^2/(122/100):=div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith[(hRow j).1])
      _=_:=by ring
  have H:=Finset.sum_le_sum (s:=Finset.univ) fun j _=>mul_le_mul_of_nonneg_left (hEach j) (hlam j)
  simp_rw[mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hlamsum] at H
  have hCE:C*e≤(1655/1000:ℝ)*e:=mul_le_mul_of_nonneg_right hC he0
  have hFinal:(1655/1000:ℝ)*e≤(49/100:ℝ)*(7/100)*t^2:=by
    unfold e
    nlinarith[sq_nonneg t]
  linarith
end
end R533.Actual
