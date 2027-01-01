module
public import R587.ActualFreeMomentIBP
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter
open scoped Topology

/-- A genuine scalar weighted Cauchy–Schwarz consequence proved by
integrating a completed square on (0,T]. -/
theorem freeMoment_weighted_cauchy {a T:ℝ}(ha:a∈Ioo 0 1)(hT:0 < T)
    (e:ℝ → ℝ)(he:∀ t:ℝ, 0 < t  →  0  ≤  e t)
    (h₁:IntegrableOn (fun t:ℝ=>t^(a-1)*e t) (Ioi 0))
    (h₂:IntegrableOn (fun t:ℝ=>t^(a-1)*e t^2) (Ioi 0))
    {m:ℝ}(hm:0 ≤ m)(hmSmall:m ≤ ∫ t in Ioc 0 T,t^(a-1)*e t):
    m^2/(T^a/a) ≤ ∫ t in Ioi 0,t^(a-1)*e t^2:=by
  let ν:Measure ℝ:=volume.restrict (Ioc 0 T)
  let q:ℝ → ℝ:=fun t=>t^(a-1)
  let A:ℝ:=T^a/a
  let c:ℝ:=m/A
  have ha₁:-1<a-1:=by linarith [ha.1]
  have hQ:Integrable q ν:=
    ((intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=T) ha₁).1)
  have hA:0<A:=by unfold A;exact div_pos (Real.rpow_pos_of_pos hT _) ha.1
  have hqInt:(∫ t,q t ∂ν)=A:=by
    change (∫ t in Ioc 0 T,t^(a-1))=T^a/a
    rw [←intervalIntegral.integral_of_le hT.le,integral_rpow (Or.inl ha₁),sub_add_cancel,Real.zero_rpow ha.1.ne',sub_zero]
  have h₁':Integrable (fun t=>q t*e t) ν:=h₁.mono_set (fun _ hx=>hx.1)
  have h₂':Integrable (fun t=>q t*e t^2) ν:=h₂.mono_set (fun _ hx=>hx.1)
  have hI:Integrable (fun t=>q t*e t^2-2*c*(q t*e t)+c^2*q t) ν:=
    (h₂'.sub (h₁'.const_mul (2*c))).add (hQ.const_mul (c^2))
  have hn:∀ᵐ t ∂ν,0 ≤ q t*e t^2-2*c*(q t*e t)+c^2*q t:=by
    change ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 T),0 ≤ _
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ (fun t ht=>by
      rw [show q t*e t^2-2*c*(q t*e t)+c^2*q t=q t*(e t-c)^2 by ring]
      exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (sq_nonneg _))
  have hSquare:=integral_nonneg_of_ae hn
  have hAdd:=integral_add (h₂'.sub (h₁'.const_mul (2*c))) (hQ.const_mul (c^2))
  change (∫ t,q t*e t^2-2*c*(q t*e t)+c^2*q t ∂ν)=
    (∫ t,q t*e t^2-2*c*(q t*e t) ∂ν)+(∫ t,c^2*q t ∂ν) at hAdd
  have hSub:=integral_sub h₂' (h₁'.const_mul (2*c))
  change (∫ t,q t*e t^2-2*c*(q t*e t) ∂ν)=
    (∫ t,q t*e t^2 ∂ν)-(∫ t,2*c*(q t*e t) ∂ν) at hSub
  rw [hAdd,hSub,integral_const_mul,integral_const_mul,hqInt] at hSquare
  have hcm:0 ≤ c:=div_nonneg hm hA.le
  have hnum:m^2/A ≤ ∫ t,q t*e t^2 ∂ν:=by
    have hS: m ≤ ∫ t,q t*e t ∂ν:=hmSmall
    have hmul:=mul_le_mul_of_nonneg_left hS (show 0 ≤ 2*c by positivity)
    have heq:2*c*m-c^2*A=m^2/A:=by
      dsimp [c]
      field_simp [hA.ne']
      <;> ring
    linarith
  refine hnum.trans ?_
  apply setIntegral_mono_set h₂
  · exact ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht=>mul_nonneg (Real.rpow_nonneg ht.le _) (sq_nonneg _))
  · exact ae_of_all _ (fun t ht=>ht.1)

/-- The exact tail contribution controlled only by e(t) ≤ t⁻¹. -/
theorem freeMoment_tail {a T:ℝ}(ha:a∈Ioo 0 1)(hT:0 < T)
    (e:ℝ → ℝ)(he:∀ t:ℝ, 0 < t  →  e t  ≤  t⁻¹)
    (h₁:IntegrableOn (fun t:ℝ=>t^(a-1)*e t) (Ioi 0)):
    (∫ t in Ioi T,t^(a-1)*e t) ≤ T^(a-1)/(1-a):=by
  have hi:=h₁.mono_set (Ioi_subset_Ioi hT.le)
  have hg:IntegrableOn (fun t:ℝ=>t^(a-2)) (Ioi T):=
    integrableOn_Ioi_rpow_of_lt (by linarith [ha.2]) hT
  have H:=setIntegral_mono_on hi hg measurableSet_Ioi (fun t ht=>by
    have hp:0<t:=hT.trans ht
    calc
      _ ≤ t^(a-1)*t⁻¹:=mul_le_mul_of_nonneg_left (he t hp) (Real.rpow_nonneg hp.le _)
      _=t^(a-2):=by rw [←Real.rpow_neg_one,←Real.rpow_add hp];congr 1;ring)
  refine H.trans_eq ?_
  rw [integral_Ioi_rpow_of_lt (by linarith [ha.2]) hT]
  rw [show a-2+1=a-1 by ring]
  field_simp [show 1-a≠0 by linarith [ha.2],show a-1≠0 by linarith [ha.2]]
  <;> ring

/-- Quantitative weighted square lower bound, with the same exponent
1+1/(1-a) as the original proof. The constant depends only on a. -/
theorem freeMoment_square_lower {a:ℝ}(ha:a∈Ioo 0 1):
    ∃ C:ℝ,0 < C ∧ ∀ (e:ℝ → ℝ),
      (∀ t:ℝ, 0 < t  →  0  ≤  e t) → (∀ t:ℝ, 0 < t  →  e t  ≤  t⁻¹) → 
      IntegrableOn (fun t:ℝ=>t^(a-1)*e t) (Ioi 0) → 
      IntegrableOn (fun t:ℝ=>t^(a-1)*e t^2) (Ioi 0) → 
      ∀m:ℝ,0 < m → (∫ t in Ioi 0,t^(a-1)*e t)=m → 
      C*m^(1+1/(1-a)) ≤ ∫ t in Ioi 0,t^(a-1)*e t^2:=by
  let C:=a/4*((1-a)/2)^(a/(1-a))
  have ha':0<1-a:=by linarith [ha.2]
  refine ⟨C,mul_pos (div_pos ha.1 (by norm_num)) (Real.rpow_pos_of_pos (by positivity) _),?_⟩
  intro e he he' h₁ h₂ m hm hmEq
  let T:ℝ:=(2/((1-a)*m))^(1/(1-a))
  have hpos:0<2/((1-a)*m):=by positivity
  have hT:0 < T:=Real.rpow_pos_of_pos hpos _
  have hTp:T^(a-1)=(1-a)*m/2:=by
    unfold T
    rw [←Real.rpow_mul hpos.le]
    have hExp:1/(1-a)*(a-1)=-1:=by field_simp [ha'.ne'];ring
    rw [hExp,Real.rpow_neg_one]
    field_simp
  have htail:=freeMoment_tail ha hT e he' h₁
  rw [hTp] at htail
  have htail':(∫ t in Ioi T,t^(a-1)*e t) ≤ m/2:=by
    refine htail.trans_eq ?_
    field_simp [ha'.ne']
  have hpart:Ioc 0 T∪Ioi T=Ioi (0:ℝ):=by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨h,_⟩|h) <;> linarith
    · intro hx
      by_cases h:x ≤ T
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr (lt_of_not_ge h)
  have hdis:Disjoint (Ioc 0 T) (Ioi T):=by rw [Set.disjoint_left];intro x hx hy;exact (not_lt_of_ge hx.2) hy
  have hsplit:∫ t in Ioi 0,t^(a-1)*e t=(∫ t in Ioc 0 T,t^(a-1)*e t)+(∫ t in Ioi T,t^(a-1)*e t):=by
    rw [←hpart,setIntegral_union hdis measurableSet_Ioi (h₁.mono_set (fun _ hx=>hx.1)) (h₁.mono_set (Ioi_subset_Ioi hT.le))]
  have hsmall:m/2 ≤ ∫ t in Ioc 0 T,t^(a-1)*e t:=by rw [hmEq] at hsplit;linarith
  have hJ:=freeMoment_weighted_cauchy ha hT e he h₁ h₂ (show 0 ≤ m/2 by positivity) hsmall
  have hEq:C*m^(1+1/(1-a))=(m/2)^2/(T^a/a):=by
    dsimp [C,T]
    rw [←Real.rpow_mul hpos.le]
    have he₁:1/(1-a)*a=a/(1-a):=by ring
    rw [he₁,div_div_eq_mul_div,div_eq_mul_inv ((m/2)^2*a),
      ←Real.inv_rpow hpos.le]
    have hInv:(2/((1-a)*m))⁻¹=((1-a)/2)*m:=by field_simp <;> ring
    rw [hInv,Real.mul_rpow (by positivity) hm.le]
    rw [show 1+1/(1-a)=2+a/(1-a) by field_simp [ha'.ne'];ring,
      Real.rpow_add hm,Real.rpow_two]
    ring
  exact hEq.trans_le hJ

end R587
