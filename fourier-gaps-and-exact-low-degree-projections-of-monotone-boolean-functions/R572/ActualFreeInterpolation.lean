module
public import R572.ActualCoinCounting
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def freeL1 {n:ℕ} (A:Finset (Cube n)) (f:Cube n→ℝ) : ℝ := cubeMean (mask (↑A) (fun x=>|f x|))

theorem freeL1_nonneg {n:ℕ} (A:Finset (Cube n)) (f:Cube n→ℝ) : 0≤freeL1 A f :=
  mean_nonnegative fun x=>by unfold mask;split_ifs <;> positivity

theorem freeEnergy_interpolation {n:ℕ} (A:Finset (Cube n)) (f:Cube n→ℝ) :
    freeEnergy A f*Real.sqrt (freeEnergy A f)≤freeL1 A f*cubeL4Square f := by
  let q:=mask (↑A) (fun x=>|f x|)
  let a:=cubeMean q
  let b:=cubeMean (fun x=>q x^2)
  let c:=cubeMean (fun x=>q x^3)
  let e:=cubeMean (fun x=>q x^4)
  have hq (x:Cube n):0≤q x := by unfold q mask;split_ifs <;> positivity
  have ha:0≤a:=mean_nonnegative hq
  have hb:0≤b:=mean_sq_nonnegative q
  have hc:0≤c:=mean_nonnegative fun x=>pow_nonneg (hq x) _
  have he:0≤e:=mean_nonnegative fun x=>pow_nonneg (hq x) _
  have he1:b=freeEnergy A f := by
    unfold b freeEnergy
    congr 1;funext x
    unfold q mask
    by_cases hx:x∈A <;> simp [hx,sq_abs]
  have he2:e≤cubeMean (fun x=>f x^4) := by
    apply mean_mono;intro x
    unfold q mask
    by_cases hx:x∈A
    · simp only [hx,Finset.mem_coe,if_pos]
      rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
    · simp [hx];positivity
  have hBC:b≤Real.sqrt a*Real.sqrt c := by
    have h:=cube_mean_cauchy_schwarz (fun x=>Real.sqrt (q x)) (fun x=>Real.sqrt (q x)*q x)
    have e1:(fun x=>Real.sqrt (q x)*(Real.sqrt (q x)*q x))=fun x=>q x^2 := by
      funext x
      rw [←mul_assoc,←pow_two,Real.sq_sqrt (hq x),pow_two]
    have e2:(fun x=>(Real.sqrt (q x))^2)=q:=funext fun x=>Real.sq_sqrt (hq x)
    have e3:(fun x=>(Real.sqrt (q x)*q x)^2)=fun x=>q x^3 := by
      funext x;rw [mul_pow,Real.sq_sqrt (hq x)];ring
    rw [e1,e2,e3] at h;exact h
  have hCE:c≤Real.sqrt b*Real.sqrt e := by
    have h:=cube_mean_cauchy_schwarz q (fun x=>q x^2)
    simp_rw [←pow_mul] at h
    have hh:(fun x=>q x*q x^2)=fun x=>q x^3 := by funext x;ring
    rw [hh] at h;exact h
  have hB2:b^2≤a*c := by
    have h:=pow_le_pow_left₀ hb hBC 2
    rwa [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hc] at h
  have hC2:c^2≤b*e := by
    have h:=pow_le_pow_left₀ hc hCE 2
    rwa [mul_pow,Real.sq_sqrt hb,Real.sq_sqrt he] at h
  have hB3:b^3≤a^2*e := by
    by_cases hb0:b=0
    · rw [hb0];norm_num;positivity
    · have h1:=pow_le_pow_left₀ (sq_nonneg b) hB2 2
      rw [mul_pow] at h1
      have h2:=mul_le_mul_of_nonneg_left hC2 (sq_nonneg a)
      apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hb (Ne.symm hb0))
      nlinarith only [h1,h2]
  have hMain:b*Real.sqrt b≤a*Real.sqrt e := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hb,Real.sq_sqrt he]
    nlinarith only [hB3]
  rw [←he1]
  change b*Real.sqrt b≤a*cubeL4Square f
  exact hMain.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he2) ha)

theorem freeL1_quantitative {n d:ℕ} (A:Finset (Cube n)) {s:ℝ} (hs:0<s)
    (hE:∀f:Cube n→ℝ,degreeLE d f→s/512*cubeMean (fun x=>f x^2)≤freeEnergy A f)
    (f:Cube n→ℝ) (hf:degreeLE d f) :
    ((s/512)*Real.sqrt (s/512)/(3:ℝ)^d)*cubeL2 f≤freeL1 A f := by
  let B:=cubeMean (fun x=>f x^2)
  have hB:0≤B:=mean_sq_nonnegative f
  have hF:0≤freeEnergy A f:=(mul_nonneg (by positivity : 0 ≤ s/512) hB).trans (hE f hf)
  have hI:=freeEnergy_interpolation A f
  have hL:=freeL1_nonneg A f
  have h1:((s/512)*B)*Real.sqrt ((s/512)*B)≤freeEnergy A f*Real.sqrt (freeEnergy A f) :=
    mul_le_mul (hE f hf) (Real.sqrt_le_sqrt (hE f hf)) (Real.sqrt_nonneg _) hF
  have h2:freeL1 A f*cubeL4Square f≤freeL1 A f*((3:ℝ)^d*B) :=
    mul_le_mul_of_nonneg_left (actual_bonami_beckner_fourth hf) hL
  by_cases hB0:B=0
  · unfold cubeL2
    change _*Real.sqrt B≤_
    rw [hB0,Real.sqrt_zero,mul_zero]
    exact hL
  · have hBp:0<B:=lt_of_le_of_ne hB (Ne.symm hB0)
    rw [Real.sqrt_mul (by positivity : 0 ≤ s/512)] at h1
    change _*Real.sqrt B≤_
    apply (le_of_mul_le_mul_right ?_ (show 0<(3:ℝ)^d*B by positivity))
    have hComb:=h1.trans (hI.trans h2)
    have he:((s/512*Real.sqrt (s/512)/(3:ℝ)^d)*Real.sqrt B)*((3:ℝ)^d*B)=
        ((s/512)*B)*(Real.sqrt (s/512)*Real.sqrt B) := by field_simp <;> ring
    rw [he];exact hComb

end R572
