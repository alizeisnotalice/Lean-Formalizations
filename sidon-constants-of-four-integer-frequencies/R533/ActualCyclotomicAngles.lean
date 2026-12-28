module
public import R533.ActualMissingAverage
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.Index

@[expose] public section
namespace R533.Actual
open Complex Real Polynomial
open scoped ComplexConjugate
noncomputable section

theorem cis_primitive {n u:ℕ}(hn:0<n)(hu:Nat.Coprime u n):
    IsPrimitiveRoot (cis (2*π*(u:ℝ)/n)) n:=by
  have H:=Complex.isPrimitiveRoot_exp_of_coprime u n hn.ne' hu
  convert H using 1
  unfold cis
  rw[Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem cis_pow_natural (t:ℝ)(a:ℕ):cis t^a=cis ((a:ℝ)*t):=by
  have H:=cis_zpow t (a:ℤ)
  simpa using H.symm

theorem cyclotomic_aeval_transport {n u:ℕ}(hn:0<n)(hu:Nat.Coprime u n)(P:ℚ[X])
    (h:Polynomial.aeval (cis (2*π/n)) P=0):
    Polynomial.aeval (cis (2*π*(u:ℝ)/n)) P=0:=by
  have h0:IsPrimitiveRoot (cis (2*π/n)) n:=by
    simpa using (cis_primitive (u:=1) hn (Nat.coprime_one_left n))
  have h1:=cis_primitive hn hu
  have hP:=minpoly.dvd ℚ _ h
  have hI:=Polynomial.cyclotomic.irreducible_rat hn
  have he:=Polynomial.cyclotomic_eq_minpoly_rat h0 hn
  have he':=Polynomial.cyclotomic_eq_minpoly_rat h1 hn
  rw[←he,he'] at hP
  obtain ⟨Q,hQ⟩:=hP
  rw[hQ,map_mul,minpoly.aeval,zero_mul]

theorem cis_cos_pair {n u a:ℕ}(hn:0<n)(ha:a≤n):
    cis (2*π*(u:ℝ)/n)^a+cis (2*π*(u:ℝ)/n)^(n-a)=
      ((2*Real.cos ((a:ℝ)*(2*π*(u:ℝ)/n)):ℝ):ℂ):=by
  let z:=cis (2*π*(u:ℝ)/n)
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hz:‖z‖=1:=cis_norm _
  have hZ:z^n=1:=by
    unfold z
    rw[cis_pow_natural,←cis_zero]
    apply (cis_congruent_iff _ _).2
    refine ⟨(u:ℤ),?_⟩
    push_cast
    field_simp <;> ring
  have hzn:z^(n-a)=(z^a)⁻¹:=by
    have h0:z^a≠0:=pow_ne_zero _ (norm_ne_zero_iff.mp (by rw[hz];norm_num))
    rw[←one_div]
    apply (eq_div_iff h0).2
    rw[←pow_add,Nat.sub_add_cancel ha,hZ]
  rw[show cis (2*π*(u:ℝ)/n)=z from rfl,hzn,Complex.inv_eq_conj (by rw[norm_pow,hz,one_pow])]
  rw[cis_pow_natural]
  apply Complex.ext
  · simp only[Complex.add_re,Complex.conj_re,Complex.ofReal_re,cis_re]
    ring
  · simp only[Complex.add_im,Complex.conj_im,Complex.ofReal_im]
    ring

theorem circular_half_integer_phase {l:ℕ}(hl:0<l)(p:ℤ):
    ∃r:ℕ,2*r≤l∧halfCircularDistance ((π/l)*(p:ℝ))=(π/l)*(r:ℝ):=by
  let α:ℝ:=(π/l)*(p:ℝ)
  let q:=toIocDiv Real.two_pi_pos (-π) (2*α)
  let r:ℤ:=p-q*l
  have hL:0<(l:ℝ):=by exact_mod_cast hl
  have he:wrappedAngle (2*α)=2*(π/l)*(r:ℝ):=by
    rw[wrappedAngle_eq]
    change 2*α-(q:ℝ)*(2*π)=2*(π/l)*(r:ℝ)
    unfold α r
    push_cast
    field_simp <;> ring
  have hA:halfCircularDistance α=(π/l)*(r.natAbs:ℝ):=by
    unfold halfCircularDistance circularDistance
    rw[he,abs_mul,abs_of_nonneg (by positivity),←natAbs_real]
    ring
  have H:=circularDistance_bounds (2*α)
  have H':halfCircularDistance α≤π/2:=by unfold halfCircularDistance;linarith[H.2]
  rw[hA] at H'
  have hh:= (div_le_iff₀ hL).1 (show π*(r.natAbs:ℝ)/l≤π/2 by linear_combination H')
  have hr:(2:ℝ)*r.natAbs≤l:=by
    by_contra! h
    nlinarith[mul_pos Real.pi_pos (sub_pos.mpr h)]
  exact ⟨r.natAbs,by exact_mod_cast hr,hA⟩

end
end R533.Actual
