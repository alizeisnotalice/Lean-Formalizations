module
public import R533.ActualCyclotomicExclusionCore
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Data.Nat.Totient

@[expose] public section
namespace R533.Actual
open Real
noncomputable section

theorem cosine_large_residue {l g u:ℕ}(hl:4≤l)(hg:2≤g)(hgl:g<l)
    (hu:Nat.Coprime u (2*g))
    (h:cos (π*(u:ℝ)/g)>cos (2*π/l)):
    (u:ZMod (2*g))=1∨(u:ZMod (2*g))= -1:=by
  let x:=π*(u:ℝ)/g
  let q:=toIocDiv Real.two_pi_pos (-π) x
  let r:ℤ:=(u:ℤ)-(2*g:ℕ)*q
  have hG:0<(g:ℝ):=by exact_mod_cast (show 0<g by omega)
  have hL:0<(l:ℝ):=by exact_mod_cast (show 0<l by omega)
  have he:wrappedAngle x=(π/g)*(r:ℝ):=by
    rw[wrappedAngle_eq]
    change x-(q:ℝ)*(2*π)=(π/g)*(r:ℝ)
    unfold x r
    push_cast
    field_simp <;> ring
  have habs:|wrappedAngle x|<2*π/l:=by
    by_contra! hh
    have hb:|wrappedAngle x|≤π:=abs_le.mpr (wrappedAngle_mem x)
    have hcmp:=Real.cos_le_cos_of_nonneg_of_le_pi (show 0≤2*π/l by positivity) hb hh
    rw[Real.cos_abs,cos_wrappedAngle] at hcmp
    exact (not_le_of_gt h) hcmp
  rw[he,abs_mul,abs_of_pos (div_pos Real.pi_pos hG),←natAbs_real] at habs
  have hr:(r.natAbs:ℝ)<2:=by
    have hgt:(g:ℝ)<l:=by exact_mod_cast hgl
    have H:2*π/(l:ℝ)<2*π/g:=div_lt_div_of_pos_left (by positivity) hG hgt
    have HH:π/g*(r.natAbs:ℝ)<π/g*2:=by
      calc
        _<2*π/g:=habs.trans H
        _=π/g*2:=by ring
    exact (mul_lt_mul_iff_of_pos_left (div_pos Real.pi_pos hG)).1 HH
  have hrn:r.natAbs<2:=by exact_mod_cast hr
  have hz:((r:ℤ):ZMod (2*g))=(u:ZMod (2*g)):=by
    unfold r
    rw[Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_self,zero_mul,sub_zero]
  have hunit:IsUnit (u:ZMod (2*g)):=(ZMod.isUnit_iff_coprime _ _).2 hu
  letI:NeZero (2*g):=⟨by omega⟩
  letI:Fact (1<2*g):=⟨by omega⟩
  have hr0:r≠0:=by
    intro hr0
    rw[hr0,Int.cast_zero] at hz
    exact hunit.ne_zero hz.symm
  have hcases:r=1∨r= -1:=by omega
  rcases hcases with h1|h1
  · left;rw[←hz,h1,Int.cast_one]
  · right;rw[←hz,h1,Int.cast_neg,Int.cast_one]

theorem missing_equal_allowed_unit {l g:ℕ}(hl:4≤l)(hg:2≤g)(hgl:g<l)(p:ℤ)
    (he:missingAStar (g:ℝ) ((π/l)*(p:ℝ))=cos (π/l))
    (u:ℕ)(hu:Nat.Coprime u (2*l*g))(hmod:Nat.ModEq (2*l) u 1):
    (u:ZMod (2*g))=1∨(u:ZMod (2*g))= -1:=by
  have H:=missingAStar_eq_cyclotomic hl hg hgl p he u hu
  rw[cos_period_nat_mod_one (by omega) hmod] at H
  exact cosine_large_residue hl hg hgl
    (hu.coprime_dvd_right (show 2*g∣2*l*g from ⟨l,by ring⟩))
    (lt_of_lt_of_le (cosine_gt_double_of_ge_four hl) H)

theorem missing_equal_CRT_unit {l g:ℕ}(hl:4≤l)(hg:2≤g)(hgl:g<l)(p:ℤ)
    (he:missingAStar (g:ℝ) ((π/l)*(p:ℝ))=cos (π/l))
    (v:ℕ)(hv:Nat.Coprime v (2*g))(hmod:Nat.ModEq (2*Nat.gcd g l) v 1):
    (v:ZMod (2*g))=1∨(v:ZMod (2*g))= -1:=by
  have hh:Nat.ModEq (Nat.gcd (2*g) (2*l)) v 1:=by
    rw[Nat.gcd_mul_left];exact hmod
  let u:=Nat.chineseRemainder' hh
  have h1:u.val≡v [MOD 2*g]:=u.property.1
  have h2:u.val≡1 [MOD 2*l]:=u.property.2
  have h1z: (u.val:ZMod (2*g))=(v:ZMod (2*g)):=(ZMod.natCast_eq_natCast_iff _ _ _).2 h1
  have h2z: (u.val:ZMod (2*l))=1:=by simpa only[Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).2 h2
  have hc1:Nat.Coprime u.val (2*g):=(ZMod.isUnit_iff_coprime _ _).1 (h1z ▸ (ZMod.isUnit_iff_coprime _ _).2 hv)
  have hc2:Nat.Coprime u.val (2*l):=(ZMod.isUnit_iff_coprime _ _).1 (h2z ▸ isUnit_one)
  have hc:Nat.Coprime u.val (2*l*g):=hc2.mul_right (hc1.coprime_dvd_right (dvd_mul_left g 2))
  simpa only[h1z] using missing_equal_allowed_unit hl hg hgl p he u.val hc h2

end
end R533.Actual
