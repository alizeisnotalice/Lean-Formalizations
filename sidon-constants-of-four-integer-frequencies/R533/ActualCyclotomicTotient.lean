module
public import R533.ActualCyclotomicResidue

@[expose] public section
namespace R533.Actual
open Real
noncomputable section

theorem missing_equal_gcd_le_one {l g:ℕ}(hl:4≤l)(hg:2≤g)(hgl:g<l)(p:ℤ)
    (he:missingAStar (g:ℝ) ((π/l)*(p:ℝ))=cos (π/l)):
    Nat.gcd g l≤1:=by
  by_contra! hE
  let e:=Nat.gcd g l
  change 1<e at hE
  have hdiv:2*e∣2*g:=Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_left g l)
  letI:NeZero (2*e):=⟨by omega⟩
  letI:NeZero (2*g):=⟨by omega⟩
  let φ:=ZMod.unitsMap hdiv
  have hinj:Function.Injective φ:=by
    apply (injective_iff_map_eq_one φ).2
    intro a ha
    let v:ℕ:=(a:ZMod (2*g)).val
    have hv:Nat.Coprime v (2*g):=ZMod.val_coe_unit_coprime a
    have hV:(v:ZMod (2*g))=a:=ZMod.natCast_zmod_val _
    have HV:((v:ℕ):ZMod (2*e))=1:=by
      have H:=congrArg (fun u:(ZMod (2*e))ˣ => (u:ZMod (2*e))) ha
      change ((φ a: (ZMod (2*e))ˣ):ZMod (2*e))=1 at H
      rw[ZMod.unitsMap_val hdiv,←hV,ZMod.cast_natCast hdiv] at H
      exact H
    have HM:Nat.ModEq (2*e) v 1:=(ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using HV)
    have H:=missing_equal_CRT_unit hl hg hgl p he v hv HM
    rw[hV] at H
    rcases H with H|H
    · exact Units.ext H
    · have hN:(-1:ZMod (2*e))=1:=by
        have h:=congrArg (ZMod.castHom hdiv (ZMod (2*e))) H
        rw[map_neg,map_one,ZMod.castHom_apply,←hV,ZMod.cast_natCast hdiv,HV] at h
        exact h.symm
      have h2:(2:ZMod (2*e))=0:=by linear_combination -hN
      have hd:2*e∣2:=by
        have h:= (ZMod.intCast_zmod_eq_zero_iff_dvd 2 (2*e)).1 (by exact_mod_cast h2)
        exact_mod_cast h
      have hle:=Nat.le_of_dvd (by decide : 0<2) hd
      omega
  have hsur:Function.Surjective φ:=ZMod.unitsMap_surjective hdiv
  letI:Fintype (ZMod (2*g))ˣ:=Fintype.ofFinite _
  letI:Fintype (ZMod (2*e))ˣ:=Fintype.ofFinite _
  have hcard:=Fintype.card_congr (Equiv.ofBijective φ ⟨hinj,hsur⟩)
  rw[ZMod.card_units_eq_totient,ZMod.card_units_eq_totient] at hcard
  have heq:2*e=2*g:=Even.eq_of_totient_eq_totient hdiv (by exact ⟨e,by omega⟩) hcard.symm
  have heg:e=g:=by omega
  have hgdl:g∣l:=heg ▸ Nat.gcd_dvd_right g l
  obtain ⟨d,hd⟩:=hgdl
  have hd2:2≤d:=by
    by_contra! h
    interval_cases d <;> simp_all
  have hgl2:2*g≤l:=by rw[hd];nlinarith
  have H:=missingAStar_eq_cyclotomic hl hg hgl p he 1 (Nat.coprime_one_left _)
  norm_num at H
  have hG:0<(g:ℝ):=by exact_mod_cast (show 0<g by omega)
  have hL:0<(l:ℝ):=by exact_mod_cast (show 0<l by omega)
  have hcmp:2*π/l≤π/g:=by
    apply (div_le_div_iff₀ hL hG).2
    have hle:(2:ℝ)*g≤l:=by exact_mod_cast hgl2
    nlinarith[ mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hle)]
  have hcmp':cos (π/g)≤cos (2*π/l):=Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (div_le_self Real.pi_pos.le (by exact_mod_cast (show 1≤g by omega))) hcmp
  linarith[cosine_gt_double_of_ge_four hl,H,hcmp']

theorem missing_equal_g_three {l g:ℕ}(hl:4≤l)(hEven:Even l)(hg:2≤g)(hgl:g<l)(p:ℤ)
    (he:missingAStar (g:ℝ) ((π/l)*(p:ℝ))=cos (π/l)):
    g=3:=by
  have hgcd:Nat.gcd g l=1:=by
    have H:=missing_equal_gcd_le_one hl hg hgl p he
    have h:=Nat.gcd_pos_of_pos_right g (show 0<l by omega)
    omega
  have hc:Nat.Coprime g l:=hgcd
  have hodd:Odd g:=Nat.coprime_two_right.mp (hc.coprime_dvd_right hEven.two_dvd)
  have hodd' : g%2=1:=by obtain ⟨k,hk⟩:=hodd;omega
  by_contra! hne
  have h5:5≤g:=by omega
  let v:=g-2
  have hvodd:Odd v:=by
    obtain ⟨k,hk⟩:=hodd
    refine ⟨k-1,?_⟩
    unfold v
    omega
  have hv:Nat.Coprime v (2*g):=by
    apply (Nat.coprime_two_right.mpr hvodd).mul_right
    change Nat.Coprime (g-2) g
    apply (Nat.coprime_self_sub_left (show 2≤g by omega)).2
    exact (Nat.coprime_two_left.mpr hodd)
  have hm:Nat.ModEq (2*Nat.gcd g l) v 1:=by
    rw[hgcd,mul_one]
    change v%2=1%2
    obtain ⟨k,hk⟩:=hvodd
    omega
  have H:=missing_equal_CRT_unit hl hg hgl p he v hv hm
  letI:NeZero (2*g):=⟨by omega⟩
  have hvlt:v<2*g:=by unfold v;omega
  have hvVal:((v:ℕ):ZMod (2*g)).val=v:=ZMod.val_natCast_of_lt hvlt
  have h1Val:(1:ZMod (2*g)).val=1:=by
    simpa only[Nat.cast_one] using (ZMod.val_natCast_of_lt (n:=2*g) (show 1<2*g by omega))
  rcases H with H|H
  · have hh:=congrArg ZMod.val H
    rw[hvVal,h1Val] at hh
    unfold v at hh
    omega
  · have hn:(-1:ZMod (2*g))=((2*g-1:ℕ):ZMod (2*g)):=by
      have hz:((2*g-1:ℕ):ZMod (2*g))+1=0:=by
        calc
          _=((2*g-1+1:ℕ):ZMod (2*g)):=by simp only[Nat.cast_add,Nat.cast_one]
          _=0:=by rw[Nat.sub_add_cancel (by omega),ZMod.natCast_self]
      linear_combination -hz
    rw[hn] at H
    have hh:=congrArg ZMod.val H
    rw[hvVal,ZMod.val_natCast_of_lt (show 2*g-1<2*g by omega)] at hh
    unfold v at hh
    omega

end
end R533.Actual
