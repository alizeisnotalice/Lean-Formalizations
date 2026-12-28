module
public import R533.ActualTwoRowBound
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

def affineBasis {m:ℕ}(n k b:Fin m→ℤ):Prop:=
  rankTwoAffineLattice n k b∧∀p q:ℤ,(∀i,p*k i+q*b i=0)→p=0∧q=0

/-- Signed complementary minors in the explicit oriented basis. -/
def fourMinorPattern (A B H:ℕ)(k b:Fin 4→ℤ):Prop:=
  k 0*b 1-k 1*b 0=(H:ℤ)-B∧
  k 0*b 2-k 2*b 0=(A:ℤ)-H∧
  k 0*b 3-k 3*b 0=(B:ℤ)-A∧
  k 1*b 2-k 2*b 1=(H:ℤ)∧
  k 1*b 3-k 3*b 1=-(B:ℤ)∧
  k 2*b 3-k 3*b 2=(A:ℤ)

theorem normalized_four_basis_minors_exists {A B H:ℕ}(hn:normalizedTuple A B H):
    ∃k b:Fin 4→ℤ,affineBasis (fourTuple A B H) k b∧fourMinorPattern A B H k b:=by
  let g:=Nat.gcd A B
  have hg:0<g:=Nat.gcd_pos_of_pos_left B hn.1
  obtain ⟨a,ha⟩:=Nat.gcd_dvd_left A B
  obtain ⟨b,hb⟩:=Nat.gcd_dvd_right A B
  change A=g*a at ha
  change B=g*b at hb
  have hA:0<a:=by
    by_contra! h;have he:a=0:=by omega
    have hp:=hn.1
    simp[he] at ha
    omega
  have hB:0<b:=by
    by_contra! h;have he:b=0:=by omega
    have hp:=hn.1
    have hlt:=hn.2.1
    simp[he] at hb
    omega
  let u:=Nat.gcdA A B
  let v:=Nat.gcdB A B
  have hbez:(A:ℤ)*u+(B:ℤ)*v=(g:ℤ):=(Nat.gcd_eq_gcd_ab A B).symm
  have haI:(A:ℤ)=(g:ℤ)*a:=by exact_mod_cast ha
  have hbI:(B:ℤ)=(g:ℤ)*b:=by exact_mod_cast hb
  have hgI:(g:ℤ)≠0:=by exact_mod_cast hg.ne'
  have hbez':(a:ℤ)*u+(b:ℤ)*v=1:=by
    rw[haI,hbI] at hbez
    apply mul_left_cancel₀ hgI
    linear_combination hbez
  have hcop:Nat.gcd g H=1:=by
    change Nat.gcd (Nat.gcd A B) H=1
    rw[Nat.gcd_assoc]
    exact hn.2.2.2.1
  let U:=Nat.gcdA g H
  let V:=Nat.gcdB g H
  have hbez₂:(g:ℤ)*U+(H:ℤ)*V=1:=by rw[←Nat.gcd_eq_gcd_ab,hcop];norm_num
  let K:Fin 4→ℤ:=![(b:ℤ)-a,-(b:ℤ),a,0]
  let C:Fin 4→ℤ:=![(H:ℤ)*(u+v)-g,-(H:ℤ)*u,-(H:ℤ)*v,g]
  refine ⟨K,C,⟨?_,?_⟩,?_⟩
  · intro z
    constructor
    · rintro ⟨hz₀,hz₁⟩
      have h0:z 0+z 1+z 2+z 3=0:=by simpa[Fin.sum_univ_four] using hz₀
      have h1:(A:ℤ)*z 1+(B:ℤ)*z 2+(H:ℤ)*z 3=0:=by simpa[Fin.sum_univ_four,fourTuple,mul_comm] using hz₁
      let r:ℤ:=U*z 3-V*((a:ℤ)*z 1+(b:ℤ)*z 2)
      have hr:z 3=(g:ℤ)*r:=by
        dsimp[r]
        rw[haI,hbI] at h1
        linear_combination -z 3*hbez₂ + V*h1
      let p:=u*(z 2+(H:ℤ)*v*r)-v*(z 1+(H:ℤ)*u*r)
      have hZ:(a:ℤ)*(z 1+(H:ℤ)*u*r)+(b:ℤ)*(z 2+(H:ℤ)*v*r)=0:=by
        apply mul_left_cancel₀ hgI
        rw[mul_zero]
        rw[haI,hbI] at h1
        linear_combination h1 - (H:ℤ)*hr +(g:ℤ)*(H:ℤ)*r*hbez'
      have hzA:z 1+(H:ℤ)*u*r=-(b:ℤ)*p:=by
        dsimp[p]
        linear_combination - (z 1+(H:ℤ)*u*r)*hbez'+u*hZ
      have hzB:z 2+(H:ℤ)*v*r=(a:ℤ)*p:=by
        dsimp[p]
        linear_combination -(z 2+(H:ℤ)*v*r)*hbez'+v*hZ
      refine ⟨p,r,fun i=>?_⟩
      fin_cases i <;> simp[K,C]
      · linear_combination h0-hzA-hzB-hr
      · linear_combination hzA
      · linear_combination hzB
      · linear_combination hr
    · rintro ⟨p,q,hz⟩
      refine ⟨?_,?_⟩
      · simp_rw[hz];simp[K,C,Fin.sum_univ_four];ring
      · simp_rw[hz];simp[K,C,fourTuple,Fin.sum_univ_four];rw[haI,hbI]
        linear_combination -(g:ℤ)*(H:ℤ)*q*hbez'
  · intro p q h
    have H₀:=h 3
    simp[K,C] at H₀
    have hq:q=0:=H₀.resolve_right hg.ne'
    have H₁:=h 2
    simp[K,C,hq] at H₁
    have ha0:(a:ℤ)≠0:=by exact_mod_cast hA.ne'
    exact ⟨H₁.resolve_right hA.ne',hq⟩
  · unfold fourMinorPattern
    simp [K,C]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · linear_combination (H:ℤ)*hbez'+hbI
    · linear_combination -(H:ℤ)*hbez'-haI
    · linear_combination haI-hbI
    · linear_combination (H:ℤ)*hbez'
    · linear_combination -hbI
    · linear_combination -haI

theorem normalized_four_basis_exists {A B H:ℕ}(hn:normalizedTuple A B H):
    ∃k b:Fin 4→ℤ,affineBasis (fourTuple A B H) k b:=by
  obtain ⟨k,b,h,_⟩:=normalized_four_basis_minors_exists hn
  exact ⟨k,b,h⟩

theorem affineBasis_not_proportional {m:ℕ}{n k b:Fin m→ℤ}(h:affineBasis n k b):
    ¬∃lam:ℝ,∀i,(b i:ℝ)=lam*(k i:ℝ):=by
  rintro ⟨lam,hlam⟩
  have hk:∃j,k j≠0:=by
    by_contra! hh
    have H:=h.2 1 0 (fun i=>by simp[hh])
    norm_num at H
  obtain ⟨j,hj⟩:=hk
  have he(i:Fin m):(-(b j))*k i+k j*b i=0:=by
    have Hr:((-(b j))*k i+k j*b i:ℤ)=0:=by
      -- The two real equations imply an exact integer relation.
      have H: (-(b j:ℝ))*(k i:ℝ)+(k j:ℝ)*(b i:ℝ)=0:=by
        rw[hlam j,hlam i]
        ring
      exact_mod_cast H
    exact Hr
  exact hj (h.2 (-(b j)) (k j) he).2

theorem affineBasis_first_nonzero {m:ℕ}{n k b:Fin m→ℤ}(h:affineBasis n k b):
    ∃i,k i≠0:=by
  by_contra! H
  have hh:=h.2 1 0 (fun i=>by simp[H])
  norm_num at hh

theorem affineBasis_det_one {m:ℕ}{n k b:Fin m→ℤ}(h:affineBasis n k b)
    (p q u v:ℤ)(hdet:p*v-q*u=1):
    affineBasis n (fun i=>p*k i+q*b i) (fun i=>u*k i+v*b i):=by
  refine ⟨?_,?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨x,y,hz⟩:=(h.1 z).1 hz
      refine ⟨v*x-u*y,-q*x+p*y,fun i=>?_⟩
      rw[hz]
      linear_combination -(x*k i+y*b i)*hdet
    · rintro ⟨x,y,hz⟩
      refine (h.1 z).2 ⟨x*p+y*u,x*q+y*v,fun i=>?_⟩
      rw[hz]
      ring
  · intro x y hz
    have he(i:Fin m):(x*p+y*u)*k i+(x*q+y*v)*b i=0:=by
      linear_combination hz i
    obtain ⟨hx,hy⟩:=h.2 _ _ he
    constructor
    · linear_combination v*hx-u*hy-x*hdet
    · linear_combination -q*hx+p*hy-y*hdet
end
end R533.Actual
