module
public import R533.ActualSidonTransform
public import R533.GoldenMoments

@[expose] public section
namespace R533.Actual
open Real Finset
open scoped BigOperators
noncomputable section

theorem two_frequency_sidonBound_one (n:Fin 2→ℤ)(hn:Function.Injective n):
    sidonBound n 1:=by
  intro a M h
  obtain ⟨ξ,hξ,halign⟩:=R533.GoldenMoments.exists_alignment (a 0) (a 1)
  have hd:n 1-n 0≠0:=sub_ne_zero.mpr (hn.ne (by decide))
  obtain ⟨z,hz,hpow⟩:=unit_zpow_surjective (n 1-n 0) hd hξ
  have hz0:z≠0:=by intro H;simp[H] at hz
  have hval:evalLaurent n a z=z^(n 0)*(a 0+a 1*ξ):=by
    rw[←hpow,evalLaurent,Fin.sum_univ_two,mul_add]
    rw[←mul_assoc, mul_comm (z^(n 0)) (a 1),mul_assoc,←zpow_add₀ hz0]
    rw[show n 0+(n 1-n 0)=n 1 by ring]
    ring
  have H:=h z hz
  rw[hval,norm_mul,norm_zpow,hz,one_zpow,one_mul,halign] at H
  simpa[coefficientMass,Fin.sum_univ_two] using H

theorem positive_two_or_one_constants {m:ℕ}(hm:0<m)(hsmall:m≤2)
    (n:Fin m→ℤ)(hn:Function.Injective n):
    signOperatorConstant n realSign=1∧sidonConstant n=1:=by
  have hc:sidonBound n 1:=by
    have ha:m=1∨m=2:=by omega
    rcases ha with rfl|rfl
    · simpa using cardinal_sidonBound n hn
    · exact two_frequency_sidonBound_one n hn
  have hs:=sidonConstant_isLeast hm n hn
  have hu:=hs.2 hc
  have hd:=sidonBound_one_le hm n hs.1
  have hm' :=signConst_real_le_complex hm n hn
  have hr:=realSignConstant_isLeast hm n hn
  have hlow:=signBound_one_le hm n realSign (Or.inl rfl) _ hr.1
  exact ⟨le_antisymm (hm'.trans hu) hlow, le_antisymm hu hd⟩

theorem three_frequency_normalize (n:Fin 3→ℤ)(hn:Function.Injective n):
    ∃e:Fin 3≃Fin 3,∃r g A B:ℤ,0<g∧0<A∧A<B∧Int.gcd A B=1∧
      n∘e=(fun i=>g*tripleTuple A B i+r) :=by
  obtain ⟨e,he⟩:=sorted_frequency_permutation n hn
  let N:=n∘e
  let a:=N 1-N 0
  let b:=N 2-N 0
  have h01:N 0<N 1:=he (by decide)
  have h12:N 1<N 2:=he (by decide)
  have ha:0<a:=by dsimp[a];omega
  have hab:a<b:=by dsimp[a,b];omega
  have hg:0<Int.gcd a b:=by
    by_contra! h
    have hz:Int.gcd a b=0:=by omega
    have hd:=Int.gcd_dvd_left a b
    rw[hz,Int.natCast_zero,zero_dvd_iff] at hd
    omega
  obtain ⟨g,A,B,hg',hcop,hA,hB⟩:=Int.exists_gcd_one' hg
  have hgI:0<(g:ℤ):=by exact_mod_cast hg'
  have hA':0<A:=by
    by_contra! H
    have hh:=mul_nonpos_of_nonpos_of_nonneg H hgI.le
    omega
  have hB':A<B:=by
    by_contra! H
    have hh:=mul_le_mul_of_nonneg_right H hgI.le
    omega
  refine ⟨e,N 0,g,A,B,hgI,hA',hB',hcop,?_⟩
  funext i
  change N i=(g:ℤ)*tripleTuple A B i+N 0
  fin_cases i <;> simp[tripleTuple]
  · dsimp[a] at hA
    linarith[mul_comm (g:ℤ) A]
  · dsimp[b] at hB
    linarith[mul_comm (g:ℤ) B]

/-- No nonempty set of at most three integer characters can separate the
real- and complex-sign operator constants. Complex coefficient inputs. -/
theorem actual_minimal_cardinality_lower {m:ℕ}(hm:0<m)(hsmall:m≤3)
    (n:Fin m→ℤ)(hn:Function.Injective n):
    signOperatorConstant n realSign=signOperatorConstant n complexSign :=by
  rw[complexSign_constant_eq_sidon]
  by_cases h2:m≤2
  · obtain ⟨hr,hc⟩:=positive_two_or_one_constants hm h2 n hn
    rw[hr,hc]
  have hm3:m=3:=by omega
  subst m
  obtain ⟨e,r,g,A,B,hg,hA,hAB,hcop,he⟩:=three_frequency_normalize n hn
  rw[←complexSign_constant_eq_sidon,←signOperatorConstant_reindex n e realSign,
    ←signOperatorConstant_reindex n e complexSign,he,
    signOperatorConstant_shift (fun i=>g*tripleTuple A B i) r realSign,
    signOperatorConstant_shift (fun i=>g*tripleTuple A B i) r complexSign,
    signOperatorConstant_scale (tripleTuple A B) hg.ne' realSign,
    signOperatorConstant_scale (tripleTuple A B) hg.ne' complexSign,
    complexSign_constant_eq_sidon]
  have H:=triple_exact_real_complex hA hAB hcop
  exact H.1.trans H.2.symm
end
end R533.Actual
