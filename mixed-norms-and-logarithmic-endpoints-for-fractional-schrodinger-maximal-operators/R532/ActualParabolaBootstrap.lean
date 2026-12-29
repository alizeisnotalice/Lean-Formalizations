module
public import R532.ActualParabolaFarBound
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set FourierTransform Finset
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem gridBlock_zero (n:ℕ):gridBlock n 0 0=Finset.range (2^n):=by
  ext i
  simp [gridBlock]

theorem GridBound.mono {C A A' q q':ℝ}(hA:0 ≤ A)(hq:0 ≤ q)(hq':0 ≤ q')
    (hAA:A ≤ A')(hqq:q ≤ q')(h:GridBound C A q):GridBound C A' q':=by
  intro a H hH n f hf
  apply (h a H hH n f hf).trans
  have hs:0 ≤ ∑i ∈ Finset.range (2^n),mass6 (f i):=Finset.sum_nonneg fun i hi=>mass6_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul hAA (pow_le_pow_left₀ hq hqq _) (by positivity)
    (hA.trans hAA)) hs

theorem integer_saving {q v:ℝ}(hq:1 ≤ q)(hv:1 ≤ v){D n:ℕ}(hD:0 < D)
    (hvD:v^D ≤ q):
    q^(n-n/D) ≤ q*(q/v)^n:=by
  have hq0:0 < q:=by linarith
  have hv0:0 < v:=by linarith
  let d:=n/D
  have hdn:d ≤ n:=Nat.div_le_self _ _
  have hn:n < D*(d+1):=by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
  have hh:v^n ≤ q^(d+1):=by
    calc
      _  ≤  v^(D*(d+1)):=pow_le_pow_right₀ hv hn.le
      _ = (v^D)^(d+1):=by rw [pow_mul]
      _  ≤  _:=pow_le_pow_left₀ (by positivity) hvD _
  apply (le_of_mul_le_mul_right _ (show 0 < v^n by positivity))
  calc
    _  ≤  q^(n-d)*q^(d+1):=mul_le_mul_of_nonneg_left hh (by positivity)
    _ = q*q^n:=by
      rw [←pow_add,show n-d+(d+1)=1+n by omega,pow_add,pow_one]
    _ = _:=by rw [div_pow]; field_simp

/-- A genuine finite quantitative improvement of the global decoupling
bound. The parameter m can be chosen once for every q above a fixed
positive-distance-from-one threshold. -/
theorem grid_bound_improve {C A q v:ℝ}(hC:0 ≤ C)(hA:0 ≤ A)
    (hq:1 ≤ q)(hv:1 < v)(hquot:1 < q/v)
    (h:GridBound C A q){m:ℕ}(hm:1 ≤ m)(hp:16 ≤ q^(m-1))
    (hvD:v^(3*2^m) ≤ q):
    ∃A':ℝ,1 ≤ A' ∧ GridBound C A' (q/v):=by
  let D:ℕ:=3*2^m
  let q':ℝ:=q/v
  have hD:0 < D:=by unfold D; positivity
  have hq':1 < q':=hquot
  have hq'0:0 ≤ q':=by linarith
  obtain ⟨h₀,hhle,hhgt⟩:=exists_nat_pow_near (x:=(6:ℝ)) (by norm_num) hq'
  let k:=h₀+1
  have hk:0 < k:=by unfold k; omega
  have hkpow:6 ≤ q'^k:=hhgt.le
  let τ:ℝ:=((2:ℝ)^k)⁻¹
  have hτ:0 < τ:=by unfold τ; positivity
  obtain ⟨B,hB⟩:=exists_nat_ge (10*(3*C+1)/(2*τ))
  have hB':10*(3*C+1) ≤ 2*τ*(B:ℝ):=by
    have hh:0 < 2*τ:=by positivity
    exact (div_le_iff₀ hh).mp hB |>.trans_eq (by ring)
  let P:ℝ:=(B+1:ℕ)
  let R:ℝ:=(2:ℝ)^k*P^m*A*q
  let A':ℝ:=1+(2:ℝ)^(D*k)+2*R
  have hP:0 ≤ P:=by unfold P; positivity
  have hR:0 ≤ R:=by unfold R; positivity
  have hA':0 ≤ A':=by unfold A'; positivity
  have hA'1:1 ≤ A':=by unfold A'; nlinarith [show 0 ≤ (2:ℝ)^(D*k) by positivity]
  have hA'small:(2:ℝ)^(D*k) ≤ A':=by unfold A'; linarith
  have hA'far:2*R ≤ A':=by unfold A'; linarith [show 0≤(2:ℝ)^(D*k) by positivity]
  refine ⟨A',hA'1,?_⟩
  have Hn:∀n:ℕ,∀(a H:ℝ),0 < H→∀f:ℕ→Packet,gridSupport C a H n f →
      mass6 (∑i ∈ Finset.range (2^n),f i)  ≤  A'*q'^n*∑i ∈ Finset.range (2^n),mass6 (f i):=by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a H hH f hf
      let E:=∑i ∈ Finset.range (2^n),mass6 (f i)
      have hE:0 ≤ E:=Finset.sum_nonneg fun i hi=>mass6_nonneg _
      by_cases hn:n < D*k
      · have htr:=mass6_trivial (Finset.range (2^n)) f
        simp only [Finset.card_range,Nat.cast_pow,Nat.cast_ofNat] at htr
        apply htr.trans
        change (2:ℝ)^n*E  ≤  A'*q'^n*E
        apply mul_le_mul_of_nonneg_right _ hE
        calc
          _  ≤  (2:ℝ)^(D*k):=pow_le_pow_right₀ (by norm_num) hn.le
          _  ≤  A':=hA'small
          _  ≤  _:=by
            have hh:1 ≤ q'^n:=one_le_pow₀ hq'.le
            nlinarith [mul_le_mul_of_nonneg_left hh hA']
      · have hn':D*k ≤ n:=by omega
        have hkD:k ≤ D*k:=Nat.le_mul_of_pos_left _ hD
        have hkn:k ≤ n:=hkD.trans hn'
        have hlt:n-k < n:=by omega
        let d:=n/D
        let b:=3*d
        have hd:k ≤ d:=(Nat.le_div_iff_mul_le hD).mpr (by convert hn' using 1 <;> ring)
        have hkb:k ≤ b:=by unfold b; omega
        have hbn:2^m*b ≤ n:=by
          have hh:=Nat.div_mul_le_self n D
          unfold b d D at *
          convert hh using 1 <;> ring
        let S:=Finset.range (2^k)
        let F:=fun i=>gridSum f n k i
        let Eblock:=fun i=>gridMass f n k i
        have hblock:∀i ∈ S, mass6 (F i)  ≤  A'*q'^(n-k)*Eblock i:=by
          intro i hi
          have hi':=Finset.mem_range.mp hi
          have hh:=ih (n-k) hlt (a+(i:ℝ)*gridWidth H k) (gridWidth H k)
            (gridWidth_pos hH k) (fun u=>f (i*2^(n-k)+u)) (gridSupport_restrict hkn hi' hf)
          unfold F Eblock gridSum gridMass
          rw [gridBlock_shift,gridBlock_shift]
          exact hh
        have hfar:∀i ∈ S,∀j ∈ S,¬nearIndex i j →
            packetNorm 3 (packetMul (F i) (F j))  ≤  P^m*A*q^(n-d)*((Eblock i+Eblock j)/2):=by
          intro i hi j hj hfar
          have hsep:=gridSeparated_coarse (a:=a) (k:=k) hH ((farIndex_iff i j).mp hfar)
          exact grid_far_product hC hA hq h hH hτ hB' hkb hbn hm hp rfl
            (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hf hsep
        have hcoarse:=mass6_coarse_bound S F Eblock
          (D:=A'*q'^(n-k)) (Q:=P^m*A*q^(n-d)) (by positivity) (by positivity)
          (fun i hi=>gridMass_nonneg _ _ _ _) hblock hfar
        have hep:(∑i ∈ S,F i)=∑i ∈ Finset.range (2^n),f i:=by
          unfold S F
          rw [←gridBlock_zero k,gridSum_partition f (Nat.zero_le k) hkn,gridSum,gridBlock_zero]
        have hem:(∑i ∈ S,Eblock i)=E:=by
          unfold S Eblock E
          rw [←gridBlock_zero k,gridMass_partition f (Nat.zero_le k) hkn,gridMass,gridBlock_zero]
        rw [hep,hem] at hcoarse
        apply hcoarse.trans
        simp only [S,Finset.card_range,Nat.cast_pow,Nat.cast_ofNat]
        change (3*(A'*q'^(n-k))+(2:ℝ)^k*(P^m*A*q^(n-d)))*E  ≤  A'*q'^n*E
        apply mul_le_mul_of_nonneg_right _ hE
        have hnear:3*(A'*q'^(n-k)) ≤ (A'/2)*q'^n:=by
          have he:q'^n=q'^k*q'^(n-k):=by rw [←pow_add,show k+(n-k)=n by omega]
          rw [he]
          have hm:=mul_le_mul_of_nonneg_right hkpow (show 0 ≤ A'*q'^(n-k) by positivity)
          nlinarith
        have hs:=integer_saving hq hv.le (n:=n) hD hvD
        change q^(n-d) ≤ q*q'^n at hs
        have hfar':(2:ℝ)^k*(P^m*A*q^(n-d)) ≤ (A'/2)*q'^n:=by
          have hh:=mul_le_mul_of_nonneg_left hs (show 0 ≤ (2:ℝ)^k*(P^m*A) by positivity)
          have he:(2:ℝ)^k*(P^m*A)*(q*q'^n)=R*q'^n:=by unfold R; ring
          rw [he] at hh
          have h₂:=mul_le_mul_of_nonneg_right (show R ≤ A'/2 by linarith) (show 0 ≤ q'^n by positivity)
          nlinarith
        linarith
  exact fun a H hH n f hf=>Hn n a H hH f hf

end
end R532.Decoupling
