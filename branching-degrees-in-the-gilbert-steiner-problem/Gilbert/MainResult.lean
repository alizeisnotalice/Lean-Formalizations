module

public import Gilbert.JointLowerReceiver
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Gilbert.Signs
public import Gilbert.CrowdedLevels
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! ## Gilbert.JointLowerThreshold -/

@[expose] public section
open Set Filter
open scoped BigOperators Topology
noncomputable section
namespace GS.JointLower
set_option maxHeartbeats 1800000

lemma lambda_log_lower {n p s q c:ℝ} (hn:1<n) (hp:p<1) (hs:0<s) (hsn:s ≤ n)
    (hq:0<q) (hc:0<c) (hU:n^(2*(1-p))-1 ≤ c*(1-p)*q) :
    2*s*Real.log (n/s)/(c*q) ≤ lambda n p s := by
  let a := 1-p
  have ha:0<a := sub_pos.mpr hp
  have hn0 : 0<n := by linarith
  have hU0 : 0<n^(2*a)-1 := sub_pos.mpr (Real.one_lt_rpow hn (by linarith))
  have hL : 0 ≤ Real.log (n/s) := Real.log_nonneg ((one_le_div hs).mpr hsn)
  have he := Real.add_one_le_exp (2*a*Real.log (n/s))
  rw [←show (n/s)^(2*a)=Real.exp (2*a*Real.log (n/s)) by rw [Real.rpow_def_of_pos (div_pos hn0 hs)]; congr 1;ring] at he
  change 2*s*Real.log (n/s)/(c*q) ≤ s*((n/s)^(2*a)-1)/(n^(2*a)-1)
  apply (div_le_div_iff₀ (mul_pos hc hq) hU0).mpr
  have H := mul_le_mul_of_nonneg_left hU (mul_nonneg (by positivity : 0 ≤ 2*s) hL)
  have H' := mul_le_mul_of_nonneg_left (show 2*a*Real.log (n/s) ≤ (n/s)^(2*a)-1 by linarith) (by positivity : 0 ≤ s*(c*q))
  dsimp[a] at *
  nlinarith only [H,H']

lemma lambda_power_lower {n p s:ℝ} (hn:1<n) (hp:p<1) (hs:1 ≤ s) (hsn:s ≤ n) :
    s^(2*p-1)*(Real.log (n/s)/Real.log n) ≤ lambda n p s := by
  let a := 2*(1-p)
  let L := Real.log (n/s)
  let T := Real.log n
  have ha:0<a := by dsimp[a];linarith
  have hn0:0<n := by linarith
  have hs0:0<s := by linarith
  have hT:0<T := Real.log_pos hn
  have hL:0 ≤ L := Real.log_nonneg ((one_le_div hs0).mpr hsn)
  have hLT:L ≤ T := by
    dsimp[L,T]; rw [Real.log_div hn0.ne' hs0.ne'];linarith [Real.log_nonneg hs]
  have H := convexOn_exp.2 (Set.mem_univ (-a*T)) (Set.mem_univ (0:ℝ))
    (div_nonneg hL hT.le) (sub_nonneg.mpr ((div_le_one hT).mpr hLT))
    (show L/T+(1-L/T)=1 by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at H
  rw [show L/T*(-a*T)= -a*L by field_simp [hT.ne'] <;> ring] at H
  have he : L/T*(1-Real.exp (-a*T)) ≤ 1-Real.exp (-a*L) := by linarith
  have hTexp : Real.exp (-a*T)=(n^a)⁻¹ := by
    rw [←Real.rpow_neg hn0.le,Real.rpow_def_of_pos hn0];dsimp[T]; congr 1;ring
  have hLexp : Real.exp (-a*L)=((n/s)^a)⁻¹ := by
    rw [←Real.rpow_neg (div_nonneg hn0.le hs0.le),Real.rpow_def_of_pos (div_pos hn0 hs0)];dsimp[L];congr 1;ring
  rw [hTexp,hLexp,Real.div_rpow hn0.le hs0.le,inv_div] at he
  have hnA : 1<n^a := Real.one_lt_rpow hn ha
  have hS : 0<s^a := Real.rpow_pos_of_pos hs0 _
  have hN : 0<n^a := Real.rpow_pos_of_pos hn0 _
  have hsEq : s^(2*p-1)=s/s^a := by
    rw [show 2*p-1=1-a by dsimp[a];ring,Real.rpow_sub hs0,Real.rpow_one]
  change s^(2*p-1)*(L/T) ≤ s*((n/s)^a-1)/(n^a-1)
  rw [hsEq,Real.div_rpow hn0.le hs0.le]
  apply (le_div_iff₀ (sub_pos.mpr hnA)).mpr
  have H' := mul_le_mul_of_nonneg_right he (mul_nonneg (div_nonneg hs0.le hS.le) hN.le)
  convert H' using 1 <;> field_simp [hT.ne',hS.ne',hN.ne'] <;> ring

lemma lambda_one {n p:ℝ} (hn:1<n) (hp:p<1) : lambda n p 1=1 := by
  unfold lambda
  rw [div_one,one_mul,div_self (sub_ne_zero.mpr (Real.one_lt_rpow hn (by linarith : 0<2*(1-p))).ne')]

/-- The target even sample count is large faster than every fixed polynomial
in q. This lower bound follows immediately by concavity of log in a, rather
than requiring a particular relative speed of a→0 and q→∞. -/
def idealSize (q c a:ℝ) := (1+c*a*q)^(1/(2*a))

end GS.JointLower

end
end

/-! ## Gilbert.JointLowerSize -/

@[expose] public section
open Set Filter
open scoped BigOperators Topology
noncomputable section
namespace GS.JointLower
set_option maxHeartbeats 1800000

lemma ideal_positive {q c a:ℝ} (hq:0 ≤ q) (hc:0<c) (ha:0<a) : 0 < idealSize q c a :=
  Real.rpow_pos_of_pos (by positivity) _
lemma ideal_upper_log {q c a:ℝ} (hq:0 ≤ q) (hc:0<c) (hc':c ≤ 1) (ha:0<a) :
    Real.log (idealSize q c a) ≤ q/2 := by
  have h : 0 ≤ c*a*q := by positivity
  rw [idealSize,Real.log_rpow (show 0<1+c*a*q by positivity)]
  have H := Real.log_le_sub_one_of_pos (show 0<1+c*a*q by positivity)
  have h2 : c*a*q ≤ a*q := by nlinarith [mul_nonneg (sub_nonneg.mpr hc') (mul_nonneg ha.le hq)]
  rw [one_div,inv_mul_eq_div]
  apply (div_le_iff₀ (show 0<2*a by positivity)).mpr
  linarith

lemma ideal_power {q c a:ℝ} (hq:0 ≤ q) (hc:0<c) (ha:0<a) :
    (idealSize q c a)^(2*a)=1+c*a*q := by
  unfold idealSize
  rw [←Real.rpow_mul (show 0 ≤ 1+c*a*q by positivity),div_mul_cancel₀ _ (by positivity : 2*a≠0),Real.rpow_one]

lemma ideal_fixed_lower {q c a A:ℝ} (hq:0 ≤ q) (hc:0<c) (ha:0<a) (hA:a ≤ A) :
    idealSize q c A ≤ idealSize q c a := by
  have hAp : 0<A := ha.trans_le hA
  have hα : 0 ≤ a/A := div_nonneg ha.le hAp.le
  have hα1 : 0 ≤ 1-a/A := sub_nonneg.mpr ((div_le_one hAp).mpr hA)
  have H := strictConcaveOn_log_Ioi.concaveOn.2 (show 1+c*A*q∈Ioi (0:ℝ) from (show 0<1+c*A*q by positivity))
    (show (1:ℝ)∈Ioi 0 by norm_num) hα hα1 (show a/A+(1-a/A)=1 by ring)
  simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero,mul_one] at H
  rw [show a/A*(1+c*A*q)+(1-a/A)=1+c*a*q by field_simp [hAp.ne'] <;> ring] at H
  apply (Real.log_le_log_iff (ideal_positive hq hc hAp) (ideal_positive hq hc ha)).mp
  rw [idealSize,idealSize,Real.log_rpow (by positivity : 0<1+c*A*q),Real.log_rpow (by positivity : 0<1+c*a*q)]
  have h := (mul_le_mul_of_nonneg_right H (inv_nonneg.mpr (show 0 ≤ 2*a by positivity)))
  convert h using 1 <;> field_simp [ha.ne',hAp.ne'] <;> ring

def targetK (q c a:ℝ) : ℕ := ⌊idealSize q c a/2⌋₊
def targetN (q c a:ℝ) : ℕ := 2*targetK q c a

lemma target_bounds {q c a:ℝ} (hq:0 ≤ q) (hc:0<c) (ha:0<a) :
    (targetN q c a:ℝ) ≤ idealSize q c a ∧ idealSize q c a < (targetN q c a:ℝ)+2 := by
  have h := Nat.floor_le (div_nonneg (ideal_positive hq hc ha).le (by norm_num : (0:ℝ) ≤ 2))
  have h' := Nat.lt_floor_add_one (idealSize q c a/2)
  unfold targetN targetK
  push_cast
  constructor <;> linarith

lemma target_power_bounds {q c a:ℝ} (hq:0 ≤ q) (hc:0<c) (ha:0<a) (ha':2*a ≤ 1)
    (hn:1 ≤ targetN q c a) :
    c*a*q-4*a ≤ (targetN q c a:ℝ)^(2*a)-1 ∧
    (targetN q c a:ℝ)^(2*a)-1 ≤ c*a*q := by
  let n := (targetN q c a:ℝ)
  let N := idealSize q c a
  have hn1:1 ≤ n := by dsimp[n];exact_mod_cast hn
  have hn0:0<n := by linarith
  have hN:0<N := ideal_positive hq hc ha
  have hnt : n ≤ N ∧ N<n+2 := target_bounds hq hc ha
  have hNp : N^(2*a)=1+c*a*q := ideal_power hq hc ha
  have H := Real.rpow_le_rpow hn0.le hnt.1 (by positivity : 0 ≤ 2*a)
  rw [hNp] at H
  have hratio := rpow_one_add_le_one_add_mul_self (s:=N/n-1) (by linarith [div_nonneg hN.le hn0.le] : -1 ≤ N/n-1)
    (show 0 ≤ 2*a by positivity) ha'
  rw [show 1+(N/n-1)=N/n by ring,Real.div_rpow hN.le hn0.le,hNp] at hratio
  have H' := mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hn0.le (2*a))
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn0 _).ne'] at H'
  have hp : n^(2*a) ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 ha'
  have hd : 0 ≤ N/n-1 := sub_nonneg.mpr ((one_le_div hn0).mpr hnt.1)
  have hD : 2*a*(N/n-1)*n^(2*a) ≤ 4*a := by
    have hh:=mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity : 0 ≤ 2*a) hd)
    have h' : 2*a*(N/n-1)*n=2*a*(N-n) := by field_simp [hn0.ne'] <;> ring
    rw [h'] at hh
    exact hh.trans (by nlinarith [mul_nonneg ha.le (show 0 ≤ n+2-N by linarith [hnt.2])])
  change c*a*q-4*a ≤ n^(2*a)-1 ∧ n^(2*a)-1 ≤ c*a*q
  constructor <;> nlinarith only [H,H',hD]

lemma target_log_upper {q c a:ℝ} (hq:0 ≤ q) (hc:0<c) (hc':c ≤ 1) (ha:0<a)
    (hn:0<targetN q c a) : Real.log (targetN q c a:ℝ) ≤ q/2 :=
  (Real.log_le_log (Nat.cast_pos.mpr hn) (target_bounds hq hc ha).1).trans (ideal_upper_log hq hc hc' ha)

/-- Eventual superpolynomial size for every joint sequence q→∞, a→0+.
For any power R a sufficiently small fixed A gives a lower ideal size
comparable to q^(2R), so this needs no relative rate assumption. -/
theorem target_superpoly (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,0<a j) (ha0:Tendsto a atTop (𝓝 0)) {c:ℝ} (hc:0<c)
    (R:ℕ) (C:ℝ) (hC:0<C) :
    ∀ᶠ j in atTop,C*(q j:ℝ)^R ≤ (targetN (q j) c (a j):ℝ) := by
  let A : ℝ := 1/(2*((R+1:ℕ):ℝ))
  have hAp:0<A := by dsimp[A];positivity
  have haA:∀ᶠ j in atTop,a j<A := ha0.eventually_lt_const hAp
  have hqr:Tendsto (fun j=>(q j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  let K := (c*A)^(R+1)
  have Kp:0<K := by dsimp[K];positivity
  have hlarge:∀ᶠ j in atTop, max 1 ((C+2)/K) ≤ (q j:ℝ) := hqr.eventually (eventually_ge_atTop _)
  filter_upwards [haA,hlarge] with j haj hj
  have hq1 : (1:ℝ) ≤ q j := (le_max_left _ _).trans hj
  have hq0 : (0:ℝ) ≤ q j := Nat.cast_nonneg _
  have hqL : (C+2)/K ≤ (q j:ℝ) := (le_max_right _ _).trans hj
  have hmul := (div_le_iff₀ Kp).mp hqL
  have hI := ideal_fixed_lower hq0 hc (ha j) haj.le
  have he : idealSize (q j) c A=(1+c*A*(q j:ℝ))^(R+1) := by
    rw [idealSize,show 1/(2*A)=((R+1:ℕ):ℝ) by dsimp[A];field_simp,Real.rpow_natCast]
  rw [he] at hI
  have hpow := pow_le_pow_left₀ (show 0≤c*A*(q j:ℝ) by positivity) (show c*A*(q j:ℝ)≤1+c*A*(q j:ℝ) by linarith) (R+1)
  rw [mul_pow] at hpow
  change K*(q j:ℝ)^(R+1) ≤ _ at hpow
  have hB := (target_bounds hq0 hc (ha j)).2
  have hqpow : 1≤(q j:ℝ)^R := one_le_pow₀ hq1
  have H := mul_le_mul_of_nonneg_right hmul (pow_nonneg hq0 R)
  rw [pow_succ] at hpow
  have h := hpow.trans hI
  nlinarith only [H,h,hB,hqpow,hC]

end GS.JointLower

end
end

/-! ## Gilbert.JointTargetInterface -/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace GS.JointRate
/-- Explicit remaining construction interface, with no asymptotic estimates or
rounding losses for the integration author to assume. -/
def targetRealized:Prop:=∀ (q:ℕ→ℕ)(a:ℕ→ℝ),Tendsto q atTop atTop →
    (∀ j,a j∈Ioo (0:ℝ) (1/2)) → Tendsto a atTop (𝓝 0) →
    ∀ c:ℝ,0<c → c<1 → ∀ᶠ i in atTop,
      GS.JointLower.targetN (q i) c (a i)∈equalMassCounts (q i+1) (1-a i)
theorem target_to_witnesses (optimal:targetRealized):jointLowerWitnesses:=by
  intro d p hd hp hp1 ε εp
  let q:=fun j=>d j-1
  let a:=fun j=>1-p j
  let e:=min (ε/2) (1/2:ℝ);let c:=1-e
  have e0:0<e:=lt_min (half_pos εp) (by norm_num)
  have e1:e≤1/2:=min_le_right _ _
  have he:e≤ε/2:=min_le_left _ _
  have c0:0<c:=by dsimp only [c];linarith
  have c1:c<1:=by dsimp only [c];linarith
  have cg:1-ε<c:=by dsimp only [c];linarith
  have aa(j:ℕ):a j∈Ioo (0:ℝ) (1/2):=by
    refine ⟨sub_pos.mpr (hp j).2,?_⟩
    change 1-p j<1/2;linarith only [(hp j).1]
  have at0:Tendsto a atTop (𝓝 0):=by simpa [a] using (tendsto_const_nhds (x:=(1:ℝ))).sub hp1
  have qt:Tendsto q atTop atTop:=tendsto_atTop.2 fun m=>(hd.eventually (eventually_ge_atTop (m+1))).mono fun j h=>by dsimp only [q];omega
  have bound:=optimal q a qt aa at0 c c0 c1
  have large:=JointLower.target_superpoly q a qt (fun j=>(aa j).1) at0 c0 0 1 (by norm_num)
  have it:Tendsto (fun j=>(d j:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hd)
  have et:Tendsto (fun j=>c-(c+4)*(d j:ℝ)⁻¹) atTop (𝓝 c):=by simpa using (tendsto_const_nhds (x:=c)).sub (it.const_mul (c+4))
  filter_upwards [bound,large,(tendsto_order.mp et).1 (1-ε) cg,hd.eventually (eventually_ge_atTop 2)] with j mem sz discount dj
  have qd:q j+1=d j:=by dsimp only [q];omega
  have pa:1-a j=p j:=by dsimp only [a];ring
  rw [qd,pa] at mem
  let n:=JointLower.targetN (q j) c (a j)
  have szn:1≤n:=by exact_mod_cast (by simpa using sz : (1:ℝ)≤(n:ℝ))
  have ap:0<a j:=(aa j).1
  have aj2:a j<1/2:=(aa j).2
  have ar:2*a j≤1:=by rw [mul_comm];exact ((lt_div_iff₀ (by norm_num:(0:ℝ)<2)).mp aj2).le
  have lo: c*(a j)*(q j:ℝ)-4*(a j)≤(n:ℝ)^(2*(a j))-1:=(JointLower.target_power_bounds (Nat.cast_nonneg _) c0 ap ar szn).1
  have dp:(0:ℝ)<d j:=by exact_mod_cast (show 0<d j by omega)
  have subdim: (q j:ℝ)=(d j:ℝ)-1:=by exact_mod_cast (show ((q j:ℕ):ℝ)=(d j:ℝ)-1 by exact (eq_sub_iff_add_eq.mpr (by exact_mod_cast qd)))
  refine ⟨n,mem,?_⟩
  change 1-ε≤((n:ℝ)^(2*(a j))-1)/((a j)*(d j:ℝ))
  apply discount.le.trans
  apply (le_div_iff₀ (mul_pos ap dp)).mpr
  apply le_trans _ lo
  rw [subdim];apply le_of_eq;field_simp [dp.ne'] <;> ring
theorem of_target_realized (optimal:targetRealized):GS.jointTarget :=
  assemble (target_to_witnesses optimal)
end GS.JointRate

end
end

/-! ## Gilbert.JointSequenceScope -/

@[expose] public section
open Filter Set
open scoped Topology
noncomputable section
namespace GS
/-- The manuscript's joint statement with the one-sided limit expressed
directly: finitely many exponents can even be outside the stated interval. -/
def fullJointStatement:Prop :=
  ∃ N:ℕ→ℝ→ℕ,(∀ d≥2,∀ p∈Ioo (1/2:ℝ) 1,IsGreatest (equalMassCounts d p) (N d p)) ∧
    (∀ (d:ℕ→ℕ)(p:ℕ→ℝ),Tendsto d atTop atTop → Tendsto p atTop (𝓝[<] 1) →
      Tendsto (fun j=>((N (d j) (p j):ℝ)^(2*(1-p j))-1)/((1-p j)*(d j:ℝ))) atTop (𝓝 1) ∧
      ∀ c:ℝ,0≤c → Tendsto (fun j=>(1-p j)*(d j:ℝ)) atTop (𝓝 c) →
        Tendsto (fun j=>Real.log (N (d j) (p j))/(d j:ℝ)) atTop
          (𝓝 (if c=0 then 1/2 else Real.log (1+c)/(2*c)))) ∧
    (∃ D:ℕ→ℕ,(∀ d≥2,IsGreatest ((N d) '' Ioo (1/2:ℝ) 1) (D d)) ∧
      Tendsto (fun d=>Real.log (D d)/(d:ℝ)) atTop (𝓝 (1/2:ℝ)))
theorem all_joint_sequences (result:jointTarget):fullJointStatement:=by
  obtain ⟨N,Nmax,ineq,tail⟩:=result
  refine ⟨N,Nmax,?_,tail⟩
  intro d p hd hp
  have pt:Tendsto p atTop (𝓝 1):=hp.mono_right nhdsWithin_le_nhds
  have pleft:∀ᶠ i in atTop,p i<1:=hp.eventually self_mem_nhdsWithin
  have pright:=pt.eventually (eventually_gt_nhds (by norm_num: (1/2:ℝ)<1))
  let P:=fun i=>if p i∈Ioo (1/2:ℝ) 1 then p i else (3/4:ℝ)
  have Pgood i:P i∈Ioo (1/2:ℝ) 1:=by dsimp only [P];split_ifs with h;exact h; constructor <;> norm_num
  have eq:∀ᶠ j in atTop,P j=p j:=(pleft.and pright).mono (fun i H=>if_pos ⟨H.2,H.1⟩)
  obtain ⟨m,t⟩:=ineq d P hd Pgood (pt.congr' (eq.mono fun _ e=>e.symm))
  refine ⟨m.congr' (eq.mono fun i E=>by dsimp only;rw [E]),?_⟩
  intro c c0 cd
  have dc:Tendsto (fun j=>(1-P j)*(d j:ℝ)) atTop (𝓝 c):=
    cd.congr' (eq.mono fun i E=>by dsimp only;rw [E])
  exact (t c c0 dc).congr' (eq.mono fun i E=>by dsimp only;rw [E])
end GS

end
end

/-! ## Gilbert.BranchConsequence -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace GS
/-- A count contributed by an optimal equal-mass star is one less than
an attained branch degree. No upper bound on unrestricted masses is asserted. -/
theorem succ_mem_branchDegrees {d n:ℕ}{p:ℝ}
    (hn:n∈equalMassCounts d p):n+1∈branchDegrees d p:=by
  obtain ⟨G,z,v,op,star,_,val⟩:=hn
  exact ⟨G,v,op,star.2.1,val⟩

/-- The paragraph following Theorem 1.2: an unrestricted bound depending
only on d cannot grow slower than exp((1/2−o(1))d). This exhibits actual
finite optimal networks and does not presume that a dimension-only upper
bound on unequal masses exists. -/
theorem exponential_branch_witnesses_of_joint (J:fullJointStatement) :
    ∀ ε:ℝ,0<ε → ∀ᶠ d:ℕ in atTop,∃ p∈Ioo (1/2:ℝ) 1,∃ n∈branchDegrees d p,
      Real.exp ((1/2-ε)*(d:ℝ)) ≤ (n:ℝ) := by
  obtain ⟨N,Nmax,_,D,Dmax,limit⟩:=J
  intro ε ep
  filter_upwards [limit.eventually (eventually_gt_nhds (by linarith : (1/2:ℝ)-ε<1/2)),
    eventually_ge_atTop (2:ℕ)] with d bound dh
  obtain ⟨p,hp,pval⟩:=(Dmax d dh).1
  have hpos:(0:ℝ)<d:=by exact_mod_cast (by omega:0<d)
  have cnt:D d∈equalMassCounts d p:=by rw [←pval];exact (Nmax d dh p hp).1
  have two:=GS.pair_realized d dh (show 0<p by linarith only [hp.1]) hp.2
  have atLeast:2≤D d:=by rw [←pval];exact (Nmax d dh p hp).2 two
  have dpos:(0:ℝ)<D d:=by exact_mod_cast (by omega:0<D d)
  refine ⟨p,hp,D d+1,succ_mem_branchDegrees cnt,?_⟩
  have E: (1/2-ε)*(d:ℝ)<Real.log (D d):=(lt_div_iff₀ hpos).mp bound
  calc
    _ ≤ Real.exp (Real.log (D d)) := (Real.exp_le_exp.mpr E.le)
    _ = (D d:ℝ) := Real.exp_log dpos
    _ ≤ ((D d+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ _
end GS

end
end

/-! ## Gilbert.JointLowerFiniteProb -/

@[expose] public section
open scoped BigOperators
noncomputable section
namespace GS.JointLower
set_option maxHeartbeats 1600000

/-- Elementary moment-to-count tail bound for independent finite samples. -/
theorem finite_tail {J:Type*} [Fintype J] [DecidableEq J]
    (m:ℕ) (X:J→ℝ) (s Y M:ℝ) (hs:0 ≤ s)
    (hM:∑ j,Real.exp (s*X j) ≤ (Fintype.card J:ℝ)*M) :
    ((Finset.univ.filter (fun ω:Fin m→J=>Y ≤ ∑ i,X (ω i))).card:ℝ) ≤
      (Fintype.card J:ℝ)^m*M^m*Real.exp (-s*Y) := by
  classical
  let B := Finset.univ.filter (fun ω:Fin m→J=>Y ≤ ∑ i,X (ω i))
  have H : (B.card:ℝ)*Real.exp (s*Y) ≤ ∑ ω:Fin m→J,Real.exp (s*∑ i,X (ω i)) := by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    apply (Finset.sum_le_sum (fun ω hω=>Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 hs))).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun _ _ _=>(Real.exp_pos _).le)
  have he (ω:Fin m→J) : Real.exp (s*∑ i,X (ω i))=∏ i,Real.exp (s*X (ω i)) := by rw [Finset.mul_sum,Real.exp_sum]
  simp_rw [he] at H
  rw [←Fintype.prod_sum (fun (_:Fin m) (j:J)=>Real.exp (s*X j)),Finset.prod_const,Finset.card_univ,Fintype.card_fin] at H
  have H' := H.trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>(Real.exp_pos _).le)) hM m)
  change (B.card:ℝ) ≤ _
  apply (mul_le_mul_iff_of_pos_right (Real.exp_pos (s*Y))).mp
  rw [mul_assoc,←Real.exp_add,show -s*Y+s*Y=0 by ring,Real.exp_zero,mul_one,←mul_pow]
  exact H'

/-- Centered bounded variables have a subgaussian MGF on an arbitrary finite
uniform population: proof by the chord between ±R rather than any
assumption about the law. -/
theorem bounded_mgf {J:Type*} [Fintype J] (X:J→ℝ) (R:ℝ)
    (hR:0<R) (hX:∀ i,|X i| ≤ R) (hμ:∑ i,X i=0) (s:ℝ) :
    ∑ i, Real.exp (s*X i) ≤ (Fintype.card J:ℝ)*Real.exp (s^2*R^2/2) := by
  let a (i:J) := (1+X i/R)/2
  let b (i:J) := (1-X i/R)/2
  have ha (i:J) : 0 ≤ a i := by
    dsimp[a];have H := (le_div_iff₀ hR).mpr (show (-1:ℝ)*R ≤ X i by linarith [(abs_le.mp (hX i)).1]);linarith
  have hb (i:J) : 0 ≤ b i := by
    dsimp[b];have H := (div_le_iff₀ hR).mpr (show X i ≤ (1:ℝ)*R by linarith [(abs_le.mp (hX i)).2]);linarith
  have hab (i:J) : a i+b i=1 := by dsimp[a,b];ring
  have hp (i:J) : Real.exp (s*X i) ≤ a i*Real.exp (s*R)+b i*Real.exp (-s*R) := by
    have H := convexOn_exp.2 (Set.mem_univ (s*R)) (Set.mem_univ (-s*R)) (ha i) (hb i) (hab i)
    simp only [smul_eq_mul] at H
    rw [show a i*(s*R)+b i*(-s*R)=s*X i by dsimp[a,b];field_simp [hR.ne'] <;> ring] at H
    exact H
  have hA : ∑ i,a i=(Fintype.card J:ℝ)/2 := by
    dsimp[a];rw [←Finset.sum_div,Finset.sum_add_distrib,←Finset.sum_div,hμ];simp
  have hB : ∑ i,b i=(Fintype.card J:ℝ)/2 := by
    dsimp[b];rw [←Finset.sum_div,Finset.sum_sub_distrib,←Finset.sum_div,hμ];simp
  apply (Finset.sum_le_sum fun i _=>hp i).trans
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,hA,hB,show -s*R= -(s*R) by ring]
  have H := mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq (s*R)) (Nat.cast_nonneg (Fintype.card J))
  rw [Real.cosh_eq,mul_pow] at H
  convert H using 1 <;> ring

/-- Explicit finite Hoeffding receiver, enough for uniform empirical positive
parts via a polynomial number of scalar coordinates. -/
theorem bounded_average_tail {J:Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (m:ℕ) (X:J→ℝ) (R ξ:ℝ) (hR:0<R) (hξ:0<ξ)
    (hX:∀ i,X i∈Set.Icc (0:ℝ) R) :
    ((Finset.univ.filter (fun ω:Fin m→J=>
      (m:ℝ)*((∑ j,X j)/(Fintype.card J:ℝ)+ξ) ≤ ∑ i,X (ω i))).card:ℝ) ≤
      (Fintype.card J:ℝ)^m*Real.exp (-(m:ℝ)*ξ^2/(2*R^2)) := by
  classical
  let μ := (∑ j,X j)/(Fintype.card J:ℝ)
  let s := ξ/R^2
  have hn : 0<(Fintype.card J:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hμ : μ∈Set.Icc (0:ℝ) R := by
    constructor
    · exact div_nonneg (Finset.sum_nonneg (fun i _=>(hX i).1)) hn.le
    · apply (div_le_iff₀ hn).mpr
      exact (Finset.sum_le_sum (g:=fun _=>R) fun i _=>(hX i).2).trans_eq (by simp [mul_comm])
  let C (j:J) := X j-μ
  have hc : ∑ j,C j=0 := by
    dsimp[C,μ];rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    field_simp [hn.ne'] <;> ring
  have hC (j:J) : |C j| ≤ R := by dsimp[C]; exact abs_le.mpr ⟨by linarith [(hX j).1,hμ.2],by linarith [(hX j).2,hμ.1]⟩
  have H := finite_tail m C s ((m:ℝ)*ξ) (Real.exp (s^2*R^2/2))
    (div_nonneg hξ.le (sq_nonneg R)) (bounded_mgf C R hR hC hc s)
  have he (ω:Fin m→J) : (m:ℝ)*(μ+ξ) ≤ ∑ i,X (ω i) ↔ (m:ℝ)*ξ ≤ ∑ i,C (ω i) := by
    dsimp[C];rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin];constructor <;> intro hh <;> linarith
  have hB : (Finset.univ.filter (fun ω:Fin m→J=>(m:ℝ)*(μ+ξ) ≤ ∑ i,X (ω i))) =
    (Finset.univ.filter (fun ω:Fin m→J=>(m:ℝ)*ξ ≤ ∑ i,C (ω i))) := by ext ω;simp [he]
  change ((Finset.univ.filter (fun ω:Fin m→J=>(m:ℝ)*(μ+ξ) ≤ ∑ i,X (ω i))).card:ℝ) ≤ _
  rw [hB]
  apply H.trans_eq
  rw [←Real.exp_nat_mul, mul_assoc,←Real.exp_add]
  congr 2
  dsimp[s];field_simp [hR.ne'] <;> ring

end GS.JointLower

end
end

/-! ## Gilbert.JointLowerPair -/

@[expose] public section
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace GS.JointLower
open Signs
set_option maxHeartbeats 1600000

def flip {k:ℕ} (i:Fin k) : (Fin k→Bool) ≃ (Fin k→Bool) where
  toFun σ j := if j=i then !σ j else σ j
  invFun σ j := if j=i then !σ j else σ j
  left_inv σ := by ext j;by_cases h:j=i <;> simp[h]
  right_inv σ := by ext j;by_cases h:j=i <;> simp[h]

def pairSign {k:ℕ} (i j:Fin k) (σ:Fin k→Bool) := bit (σ i)*bit (σ j)
lemma pairSign_flip {k:ℕ} {i j:Fin k} (hij:i≠j) (σ:Fin k→Bool) :
    pairSign i j (flip i σ)= -pairSign i j σ := by
  unfold pairSign;change bit (if i=i then !σ i else σ i)*bit (if j=i then !σ j else σ j)=_
  simp only [if_pos rfl,if_neg hij.symm]
  cases σ i <;> cases σ j <;> norm_num [bit]

lemma pairSign_vals {k:ℕ} (i j:Fin k) (σ:Fin k→Bool) : pairSign i j σ=1 ∨ pairSign i j σ= -1 := by
  unfold pairSign;cases σ i <;> cases σ j <;> norm_num [bit]

lemma pair_mgf {k:ℕ} {i j:Fin k} (hij:i≠j) (s:ℝ) :
    ∑ σ:Fin k→Bool,Real.exp (s*pairSign i j σ) = (2:ℝ)^k*Real.cosh s := by
  classical
  have hflip := (flip i).sum_comp (fun σ=>Real.exp (s*pairSign i j σ))
  simp only [pairSign_flip hij] at hflip
  have hpt (σ:Fin k→Bool) : Real.exp (s*pairSign i j σ)+Real.exp (s*(-pairSign i j σ))=2*Real.cosh s := by
    rw [Real.cosh_eq]
    rcases pairSign_vals i j σ with h|h <;> rw [h] <;> ring
  have H : 2*(∑ σ:Fin k→Bool,Real.exp (s*pairSign i j σ))= (2:ℝ)^k*(2*Real.cosh s) := by
    calc
      _ = (∑ σ:Fin k→Bool,(Real.exp (s*pairSign i j σ)+Real.exp (s*(-pairSign i j σ)))) := by
        rw [Finset.sum_add_distrib,hflip];ring
      _ = _ := by simp only [hpt,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  linarith

lemma cosh_three : Real.cosh 3 ≤ Real.exp (47/20) := by
  have hh : Real.exp (-6) ≤ (1/64:ℝ) := by
    rw [Real.exp_neg,one_div]
    apply (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<64)).mpr
    have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 6
    rw [←Real.exp_nat_mul] at H
    norm_num at H ⊢;exact H
  have hp : 0<1+Real.exp (-6) := by positivity
  have hl := Real.log_le_sub_one_of_pos hp
  have hlog : Real.log (Real.cosh 3) ≤ 47/20 := by
    have he : Real.cosh 3=Real.exp 3*(1+Real.exp (-6))/2 := by
      rw [Real.cosh_eq,mul_add,mul_one,←Real.exp_add];norm_num
    rw [he,Real.log_div (by positivity : Real.exp 3*(1+Real.exp (-6))≠0) (by norm_num),
      Real.log_mul (Real.exp_ne_zero _) hp.ne',Real.log_exp]
    linarith [Real.log_two_gt_d9]
  rw [←Real.exp_log (Real.cosh_pos 3)]
  exact Real.exp_le_exp.mpr hlog

lemma pair_pos_tail {k q:ℕ} {i j:Fin k} (hij:i≠j) :
    ((Finset.univ.filter (fun A:Fin q→Fin k→Bool=>
      (99/100:ℝ)*q ≤ ∑ a,pairSign i j (A a))).card:ℝ) ≤ ((2:ℝ)^k)^q*Real.exp (-(3/5:ℝ)*q) := by
  classical
  have H := finite_tail q (pairSign i j) 3 ((99/100:ℝ)*q) (Real.exp (47/20)) (by norm_num)
    (by rw [pair_mgf hij];simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left cosh_three (by positivity))
  apply H.trans
  rw [←Real.exp_nat_mul,mul_assoc,←Real.exp_add,show (Fintype.card (Fin k→Bool):ℝ)=(2:ℝ)^k by simp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) q])) (pow_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k) q)

lemma pair_neg_tail {k q:ℕ} {i j:Fin k} (hij:i≠j) :
    ((Finset.univ.filter (fun A:Fin q→Fin k→Bool=>
      (99/100:ℝ)*q ≤ ∑ a,-pairSign i j (A a))).card:ℝ) ≤ ((2:ℝ)^k)^q*Real.exp (-(3/5:ℝ)*q) := by
  classical
  have H := finite_tail q (fun σ=> -pairSign i j σ) 3 ((99/100:ℝ)*q) (Real.exp (47/20)) (by norm_num)
    (by change (∑ σ:Fin k→Bool,Real.exp (3*(-pairSign i j σ))) ≤ _
        simp_rw [mul_neg,←neg_mul]
        rw [pair_mgf hij,Real.cosh_neg]; simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left cosh_three (by positivity))
  apply H.trans
  rw [←Real.exp_nat_mul,mul_assoc,←Real.exp_add,show (Fintype.card (Fin k→Bool):ℝ)=(2:ℝ)^k by simp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) q])) (pow_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k) q)

lemma column_inner {k q:ℕ} (hq:0<q) (A:Fin q→Fin k→Bool) (i j:Fin k) :
    ⟪column A i,column A j⟫=(∑ a,pairSign i j (A a))/(q:ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_trivial]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl;intro a _
  change (bit (A a j)/Real.sqrt q)*(bit (A a i)/Real.sqrt q)=pairSign i j (A a)/(q:ℝ)
  rw [←mul_div_mul_comm,←sq,Real.sq_sqrt (Nat.cast_nonneg q),pairSign,mul_comm (bit (A a j))]

def pairBad {k q:ℕ} (i j:Fin k) : Finset (Fin q→Fin k→Bool) :=
  Finset.univ.filter (fun A=> (99/100:ℝ) ≤ |⟪column A i,column A j⟫|)

theorem pair_bad_count {k q:ℕ} (hq:0<q) {i j:Fin k} (hij:i≠j) :
    ((pairBad (q:=q) i j).card:ℝ) ≤ 2*((2:ℝ)^k)^q*Real.exp (-(3/5:ℝ)*q) := by
  classical
  let B := Finset.univ.filter (fun A:Fin q→Fin k→Bool=>(99/100:ℝ)*q ≤ ∑ a,pairSign i j (A a))
  let C := Finset.univ.filter (fun A:Fin q→Fin k→Bool=>(99/100:ℝ)*q ≤ ∑ a,-pairSign i j (A a))
  have hs : pairBad (q:=q) i j ⊆ B∪C := by
    intro A hA
    have H := (Finset.mem_filter.mp hA).2
    rw [column_inner hq,abs_div,abs_of_pos (a:=(q:ℝ)) (show 0<(q:ℝ) by exact_mod_cast hq),le_div_iff₀ (Nat.cast_pos.mpr hq),le_abs] at H
    rcases H with H|H
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [Finset.sum_neg_distrib] using H⟩))
  have H : ((pairBad (q:=q) i j).card:ℝ) ≤ B.card+C.card := by exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le B C)
  have HB := pair_pos_tail (q:=q) hij
  have HC := pair_neg_tail (q:=q) hij
  change (B.card:ℝ) ≤ _ at HB;change (C.card:ℝ) ≤ _ at HC
  linarith

end GS.JointLower

end
end

/-! ## Gilbert.JointLowerExpurgation -/

@[expose] public section
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace GS.JointLower
open Signs
set_option maxHeartbeats 1700000

def badEdges {k q:ℕ} (A:Fin q→Fin k→Bool) : Finset (Fin k×Fin k) :=
  Finset.univ.filter (fun ij=>ij.1≠ij.2 ∧ (99/100:ℝ) ≤ |⟪column A ij.1,column A ij.2⟫|)

lemma count_badEdges {k q:ℕ} (hq:0<q) :
    (∑ A:Fin q→Fin k→Bool,((badEdges A).card:ℝ)) ≤
      (k:ℝ)^2*(2*((2:ℝ)^k)^q*Real.exp (-(3/5:ℝ)*q)) := by
  classical
  have he (A:Fin q→Fin k→Bool) : ((badEdges A).card:ℝ)=∑ ij:Fin k×Fin k,
    (if ij.1≠ij.2 ∧ (99/100:ℝ) ≤ |⟪column A ij.1,column A ij.2⟫| then (1:ℝ) else 0) := by
      rw [←Finset.sum_filter];simp [badEdges]
  simp_rw [he]
  rw [Finset.sum_comm]
  have hpt (ij:Fin k×Fin k) : (∑ A:Fin q→Fin k→Bool,
    (if ij.1≠ij.2 ∧ (99/100:ℝ) ≤ |⟪column A ij.1,column A ij.2⟫| then (1:ℝ) else 0)) ≤
    2*((2:ℝ)^k)^q*Real.exp (-(3/5:ℝ)*q) := by
      by_cases hn:ij.1≠ij.2
      · simp only [hn,true_and,←Finset.sum_filter]
        simpa [pairBad,hn] using pair_bad_count hq hn
      · simp [hn];positivity
  apply (Finset.sum_le_sum fun ij _=>hpt ij).trans_eq
  simp [nsmul_eq_mul,pow_two,mul_assoc]

/-- Markov bound for the number of close-pair ordered edges; discarding one
first endpoint for every bad edge is enough and avoids an iid-thinning claim. -/
theorem bad_matrix_count {k q l:ℕ} (hq:0<q) (hl:0<l) :
    ((Finset.univ.filter (fun A:Fin q→Fin k→Bool=>l ≤ (badEdges A).card)).card:ℝ) ≤
      (k:ℝ)^2*(2*((2:ℝ)^k)^q*Real.exp (-(3/5:ℝ)*q))/l := by
  classical
  let B := Finset.univ.filter (fun A:Fin q→Fin k→Bool=>l ≤ (badEdges A).card)
  apply (le_div_iff₀ (Nat.cast_pos.mpr hl)).mpr
  change (B.card:ℝ)*l ≤ _
  rw [←nsmul_eq_mul,←Finset.sum_const]
  apply (Finset.sum_le_sum fun A hA=>show (l:ℝ) ≤ (badEdges A).card by exact_mod_cast (Finset.mem_filter.mp hA).2).trans
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun _ _ _=>Nat.cast_nonneg _)).trans (count_badEdges hq)

def kept {k q:ℕ} (A:Fin q→Fin k→Bool) : Finset (Fin k) :=
  Finset.univ \ (badEdges A).image Prod.fst

lemma kept_card {k q:ℕ} (A:Fin q→Fin k→Bool) :
    k-(badEdges A).card ≤ (kept A).card := by
  rw [kept,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  exact Nat.sub_le_sub_left Finset.card_image_le _

lemma kept_good {k q:ℕ} {A:Fin q→Fin k→Bool} {i j:Fin k} (hi:i∈kept A) (hij:i≠j) :
    |⟪column A i,column A j⟫| < (99/100:ℝ) := by
  by_contra! H
  have he : (i,j)∈badEdges A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,H⟩
  exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨(i,j),he,rfl⟩)

theorem expurgate {k q l:ℕ} (A:Fin q→Fin k→Bool) (hcard:l ≤ (kept A).card) :
    ∃ e:Fin l ↪ Fin k,(∀ i,e i∈kept A) ∧
      ∀ i j,i≠j→|⟪column A (e i),column A (e j)⟫| < (99/100:ℝ) := by
  classical
  let f : Fin l ↪ Fin (kept A).card := Fin.castLEEmb hcard
  let g : Fin (kept A).card ≃ (kept A) := (Finset.equivFin (kept A)).symm
  let e := (f.trans g.toEmbedding).trans (Function.Embedding.subtype _)
  refine ⟨e,fun i=>(g (f i)).2,?_⟩
  intro i j hij
  exact kept_good (g (f i)).2 (fun h=>hij (e.injective h))

end GS.JointLower

end
end

/-! ## Gilbert.JointLowerMaskLift -/

@[expose] public section
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace GS.JointLower
open Signs EqualLadder
set_option maxHeartbeats 1500000

def liftWord {k l:ℕ} (e:Fin k↪Fin l) (w:Word k) : Word l :=
  ⟨w.1.map e,fun j=>w.2 ⟨Classical.choose (Finset.mem_map.mp j.2),(Classical.choose_spec (Finset.mem_map.mp j.2)).1⟩⟩

lemma lift_card {k l:ℕ} (e:Fin k↪Fin l) (w:Word k) :
    (liftWord e w).1.card=w.1.card := Finset.card_map _

lemma lift_coeff {k l:ℕ} (e:Fin k↪Fin l) (w:Word k) (i:Fin k) :
    wordCoeff (liftWord e w) (e i)=wordCoeff w i := by
  classical
  by_cases hi:i∈w.1
  · have h:e i∈(liftWord e w).1 := Finset.mem_map.mpr ⟨i,hi,rfl⟩
    rw [wordCoeff,dif_pos h,wordCoeff,dif_pos hi]
    have he : (⟨Classical.choose (Finset.mem_map.mp h),(Classical.choose_spec (Finset.mem_map.mp h)).1⟩ : w.1)=⟨i,hi⟩ := by
      apply Subtype.ext
      exact e.injective (Classical.choose_spec (Finset.mem_map.mp h)).2
    exact congrArg (fun j=>bit (w.2 j)) he
  · have h:e i∉(liftWord e w).1 := by
      intro hh
      obtain ⟨j,hj,he⟩:=Finset.mem_map.mp hh
      exact hi (e.injective he ▸ hj)
    simp [wordCoeff,h,hi]

lemma lift_sum {k l q:ℕ} (e:Fin k↪Fin l) (w:Word k) (E:Fin l→Space q) :
    (∑ i,wordCoeff (liftWord e w) i • E i)=∑ i,wordCoeff w i • E (e i) := by
  classical
  have h : Finset.univ.map e ⊆ (Finset.univ:Finset (Fin l)) := Finset.subset_univ _
  rw [←Finset.sum_subset h (f:=fun i=>wordCoeff (liftWord e w) i • E i)]
  · rw [Finset.sum_map];simp_rw [lift_coeff]
  · intro i hi hne
    have hh:i∉(liftWord e w).1 := by
      intro hh
      obtain ⟨j,hj,hij⟩ := Finset.mem_map.mp hh
      exact hne (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hij⟩)
    simp [wordCoeff,hh]

lemma small_word_bound {k q:ℕ} (E:Fin k→Space q) (unit:∀ i,‖E i‖=1)
    {μ:ℝ} (hμ:0 ≤ μ) (coh:∀ i j,i≠j→|⟪E i,E j⟫| ≤ μ) (w:Word k) :
    ‖∑ i,wordCoeff w i • E i‖^2 ≤ (w.1.card:ℝ)+μ*(w.1.card:ℝ)*((w.1.card:ℝ)-1) := by
  classical
  let Z (i:Fin k) := wordCoeff w i • E i
  have eq : ∑ i,Z i=∑ i∈w.1,Z i := by
    symm;apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi;simp [Z,wordCoeff,hi]
  change ‖∑ i,Z i‖^2 ≤ _
  rw [eq]
  apply gram_upper w.1 Z μ
  · intro i hi;dsimp[Z];rw [norm_smul,unit,mul_one,wordCoeff,dif_pos hi]
    cases w.2 ⟨i,hi⟩ <;> norm_num [bit]
  · intro i hi j hj hij
    change inner ℝ (wordCoeff w i • E i) (wordCoeff w j • E j) ≤ μ
    rw [real_inner_smul_left,real_inner_smul_right,wordCoeff,dif_pos hi,wordCoeff,dif_pos hj]
    obtain ⟨h1,h2⟩ := abs_le.mp (coh i j hij)
    cases w.2 ⟨i,hi⟩ <;> cases w.2 ⟨j,hj⟩ <;> simp only [bit,if_pos rfl,if_true,if_neg Bool.false_ne_true,mul_one,one_mul,mul_neg,neg_mul,neg_neg] <;> linarith

end GS.JointLower

end
end

/-! ## Gilbert.JointLowerEmpirical -/

@[expose] public section
open Set Filter
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace GS.JointLower
open Signs
set_option maxHeartbeats 2000000
abbrev Grid (q M:ℕ) := Fin q→Fin (2*M+1)

def gridVal {q M:ℕ} (g:Grid q M) (i:Fin q) : ℝ := (g i:ℝ)/M-1

lemma gridVal_bound {q M:ℕ} (hM:0<M) (g:Grid q M) (i:Fin q) : |gridVal g i| ≤ 1 := by
  have h : (g i:ℝ) ≤ 2*(M:ℝ) := by exact_mod_cast (show (g i:ℕ) ≤ 2*M by have := (g i).isLt;omega)
  have hp:0<(M:ℝ) := Nat.cast_pos.mpr hM
  unfold gridVal
  apply abs_le.mpr
  constructor
  · linarith [div_nonneg (Nat.cast_nonneg (g i:ℕ)) hp.le]
  · have H := (div_le_iff₀ hp).mpr h;linarith

lemma exists_grid {q M:ℕ} (hM:0<M) (v:Fin q→ℝ) (hv:∀ i,|v i| ≤ 1) :
    ∃ g:Grid q M,∀ i,|v i-gridVal g i| ≤ 1/(M:ℝ) := by
  have hMpos : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  let x (i:Fin q) := (M:ℝ)*(v i+1)
  have hx0 (i:Fin q) : 0 ≤ x i := mul_nonneg hMpos.le (by linarith [(abs_le.mp (hv i)).1])
  have hx2 (i:Fin q) : x i ≤ 2*(M:ℝ) := by dsimp[x];nlinarith [(abs_le.mp (hv i)).2]
  let g : Grid q M := fun i=>⟨⌊x i⌋₊,by
    have H := Nat.floor_le_of_le (show x i ≤ ((2*M:ℕ):ℝ) by push_cast;exact hx2 i)
    omega⟩
  refine ⟨g,?_⟩
  intro i
  have h1 := Nat.floor_le (hx0 i)
  have h2 := Nat.lt_floor_add_one (x i)
  change |v i-(((⌊x i⌋₊:ℕ):ℝ)/(M:ℝ)-1)| ≤ _
  dsimp [x] at h1 h2
  have H1 : (0:ℝ) ≤ v i-(((⌊x i⌋₊:ℕ):ℝ)/(M:ℝ)-1) := by
    apply (mul_le_mul_iff_of_pos_right hMpos).mp
    field_simp [hMpos.ne']
    nlinarith only [h1]
  rw [abs_of_nonneg H1]
  apply (le_div_iff₀ hMpos).mpr
  field_simp [hMpos.ne']
  nlinarith only [h2,hMpos]

def linearForm {q:ℕ} (v:Fin q→ℝ) (σ:Fin q→Bool) := ∑ i,bit (σ i)*v i

def positivePart (x:ℝ) : ℝ := max x 0
def pairPositive {q:ℕ} (v:Fin q→ℝ) (b:ℝ) (σ:Fin q→Bool) :=
  (positivePart (linearForm v σ-b)+positivePart (-linearForm v σ-b))/2

def empiricalMean {q:ℕ} (v:Fin q→ℝ) (b:ℝ) :=
  (∑ σ:Fin q→Bool, pairPositive v b σ)/(2:ℝ)^q

lemma positivePart_lip (x y:ℝ) : |positivePart x-positivePart y| ≤ |x-y| := by
  unfold positivePart
  rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy
  · simp [max_eq_right hx,max_eq_right hy]
  · rw [max_eq_right hx,max_eq_left hy];rw [zero_sub,abs_neg,abs_of_nonneg hy,abs_of_nonpos (by linarith)];linarith
  · rw [max_eq_left hx,max_eq_right hy,sub_zero,abs_of_nonneg hx,abs_of_nonneg (by linarith)];linarith
  · rw [max_eq_left hx,max_eq_left hy]

lemma linearForm_lip {q:ℕ} {v w:Fin q→ℝ} {δ:ℝ} (h:∀ i,|v i-w i| ≤ δ) (σ:Fin q→Bool) :
    |linearForm v σ-linearForm w σ| ≤ (q:ℝ)*δ := by
  unfold linearForm
  rw [←Finset.sum_sub_distrib]
  have H := Finset.abs_sum_le_sum_abs (s:=Finset.univ) (f:=fun i=>bit (σ i)*v i-bit (σ i)*w i)
  apply H.trans
  calc
    _ ≤ ∑ _i:Fin q,δ := by
      apply Finset.sum_le_sum; intro i _
      rw [←mul_sub,abs_mul]
      have he : |bit (σ i)|=1 := by cases σ i <;> norm_num [bit]
      rw [he,one_mul];exact h i
    _ = _ := by simp [nsmul_eq_mul]

lemma pairPositive_lip {q:ℕ} {v w:Fin q→ℝ} {δ:ℝ} (h:∀ i,|v i-w i| ≤ δ) (b:ℝ) (σ:Fin q→Bool) :
    |pairPositive v b σ-pairPositive w b σ| ≤ (q:ℝ)*δ := by
  have H := linearForm_lip h σ
  have hp := (positivePart_lip (linearForm v σ-b) (linearForm w σ-b))
  have hm := (positivePart_lip (-linearForm v σ-b) (-linearForm w σ-b))
  rw [show linearForm v σ-b-(linearForm w σ-b)=linearForm v σ-linearForm w σ by ring] at hp
  rw [show -linearForm v σ-b-(-linearForm w σ-b)= -(linearForm v σ-linearForm w σ) by ring,abs_neg] at hm
  unfold pairPositive
  rw [←sub_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have hh := abs_add_le (positivePart (linearForm v σ-b)-positivePart (linearForm w σ-b))
    (positivePart (-linearForm v σ-b)-positivePart (-linearForm w σ-b))
  rw [show positivePart (linearForm v σ-b)+positivePart (-linearForm v σ-b)-
    (positivePart (linearForm w σ-b)+positivePart (-linearForm w σ-b))=
    (positivePart (linearForm v σ-b)-positivePart (linearForm w σ-b))+
    (positivePart (-linearForm v σ-b)-positivePart (-linearForm w σ-b)) by ring]
  exact hh.trans (by linarith)

lemma pairPositive_range {q:ℕ} {v:Fin q→ℝ} (hv:∀ i,|v i| ≤ 1) (b B:ℝ) (hb:|b| ≤ B)
    (σ:Fin q→Bool) : pairPositive v b σ ∈ Icc (0:ℝ) ((q:ℝ)+B) := by
  have h : |linearForm v σ| ≤ q := by
    unfold linearForm
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i:Fin q,(1:ℝ) := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul,show |bit (σ i)|=1 by cases σ i <;> norm_num [bit],one_mul];exact hv i
      _ = _ := by simp
  have hB:0 ≤ B := (abs_nonneg b).trans hb
  have hq:0 ≤ (q:ℝ) := Nat.cast_nonneg _
  have hp : positivePart (linearForm v σ-b) ≤ (q:ℝ)+B := by
    unfold positivePart;apply max_le <;> linarith [(abs_le.mp h).2,(abs_le.mp hb).1]
  have hm : positivePart (-linearForm v σ-b) ≤ (q:ℝ)+B := by
    unfold positivePart;apply max_le <;> linarith [(abs_le.mp h).1,(abs_le.mp hb).1]
  constructor
  · exact div_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (by norm_num)
  · unfold pairPositive;linarith

def transpose {q k:ℕ} : (Fin q→Fin k→Bool) ≃ (Fin k→Fin q→Bool) where
  toFun A i j := A j i
  invFun B i j := B j i
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite count bound for the empirical positive-part error at one point. -/
theorem matrix_empirical_tail {q k:ℕ} (v:Fin q→ℝ) (hv:∀ i,|v i| ≤ 1) (b B ξ:ℝ)
    (hb:|b| ≤ B) (hR:0<(q:ℝ)+B) (hξ:0<ξ) :
    ((Finset.univ.filter (fun A:Fin q→Fin k→Bool=>
      (k:ℝ)*(empiricalMean v b+ξ) ≤ ∑ i,pairPositive v b (fun j=>A j i))).card:ℝ) ≤
      ((2:ℝ)^q)^k * Real.exp (-(k:ℝ)*ξ^2/(2*((q:ℝ)+B)^2)) := by
  classical
  have H := bounded_average_tail k (pairPositive v b) ((q:ℝ)+B) ξ hR hξ (pairPositive_range hv b B hb)
  have eq : (Fintype.card (Fin q→Bool):ℝ)=(2:ℝ)^q := by simp
  rw [eq] at H
  change ((Finset.univ.filter (fun ω:Fin k→Fin q→Bool=>
    (k:ℝ)*(empiricalMean v b+ξ) ≤ ∑ i,pairPositive v b (ω i))).card:ℝ) ≤ _ at H
  convert H using 1
  have h :
    ((Finset.univ.filter (fun A:Fin q→Fin k→Bool=>
      (k:ℝ)*(empiricalMean v b+ξ) ≤ ∑ i,pairPositive v b (fun j=>A j i))).map (transpose (q:=q) (k:=k)).toEmbedding)
      = Finset.univ.filter (fun ω:Fin k→Fin q→Bool=>
        (k:ℝ)*(empiricalMean v b+ξ) ≤ ∑ i,pairPositive v b (ω i)) := by
    ext ω; constructor
    · intro hm
      obtain ⟨A,hA,rfl⟩ := Finset.mem_map.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hA).2⟩
    · intro hm
      refine Finset.mem_map.mpr ⟨transpose.symm ω,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hm).2⟩,transpose.apply_symm_apply ω⟩
  rw [←h,Finset.card_map]

end GS.JointLower

end
end

/-! ## Gilbert.JointLowerDense -/

@[expose] public section
open Set Filter
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace GS.JointLower
open Signs
set_option maxHeartbeats 2000000

def empiricalBad {q k M l:ℕ} (b:Fin l→ℝ) (ξ:ℝ) : Finset (Fin q→Fin k→Bool) :=
  Finset.univ.biUnion (fun (z:Grid q M×Fin l)=>
    Finset.univ.filter (fun A=>(k:ℝ)*(empiricalMean (gridVal z.1) (b z.2)+ξ) ≤
      ∑ i,pairPositive (gridVal z.1) (b z.2) (fun j=>A j i)))

theorem empirical_bad_count {q k M l:ℕ} (hM:0<M) (b:Fin l→ℝ) (B ξ:ℝ)
    (hb:∀ i,|b i| ≤ B) (hR:0<(q:ℝ)+B) (hξ:0<ξ) :
    ((empiricalBad (q:=q) (k:=k) (M:=M) b ξ).card:ℝ) ≤
      ((2*(M:ℝ)+1)^q*l)*((2:ℝ)^q)^k*Real.exp (-(k:ℝ)*ξ^2/(2*((q:ℝ)+B)^2)) := by
  classical
  unfold empiricalBad
  have H : ((Finset.univ.biUnion (fun (z:Grid q M×Fin l)=>
    Finset.univ.filter (fun A:Fin q→Fin k→Bool=>(k:ℝ)*(empiricalMean (gridVal z.1) (b z.2)+ξ) ≤
      ∑ i,pairPositive (gridVal z.1) (b z.2) (fun j=>A j i)))).card:ℝ) ≤
    ∑ z:Grid q M×Fin l,((Finset.univ.filter (fun A:Fin q→Fin k→Bool=>(k:ℝ)*(empiricalMean (gridVal z.1) (b z.2)+ξ) ≤
      ∑ i,pairPositive (gridVal z.1) (b z.2) (fun j=>A j i))).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
  apply H.trans
  apply (Finset.sum_le_sum fun z _=>matrix_empirical_tail (gridVal z.1) (gridVal_bound hM z.1) _ B ξ (hb z.2) hR hξ).trans_eq
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring

lemma empiricalMean_diff {q:ℕ} {v w:Fin q→ℝ} {δ:ℝ} (hv:∀ i,|v i-w i| ≤ δ) (b:ℝ) :
    empiricalMean v b ≤ empiricalMean w b+(q:ℝ)*δ := by
  unfold empiricalMean
  have H (σ:Fin q→Bool) : pairPositive v b σ ≤ pairPositive w b σ+(q:ℝ)*δ := by
    have h := (abs_le.mp (pairPositive_lip hv b σ)).2
    linarith
  have h := Finset.sum_le_sum (s:=Finset.univ) fun σ _=>H σ
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at h
  apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^q)).mpr
  rw [add_mul,div_mul_cancel₀ _ (by positivity : (2:ℝ)^q≠0)]
  linarith

lemma uniform_empirical {q k M l:ℕ} (hM:0<M) (b:Fin l→ℝ) (ξ:ℝ)
    {A:Fin q→Fin k→Bool} (hgood:A∉empiricalBad (M:=M) b ξ)
    (v:Fin q→ℝ) (hv:∀ i,|v i| ≤ 1) (a:Fin l) :
    ∑ i,pairPositive v (b a) (fun j=>A j i) ≤
      (k:ℝ)*(empiricalMean v (b a)+ξ+2*(q:ℝ)/M) := by
  classical
  obtain ⟨g,hg⟩ := exists_grid hM v hv
  have hpt (i:Fin k) : pairPositive v (b a) (fun j=>A j i) ≤
      pairPositive (gridVal g) (b a) (fun j=>A j i)+(q:ℝ)*(1/(M:ℝ)) := by
    have h := (abs_le.mp (pairPositive_lip hg (b a) (fun j=>A j i))).2
    linarith
  have H := Finset.sum_le_sum (s:=Finset.univ) fun i _=>hpt i
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at H
  have hG : ∑ i,pairPositive (gridVal g) (b a) (fun j=>A j i) <
      (k:ℝ)*(empiricalMean (gridVal g) (b a)+ξ) := by
    by_contra! H
    exact hgood (Finset.mem_biUnion.mpr ⟨(g,a),Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩⟩)
  have hrev (i:Fin q) : |gridVal g i-v i| ≤ 1/(M:ℝ) := by rw [abs_sub_comm];exact hg i
  have hmean := empiricalMean_diff hrev (b a)
  have H' := mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg (α:=ℝ) k)
  calc
    _ ≤ (∑ i,pairPositive (gridVal g) (b a) (fun j=>A j i))+(k:ℝ)*((q:ℝ)*(1/(M:ℝ))) := H
    _ ≤ (k:ℝ)*(empiricalMean (gridVal g) (b a)+ξ)+(k:ℝ)*((q:ℝ)*(1/(M:ℝ))) := add_le_add_left hG.le _
    _ ≤ (k:ℝ)*((empiricalMean v (b a)+(q:ℝ)*(1/(M:ℝ)))+ξ)+(k:ℝ)*((q:ℝ)*(1/(M:ℝ))) :=
      add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left hmean ξ) (Nat.cast_nonneg _)) _
    _ = _ := by ring

lemma posPart_exp {x t:ℝ} (ht:0<t) : positivePart x ≤ Real.exp (t*x)/(Real.exp 1*t) := by
  unfold positivePart
  apply max_le _ (by positivity)
  have h := Real.add_one_le_exp (t*x-1)
  rw [Real.exp_sub] at h
  apply (le_div_iff₀ (by positivity : 0<Real.exp 1*t)).mpr
  have H := (le_div_iff₀ (Real.exp_pos 1)).mp (show t*x ≤ Real.exp (t*x)/Real.exp 1 by linarith)
  nlinarith only [H]

lemma empiricalMean_mgf {q:ℕ} (v:Fin q→ℝ) (hv:∑ i,(v i)^2=1) (b:ℝ) {t:ℝ} (ht:0<t) :
    empiricalMean v b ≤ Real.exp (t^2/2-t*b)/(Real.exp 1*t) := by
  have H := linear_mgf v t
  have H' := linear_mgf v (-t)
  rw [hv,mul_one] at H H'
  rw [neg_sq] at H'
  have hh1 (σ:Fin q→Bool) : positivePart (linearForm v σ-b) ≤
    Real.exp (-t*b)*Real.exp (t*linearForm v σ)/(Real.exp 1*t) := by
      apply (posPart_exp ht).trans_eq
      rw [←Real.exp_add];congr 2;ring
  have hh2 (σ:Fin q→Bool) : positivePart (-linearForm v σ-b) ≤
    Real.exp (-t*b)*Real.exp ((-t)*linearForm v σ)/(Real.exp 1*t) := by
      apply (posPart_exp ht).trans_eq
      rw [←Real.exp_add];congr 2;ring
  have sum1 := Finset.sum_le_sum (s:=Finset.univ) fun σ _=>hh1 σ
  have sum2 := Finset.sum_le_sum (s:=Finset.univ) fun σ _=>hh2 σ
  simp only [←Finset.sum_div,←Finset.mul_sum,linearForm] at sum1 sum2
  have hpos : 0 ≤ Real.exp (-t*b) := (Real.exp_pos _).le
  have hd : 0<Real.exp 1*t := by positivity
  have h1 := sum1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H hpos) hd.le)
  have h2 := sum2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H' hpos) hd.le)
  unfold empiricalMean pairPositive
  rw [←Finset.sum_div,Finset.sum_add_distrib]
  apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^q)).mpr
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rw [show Real.exp (t^2/2-t*b)=Real.exp (-t*b)*Real.exp (t^2/2) by rw [←Real.exp_add];congr 1;ring]
  simp only [linearForm]
  apply (add_le_add h1 h2).trans_eq
  ring

end GS.JointLower

namespace GS.JointLower
open Signs
lemma linearForm_column {q k:ℕ} (hq:0<q) (A:Fin q→Fin k→Bool) (v:Space q) (i:Fin k) :
    Real.sqrt q*⟪v,column A i⟫=linearForm (fun j=>v j) (fun j=>A j i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_trivial,linearForm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change Real.sqrt q*((bit (A j i)/Real.sqrt q)*v j)=bit (A j i)*v j
  field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq : 0<(q:ℝ))).ne']

lemma posPart_pair_point {q k:ℕ} (w:Word k) (v:Fin q→ℝ) (b:ℝ) (A:Fin q→Fin k→Bool) (i:Fin k) :
    wordCoeff w i*linearForm v (fun j=>A j i) ≤
      (if i∈w.1 then b else 0)+2*pairPositive v b (fun j=>A j i) := by
  classical
  have h1 : 0 ≤ positivePart (linearForm v (fun j=>A j i)-b) := le_max_right _ _
  have h2 : 0 ≤ positivePart (-linearForm v (fun j=>A j i)-b) := le_max_right _ _
  by_cases hi:i∈w.1
  · rw [wordCoeff,dif_pos hi,if_pos hi];unfold pairPositive
    cases w.2 ⟨i,hi⟩
    · simp only [bit,if_neg Bool.false_ne_true,neg_one_mul]
      have hp : -linearForm v (fun j=>A j i)-b ≤ positivePart (-linearForm v (fun j=>A j i)-b) := le_max_left _ _
      linarith
    · simp [bit]
      have hp : linearForm v (fun j=>A j i)-b ≤ positivePart (linearForm v (fun j=>A j i)-b) := le_max_left _ _
      linarith
  · rw [wordCoeff,dif_neg hi,if_neg hi,zero_mul,zero_add];unfold pairPositive;linarith

/-- Dense selected signed sums estimated against the original oversample,
not an independent retained sample. -/
theorem dense_word_bound {q k M l:ℕ} (hq:0<q) (hM:0<M) (b:Fin l→ℝ) {ξ:ℝ} (hξ:0 ≤ ξ)
    {A:Fin q→Fin k→Bool} (hgood:A∉empiricalBad (M:=M) b ξ)
    (w:Word k) (a:Fin l) (hba:0 ≤ b a) {t:ℝ} (ht:0<t) :
    Real.sqrt q*‖∑ i,wordCoeff w i • column A i‖ ≤
      (w.1.card:ℝ)*b a+2*(k:ℝ)*(Real.exp (t^2/2-t*b a)/(Real.exp 1*t)+ξ+2*(q:ℝ)/M) := by
  classical
  let Z := ∑ i,wordCoeff w i • column A i
  change Real.sqrt q*‖Z‖ ≤ _
  by_cases hz:Z=0
  · rw [hz,norm_zero,mul_zero]; positivity
  let v : Space q := ‖Z‖⁻¹ • Z
  have hp:0<‖Z‖ := norm_pos_iff.mpr hz
  have hv:‖v‖=1 := by dsimp[v];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hvZ : ⟪v,Z⟫=‖Z‖ := by change inner ℝ (‖Z‖⁻¹ • Z) Z=‖Z‖;rw [real_inner_smul_left,real_inner_self_eq_norm_sq];field_simp [hp.ne'] <;> ring
  have hvcoord (j:Fin q) : |v j| ≤ 1 := by
    rw [←Real.norm_eq_abs,←hv];exact PiLp.norm_apply_le _ _
  have hvsum : ∑ i,(v i)^2=1 := by
    have h := PiLp.norm_sq_eq_of_L2 (fun _:Fin q=>ℝ) v
    simpa [hv,Real.norm_eq_abs,sq_abs] using h.symm
  rw [←hvZ]
  dsimp only [Z]
  rw [inner_sum,Finset.mul_sum]
  simp_rw [real_inner_smul_right,show ∀ i:Fin k,Real.sqrt q*(wordCoeff w i*⟪v,column A i⟫)=
      wordCoeff w i*(Real.sqrt q*⟪v,column A i⟫) by intro i;ring,linearForm_column hq]
  have H := Finset.sum_le_sum (s:=Finset.univ) fun i _=>posPart_pair_point w (fun j=>v j) (b a) A i
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul] at H
  apply H.trans
  have h := uniform_empirical hM b ξ hgood (fun j=>v j) hvcoord a
  have hh := empiricalMean_mgf (fun j=>v j) hvsum (b a) ht
  have hh' := h.trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left hh ξ) _) (Nat.cast_nonneg _))
  apply (add_le_add_right (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ)≤2)) _).trans_eq
  ring
end GS.JointLower

end
end

/-! ## Gilbert.JointLowerFiniteConstruction -/

@[expose] public section
open Set Filter
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace GS.JointLower
open Signs EqualLadder
set_option maxHeartbeats 2200000

def sparseBad {q m:ℕ} (S:Finset ℕ) (u:ℕ→ℝ) : Finset (Fin q→Fin m→Bool) :=
  (S.sigma (fun s=>tests m s)).biUnion (fun z=>
    Finset.univ.filter (fun A=> (z.1:ℝ)*u z.1 ≤ ‖∑ i,wordCoeff z.2 i • column A i‖^2))

def sparseBudget (q m:ℕ) (S:Finset ℕ) (u:ℕ→ℝ) :=
  ∑ s∈S,((m.choose s:ℝ)*2^s)*Real.exp (-(q:ℝ)*(u s-1-Real.log (u s))/2)

lemma sparse_bad_count {q m:ℕ} (hq:0<q) (S:Finset ℕ) (u:ℕ→ℝ)
    (hS:∀ s∈S,0<s ∧ 1 ≤ u s) :
    ((sparseBad (q:=q) (m:=m) S u).card:ℝ) ≤ ((2:ℝ)^m)^q*sparseBudget q m S u := by
  classical
  let T:=S.sigma (fun s=>tests m s)
  let B (z:Σ _ : ℕ,Word m) := Finset.univ.filter (fun A:Fin q→Fin m→Bool=>
    (z.1:ℝ)*u z.1 ≤ ‖∑ i,wordCoeff z.2 i • column A i‖^2)
  have hb (z:Σ _ : ℕ,Word m) (hz:z∈T) :
    ((B z).card:ℝ) ≤ ((2:ℝ)^m)^q*Real.exp (-(q:ℝ)*(u z.1-1-Real.log (u z.1))/2) := by
    have hs := Finset.mem_sigma.mp hz
    have hcard := mem_tests.mp hs.2
    have hq0 : 0<(q:ℝ) := Nat.cast_pos.mpr hq
    have he := coeff_energy z.2
    rw [hcard] at he
    have hpos : 0<∑ i,(wordCoeff z.2 i)^2 := by rw [he];exact_mod_cast (hS _ hs.1).1
    have hB : B z=(Finset.univ.filter (fun A:Fin q→Fin m→Bool=>
      (q:ℝ)*(∑ i,(wordCoeff z.2 i)^2)*u z.1 ≤ ∑ j,(∑ i,bit (A j i)*wordCoeff z.2 i)^2)) := by
      ext A
      simp only [B,Finset.mem_filter,Finset.mem_univ,true_and,norm_combination,he,le_div_iff₀ hq0]
      constructor <;> intro H <;> nlinarith only [H]
    rw [hB]
    exact sign_matrix_chi m q (wordCoeff z.2) (u z.1) (hS _ hs.1).2 hpos
  change ((T.biUnion B).card:ℝ) ≤ _
  have H : ((T.biUnion B).card:ℝ) ≤ ∑ z∈T,((B z).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
  apply (H.trans (Finset.sum_le_sum hb)).trans_eq
  rw [←Finset.mul_sum]
  congr 1
  unfold sparseBudget T
  rw [Finset.sum_sigma]
  simp only [Finset.sum_const,nsmul_eq_mul,count_tests,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

lemma sparse_good {q m:ℕ} {S:Finset ℕ} {u:ℕ→ℝ} {A:Fin q→Fin m→Bool}
    (hgood:A∉sparseBad S u) (w:Word m) (hw:w.1.card∈S) :
    ‖∑ i,wordCoeff w i • column A i‖^2 < (w.1.card:ℝ)*u w.1.card := by
  by_contra! H
  exact hgood (Finset.mem_biUnion.mpr ⟨⟨w.1.card,w⟩,Finset.mem_sigma.mpr ⟨hw,mem_tests.mpr rfl⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩⟩)

/-- Simultaneous actual sign-matrix existence under a scalar quantitative
budget. Sparse, dense, and expurgation events are all over the SAME finite
sample space. -/
theorem common_good {q m k M:ℕ} (hq:0<q) (hk:k ≤ m) (hM:0<M)
    (S:Finset ℕ) (u:ℕ→ℝ) (hS:∀ s∈S,0<s ∧ 1 ≤ u s)
    (b:Fin (k+1)→ℝ) (B ξ:ℝ) (hb:∀ i,|b i| ≤ B) (hR:0<(q:ℝ)+B) (hξ:0<ξ)
    (budget: sparseBudget q m S u +
       ((2*(M:ℝ)+1)^q*(k+1))*Real.exp (-(m:ℝ)*ξ^2/(2*((q:ℝ)+B)^2)) +
       2*(m:ℝ)^2*Real.exp (-(3/5:ℝ)*q)/(m-k+1:ℕ) < 1) :
    ∃ A:Fin q→Fin m→Bool, A∉sparseBad S u ∧ A∉empiricalBad (M:=M) b ξ ∧
       ∃ e:Fin k↪Fin m, ∀ i j,i≠j→|⟪column A (e i),column A (e j)⟫| < (99/100:ℝ) := by
  classical
  let N:=((2:ℝ)^m)^q
  let D := sparseBad (q:=q) (m:=m) S u
  let V := empiricalBad (q:=q) (k:=m) (M:=M) b ξ
  let E := Finset.univ.filter (fun A:Fin q→Fin m→Bool=>m-k+1 ≤ (badEdges A).card)
  have hN:0<N := by dsimp[N];positivity
  have hD : (D.card:ℝ) ≤ N*sparseBudget q m S u := sparse_bad_count hq S u hS
  have hV := empirical_bad_count (q:=q) (k:=m) hM b B ξ hb hR hξ
  have hV' : (V.card:ℝ) ≤ N*(((2*(M:ℝ)+1)^q*(k+1))*Real.exp (-(m:ℝ)*ξ^2/(2*((q:ℝ)+B)^2))) := by
    apply hV.trans_eq
    dsimp[N]
    rw [←pow_mul,show q*m=m*q by exact Nat.mul_comm _ _,pow_mul]
    push_cast;ring
  have hE := bad_matrix_count (k:=m) (q:=q) (l:=m-k+1) hq (by omega)
  have hE' : (E.card:ℝ) ≤ N*(2*(m:ℝ)^2*Real.exp (-(3/5:ℝ)*q)/(m-k+1:ℕ)) := by
    apply hE.trans_eq;dsimp[N];ring
  have hU : (((D∪V)∪E).card:ℝ) ≤ D.card+V.card+E.card := by
    exact_mod_cast (Finset.card_union_le (D∪V) E).trans (Nat.add_le_add_right (Finset.card_union_le D V) _)
  have hsum:=add_le_add (add_le_add hD hV') hE'
  have hstrict : (((D∪V)∪E).card:ℝ)<N := by
    apply (hU.trans hsum).trans_lt
    rw [←mul_add,←mul_add]
    simpa using mul_lt_mul_of_pos_left budget hN
  have ht : ((Finset.univ:Finset (Fin q→Fin m→Bool)).card:ℝ)=N := by simp [N]
  have hne : ((D∪V)∪E)≠Finset.univ := by intro he; rw [he,ht] at hstrict;exact lt_irrefl _ hstrict
  have hex : ∃ A, A∉(D∪V)∪E := by
    by_contra! H
    exact hne (Finset.eq_univ_of_forall H)
  obtain ⟨A,hA⟩ := hex
  have hDgood : A∉D := fun h=>hA (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h))))
  have hVgood : A∉V := fun h=>hA (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h))))
  have hEgood : A∉E := fun h=>hA (Finset.mem_union.mpr (Or.inr h))
  have hec : (badEdges A).card < m-k+1 := by by_contra! H;exact hEgood (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
  have hkeep := kept_card A
  have hkk : k ≤ (kept A).card := by omega
  obtain ⟨e,he,hcoh⟩ := expurgate A hkk
  exact ⟨A,hDgood,hVgood,e,hcoh⟩

end GS.JointLower

namespace GS.JointLower
open Signs EqualLadder
/-- Purely finite receiver. Every probabilistic premise is an explicit
scalar budget, discharged by the separate asymptotic parameter theorem. -/
theorem finite_joint_lower {q k m M:ℕ} (hq:0<q) (hk:0<k) (hkm:k ≤ m) (hM:0<M)
    {p:ℝ} (hp:1/2<p) (hp':p<1)
    (S:Finset ℕ) (hS:∀ s∈S,0<s ∧ 1 ≤ lambda (2*(k:ℝ)) p s)
    (b:ℕ→ℝ) (B ξ:ℝ) (hb:∀ i ≤ k,|b i| ≤ B) (hR:0<(q:ℝ)+B) (hξ:0<ξ)
    (budget: sparseBudget q m S (fun s=>lambda (2*(k:ℝ)) p s) +
       ((2*(M:ℝ)+1)^q*(k+1))*Real.exp (-(m:ℝ)*ξ^2/(2*((q:ℝ)+B)^2)) +
       2*(m:ℝ)^2*Real.exp (-(3/5:ℝ)*q)/(m-k+1:ℕ) < 1)
    (criteria:∀ s:ℕ,2 ≤ s → s ≤ k →
      1+(99/100:ℝ)*((s:ℝ)-1) ≤ lambda (2*(k:ℝ)) p s ∨ s∈S ∨
      (∃ t:ℝ,0<t ∧ 0 ≤ b s ∧ 0 ≤ lambda (2*(k:ℝ)) p s ∧
        (s:ℝ)*b s+2*(m:ℝ)*(Real.exp (t^2/2-t*b s)/(Real.exp 1*t)+ξ+2*(q:ℝ)/M) ≤ Real.sqrt ((q:ℝ)*(s:ℝ)*lambda (2*(k:ℝ)) p s))) :
    2*k∈equalMassCounts (q+1) p := by
  classical
  let u (s:ℕ) := lambda (2*(k:ℝ)) p s
  let bf (i:Fin (k+1)) := b i
  obtain ⟨A,hD,hV,e,hcoh⟩ := common_good hq hkm hM S u hS bf B ξ (fun i=>hb i (by omega)) hR hξ budget
  let E (i:Fin k) := column A (e i)
  have unit (i:Fin k) : ‖E i‖=1 := column_unit hq A _
  have coh (i j:Fin k) (hij:i≠j) : |⟪E i,E j⟫| ≤ (99/100:ℝ) := (hcoh i j hij).le
  apply realized_lambda hk E unit hp hp' (by norm_num) (by norm_num) coh
  intro w hw
  let s:=w.1.card
  let Z:=∑ i,wordCoeff w i • E i
  change ‖Z‖^2 ≤ (s:ℝ)*u s
  have hs1 : 0<s := Finset.card_pos.mpr hw
  have hsk : s ≤ k := by dsimp[s];simpa using Finset.card_le_univ w.1
  by_cases hs:s=1
  · have hn : 1<2*(k:ℝ) := by
      have h:(1:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have H := word_norm_le_card E unit w
    change ‖Z‖ ≤ (s:ℝ) at H
    rw [hs,Nat.cast_one] at H
    rw [hs,Nat.cast_one]
    dsimp only [u]
    rw [Nat.cast_one,lambda_one hn hp',mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) H 2 |>.trans_eq (one_pow _)
  have hs2 : 2 ≤ s := by omega
  rcases criteria s hs2 hsk with hc|hc|⟨t,ht,hbpos,hupos,hdense⟩
  · have H := small_word_bound E unit (μ:=99/100) (by norm_num) coh w
    change ‖Z‖^2 ≤ (s:ℝ)+(99/100:ℝ)*(s:ℝ)*((s:ℝ)-1) at H
    apply H.trans
    have h := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) s)
    dsimp only [u];nlinarith only [h]
  · have H := sparse_good hD (liftWord e w) (by rwa [lift_card])
    rw [lift_sum,lift_card] at H
    exact H.le
  · let a:Fin (k+1) := ⟨s,by omega⟩
    have H := dense_word_bound hq hM bf hξ.le hV (liftWord e w) a hbpos ht
    rw [lift_sum,lift_card] at H
    change Real.sqrt q*‖Z‖ ≤ (s:ℝ)*b s+2*(m:ℝ)*(Real.exp (t^2/2-t*b s)/(Real.exp 1*t)+ξ+2*(q:ℝ)/M) at H
    have H' := H.trans hdense
    have h := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) H' 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg q),Real.sq_sqrt (by positivity : 0 ≤ (q:ℝ)*(s:ℝ)*lambda (2*(k:ℝ)) p s)] at h
    apply (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr hq : 0<(q:ℝ))).mp
    simpa only [mul_assoc,u] using h

end GS.JointLower

end
end

/-! ## Gilbert.JointLowerBudgetSize -/

@[expose] public section
namespace GS.JointLower
open Set Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def sampleK (q k : ℕ) : ℕ := k+⌈(k:ℝ)/(q:ℝ)⌉₊
def gridM (q:ℕ) (ξ:ℝ) : ℕ := ⌈2*(q:ℝ)/ξ⌉₊+1

lemma sampleK_lower (q k:ℕ) : k≤ sampleK q k := Nat.le_add_right ..

lemma sampleK_extra_bounds {q k:ℕ} (hq:0<q):
    (k:ℝ)/(q:ℝ)≤((sampleK q k-k:ℕ):ℝ) ∧
      ((sampleK q k-k:ℕ):ℝ)<(k:ℝ)/(q:ℝ)+1 := by
  unfold sampleK
  rw [Nat.add_sub_cancel_left]
  have H:=Nat.le_ceil ((k:ℝ)/(q:ℝ))
  have H':=((Nat.ceil_lt_add_one (show 0≤(k:ℝ)/(q:ℝ) by positivity)))
  exact ⟨H,H'⟩

lemma sampleK_upper {q k:ℕ} (hq:0<q):
    (sampleK q k:ℝ)≤(k:ℝ)+(k:ℝ)/q+1 := by
  have H:((⌈(k:ℝ)/(q:ℝ)⌉₊:ℕ):ℝ)<(k:ℝ)/(q:ℝ)+1:=Nat.ceil_lt_add_one (by positivity)
  unfold sampleK
  push_cast
  linarith

lemma sampleK_ratio_bound {q k:ℕ} (hq:0<q) (hk:0<k):
    1≤(sampleK q k:ℝ)/(k:ℝ) ∧ (sampleK q k:ℝ)/(k:ℝ)≤1+1/(q:ℝ)+1/(k:ℝ) := by
  have H:(k:ℝ)≤ sampleK q k:=by exact_mod_cast sampleK_lower q k
  have hkR:(0:ℝ)<k:=by exact_mod_cast hk
  refine ⟨(one_le_div hkR).mpr H,(div_le_iff₀ hkR).mpr ?_⟩
  have h:=sampleK_upper (q:=q) (k:=k) hq
  have he:(1+1/(q:ℝ)+1/(k:ℝ))*(k:ℝ)=(k:ℝ)+(k:ℝ)/q+1:=by
    field_simp [hkR.ne',show (q:ℝ)≠0 by positivity] <;> ring
  rwa [he]

lemma gridM_bounds (q:ℕ) {ξ:ℝ} (hξ:0<ξ):
    0<gridM q ξ ∧ 2*(q:ℝ)/ξ≤(gridM q ξ:ℝ) ∧
      (gridM q ξ:ℝ)≤2*(q:ℝ)/ξ+2 := by
  unfold gridM
  have H:=Nat.le_ceil (2*(q:ℝ)/ξ)
  have H':=((Nat.ceil_lt_add_one (show 0≤2*(q:ℝ)/ξ by positivity)))
  constructor
  · omega
  · push_cast
    constructor<;>linarith

theorem target_eventually_pos (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ i,0<a i) (ha0:Tendsto a atTop (𝓝 0)) {c:ℝ} (hc:0<c):
    ∀ᶠ j in atTop,0<targetK (q j) c (a j):=by
  filter_upwards [target_superpoly q a hq ha ha0 hc 0 2 (by norm_num)] with j H
  norm_num at H
  unfold targetN at H
  push_cast at H
  by_contra! hn
  have hz:targetK (q j) c (a j)=0:=by omega
  rw [hz] at H
  norm_num at H

theorem targetK_superpoly (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,0<a j) (ha0:Tendsto a atTop (𝓝 0)) {c:ℝ} (hc:0<c)
    (R:ℕ) (C:ℝ) (hC:0<C):
    ∀ᶠ j in atTop,C*(q j:ℝ)^R≤(targetK (q j) c (a j):ℝ):=by
  filter_upwards [target_superpoly q a hq ha ha0 hc R (2*C) (by positivity)] with j H
  unfold targetN at H
  push_cast at H
  linarith

theorem targetK_atTop (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,0<a j) (ha0:Tendsto a atTop (𝓝 0)) {c:ℝ} (hc:0<c):
    Tendsto (fun j=>(targetK (q j) c (a j):ℝ)) atTop atTop:=by
  refine Filter.tendsto_atTop.mpr (fun C=>?_ )
  filter_upwards [targetK_superpoly q a hq ha ha0 hc 0 (|C|+1) (by positivity)] with j H
  simp only [pow_zero,mul_one] at H
  linarith [le_abs_self C]

theorem sampleK_ratio_tendsto (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,0<a j) (ha0:Tendsto a atTop (𝓝 0)) {c:ℝ} (hc:0<c):
    Tendsto (fun j=>(sampleK (q j) (targetK (q j) c (a j)):ℝ)/(targetK (q j) c (a j):ℝ)) atTop (𝓝 1):=by
  have qT:Tendsto (fun j=>(q j:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hq
  have hinv1:Tendsto (fun j=>(1:ℝ)/(q j:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop qT
  have hinv2:Tendsto (fun j=>(1:ℝ)/(targetK (q j) c (a j):ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (targetK_atTop q a hq ha ha0 hc)
  have H:Tendsto (fun j=>1+1/(q j:ℝ)+1/(targetK (q j) c (a j):ℝ)) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds.add hinv1).add hinv2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · filter_upwards [hq.eventually (eventually_ge_atTop (1:ℕ)), target_eventually_pos q a hq ha ha0 hc] with j hj hk
    exact (sampleK_ratio_bound (by omega) hk).1
  · filter_upwards [hq.eventually (eventually_ge_atTop (1:ℕ)), target_eventually_pos q a hq ha ha0 hc] with j hj hk
    exact (sampleK_ratio_bound (by omega) hk).2

theorem target_rounded_ratio (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,0<a j) (ha0:Tendsto a atTop (𝓝 0)) {c:ℝ} (hc:0<c):
    Tendsto (fun j=>((targetN (q j) c (a j):ℝ)^(2*a j)-1)/(a j*((q j:ℝ)+1))) atTop (𝓝 c):=by
  have hqR:Tendsto (fun j=>(q j:ℝ)+1) atTop atTop:=tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hq)
  have Hlow:Tendsto (fun j=>c-(c+4)/((q j:ℝ)+1)) atTop (𝓝 c):=by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hqR)
  have Hhigh:Tendsto (fun j=>c-c/((q j:ℝ)+1)) atTop (𝓝 c):=by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hqR)
  have ha1:∀ᶠ j in atTop,2*a j≤1:=by
    filter_upwards [ha0.eventually_lt_const (show 0<(1/2:ℝ) by norm_num)] with j H
    linarith
  have hpos:=target_eventually_pos q a hq ha ha0 hc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Hlow Hhigh
  · filter_upwards [ha1,hpos] with j hj hk
    have H:1≤targetN (q j) c (a j):=by unfold targetN;omega
    have hN:=target_power_bounds (q:=q j) (c:=c) (a:=a j) (Nat.cast_nonneg _) hc (ha j) hj H
    have hp:0<a j*((q j:ℝ)+1):=mul_pos (ha j) (by positivity)
    apply (le_div_iff₀ hp).mpr
    calc
      _=c*a j*q j-4*a j:=by field_simp <;> ring
      _≤_:=hN.1
  · filter_upwards [ha1,hpos] with j hj hk
    have H:1≤targetN (q j) c (a j):=by unfold targetN;omega
    have hN:=target_power_bounds (q:=q j) (c:=c) (a:=a j) (Nat.cast_nonneg _) hc (ha j) hj H
    have hp:0<a j*((q j:ℝ)+1):=mul_pos (ha j) (by positivity)
    apply (div_le_iff₀ hp).mpr
    calc
      _≤c*a j*q j:=hN.2
      _=_:=by field_simp <;> ring
end
end GS.JointLower

end

/-! ## Gilbert.JointLowerBudgetNet -/

@[expose] public section
namespace GS.JointLower
open Set Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def netBudget (q k m M:ℕ) (B ξ:ℝ): ℝ:=
  ((2*(M:ℝ)+1)^q*(k+1))*Real.exp (-(m:ℝ)*ξ^2/(2*((q:ℝ)+B)^2))

def pairBudget (q k m:ℕ):ℝ:=
  2*(m:ℝ)^2*Real.exp (-(3/5:ℝ)*q)/(m-k+1:ℕ)

/-- Finite net budget: the entropy of the actual grid and threshold table
is quadratic, and m≫q^4 suffices with all constants fixed. -/
lemma netBudget_small {q k m:ℕ} {B ξ:ℝ} (hξ:0 < ξ) (hB:0 ≤ B)
    (hq:1 ≤ q) (hBq:B ≤ q) (hk:0 < k) (hkm:k ≤ m)
    (hlog:Real.log (2*(k:ℝ)) ≤ (q:ℝ)/2)
    (hbig:8*(4/ξ+10)/ξ^2*(q:ℝ)^4 ≤ k):
    netBudget q k m (gridM q ξ) B ξ < 1/4:=by
  let M:=gridM q ξ
  let D:ℝ:=4/ξ+5
  have hD:0 < D:=by unfold D;positivity
  have hqR:(1:ℝ) ≤ q:=by exact_mod_cast hq
  have hqp:(0:ℝ) < q:=by linarith
  have hkR:(0:ℝ) < k:=by exact_mod_cast hk
  have hm:0 < (m:ℝ):=by exact_mod_cast (hk.trans_le hkm)
  have hM:=gridM_bounds q hξ
  have hM' :2*(M:ℝ)+1 ≤ D*q:=by
    have Hbound : (M:ℝ) ≤ 2*(q:ℝ)/ξ+2 := hM.2.2
    have E:D*q=4*(q:ℝ)/ξ+5*(q:ℝ):=by dsimp [D];ring
    rw [E]
    have H:=mul_le_mul_of_nonneg_left hqR (show 0 ≤ (5:ℝ) by norm_num)
    calc
      _ ≤ 2*(2*(q:ℝ)/ξ+2)+1:=by linarith only [Hbound]
      _ = 4*(q:ℝ)/ξ+5:=by ring
      _ ≤ _:=add_le_add_right (by linarith only [H]) _
  have hbase:0 < 2*(M:ℝ)+1:=by positivity
  have hlogM:Real.log (2*(M:ℝ)+1) ≤ D*q:=by
    linarith [Real.log_le_sub_one_of_pos hbase,hM']
  have hlogK:Real.log ((k:ℝ)+1) ≤ (q:ℝ)/2:=by
    apply le_trans (Real.log_le_log (by positivity) ?_) hlog
    have H:(1:ℝ) ≤ k:=by exact_mod_cast hk
    linarith
  have hentropy:(q:ℝ)*Real.log (2*(M:ℝ)+1)+Real.log ((k:ℝ)+1) ≤ (D+1)*(q:ℝ)^2:=by
    have H:=mul_le_mul_of_nonneg_left hlogM hqp.le
    nlinarith [mul_nonneg hqp.le (sub_nonneg.mpr hqR)]
  have hden:0 < 2*((q:ℝ)+B)^2:=by positivity
  have hdenUpper:2*((q:ℝ)+B)^2 ≤ 8*(q:ℝ)^2:=by
    have H: (q:ℝ)+B ≤ 2*(q:ℝ):=by linarith
    nlinarith [(sq_le_sq₀ (by positivity : 0 ≤ (q:ℝ)+B) (by positivity : 0 ≤ 2*(q:ℝ))).mpr H]
  have hbudget:(D+5)*(q:ℝ)^2 ≤ (m:ℝ)*ξ^2/(2*((q:ℝ)+B)^2):=by
    apply (le_div_iff₀ hden).mpr
    have H:=mul_le_mul_of_nonneg_left hdenUpper (show 0 ≤ (D+5)*(q:ℝ)^2 by positivity)
    have Hm:(k:ℝ) ≤ m:=by exact_mod_cast hkm
    have hB':8*(D+5)/ξ^2*(q:ℝ)^4 ≤ (m:ℝ):=by
      change 8*((4/ξ+5)+5)/ξ^2*(q:ℝ)^4 ≤ (m:ℝ)
      convert hbig.trans Hm using 2 <;> ring
    have Heq:8*(D+5)/(ξ^2)*(q:ℝ)^4*ξ^2 = (D+5)*(q:ℝ)^2*(8*(q:ℝ)^2):=by
      field_simp [hξ.ne'] <;> ring
    exact H.trans (by rw [←Heq];exact mul_le_mul_of_nonneg_right hB' (sq_nonneg _))
  have he:netBudget q k m M B ξ ≤ Real.exp (-4):=by
    unfold netBudget
    rw [←Real.exp_log hbase,←Real.exp_nat_mul,show (k:ℝ)+1=Real.exp (Real.log ((k:ℝ)+1)) by rw [Real.exp_log (by positivity)],
      ←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    -- cast normalization in the product k+1 as above
    have ht := sub_le_sub hentropy hbudget
    have hq2 := (sq_le_sq₀ (by norm_num:0 ≤ (1:ℝ)) hqp.le).mpr hqR
    calc
      _ = (q:ℝ)*Real.log (2*(M:ℝ)+1)+Real.log ((k:ℝ)+1)-(m:ℝ)*ξ^2/(2*((q:ℝ)+B)^2):=by ring
      _ ≤ (D+1)*(q:ℝ)^2-(D+5)*(q:ℝ)^2:=ht
      _ = -4*(q:ℝ)^2:=by ring
      _ ≤ -4:=by nlinarith [hq2]
  have he4:Real.exp (-4) < (1/4:ℝ):=by
    rw [Real.exp_neg,one_div]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num : 0 < (4:ℝ))).mpr (by linarith [Real.add_one_le_exp (4:ℝ)])
  exact he.trans_lt he4

theorem netBudget_eventually (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ i,0 < a i) (ha0:Tendsto a atTop (𝓝 0)) {c ξ B:ℝ} (hc:0 < c) (hc1:c < 1)
    (hξ:0 < ξ) (hB:0 ≤ B):
    ∀ᶠ j in atTop,netBudget (q j) (targetK (q j) c (a j))
      (sampleK (q j) (targetK (q j) c (a j))) (gridM (q j) ξ) B ξ < 1/4 := by
  have hqR:Tendsto (fun j=> (q j:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hq
  filter_upwards [hq.eventually (eventually_ge_atTop (1:ℕ)),hqR.eventually (eventually_ge_atTop B),
    target_eventually_pos q a hq ha ha0 hc,
    targetK_superpoly q a hq ha ha0 hc 4 (8*(4/ξ+10)/ξ^2) (by positivity)] with j hq1 hBq hk hbig
  have H:=target_log_upper (q:=q j) (c:=c) (a:=a j) (Nat.cast_nonneg _) hc hc1.le (ha j)
    (show 0 < targetN (q j) c (a j) by unfold targetN;omega)
  unfold targetN at H
  push_cast at H
  exact netBudget_small hξ hB hq1 hBq hk (sampleK_lower ..) H hbig

/-- Expurgation error. Oversampling is only k/q rounded upwards, and the
fixed .6q correlation Chernoff exponent beats the exact q/2 log n bound. -/
lemma pairBudget_le {q k:ℕ} (hq:0 < q) (hk:0 < k)
    (hr:(sampleK q k:ℝ)/(k:ℝ) ≤ 2)
    (hlog:Real.log (2*(k:ℝ)) ≤ (q:ℝ)/2):
    pairBudget q k (sampleK q k) ≤ 4*(q:ℝ)*Real.exp (-(q:ℝ)/10):=by
  let m:=sampleK q k
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  have hkR:(0:ℝ) < k:=by exact_mod_cast hk
  have hmR:(0:ℝ) < m:=by exact_mod_cast (hk.trans_le (sampleK_lower q k))
  have hm2:(m:ℝ) ≤ 2*(k:ℝ):=(div_le_iff₀ hkR).mp hr
  have hden0:0 < ((m-k+1:ℕ):ℝ):=by positivity
  have hden:(k:ℝ)/q ≤ ((m-k+1:ℕ):ℝ):=by
    have H: (k:ℝ)/q ≤ ((m-k:ℕ):ℝ):=(sampleK_extra_bounds (q:=q) (k:=k) hq).1
    push_cast
    linarith
  have hkexp:2*(k:ℝ) ≤ Real.exp ((q:ℝ)/2):=by
    rw [←Real.exp_log (show 0 < 2*(k:ℝ) by positivity)]
    exact Real.exp_le_exp.mpr hlog
  have hfactor:2*(m:ℝ)^2/((m-k+1:ℕ):ℝ) ≤ 8*(k:ℝ)*q:=by
    apply (div_le_iff₀ hden0).mpr
    have hs:=(sq_le_sq₀ hmR.le (show 0 ≤ 2*(k:ℝ) by positivity)).mpr hm2
    have H:=mul_le_mul_of_nonneg_left hden (show 0 ≤ 8*(k:ℝ)*q by positivity)
    have he:8*(k:ℝ)*q*((k:ℝ)/q)=8*(k:ℝ)^2:=by field_simp <;> ring
    rw [he] at H
    nlinarith only [hs,H]
  unfold pairBudget
  change 2*(m:ℝ)^2*Real.exp (-(3/5:ℝ)*q)/(m-k+1:ℕ) ≤ _
  rw [mul_div_assoc,show 2*(m:ℝ)^2*(Real.exp (-(3/5:ℝ)*q)/((m-k+1:ℕ):ℝ)) =
    (2*(m:ℝ)^2/((m-k+1:ℕ):ℝ))*Real.exp (-(3/5:ℝ)*q) by ring]
  calc
    _ ≤ 8*(k:ℝ)*q*Real.exp (-(3/5:ℝ)*q):=mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le
    _ ≤ 4*(q:ℝ)*Real.exp ((q:ℝ)/2)*Real.exp (-(3/5:ℝ)*q):=by
      have H:=mul_le_mul_of_nonneg_left hkexp (show 0 ≤ 4*(q:ℝ)*Real.exp (-(3/5:ℝ)*q) by positivity)
      convert H using 1 <;> ring
    _=_:=by rw [mul_assoc,←Real.exp_add]; congr 2;ring

theorem pairBudget_eventually (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ i,0 < a i) (ha0:Tendsto a atTop (𝓝 0)) {c:ℝ} (hc:0 < c) (hc1:c < 1):
    ∀ᶠ j in atTop,pairBudget (q j) (targetK (q j) c (a j))
      (sampleK (q j) (targetK (q j) c (a j))) < 1/4 := by
  have hqR:Tendsto (fun j=> (q j:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hq
  have hT:Tendsto (fun j=> 4*(q j:ℝ)*Real.exp (-(q j:ℝ)/10)) atTop (𝓝 0):=by
    have H: Tendsto (fun x:ℝ=> x*Real.exp (-(x/10))) atTop (𝓝 0):=by
      convert tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/10) (by norm_num) using 1
      funext x
      rw [Real.rpow_one]
      congr 1
      ring
    simpa [mul_assoc,neg_div] using (H.comp hqR).const_mul 4
  filter_upwards [hq.eventually (eventually_ge_atTop (1:ℕ)),target_eventually_pos q a hq ha ha0 hc,
    (sampleK_ratio_tendsto q a hq ha ha0 hc).eventually_lt_const (show (1:ℝ) < 2 by norm_num),
    hT.eventually_lt_const (show 0 < (1/4:ℝ) by norm_num)] with j hq1 hk hr ht
  have H:=target_log_upper (q:=q j) (c:=c) (a:=a j) (Nat.cast_nonneg _) hc hc1.le (ha j)
    (show 0 < targetN (q j) c (a j) by unfold targetN;omega)
  unfold targetN at H
  push_cast at H
  exact (pairBudget_le (by omega) hk hr.le H).trans_lt ht

end
end GS.JointLower

end

/-! ## Gilbert.JointLowerScalarCriteria -/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace GS.JointLower
def gapRatio (c:ℝ):ℝ := (Real.sqrt c)⁻¹-1
def denseXi (c L₀:ℝ):ℝ := gapRatio c/(16*Real.exp L₀)
def denseB (L₀:ℝ):ℝ := Real.sqrt (2*L₀)
def denseShift (n L₀:ℝ) (s:ℕ):ℝ :=
  let t:=Real.sqrt (2*min L₀ (Real.log (n/s)))
  max 0 (t-t⁻¹)
lemma gap_pos {c:ℝ}(hc:0<c)(c1:c<1):0<gapRatio c:=by
  apply sub_pos.mpr
  rw [one_lt_inv₀ (Real.sqrt_pos.mpr hc)]
  nlinarith only [Real.sq_sqrt hc.le,Real.sqrt_nonneg c,c1]
lemma xi_pos {c L₀:ℝ}(hc:0<c)(c1:c<1):0<denseXi c L₀:=div_pos (gap_pos hc c1) (by positivity)
lemma denseShift_bound {L₀ n:ℝ} (L0:0≤L₀) (s:ℕ) : |denseShift n L₀ s|≤denseB L₀:=by
  let t:=Real.sqrt (2*min L₀ (Real.log (n/s)))
  have pt:0≤t:=Real.sqrt_nonneg _
  have tu:t≤denseB L₀:=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  change |max 0 (t-t⁻¹)|≤denseB L₀
  rw [abs_of_nonneg (le_max_left _ _)]
  apply max_le (Real.sqrt_nonneg _);exact (sub_le_self _ (inv_nonneg.mpr pt)).trans tu
/-- Pointwise dense receiver with the correct oversampling normalization.
The exponential envelope is evaluated against the post-deletion denominator n,
whereas the common empirical bound uses all 2m original vectors. -/
theorem dense_scalar {q k m M s:ℕ}{c p L₀:ℝ} (hq:0<q) (hk:0<k) (hs:0<s)(hsk:s≤k)
    (c0:0<c)(c1:c<1)(p1:p<1)
    (power:(2*(k:ℝ))^(2*(1-p))-1≤c*(1-p)*(q:ℝ))
    (Lmax:Real.log ((2*(k:ℝ))/s)≤L₀) (ovs:(m:ℝ)/k≤1+gapRatio c/4) (two:(m:ℝ)/k≤2)
    (mesh:2*(q:ℝ)/M≤denseXi c L₀) :
    ∃ t:ℝ,0<t ∧ 0≤denseShift (2*(k:ℝ)) L₀ s ∧ 0≤lambda (2*(k:ℝ)) p s ∧
    (s:ℝ)*denseShift (2*(k:ℝ)) L₀ s+2*(m:ℝ)*(Real.exp (t^2/2-t*denseShift (2*(k:ℝ)) L₀ s)/(Real.exp 1*t)+denseXi c L₀+2*(q:ℝ)/M)≤Real.sqrt ((q:ℝ)*(s:ℝ)*lambda (2*(k:ℝ)) p s) := by
  let n:=2*(k:ℝ);let L:=Real.log (n/s);let t:=Real.sqrt (2*L);let b:=denseShift n L₀ s;let ρ:=(m:ℝ)/k;let g:=gapRatio c;let ξ:=denseXi c L₀
  have qp:(0:ℝ)<q:=Nat.cast_pos.mpr hq
  have sp:(0:ℝ)<s:=Nat.cast_pos.mpr hs
  have kp:(0:ℝ)<k:=Nat.cast_pos.mpr hk
  have k1:(1:ℝ)≤k:=by exact_mod_cast hk
  have sk:(s:ℝ)≤k:=by exact_mod_cast hsk
  have np:0<n:=by dsimp only [n];positivity
  have n1:1<n:=by dsimp only [n];linarith
  have sN: (s:ℝ)≤n:=by dsimp only [n];linarith
  have Lp:1/2≤L:=by
    have h: (2:ℝ)≤n/s:=(le_div_iff₀ sp).mpr (by dsimp only [n];linarith only [sk])
    exact (by linarith only [Real.log_two_gt_d9] : (1/2:ℝ)≤Real.log 2).trans (Real.log_le_log (by norm_num) h)
  have tpos:0<t:=Real.sqrt_pos.mpr (by linarith)
  have tsq:t^2=2*L:=Real.sq_sqrt (by linarith)
  have t1:1≤t:=by nlinarith only [Lp,tsq,tpos]
  have invt:t⁻¹≤1:=(inv_le_one₀ tpos).mpr t1
  have bb: b=t-t⁻¹:=by change max 0 (_-_) = _; rw [min_eq_right Lmax];exact max_eq_right (by linarith only [invt,t1])
  have cut:=lambda_log_lower n1 p1 sp sN qp c0 power
  have ul:0≤lambda n p s:=(div_nonneg (by linarith only [mul_nonneg sp.le (show 0≤L by linarith)]) (mul_nonneg c0.le qp.le) : 0≤2*(s:ℝ)*L/(c*q)).trans cut
  have g0:0<g:=gap_pos c0 c1
  have ξp:0<ξ:=xi_pos c0 c1
  have R0:0≤ρ:=div_nonneg (Nat.cast_nonneg m) kp.le
  have R1:ρ-1≤g/4:=by linarith only [ovs]
  have R2:ρ≤2:=two
  have data:Real.exp (t^2/2-t*b)/(Real.exp 1*t)=((s:ℝ)/n)/t:=by
    have ti:t*t⁻¹=1:=mul_inv_cancel₀ tpos.ne'
    have z:t^2/2-t*b=1+(-L):=by rw [bb]; nlinarith only [tsq,ti]
    rw [z,Real.exp_add,Real.exp_neg,Real.exp_log (div_pos np sp)];field_simp [tpos.ne',np.ne',sp.ne',(Real.exp_pos 1).ne'] <;> ring
  have rat: n/(s:ℝ)≤Real.exp L₀:=by calc
    _=Real.exp L:= (Real.exp_log (div_pos np sp)).symm
    _≤_:=Real.exp_le_exp.mpr Lmax
  have gdef: 4*Real.exp L₀*ξ=g/4:=by dsimp only [ξ,denseXi,g];field_simp [(Real.exp_pos L₀).ne'] <;> ring
  have ratio:ρ*(n/(s:ℝ))*(ξ+2*(q:ℝ)/M) ≤g/4:=by
    rw [←gdef]
    calc
      _≤(2*Real.exp L₀)*(2*ξ):=mul_le_mul (mul_le_mul R2 rat (div_nonneg np.le sp.le) (by norm_num)) (by linarith only [mesh]) (by positivity) (by positivity)
      _ = _:=by ring
  have excess:(ρ-1)/t≤g/4:=by
    apply (div_le_iff₀ tpos).mpr
    exact R1.trans (by simpa using mul_le_mul_of_nonneg_left t1 (show 0≤g/4 by positivity))
  have main: b+ ρ/t+ρ*(n/(s:ℝ))*(ξ+2*(q:ℝ)/M)≤t/Real.sqrt c:=by
    have S:t*g≥g:=by simpa using mul_le_mul_of_nonneg_right t1 g0.le
    have U: t/Real.sqrt c = t+t*g:=by dsimp only [g,gapRatio];rw [div_eq_mul_inv];ring
    rw [bb,U];rw [sub_div,one_div] at excess;linarith only [excess,ratio,S,g0]
  have Rw:(s:ℝ)*(b+ρ/t+ρ*(n/(s:ℝ))*(ξ+2*(q:ℝ)/M)) = (s:ℝ)*b+2*(m:ℝ)*(((s:ℝ)/n)/t+ξ+2*(q:ℝ)/M):=by dsimp only [ρ,n];field_simp [kp.ne',sp.ne',tpos.ne'] <;> ring
  have maxb : (s:ℝ)*(t/Real.sqrt c)≤Real.sqrt ((q:ℝ)*(s:ℝ)*lambda n p s):=by
    have bound:2*(s:ℝ)*L≤lambda n p s*(c*q):=(div_le_iff₀ (mul_pos c0 qp)).mp cut
    have Cq: (2*(s:ℝ)*L)*(s:ℝ)≤(lambda n p s*(c*q))*s:=mul_le_mul_of_nonneg_right bound sp.le
    apply (Real.le_sqrt (by positivity) (mul_nonneg (mul_nonneg qp.le sp.le) ul)).mpr
    rw [mul_pow,div_pow,Real.sq_sqrt c0.le,tsq]
    apply le_of_mul_le_mul_right (a:=c) _ c0
    calc
      _ = 2*(s:ℝ)*L*s := by field_simp [c0.ne'] <;> ring
      _ ≤ _ := Cq
      _ = _ := by ring
  refine ⟨t,tpos,le_max_left _ _,ul,?_⟩
  change (s:ℝ)*b+2*(m:ℝ)*(Real.exp (t^2/2-t*b)/(Real.exp 1*t)+ξ+2*(q:ℝ)/M) ≤ _
  rw [data,←Rw];exact (mul_le_mul_of_nonneg_left main sp.le).trans maxb
end GS.JointLower

end
end

/-! ## Gilbert.JointLowerSmall -/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace GS.JointLower
/-- Every bounded size eventually passes the genuine pair-coherence bound.
Computed for the target, not the larger sample used for expurgation. -/
theorem all_small (n p:ℕ→ℝ)(nt:Tendsto n atTop atTop)(pt:Tendsto p atTop (𝓝 1))
    (p1:∀ i,p i<1)(s₀:ℕ) :
    ∀ᶠ i in atTop,∀ s∈Finset.Icc 2 s₀,1+(99/100:ℝ)*((s:ℝ)-1)≤lambda (n i) (p i) s := by
  apply (eventually_all_finset (Finset.Icc 2 s₀)).mpr
  intro s hs
  have s2:(2:ℝ)≤ s:=by exact_mod_cast (Finset.mem_Icc.mp hs).1
  have sp:(0:ℝ)<s:=by linarith
  have G:Tendsto (fun i=>2*p i-1) atTop (𝓝 1):=by convert (pt.const_mul 2).sub_const 1 using 1 <;> norm_num
  have T:Tendsto (fun i=>(s:ℝ)^(2*p i-1)) atTop (𝓝 (s:ℝ)):=by simpa [Function.comp_def] using (Real.continuousAt_const_rpow sp.ne').tendsto.comp G
  have ln:Tendsto (fun i=>Real.log (n i)) atTop atTop:=Real.tendsto_log_atTop.comp nt
  have ratio:Tendsto (fun i=>1-Real.log s*(Real.log (n i))⁻¹) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_inv_atTop_zero.comp ln).const_mul (Real.log s))
  have U:Tendsto (fun i=>(s:ℝ)^(2*p i-1)*(1-Real.log s*(Real.log (n i))⁻¹)) atTop (𝓝 (s:ℝ)):=by simpa using T.mul ratio
  have gap:1+(99/100:ℝ)*((s:ℝ)-1)<s:=by linarith
  filter_upwards [(tendsto_order.mp U).1 _ gap,nt.eventually (eventually_ge_atTop (s:ℝ))] with i H ns
  have n1:1<n i:=by linarith
  have ln0:(Real.log (n i))≠0:=(Real.log_pos n1).ne'
  have low:=lambda_power_lower n1 (p1 i) (show 1≤(s:ℝ) by linarith) ns
  have eq:1-Real.log s*(Real.log (n i))⁻¹=Real.log (n i/s)/Real.log (n i):=by
    rw [Real.log_div (by linarith: n i≠0) sp.ne'];field_simp [ln0] <;> ring
  rw [eq] at H;exact H.le.trans low

/-- Assemble the exact disjunction required by the finite stochastic
construction. S is any superset of the indicated intermediate sparse sizes. -/
theorem size_criteria {q k m M s₀:ℕ}{p c L₀:ℝ} (hq:0<q)(hk:0<k)(hp:p<1)(c0:0<c)(c1:c<1)
    (pow:(2*(k:ℝ))^(2*(1-p))-1≤c*(1-p)*(q:ℝ))
    (S:Finset ℕ)(sparse:∀ s:ℕ,2≤ s → s≤k → s₀≤ s → L₀≤Real.log ((2*(k:ℝ))/s) → s∈S)
    (small:∀ s∈Finset.Icc 2 s₀,1+(99/100:ℝ)*((s:ℝ)-1)≤lambda (2*(k:ℝ)) p s)
    (ovs:(m:ℝ)/k≤1+gapRatio c/4)(two:(m:ℝ)/k≤2)(mesh:2*(q:ℝ)/M≤denseXi c L₀):
    ∀ s:ℕ,2≤ s → s≤k →
      1+(99/100:ℝ)*((s:ℝ)-1)≤lambda (2*(k:ℝ)) p s ∨ s∈S ∨
       (∃ t:ℝ,0<t ∧ 0≤denseShift (2*(k:ℝ)) L₀ s ∧ 0≤lambda (2*(k:ℝ)) p s ∧
         (s:ℝ)*denseShift (2*(k:ℝ)) L₀ s+2*(m:ℝ)*(Real.exp (t^2/2-t*denseShift (2*(k:ℝ)) L₀ s)/(Real.exp 1*t)+denseXi c L₀+2*(q:ℝ)/M)≤Real.sqrt ((q:ℝ)*(s:ℝ)*lambda (2*(k:ℝ)) p s)):=by
  intro s h2 sk
  by_cases h:s≤ s₀
  · exact Or.inl (small s (Finset.mem_Icc.mpr ⟨h2,h⟩))
  by_cases l:L₀≤Real.log ((2*(k:ℝ))/s)
  · exact Or.inr (Or.inl (sparse s h2 sk (by omega) l))
  · exact Or.inr (Or.inr (dense_scalar hq hk (by omega) sk c0 c1 hp pow (le_of_not_ge l) ovs two mesh))
end GS.JointLower

end
end

/-! ## Gilbert.JointLowerFinalAux -/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace GS.JointLower
set_option maxHeartbeats 1600000
lemma targetN_tendsto (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,0<a j) (ha0:Tendsto a atTop (𝓝 0)) {c:ℝ} (hc:0<c) :
    Tendsto (fun j=>(targetN (q j) c (a j):ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  have h := target_superpoly q a hq ha ha0 hc 0 (max 1 B) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  filter_upwards [h] with j hj
  exact (le_max_right (1:ℝ) B).trans (by simpa only [pow_zero,mul_one] using hj)

lemma eventual_target_rate (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,0<a j) (ha0:Tendsto a atTop (𝓝 0)) {c ε:ℝ} (hc:0<c) (hc':1-ε<c) :
    ∀ᶠ j in atTop,1-ε ≤ (((targetN (q j) c (a j):ℕ):ℝ)^(2*a j)-1)/(a j*((q j:ℝ)+1)) := by
  have hqR:Tendsto (fun j=>(q j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  have ha' : ∀ᶠ j in atTop,a j<1/2 := ha0.eventually_lt_const (by norm_num)
  have hN : ∀ᶠ j in atTop,1 ≤ (targetN (q j) c (a j):ℝ) :=
    (targetN_tendsto q a hq ha ha0 hc).eventually (eventually_ge_atTop 1)
  have hq' : ∀ᶠ j in atTop, (4+|1-ε|)/(c-(1-ε)) ≤ (q j:ℝ) :=
    hqR.eventually (eventually_ge_atTop _)
  filter_upwards [ha',hN,hq'] with j haj hNj hqj
  have hA := ha j
  have hN1 : 1 ≤ targetN (q j) c (a j) := by exact_mod_cast hNj
  have hq0:0 ≤ (q j:ℝ) := Nat.cast_nonneg _
  have hd:0<(q j:ℝ)+1 := by positivity
  have H := (target_power_bounds hq0 hc hA (by linarith) hN1).1
  have G := (div_le_iff₀ (sub_pos.mpr hc')).mp hqj
  have B : (1-ε)*((q j:ℝ)+1) ≤ c*q j-4 := by nlinarith [le_abs_self (1-ε),G]
  have B' := mul_le_mul_of_nonneg_right B hA.le
  apply (le_div_iff₀ (mul_pos hA hd)).mpr
  nlinarith only [B',H]
end GS.JointLower

end
end

/-! ## Gilbert.JointLowerFinal -/

@[expose] public section
open Set Filter
open scoped Topology BigOperators
noncomputable section
namespace GS.JointLower
set_option maxHeartbeats 2600000

/-- Glue the scalar budget estimates to the actual finite geometric receiver.
The only input still left to discharge is the sparse budget selection. -/
theorem realized_of_sparse_budget (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,a j∈Ioo (0:ℝ) (1/2)) (ha0:Tendsto a atTop (𝓝 0))
    {c:ℝ} (hc:0<c) (hc1:c<1)
    (s₀:ℕ) (L₀:ℝ) (hL₀:0 ≤ L₀) (S:ℕ→Finset ℕ)
    (scope : ∀ᶠ j in atTop,∀ s:ℕ,2 ≤ s → s ≤ targetK (q j) c (a j) → s₀ ≤ s →
      L₀ ≤ Real.log ((2*(targetK (q j) c (a j):ℝ))/s) → s∈S j)
    (large : ∀ᶠ j in atTop,∀ s∈S j,0<s ∧
      1 ≤ lambda (2*(targetK (q j) c (a j):ℝ)) (1-a j) s)
    (sparse : ∀ᶠ j in atTop,
      sparseBudget (q j) (sampleK (q j) (targetK (q j) c (a j))) (S j)
        (fun s=>lambda (2*(targetK (q j) c (a j):ℝ)) (1-a j) s) < 1/4) :
    ∀ᶠ j in atTop,targetN (q j) c (a j)∈equalMassCounts (q j+1) (1-a j) := by
  let k (j:ℕ) := targetK (q j) c (a j)
  let n (j:ℕ) : ℝ := 2*(k j:ℝ)
  let p (j:ℕ) := 1-a j
  let m (j:ℕ) := sampleK (q j) (k j)
  let B := denseB L₀
  let ξ := denseXi c L₀
  let M (j:ℕ) := gridM (q j) ξ
  have haP (j:ℕ) : 0<a j := (ha j).1
  have p1 (j:ℕ) : p j<1 := by dsimp[p];linarith [haP j]
  have pp (j:ℕ) : 1/2<p j := by dsimp[p];linarith [(ha j).2]
  have pt:Tendsto p atTop (𝓝 1) := by simpa [p] using (tendsto_const_nhds (x:=(1:ℝ))).sub ha0
  have ξp:0<ξ := xi_pos hc hc1
  have B0:0 ≤ B := Real.sqrt_nonneg _
  have nt:Tendsto n atTop atTop := by
    have h:=targetN_tendsto q a hq haP ha0 hc
    simpa only [n,k,targetN,Nat.cast_mul,Nat.cast_ofNat] using h
  have small := all_small n p nt pt p1 s₀
  have nb := netBudget_eventually q a hq haP ha0 hc hc1 ξp B0
  have pb := pairBudget_eventually q a hq haP ha0 hc hc1
  have ratio := sampleK_ratio_tendsto q a hq haP ha0 hc
  have ovs := ratio.eventually_lt_const (by linarith [gap_pos hc hc1] : (1:ℝ)<1+gapRatio c/4)
  have two := ratio.eventually_lt_const (by norm_num : (1:ℝ)<2)
  have kp := target_eventually_pos q a hq haP ha0 hc
  filter_upwards [scope,large,sparse,small,nb,pb,ovs,two,kp,hq.eventually (eventually_ge_atTop (1:ℕ))] with j hscope hlarge hsparse hsmall hnb hpb hov htwo hkp hqj
  have hQ : 0<q j := by omega
  have hK : 0<k j := hkp
  have hKM : k j ≤ m j := sampleK_lower _ _
  have hMp : 0<M j := (gridM_bounds _ ξp).1
  have hpow : n j^(2*(1-p j))-1 ≤ c*(1-p j)*(q j:ℝ) := by
    have hN : 1 ≤ targetN (q j) c (a j) := by unfold targetN;omega
    have H := (target_power_bounds (Nat.cast_nonneg (α:=ℝ) (q j)) hc (haP j)
      (by linarith [(ha j).2] : 2*a j ≤ 1) hN).2
    simpa only [n,k,p,sub_sub_cancel,targetN,Nat.cast_mul,Nat.cast_ofNat] using H
  have hmesh : 2*(q j:ℝ)/(M j:ℝ) ≤ ξ := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hMp)).mpr
    have H := (gridM_bounds (q j) ξp).2.1
    exact (div_le_iff₀ ξp).mp H |>.trans_eq (mul_comm _ _)
  have hR : 0<(q j:ℝ)+B := add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hQ) B0
  have hC : ∀ s:ℕ,2 ≤ s→s ≤ k j→1+(99/100:ℝ)*((s:ℝ)-1) ≤ lambda (n j) (p j) s ∨ s∈S j ∨
    (∃ t:ℝ,0<t ∧ 0 ≤ denseShift (n j) L₀ s ∧ 0 ≤ lambda (n j) (p j) s ∧
      (s:ℝ)*denseShift (n j) L₀ s+2*(m j:ℝ)*(Real.exp (t^2/2-t*denseShift (n j) L₀ s)/(Real.exp 1*t)+ξ+2*(q j:ℝ)/(M j:ℝ)) ≤ Real.sqrt ((q j:ℝ)*(s:ℝ)*lambda (n j) (p j) s)) :=
    size_criteria hQ hK (p1 j) hc hc1 hpow (S j) hscope hsmall hov.le htwo.le hmesh
  have hbud : sparseBudget (q j) (m j) (S j) (fun s=>lambda (n j) (p j) s) +
      netBudget (q j) (k j) (m j) (M j) B ξ + pairBudget (q j) (k j) (m j) < 1 := by
    change sparseBudget (q j) (m j) (S j) (fun s=>lambda (n j) (p j) s)<1/4 at hsparse
    change netBudget (q j) (k j) (m j) (M j) B ξ<1/4 at hnb
    change pairBudget (q j) (k j) (m j)<1/4 at hpb
    linarith
  change 2*k j∈equalMassCounts (q j+1) (p j)
  exact finite_joint_lower hQ hK hKM hMp (pp j) (p1 j) (S j) hlarge
    (denseShift (n j) L₀) B ξ (fun i _=>denseShift_bound hL₀ i) hR ξp hbud hC
end GS.JointLower

end
end

/-! ## Gilbert.JointLowerLargeLambda -/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace GS.JointLower
set_option maxHeartbeats 1600000

/-- The chi receiver needs lambda_s≥A in the entire intermediate range.
This scalar proof makes the two ranges s²≤n and s²>n explicit; n merely
has to dominate (A q)², so no delicate relative rate is required. -/
lemma large_lambda_of_bounds {n p s q c A:ℝ}
    (hn:1<n) (hp:3/4 ≤ p) (hp':p<1) (hq:0<q) (hc:0<c) (hc':c ≤ 1)
    (hU:n^(2*(1-p))-1 ≤ c*(1-p)*q)
    (hA:1 ≤ A) (hs:4*A^2 ≤ s) (hsn:2*s ≤ n)
    (hnlarge:(A*q)^2 ≤ n) :
    A ≤ lambda n p s := by
  have hA0:0<A := by linarith
  have hs1:1 ≤ s := by nlinarith
  have hs0:0<s := by linarith
  have hn0:0<n := by linarith
  have hst:s ≤ n := by linarith
  have hL0 : (1/2:ℝ) ≤ Real.log (n/s) :=
    (by linarith [Real.log_two_gt_d9] : (1/2:ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) ((le_div_iff₀ hs0).mpr hsn))
  by_cases H:s^2 ≤ n
  · have Hlog := Real.log_le_log (sq_pos_of_pos hs0) H
    rw [Real.log_pow] at Hlog
    norm_num at Hlog
    have hT:0<Real.log n := Real.log_pos hn
    have hratio : (1/2:ℝ) ≤ Real.log (n/s)/Real.log n := by
      apply (le_div_iff₀ hT).mpr
      rw [Real.log_div hn0.ne' hs0.ne']
      linarith
    have hpow : Real.sqrt s ≤ s^(2*p-1) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
    have hroot : 2*A ≤ Real.sqrt s := (Real.le_sqrt (by positivity) hs0.le).mpr (by nlinarith)
    have h := lambda_power_lower hn hp' hs1 hst
    apply le_trans _ h
    have hm := mul_le_mul (hroot.trans hpow) hratio (by norm_num : (0:ℝ)≤1/2) (Real.rpow_nonneg hs0.le _)
    linarith
  · have hss : A*q ≤ s := (sq_le_sq₀ (mul_nonneg hA0.le hq.le) hs0.le).mp (hnlarge.trans (lt_of_not_ge H).le)
    have h := lambda_log_lower hn hp' hs0 hst hq hc hU
    apply le_trans _ h
    apply (le_div_iff₀ (mul_pos hc hq)).mpr
    have H' := mul_le_mul_of_nonneg_left hc' (mul_nonneg hA0.le hq.le)
    have H'' := mul_le_mul_of_nonneg_left hL0 (show 0 ≤ 2*s by positivity)
    nlinarith only [H',H'',hss]

end GS.JointLower

end
end

/-! ## Gilbert.JointLowerSparseBudget -/

@[expose] public section
namespace GS.JointLower
open Set Filter
open scoped Topology BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

/-- For any c'<1 choose a fixed large chi-square threshold on which the
linear tail lower bound c' u is valid. No asymptotic relation to q is used. -/
theorem tail_fraction_eventually {cp:ℝ} (hcp:0<cp) (hcp1:cp<1):
    ∃ A:ℝ,1≤A∧∀ u:ℝ,A≤u→cp*u≤u-1-Real.log u:=by
  let T:ℝ:=2/(1-cp)
  have hT:0<T:=div_pos (by norm_num) (sub_pos.mpr hcp1)
  let A:ℝ:=max 1 (T*max 0 (Real.log T))
  refine ⟨A,le_max_left _ _,?_⟩
  intro u hu
  have hu1:1≤u:=(le_max_left _ _).trans hu
  have hu0:0<u:=by linarith
  have H:=Real.log_le_sub_one_of_pos (div_pos hu0 hT)
  rw [Real.log_div hu0.ne' hT.ne'] at H
  have hprod:T*Real.log T≤u:=(mul_le_mul_of_nonneg_left (le_max_right _ _) hT.le).trans ((le_max_right _ _).trans hu)
  have hlog:Real.log T≤u/T:=(le_div_iff₀ hT).mpr (by rwa [mul_comm])
  have he:u/T=(1-cp)*u/2:=by unfold T;field_simp [sub_ne_zero.mpr hcp1.ne'] <;> ring
  rw [he] at H hlog
  linarith

/-- Actual sparse support cardinality set from the final joint proof. -/
def sparseSizes (k:ℕ) (L0:ℝ) (s0:ℕ):Finset ℕ:=
  (Finset.Icc 2 k).filter (fun s=>s0≤ s ∧ L0≤Real.log ((2*(k:ℝ))/(s:ℝ)))

def sparseBudgetTerm (q m n:ℕ) (p:ℝ) (s:ℕ):ℝ:=
  ((m.choose s:ℝ)*2^s)*Real.exp (-(q:ℝ)*(lambda (n:ℝ) p (s:ℝ)-1-Real.log (lambda (n:ℝ) p (s:ℝ)))/2)

/-- Exact word-count entropy uses the oversampled m, not the target k.
A fixed slack in the chi tail absorbs that oversampling and leaves exp(-3s). -/
theorem sparse_budget_term_bound (q k m s:ℕ) (p c cp:ℝ)
    (hq:0<q) (hk:0<k) (hm:1≤(m:ℝ)/(k:ℝ)) (hm2:(m:ℝ)/(k:ℝ)≤2)
    (hs:0<s) (hc:0<c) (hcp:0<cp)
    (hli:0≤Real.log (2*(k:ℝ)/(s:ℝ)))
    (hgap:5≤(cp/c-1)*Real.log (2*(k:ℝ)/(s:ℝ)))
    (hLam:2*(s:ℝ)*Real.log (2*(k:ℝ)/(s:ℝ))/(c*(q:ℝ))≤lambda (2*(k:ℝ)) p (s:ℝ))
    (hTail:cp*lambda (2*(k:ℝ)) p (s:ℝ)≤lambda (2*(k:ℝ)) p (s:ℝ)-1-Real.log (lambda (2*(k:ℝ)) p (s:ℝ))):
    sparseBudgetTerm q m (2*k) p s≤Real.exp (-3*(s:ℝ)):=by
  have hqR:0<(q:ℝ):=Nat.cast_pos.mpr hq
  have hkR:0<(k:ℝ):=Nat.cast_pos.mpr hk
  have hsR:0<(s:ℝ):=Nat.cast_pos.mpr hs
  have hmR:0<(m:ℝ):=by
    have H : (k:ℝ) ≤ (m:ℝ) :=(one_le_div hkR).mp hm
    linarith
  have hmN : 0 < m :=Nat.cast_pos.mp hmR
  let L:=Real.log (2*(k:ℝ)/(s:ℝ))
  let u:=lambda (2*(k:ℝ)) p (s:ℝ)
  have hmLog:Real.log ((m:ℝ)/(k:ℝ))≤1:=by
    have H:=Real.log_le_sub_one_of_pos (div_pos hmR hkR)
    linarith
  have hlogs:Real.log (2*(m:ℝ)/(s:ℝ))=L+Real.log ((m:ℝ)/(k:ℝ)):=by
    unfold L
    rw [←Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp [hkR.ne',hsR.ne'] <;> ring
  have hLog:Real.log (2*(m:ℝ)/(s:ℝ))≤L+1:=by linarith
  have hL:u*(c*(q:ℝ))≥2*(s:ℝ)*L:=(div_le_iff₀ (mul_pos hc hqR)).mp hLam
  have H1:(cp/c)*((s:ℝ)*L)≤(q:ℝ)*(cp*u)/2:=by
    have H:=mul_le_mul_of_nonneg_left hL (show 0≤cp/(2*c) by positivity)
    convert H using 1 <;> field_simp [hc.ne'] <;> ring
  have H2: (q:ℝ)*(cp*u)/2≤(q:ℝ)*(u-1-Real.log u)/2:=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTail hqR.le) (by norm_num)
  have Hgap:(s:ℝ)*5≤(s:ℝ)*((cp/c-1)*L):=mul_le_mul_of_nonneg_left hgap hsR.le
  have Hcount:(s:ℝ)*(1+Real.log (2*(m:ℝ)/(s:ℝ)))≤(s:ℝ)*(2+L):=
    mul_le_mul_of_nonneg_left (by linarith) hsR.le
  unfold sparseBudgetTerm
  push_cast
  apply (mul_le_mul_of_nonneg_right (Signs.signed_choices_le m s hs hmN) (Real.exp_pos _).le).trans
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  change (s:ℝ)*(1+Real.log (2*(m:ℝ)/(s:ℝ))) + -(q:ℝ)*(u-1-Real.log u)/2 ≤ _
  nlinarith only [H1,H2,Hgap,Hcount]

theorem exp_neg_three_le_eighth (s:ℕ):Real.exp (-3*(s:ℝ))≤(1/8:ℝ)^s:=by
  have H:2≤Real.exp 1:=by linarith [Real.add_one_le_exp (1:ℝ)]
  have H3:8≤Real.exp 3:=by
    have He:Real.exp (3:ℝ)=(Real.exp 1)^3:=by
      rw [show (3:ℝ)=(3:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
    rw [He]
    rw [show (8:ℝ)=2^3 by norm_num]
    exact pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) H 3
  have Hinv:Real.exp (-3)≤1/8:=by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr H3
  rw [show -3*(s:ℝ)=(s:ℝ)*(-3) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Hinv _

theorem finite_positive_geometric_budget (S:Finset ℕ) (h0:0∉S):
    (∑ s∈S,(1/8:ℝ)^s)<1/4:=by
  let r:ℝ:=1/8
  have hr0:0≤r:=by norm_num [r]
  have hr1:r<1:=by norm_num [r]
  have H:∑ s∈insert 0 S,r^s≤∑' s:ℕ,r^s:=
    (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun i _=>pow_nonneg hr0 _)
  rw [tsum_geometric_of_lt_one hr0 hr1,Finset.sum_insert h0,pow_zero] at H
  change (∑ s∈S,r^s)<1/4
  norm_num [r] at H
  linarith
/-- Joint q→∞, a→0^+ sparse receiver budget. There is no assumed relation
between the speed of either limit. All cardinalities in the exact sparse set
are uniformly admissible; the oversampled signed count has total cost <1/4. -/
theorem sparse_budget_eventually {c:ℝ} (hc:0<c) (hc1:c<1):
    ∃ L0:ℝ,1≤L0∧∃ s0:ℕ,2≤ s0∧
      ∀ (q:ℕ→ℕ) (a:ℕ→ℝ),Tendsto q atTop atTop→(∀ j,0<a j)→Tendsto a atTop (𝓝 0)→
      ∀ᶠ j in atTop,
        (∀ s∈sparseSizes (targetK (q j) c (a j)) L0 s0,0<s∧
          1≤lambda (2*(targetK (q j) c (a j):ℝ)) (1-a j) (s:ℝ)) ∧
        (∑ s∈sparseSizes (targetK (q j) c (a j)) L0 s0,
          sparseBudgetTerm (q j) (sampleK (q j) (targetK (q j) c (a j)))
            (2*targetK (q j) c (a j)) (1-a j) s)<1/4:=by
  let cp:ℝ:=(1+c)/2
  have hcp:0<cp:=by dsimp [cp];linarith
  have hcp1:cp<1:=by dsimp [cp];linarith
  have hc_cp:c<cp:=by dsimp [cp];linarith
  obtain ⟨A,hA,hTail⟩:=tail_fraction_eventually hcp hcp1
  let delta:ℝ:=cp/c-1
  have hdelta:0<delta:=sub_pos.mpr ((one_lt_div hc).mpr hc_cp)
  let L0:ℝ:=max 1 (5/delta)
  let s0:ℕ:=max 2 ⌈4*A^2⌉₊
  have hL0:1≤L0:=le_max_left _ _
  have hs0:2≤ s0:=le_max_left _ _
  have hA0:0<A:=by linarith
  have hLgap:5≤delta*L0:=by
    have H:5/delta≤L0:=le_max_right _ _
    exact (by simpa [mul_comm] using (div_le_iff₀ hdelta).mp H)
  have hSlarge:4*A^2≤(s0:ℝ):=(Nat.le_ceil (4*A^2)).trans
    (by exact_mod_cast (show ⌈4*A^2⌉₊≤ s0 from le_max_right _ _))
  refine ⟨L0,hL0,s0,hs0,?_⟩
  intro q a hq ha ha0
  have hbig:=target_superpoly q a hq ha ha0 hc 2 (A^2) (by positivity)
  have ha4:=ha0.eventually_lt_const (show (0:ℝ)<1/4 by norm_num)
  have hq1:=hq.eventually (eventually_ge_atTop (1:ℕ))
  have hpos:=target_eventually_pos q a hq ha ha0 hc
  have htwo:∀ᶠ j in atTop,(sampleK (q j) (targetK (q j) c (a j)):ℝ)/(targetK (q j) c (a j):ℝ)<2:=
    (sampleK_ratio_tendsto q a hq ha ha0 hc).eventually_lt_const (by norm_num)
  filter_upwards [hbig,ha4,hq1,hpos,htwo] with j hjbig hja hjq hjk hjtwo
  let k:ℕ:=targetK (q j) c (a j)
  let n:ℝ:=2*(k:ℝ)
  let m:ℕ:=sampleK (q j) k
  let p:ℝ:=1-a j
  let S:Finset ℕ:=sparseSizes k L0 s0
  have hqN:0<q j:=by omega
  have hqR:0<(q j:ℝ):=Nat.cast_pos.mpr hqN
  have hk:0<k:=hjk
  have hkR:0<(k:ℝ):=Nat.cast_pos.mpr hk
  have hn:1<n:=by
    have H:(1:ℝ)≤k:=by exact_mod_cast (show 1≤k by omega)
    dsimp [n];linarith
  have hp:3/4≤p:=by dsimp [p];linarith
  have hp1:p<1:=by dsimp [p];linarith [ha j]
  have hN:1≤targetN (q j) c (a j):=by unfold targetN;change 1≤2*k;omega
  have hU:n^(2*(1-p))-1≤c*(1-p)*(q j:ℝ):=by
    have H:=(target_power_bounds (Nat.cast_nonneg (α:=ℝ) (q j)) hc (ha j) (by linarith : 2*a j≤1) hN).2
    simpa only [n,k,p,sub_sub_cancel,targetN,Nat.cast_mul,Nat.cast_ofNat] using H
  have hnlarge:(A*(q j:ℝ))^2≤n:=by
    have H:A^2*(q j:ℝ)^2≤n:=by simpa only [n,k,targetN,Nat.cast_mul,Nat.cast_ofNat] using hjbig
    simpa only [mul_pow] using H
  have hm:1≤(m:ℝ)/(k:ℝ):=(sampleK_ratio_bound hqN hk).1
  have hm2:(m:ℝ)/(k:ℝ)≤2:=hjtwo.le
  have member:∀ s∈S,2≤ s∧s≤k∧s0≤ s∧L0≤Real.log (n/(s:ℝ)):=by
    intro s hs
    have h:=Finset.mem_filter.mp hs
    exact ⟨(Finset.mem_Icc.mp h.1).1,(Finset.mem_Icc.mp h.1).2,h.2.1,h.2.2⟩
  have large:∀ s∈S,0<s∧A≤lambda n p (s:ℝ):=by
    intro s hs
    obtain ⟨hs2,hsk,hs0',hLs⟩:=member s hs
    have hsN:0<s:=by omega
    have hss:4*A^2≤(s:ℝ):=hSlarge.trans (by exact_mod_cast hs0')
    have hsn:2*(s:ℝ)≤n:=mul_le_mul_of_nonneg_left (by exact_mod_cast hsk) (by norm_num)
    exact ⟨hsN,large_lambda_of_bounds hn hp hp1 hqR hc hc1.le hU hA hss hsn hnlarge⟩
  have hTerm:∀ s∈S,sparseBudgetTerm (q j) m (2*k) p s≤(1/8:ℝ)^s:=by
    intro s hs
    obtain ⟨hs2,hsk,hs0',hLs⟩:=member s hs
    obtain ⟨hsN,hLamA⟩:=large s hs
    have hsR:0<(s:ℝ):=Nat.cast_pos.mpr hsN
    have hsn:(s:ℝ)≤n:=by
      have H:(s:ℝ)≤k:=by exact_mod_cast hsk
      dsimp [n];linarith
    have hGap:5≤(cp/c-1)*Real.log (n/(s:ℝ)):=
      hLgap.trans (mul_le_mul_of_nonneg_left hLs hdelta.le)
    have hLower:=lambda_log_lower hn hp1 hsR hsn hqR hc hU
    have hTail' := hTail _ hLamA
    exact (sparse_budget_term_bound (q j) k m s p c cp hqN hk hm hm2 hsN hc hcp
      (by linarith [hL0,hLs]) hGap hLower hTail').trans (exp_neg_three_le_eighth s)
  have hzero:0∉S:=fun H=>by linarith [(member 0 H).1]
  have hsum:(∑ s∈S,sparseBudgetTerm (q j) m (2*k) p s)<1/4:=
    (Finset.sum_le_sum hTerm).trans_lt (finite_positive_geometric_budget S hzero)
  exact ⟨fun s hs=>⟨(large s hs).1,hA.trans (large s hs).2⟩,hsum⟩
end
end GS.JointLower

end

/-! ## Gilbert.JointLowerActual -/

@[expose] public section
open Set Filter
open scoped Topology BigOperators
noncomputable section
namespace GS.JointLower
/-- Actual Gilbert-Steiner stars attain the joint sharp lower asymptotic,
uniformly along every q→∞ and every a→0 through (0,1/2), with no
restriction on relative speed. All scalar and stochastic premises of the
finite receiver are proved in the imported modules. -/
theorem actual_target_realized (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,a j∈Ioo (0:ℝ) (1/2)) (ha0:Tendsto a atTop (𝓝 0))
    (c:ℝ) (hc:0<c) (hc1:c<1) :
    ∀ᶠ j in atTop,targetN (q j) c (a j)∈equalMassCounts (q j+1) (1-a j) := by
  classical
  obtain ⟨L₀,hL₀,s₀,hs₀,H⟩ := sparse_budget_eventually hc hc1
  let S (j:ℕ) := sparseSizes (targetK (q j) c (a j)) L₀ s₀
  have h := H q a hq (fun j=>(ha j).1) ha0
  apply realized_of_sparse_budget q a hq ha ha0 hc hc1 s₀ L₀ (by linarith) S
  · exact Eventually.of_forall (fun j s hs hsk h0 hL=>Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs,hsk⟩,h0,hL⟩)
  · exact h.mono fun j hx=>hx.1
  · exact h.mono fun j hx=>by simpa only [S,sparseBudget,sparseBudgetTerm,Nat.cast_mul,Nat.cast_ofNat] using hx.2
-- Auxiliary axiom audit in scripts/auxiliary.json
end GS.JointLower

end
end

/-! ## Gilbert.MainResult -/

@[expose] public section
noncomputable section
namespace GS
/-- An actual star optimizes against all finite competitors at the chosen
rounded cardinality uniformly in the two parameters. -/
theorem joint_realizations : JointRate.targetRealized := JointLower.actual_target_realized
/-- All components of Theorem 1.2 with admissible exponents at every index. -/
theorem theorem_1_2_admissible : jointTarget := JointRate.of_target_realized joint_realizations
/-- Theorem 1.2 of Version 2. The limits are joint with no relation
between the rates. A finite number of inadmissible initial exponents is harmless. -/
theorem theorem_1_2 : fullJointStatement := all_joint_sequences theorem_1_2_admissible
/-- The direct consequence concerning arbitrary optimal branching degrees. -/
theorem unrestricted_branch_exponential_lower :
    ∀ ε:ℝ,0<ε → ∀ᶠ d:ℕ in Filter.atTop,∃ p∈Set.Ioo (1/2:ℝ) 1,∃ n∈branchDegrees d p,
      Real.exp ((1/2-ε)*(d:ℝ)) ≤ (n:ℝ) :=
  exponential_branch_witnesses_of_joint theorem_1_2
end GS

end
end
