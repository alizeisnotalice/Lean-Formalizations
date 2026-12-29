module
public import R532.ActualParabolaDecoupling
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set FourierTransform Finset
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

/-- The localized CFJLZ strip and horizontal cap, at parameter scale r=L⁻¹. -/
def localizedCap (R Q r c:ℝ):Set Plane:=
  {x | |x 0| ≤ 1/4  ∧  |x 1-(x 0)^2| ≤ Q*r^2  ∧  |x 0-c| ≤ R*r}

def localizedAperture (R Q:ℝ):ℝ:=(2*R+1)+Q+(2*R+1)^2

def capBucket (n:ℕ)(u:ℝ):ℕ:=Nat.floor ((u+1/2)/gridWidth 1 n)

/-- At every dyadic scale the actual support-coordinate belongs to a
fixed grid bucket in [-1/2,1/2]. -/
theorem capBucket_bound (n:ℕ){u:ℝ}(hu:|u| ≤ 1/4):
    capBucket n u < 2^n ∧ 
      |u-gridCenter (-1/2) 1 n (capBucket n u)| ≤ gridWidth 1 n:=by
  have hr:=gridWidth_pos (show 0 <(1:ℝ) by norm_num) n
  have ha:=abs_le.mp hu
  let t:ℝ:=(u+1/2)/gridWidth 1 n
  have ht:0 ≤ t:=div_nonneg (by linarith [ha.1]) hr.le
  have hlo:(capBucket n u:ℝ) ≤ t:=Nat.floor_le ht
  have hhi:t<(capBucket n u:ℝ)+1:=Nat.lt_floor_add_one t
  have hpow:(2:ℝ)^n*gridWidth 1 n=1:=by
    unfold gridWidth; field_simp
  constructor
  · have htg:t<(2:ℝ)^n:=by
      apply (div_lt_iff₀ hr).mpr
      rw [hpow]
      linarith [ha.2]
    exact_mod_cast (hlo.trans_lt htg)
  · have h₁: (capBucket n u:ℝ)*gridWidth 1 n ≤ u+1/2:=
      (le_div_iff₀ hr).mp hlo
    have h₂: u+1/2<((capBucket n u:ℝ)+1)*gridWidth 1 n:=
      (div_lt_iff₀ hr).mp hhi
    unfold gridCenter
    rw [abs_le]
    constructor <;> nlinarith

/-- A nonempty irregular cap with any chosen support point lies inside
a single enlarged tangent cap. No horizontal Fourier projection or
additional smooth cap decomposition is needed. -/
theorem localizedCap_subset_bucket {R Q r c d:ℝ}(hR:0 ≤ R)(hQ:0 ≤ Q)(hr:0 <r)
    {z:Plane}(hz:z ∈ localizedCap R Q r c)(hd:|z 0-d| ≤ r):
    localizedCap R Q r c ⊆ tangentCap (localizedAperture R Q) d r:=by
  intro x hx
  rcases hz with ⟨hz₁,hz₂,hz₃⟩
  rcases hx with ⟨hx₁,hx₂,hx₃⟩
  have hz':|c-d| ≤ (R+1)*r:=by
    have e:c-d=-(z 0-c)+(z 0-d):=by ring
    rw [e]
    calc
      _  ≤  |-(z 0-c)|+|z 0-d|:=abs_add_le _ _
      _  ≤  R*r+r:=by rw [abs_neg]; exact add_le_add hz₃ hd
      _ = _:=by ring
  have hxd:|x 0-d| ≤ (2*R+1)*r:=by
    have e:x 0-d=(x 0-c)+(c-d):=by ring
    rw [e]
    calc
      _  ≤  |x 0-c|+|c-d|:=abs_add_le _ _
      _  ≤  R*r+(R+1)*r:=add_le_add hx₃ hz'
      _ = _:=by ring
  have hcap:0 ≤ localizedAperture R Q:=by unfold localizedAperture; positivity
  constructor
  · apply hxd.trans
    unfold localizedAperture
    nlinarith [mul_nonneg hQ hr.le,mul_nonneg (sq_nonneg (2*R+1)) hr.le]
  · have e:x 1-2*d*x 0+d^2=(x 1-(x 0)^2)+(x 0-d)^2:=by ring
    rw [e]
    have hsq:(x 0-d)^2 ≤ (2*R+1)^2*r^2:=by
      rw [←sq_abs (x 0-d),←mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hxd _
    calc
      _  ≤  |x 1-(x 0)^2|+|(x 0-d)^2|:=abs_add_le _ _
      _  ≤  Q*r^2+(2*R+1)^2*r^2:=by rw [abs_of_nonneg (sq_nonneg (x 0-d))]; exact add_le_add hx₂ hsq
      _  ≤  _:=by unfold localizedAperture; nlinarith [mul_nonneg (show 0 ≤ 2*R+1 by linarith) (sq_nonneg r)]

/-- Genuine spacing cardinality for arbitrary finite sets of real cap centers. -/
theorem real_separated_card {ι:Type*}(s:Finset ι)(c:ι → ℝ){a b δ:ℝ}
    (hδ:0 <δ){B:ℕ}(hB:b-a ≤ δ*(B:ℝ))
    (hI:∀i ∈ s,a ≤ c i ∧ c i ≤ b)
    (hsep:∀i ∈ s,∀j ∈ s,i ≠ j → δ ≤ |c i-c j|):
    s.card ≤ B+1:=by
  classical
  let p:=fun i=>Nat.floor ((c i-a)/δ)
  have hmaps: Set.MapsTo p (s:Set ι) (Finset.range (B+1):Set ℕ):=by
    intro i hi
    have h:=hI i hi
    have hnon:0 ≤ (c i-a)/δ:=div_nonneg (by linarith [h.1]) hδ.le
    have ht:(c i-a)/δ ≤ (B:ℝ):=(div_le_iff₀ hδ).2 (by nlinarith [h.2])
    have hf:(p i:ℝ) ≤ (B:ℝ):=(Nat.floor_le hnon).trans ht
    have hh:p i ≤ B:=by exact_mod_cast hf
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hh)
  have hinj:Set.InjOn p (s:Set ι):=by
    intro i hi j hj he
    by_contra hn
    have h₁:0 ≤ (c i-a)/δ:=div_nonneg (by linarith [(hI i hi).1]) hδ.le
    have h₂:0 ≤ (c j-a)/δ:=div_nonneg (by linarith [(hI j hj).1]) hδ.le
    have il:(p i:ℝ) ≤ (c i-a)/δ:=Nat.floor_le h₁
    have iu:(c i-a)/δ<(p i:ℝ)+1:=Nat.lt_floor_add_one _
    have jl:(p j:ℝ) ≤ (c j-a)/δ:=Nat.floor_le h₂
    have ju:(c j-a)/δ<(p j:ℝ)+1:=Nat.lt_floor_add_one _
    have hlt:|c i-c j| <δ:=by
      rw [abs_lt]
      rw [he] at il iu
      have h₁':((c i-a)/δ)-((c j-a)/δ)<1:=by linarith
      have h₂':((c j-a)/δ)-((c i-a)/δ)<1:=by linarith
      rw [←sub_div] at h₁' h₂'
      have h₁'':c i-c j<δ:=by have hh:=(div_lt_iff₀ hδ).mp h₁'; linarith
      have h₂'':c j-c i<δ:=by have hh:=(div_lt_iff₀ hδ).mp h₂'; linarith
      exact ⟨by linarith,h₁''⟩
    exact (not_lt_of_ge (hsep i hi j hj hn)) hlt
  simpa using Finset.card_le_card_of_injOn p hmaps hinj

theorem forwardFreq_nonempty {f:Packet}(hf:f ≠ 0):
    ∃ x:Plane,𝓕 f x ≠ 0:=by
  by_contra! h
  have he:(𝓕 f:Packet)=0:=by ext x; exact h x
  have hi:=congrArg (fun g:Packet=>(𝓕⁻ g:Packet)) he
  exact hf (by simpa using hi)

theorem forwardFreq_sum {ι:Type*}(s:Finset ι)(f:ι → Packet)(T:Set Plane)
    (h:∀i ∈ s,Function.support (fun x:Plane=>𝓕 (f i) x) ⊆ T):
    Function.support (fun x:Plane=>𝓕 (∑i ∈ s,f i) x) ⊆ T:=by
  intro x hx
  by_contra hn
  apply hx
  simp only [FourierTransform.fourier_sum,SchwartzMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  by_contra hh
  exact hn (h i hi hh)

end
end R532.Decoupling
