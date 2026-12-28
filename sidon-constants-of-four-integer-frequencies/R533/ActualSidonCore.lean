module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

@[expose] public section
namespace R533.Actual
open Real MeasureTheory Set Metric Finset
open scoped BigOperators ENNReal ComplexConjugate
noncomputable section

/-- Actual Laurent polynomial evaluation of integer characters. -/
def evalLaurent {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ)(z:ℂ):ℂ:=∑i,a i * z^(n i)

def coefficientMass {m:ℕ}(a:Fin m→ℂ):ℝ:=∑i,‖a i‖

def unitCircle:Set ℂ:= {z|‖z‖=1}

def laurentBound {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ)(M:ℝ):Prop:=
  ∀z:ℂ,‖z‖=1→‖evalLaurent n a z‖≤M

def sidonBound {m:ℕ}(n:Fin m→ℤ)(C:ℝ):Prop:=
  ∀a:Fin m→ℂ,∀M:ℝ,laurentBound n a M→coefficientMass a≤C*M

def circleNorm {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ):ℝ:=
  sSup ((fun z:ℂ=>‖evalLaurent n a z‖) '' unitCircle)

def sidonConstant {m:ℕ}(n:Fin m→ℤ):ℝ:=sInf {C|sidonBound n C}

theorem unitCircle_eq_sphere:unitCircle=sphere (0:ℂ) 1:=by
  ext z; simp[unitCircle,mem_sphere,dist_zero_right]

theorem evalLaurent_continuousOn {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ):
    ContinuousOn (evalLaurent n a) unitCircle:=by
  unfold evalLaurent
  apply continuousOn_finsetSum _ fun i _=>?_
  apply continuousOn_const.mul
  refine (continuousOn_zpow₀ (n i)).mono ?_
  intro z hz
  have h:‖z‖=1:=hz
  have hn:z≠0:=by
    intro h0
    simp[h0] at h
  simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hn

theorem circleNorm_greatest {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ):
    IsGreatest ((fun z:ℂ=>‖evalLaurent n a z‖) '' unitCircle) (circleNorm n a):=by
  have hC:IsCompact unitCircle:=by rw[unitCircle_eq_sphere];exact isCompact_sphere _ _
  have hN:unitCircle.Nonempty:=⟨1,by simp[unitCircle]⟩
  obtain ⟨z,hz,hmax⟩:=hC.exists_isMaxOn hN (evalLaurent_continuousOn n a).norm
  have H:IsGreatest ((fun z:ℂ=>‖evalLaurent n a z‖) '' unitCircle) ‖evalLaurent n a z‖:=
    ⟨⟨z,hz,rfl⟩,by
      intro y hy
      obtain ⟨w,hw,he⟩:=hy
      rw[←he]
      exact hmax hw⟩
  rw[circleNorm,H.csSup_eq]
  exact H

theorem circleNorm_attain {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ):
    ∃z:ℂ,‖z‖=1∧‖evalLaurent n a z‖=circleNorm n a:=
  (circleNorm_greatest n a).1

theorem circleNorm_bound {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ):
    laurentBound n a (circleNorm n a):=fun z hz=>
  (circleNorm_greatest n a).2 ⟨z,hz,rfl⟩

theorem circleNorm_le_of_bound {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ){M:ℝ}
    (h:laurentBound n a M):circleNorm n a≤M:=by
  obtain ⟨z,hz,he⟩:=circleNorm_attain n a
  rw[←he]
  exact h z hz

theorem circleNorm_nonneg {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ):0≤circleNorm n a:=
  (norm_nonneg _).trans (circleNorm_bound n a 1 norm_one)

theorem evalLaurent_triangle {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ){z:ℂ}(hz:‖z‖=1):
    ‖evalLaurent n a z‖≤coefficientMass a :=by
  unfold evalLaurent coefficientMass
  exact (norm_sum_le _ _).trans_eq (by simp[norm_mul,norm_zpow,hz])

instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

/-- A genuine Haar-integrable polynomial, with the actual integer
characters of the additive circle. -/
def haarLaurent {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ)(t:AddCircle (1:ℝ)):ℂ:=
  ∑i,a i * AddCircle.fourier (n i) t

theorem haarLaurent_toCircle {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ)(t:AddCircle (1:ℝ)):
    haarLaurent n a t=evalLaurent n a (AddCircle.toCircle t):=by
  unfold haarLaurent evalLaurent
  simp only [AddCircle.fourier_apply,AddCircle.toCircle_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1

theorem haarLaurent_continuous {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ):
    Continuous (haarLaurent n a):=by
  unfold haarLaurent
  exact continuous_finsetSum _ fun i _=>continuous_const.mul (AddCircle.fourier (n i)).continuous

theorem haarLaurent_coefficient {m:ℕ}(n:Fin m→ℤ)(hn:Function.Injective n)
    (a:Fin m→ℂ)(j:Fin m):
    AddCircle.fourierCoeff (haarLaurent n a) (n j)=a j :=by
  classical
  have hfun:haarLaurent n a=∑i:Fin m,fun t:AddCircle (1:ℝ)=>a i * AddCircle.fourier (n i) t:=by
    funext t
    simp[haarLaurent]
  rw[hfun,AddCircle.fourierCoeff_sum]
  · rw[Finset.sum_apply]
    simp_rw[AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_fourier,Pi.single_apply]
    simp [hn.eq_iff,eq_comm,Finset.sum_ite_eq']
  · intro i _
    exact (continuous_const.mul (AddCircle.fourier (T:=(1:ℝ)) (n i)).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem coefficient_le_bound {m:ℕ}(n:Fin m→ℤ)(hn:Function.Injective n)
    (a:Fin m→ℂ){M:ℝ}(h:laurentBound n a M)(i:Fin m):‖a i‖≤M:=by
  rw[←haarLaurent_coefficient n hn a i,AddCircle.fourierCoeff]
  have H(t:AddCircle (1:ℝ)):‖AddCircle.fourier (-(n i)) t • haarLaurent n a t‖≤M:=by
    rw[norm_smul,AddCircle.fourier_apply,Circle.norm_coe,one_mul,haarLaurent_toCircle]
    exact h _ (Circle.norm_coe _)
  have hI:=MeasureTheory.norm_integral_le_of_norm_le_const (μ:=@AddCircle.haarAddCircle (1:ℝ) _) (Filter.Eventually.of_forall H)
  simpa using hI

theorem cardinal_sidonBound {m:ℕ}(n:Fin m→ℤ)(hn:Function.Injective n):
    sidonBound n (m:ℝ):=by
  intro a M h
  unfold coefficientMass
  calc
    _≤∑_i:Fin m,M:=Finset.sum_le_sum fun i _=>coefficient_le_bound n hn a h i
    _=(m:ℝ)*M:=by simp

theorem sidonBound_one_le {m:ℕ}(hm:0<m)(n:Fin m→ℤ){C:ℝ}(h:sidonBound n C):1≤C:=by
  let j:Fin m:=⟨0,hm⟩
  let a:Fin m→ℂ:=fun i=>if i=j then 1 else 0
  have hP:laurentBound n a 1:=by
    intro z hz
    simp[evalLaurent,a,Finset.sum_ite_eq',norm_zpow,hz]
  have hmass:coefficientMass a=1:=by
    unfold coefficientMass
    have he (i:Fin m):‖a i‖=(if i=j then (1:ℝ) else 0):=by
      by_cases h:i=j <;> simp[a,h]
    simp_rw[he]
    simp
  have H:=h a 1 hP
  rw[hmass,mul_one] at H
  exact H

theorem sidonBound_set_closed {m:ℕ}(n:Fin m→ℤ):IsClosed {C:ℝ|sidonBound n C}:=by
  have he:{C:ℝ|sidonBound n C}=⋂a:Fin m→ℂ,⋂M:ℝ,⋂_h:laurentBound n a M,
      {C:ℝ|coefficientMass a≤C*M}:=by ext; simp[sidonBound]
  rw[he]
  exact isClosed_iInter fun a=>isClosed_iInter fun M=>isClosed_iInter fun _=>
    isClosed_le continuous_const (continuous_id.mul continuous_const)

theorem sidonConstant_isLeast {m:ℕ}(hm:0<m)(n:Fin m→ℤ)(hn:Function.Injective n):
    IsLeast {C:ℝ|sidonBound n C} (sidonConstant n):=
  (sidonBound_set_closed n).isLeast_csInf ⟨m,cardinal_sidonBound n hn⟩
    ⟨1,fun C h=>sidonBound_one_le hm n h⟩

theorem sidonConstant_pos {m:ℕ}(hm:0<m)(n:Fin m→ℤ)(hn:Function.Injective n):
    0<sidonConstant n :=
  zero_lt_one.trans_le (sidonBound_one_le hm n (sidonConstant_isLeast hm n hn).1)
end
end R533.Actual
