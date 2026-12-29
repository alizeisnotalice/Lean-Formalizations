module
public import R532.DW24.BinSchedule

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

theorem dw_threshold_round {J:ℕ}(hJ:0 < J){τ:ℝ}(hτ:0 ≤ τ)(hτ3:τ ≤ 3):
    ∃q ≤ J,τ ≤ dwThreshold J q ∧ dwThreshold J q ≤ τ+3/J:=by
  let h:ℝ:=3/J
  have hJ':0 < (J:ℝ):=by exact_mod_cast hJ
  have hh:0 < h:=div_pos (by norm_num) hJ'
  let q:=⌈τ/h⌉₊
  have hq:J ≥ q:=Nat.ceil_le.mpr (by
    apply (div_le_iff₀ hh).mpr
    dsimp [h];field_simp [hJ'.ne'];nlinarith only [hτ3,mul_nonneg (sub_nonneg.mpr hτ3) hJ'.le])
  have h1:τ/h ≤ q:=Nat.le_ceil _
  have h2:(q:ℝ) ≤ τ/h+1:=(Nat.ceil_lt_add_one (div_nonneg hτ hh.le)).le
  have he:dwThreshold J q=h*q:=by unfold dwThreshold;dsimp [h];ring
  refine ⟨q,hq,?_ ,?_⟩
  · rw [he];nlinarith only [(div_le_iff₀ hh).mp h1]
  · rw [he]
    have h3:=mul_le_mul_of_nonneg_left h2 hh.le
    rw [mul_add,mul_one,show h*(τ/h)=τ by field_simp [hh.ne']] at h3
    exact h3

/-- Literal strengthened WW 3.8 alternative (2) in the exact dyadic
grid: the same suffix scale works at every occupied parent, with
relative point NC, actual uniform ancestry, and the size lower bound. -/
def DWHighSuffix (T m:ℕ)(s η:ℝ)(P:Finset GridPoint):Prop:=
    ∃k:ℕ,k < m ∧ Real.sqrt η*(m:ℝ) ≤ (m-k:ℕ) ∧ 
      ∀q∈branchNodes T m P k,
        pointNC (delta (T*(m-k))) (2-s+η^(1/4:ℝ)) ((delta (T*m))^(-η)) (branchLocal T m P k m q) ∧ 
        (∀j ≤ m-k,branchUniformAt (branchLocal T m P k m q) (T*j)) ∧ 
        (delta (T*(m-k)))^(-(2-s+η^(1/4:ℝ))) ≤ ((branchLocal T m P k m q).card:ℝ)

theorem dw_high_suffix_of_contact {T m J q:ℕ}{s η:ℝ}
    (hT:0 < T)(hm:0 < m)(hη:0 < η)
    (hτ:0 ≤ 2-s+η^(1/4:ℝ))(hτ2:2-s+η^(1/4:ℝ) ≤ 2)
    {P:Finset GridPoint}(hP:P.Nonempty)(hU:∀j ≤ m,branchUniformAt P (T*j))
    (hThreshold:2-s+η^(1/4:ℝ) ≤ dwThreshold J q)
    (hConst:25*((2:ℝ)^T)^2 ≤ (delta (T*m))^(-η))
    (hLength:Real.sqrt η*(m:ℝ) ≤ (m:ℝ)-dwBinStart J m (dwProfile T m P) q):
    DWHighSuffix T m s η P:=by
  let f:=dwProfile T m P
  let k:=dwBinStart J m f q
  let u:=2-s+η^(1/4:ℝ)
  have hk:k ≤ m:=dwBinStart_le _ _ _ _
  have hLengthPos:0 < Real.sqrt η*(m:ℝ):=mul_pos (Real.sqrt_pos.2 hη) (by exact_mod_cast hm)
  have hkm:k < m:=by
    have hh:(k:ℝ) < m:=by linarith only [hLength,hLengthPos]
    exact_mod_cast hh
  have hContacts:=dwContact_spec m f (dwThreshold J q)
  have hLower:∀j,k ≤ j → j ≤ m → u*((j:ℝ)-k) ≤ f j-f k:=by
    intro j hj hjm
    have h1:=hContacts.2.1 j hjm
    have h2:=mul_le_mul_of_nonneg_right hThreshold (sub_nonneg.mpr (by exact_mod_cast hj : (k:ℝ) ≤ j))
    change f k-dwThreshold J q*k ≤ f j-dwThreshold J q*j at h1
    dsimp [u]
    nlinarith only [h1,h2]
  refine ⟨k,hkm,?_,?_⟩
  · rw [Nat.cast_sub hk];exact hLength
  · intro p hp
    have hNC:=dwLocal_density hT hkm le_rfl hP hU hp hτ hτ2 hLower
    refine ⟨pointNC_enlarge (delta_pos _) hConst hNC,fun j hj=>dwLocal_uniform hT hk le_rfl hj hP hU hp,?_⟩
    have hS:1 < (2^T:ℕ):=one_lt_pow₀ (by norm_num) hT.ne'
    have hU':∀j ≤ m,R532.rwUniformAt P ((2^T)^(m-j)):=fun j hj=>branch_uniform_peer (hU (m-j) (by omega))
    have hLocal:=R532.rwBranchLocalNodes_card (by positivity : 0 < (2^T:ℕ)) hk le_rfl hP hU' hp
    change ((branchLocal T m P k m p).card:ℝ)=_ at hLocal
    have hLow:=hLower m hk le_rfl
    let Z:=1/((2^T:ℕ):ℝ)
    have hZ:0 < Z:=by dsimp [Z];positivity
    have hZ1:Z ≤ 1:=by dsimp [Z];apply (div_le_iff₀ (by positivity)).mpr;simpa using (show (1:ℝ) ≤ ((2^T:ℕ):ℝ) by exact_mod_cast hS.le)
    have hLow':-(f m-f k) ≤ (-u)*((m:ℝ)-k):=by linarith
    have hPow:=Real.rpow_le_rpow_of_exponent_ge hZ hZ1 hLow'
    rw [show -(f m-f k)=R532.rwBranchValue (2^T) m P k-R532.rwBranchValue (2^T) m P m by dsimp [f,dwProfile];ring,
      R532.rwBranchValue_powRatio hS hP,←Nat.cast_sub hk,branch_scaled_power] at hPow
    exact hPow.trans_eq hLocal.symm

end
end R532.OS29
