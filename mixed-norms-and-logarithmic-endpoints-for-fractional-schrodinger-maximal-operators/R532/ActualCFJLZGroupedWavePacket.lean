module
public import R532.ActualCFJLZOriginalWavePacket
public import Mathlib.Data.Int.Interval

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 2000000

theorem int_grid_group_card (T:Finset ℤ){d W b:ℝ}(hd:0 < d)(hW:0 < W)
    (hT:∀j∈T,b ≤ (j:ℝ)*d ∧ (j:ℝ)*d ≤ b+W):
    (T.card:ℝ) ≤ W/d+1:=by
  by_cases hn:T.Nonempty
  · let a:=T.min' hn
    let c:=T.max' hn
    have ha:a∈T:=Finset.min'_mem _ _
    have hc:c∈T:=Finset.max'_mem _ _
    have hac:a≤c:=Finset.min'_le _ _ hc
    have hsub:T⊆Finset.Icc a c:=fun j hj=>Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hj,Finset.le_max' _ _ hj⟩
    have hcard:=Finset.card_le_card hsub
    rw [Int.card_Icc] at hcard
    have hcpos:0 ≤ c+1-a:=by omega
    have hreal:(T.card:ℝ) ≤ (c:ℝ)+1-(a:ℝ):=by exact_mod_cast (show (T.card:ℤ) ≤ c+1-a by omega)
    have hh:((c:ℝ)-(a:ℝ))*d ≤ W:=by linarith [hT a ha |>.1,hT c hc |>.2]
    have hhh:= (le_div_iff₀ hd).2 hh
    linarith
  · have he:T=∅:=Finset.not_nonempty_iff_eq_empty.mp hn
    rw [he,Finset.card_empty,Nat.cast_zero]
    positivity

def tubeTranslation (H:ℝ)(j:ℤ):ℝ:=Real.pi*(j:ℝ)*H/2

def groupedPacketMass (H:ℝ)(J:Finset ℤ)(coeff:ℤ→ℂ):ℝ:=
  H⁻¹*∑j∈J,‖coeff j‖^2

theorem groupedPacketMass_nonneg {H:ℝ}(hH:0 < H)(J:Finset ℤ)(coeff:ℤ→ℂ):
    0 ≤ groupedPacketMass H J coeff:=mul_nonneg (inv_nonneg.mpr hH.le) (Finset.sum_nonneg fun j hj=>sq_nonneg _)

theorem grouped_coeff_l1 (J:Finset ℤ)(coeff:ℤ→ℂ){H W b:ℝ}(hH:0 < H)(hHW:H ≤ W)
    (hJ:∀j∈J,b≤tubeTranslation H j ∧ tubeTranslation H j≤b+W):
    ∑j∈J,‖coeff j‖ ≤ Real.sqrt (2*W*groupedPacketMass H J coeff):=by
  let d:=Real.pi*H/2
  have hd:0 < d:=by unfold d; positivity
  have hHd:H ≤ d:=by unfold d; nlinarith [mul_le_mul_of_nonneg_right (show (2:ℝ)≤Real.pi by linarith [Real.pi_gt_three]) hH.le]
  have hW:0 < W:=hH.trans_le hHW
  have hJ':∀j∈J,b≤(j:ℝ)*d ∧ (j:ℝ)*d≤b+W:=by
    intro j hj
    have hh:=hJ j hj
    unfold tubeTranslation at hh
    convert hh using 1 <;> unfold d <;> ring
  have hcard:=int_grid_group_card J hd hW hJ'
  have hCard':(J.card:ℝ) ≤ 2*W/H:=by
    have hh:=div_le_div_of_nonneg_left hW.le hH hHd
    have hg:1 ≤ W/H:=(one_le_div hH).2 hHW
    linarith [show 2*W/H=W/H+W/H by ring]
  have hs:=sq_sum_le_card_mul_sum_sq (s:=J) (f:=fun j=>‖coeff j‖)
  apply (Real.le_sqrt (Finset.sum_nonneg fun j hj=>norm_nonneg _) (by unfold groupedPacketMass; positivity)).2
  apply hs.trans
  calc
    _ ≤ (2*W/H)*(∑j∈J,‖coeff j‖^2):=mul_le_mul_of_nonneg_right hCard' (Finset.sum_nonneg fun j hj=>sq_nonneg _)
    _ = _:=by unfold groupedPacketMass; ring

def originalGroupedWavePacket (q:LinePacket)(φ:ℝ→ℝ)(ν H:ℝ)(J:Finset ℤ)(coeff:ℤ→ℂ)(z:Plane):ℂ:=
  ∑j∈J,coeff j*originalSingleWavePacket q φ ν H (tubeTranslation H j) z

/-- Actual grouped original (2.22), m=1, with exact Parseval weight p_T
and literal physical translation spacing π j H/2. -/
theorem original_groupedWavePacket_decay (q:LinePacket)(hq:HasCompactSupport (q:ℝ→ℂ))
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2){M:ℝ}(hM:0 ≤ M)(N:ℕ):
    ∃C:ℝ,0 ≤ C ∧ ∀(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)(ν H K W b:ℝ),
      8 ≤ H → H ≤ K → W=K^2/H → |ν| ≤ 2 →
      (∀x∈phaseDomain,∀j:ℕ,2 ≤ j → j ≤ max 2 N → |iteratedDeriv j φ x| ≤ M) →
      ∀(J:Finset ℤ)(coeff:ℤ→ℂ),(∀j∈J,b≤tubeTranslation H j ∧ tubeTranslation H j≤b+W) →
      ∀z:Plane,‖originalGroupedWavePacket q φ ν H J coeff z‖ ≤
        C*Real.sqrt (W*groupedPacketMass H J coeff)/H*(1+|z 1|/K^2)^N*
          tubeWeight W (deriv φ ν) b N z:=by
  obtain ⟨C,hC,h⟩:=original_singleWavePacket_decay q hq hS hM N
  refine ⟨C*Real.sqrt 2,by positivity,?_⟩
  intro φ hf ν H K W b hH hHK hWdef hν hDer J coeff hJ z
  have hHp:0 < H:=by linarith
  have hK:0 < K:=hHp.trans_le hHK
  have hW:0 < W:=by rw [hWdef]; positivity
  have hHW:H ≤ W:=by rw [hWdef]; apply (le_div_iff₀ hHp).2; nlinarith [pow_le_pow_left₀ hHp.le hHK 2]
  let D:=C/H*(1+|z 1|/K^2)^N*tubeWeight W (deriv φ ν) b N z
  have hD:0 ≤ D:=by
    unfold D
    exact mul_nonneg (by positivity) (tubeWeight_pos hW _ _ _ _).le
  unfold originalGroupedWavePacket
  calc
    _ ≤ ∑j∈J,‖coeff j*originalSingleWavePacket q φ ν H (tubeTranslation H j) z‖:=norm_sum_le _ _
    _ ≤ ∑j∈J,‖coeff j‖*D:=by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h φ hf ν H K W (tubeTranslation H j) b hH hHK hWdef hν hDer (hJ j hj).1 (hJ j hj).2 z) (norm_nonneg _)
    _ = (∑j∈J,‖coeff j‖)*D:=by rw [Finset.sum_mul]
    _ ≤ Real.sqrt (2*W*groupedPacketMass H J coeff)*D:=mul_le_mul_of_nonneg_right (grouped_coeff_l1 J coeff hHp hHW hJ) hD
    _ = _:=by
      rw [mul_assoc (2:ℝ),Real.sqrt_mul (by norm_num:0 ≤ (2:ℝ))]
      unfold D; ring

theorem linePacket_time_decay (Ω:LinePacket)(N:ℕ):
    ∃C:ℝ,0 ≤ C ∧ ∀x:ℝ,‖Ω x‖*(1+|x|)^N ≤ C*lineDecay 1 x:=by
  let C:=2^(N+1)*((SchwartzMap.seminorm ℝ 0 0) Ω+(SchwartzMap.seminorm ℝ (N+1) 0) Ω)
  have hC:0 ≤ C:=by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro x
  -- Derive the usual Schwartz weight bound by splitting at |x|=1.
  have hh:(1+|x|)^(N+1)*‖Ω x‖ ≤ C:=by
    by_cases hx:|x|≤1
    · have hp:=pow_le_pow_left₀ (by positivity:0 ≤ 1+|x|) (by linarith:1+|x|≤2) (N+1)
      have h0:=SchwartzMap.norm_le_seminorm ℝ Ω x
      exact (mul_le_mul hp h0 (norm_nonneg _) (by positivity)).trans (by unfold C; nlinarith [show 0 ≤ (2:ℝ)^(N+1)*(SchwartzMap.seminorm ℝ (N+1) 0) Ω by positivity])
    · have hp:=pow_le_pow_left₀ (by positivity:0 ≤ 1+|x|) (by linarith [le_of_lt (lt_of_not_ge hx)]:1+|x|≤2*|x|) (N+1)
      rw [mul_pow] at hp
      have h1:|x|^(N+1)*‖Ω x‖ ≤ (SchwartzMap.seminorm ℝ (N+1) 0) Ω:=by
        simpa [Real.norm_eq_abs,norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ (N+1) 0 Ω x
      calc
        _ ≤ (2:ℝ)^(N+1)*|x|^(N+1)*‖Ω x‖:=mul_le_mul_of_nonneg_right hp (norm_nonneg _)
        _ ≤ C:=by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h1.trans (by linarith [show 0 ≤ (SchwartzMap.seminorm ℝ 0 0) Ω by positivity])) (by positivity)
  rw [lineDecay,pow_one,mul_one_div,le_div_iff₀ (by positivity)]
  rw [pow_succ] at hh
  nlinarith only [hh]

end
end R532.Decoupling
