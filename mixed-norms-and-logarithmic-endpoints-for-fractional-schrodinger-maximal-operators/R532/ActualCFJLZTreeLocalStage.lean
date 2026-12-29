module
public import R532.ActualCFJLZTreeSupport

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 3000000

structure CFJLZPhysicalData {ι:Type*}(D:CFJLZTreeData ι)(φ:ℝ→ℝ)(K M Nbound R:ℝ)(N:ℕ) where
  freq:ι→ℝ
  intercept:ι→ℤ
  W:ℝ
  hH:8≤D.T.H
  hHK:D.T.H≤K
  hW:W=K^2/D.T.H
  hΛ:0<D.Λ
  hκ:0<D.κ
  hp:∀i∈D.S,0<D.p i
  hmass:∑i∈D.S,D.p i≤M
  hfreq:∀i∈D.S,freq i∈D.T.interval 0 (D.leaf i)
  hleaf:∀i∈D.S,D.leaf i<D.T.nodeCount 0
  hslope:D.slope=deriv φ
  hw:∀i∈D.S,D.w i=tubeWeight W (deriv φ (freq i)) (W*(intercept i:ℝ)) N
  hf:ContDiffOn ℝ ∞ φ phaseDomain
  hφ:∀x∈phaseDomain,∀j≤max 3 N,|iteratedDeriv j φ x|≤Nbound
  hR:0≤R
  hcap:∀r≤D.T.depth,D.T.H^(-3:ℝ)≤D.cap r
  hF:∀i∈D.S,ForwardSupport (D.F i) {ξ| |twoPi*ξ 0-freq i|≤2/D.T.H ∧ |ξ 1-cyclePhase φ (ξ 0)|≤R/K^2}


namespace CFJLZPhysicalData
variable {ι:Type*}{D:CFJLZTreeData ι}{φ:ℝ→ℝ}{K M Nbound R:ℝ}{N:ℕ}
variable (P:CFJLZPhysicalData D φ K M Nbound R N)
include P

theorem H_pos:0<D.T.H:=lt_of_lt_of_le (by norm_num : (0:ℝ)<8) P.hH
theorem K_pos:0<K:=P.H_pos.trans_le P.hHK
theorem W_ge_H:D.T.H≤P.W:=by
  rw [P.hW,le_div_iff₀ P.H_pos]
  nlinarith [mul_le_mul P.hHK P.hHK P.H_pos.le P.K_pos.le]
theorem W_pos:0<P.W:=P.H_pos.trans_le P.W_ge_H
theorem Nbound_nonneg:0≤Nbound:=(abs_nonneg _).trans (P.hφ 0 (by norm_num [phaseDomain]) 0 (by omega))
theorem M_nonneg:0≤M:=(Finset.sum_nonneg (fun i hi=>(P.hp i hi).le)).trans P.hmass

theorem weight_pos:∀i∈D.S,∀z,0<D.w i z:=by
  intro i hi z
  rw [P.hw i hi]
  exact tubeWeight_pos P.W_pos _ _ _ _
theorem weight_le_one:∀i∈D.S,∀z,D.w i z≤1:=by
  intro i hi z
  rw [P.hw i hi]
  exact tubeWeight_le_one P.W_pos _ _ _ _
theorem weight_measurable:∀i∈D.S,Measurable (D.w i):=by
  intro i hi
  rw [P.hw i hi]
  exact (tubeWeight_continuous P.W_pos _ _ _).measurable

theorem node_mass_bounds (r k:ℕ)(z:Plane):
    0≤D.weight r k z ∧ D.weight r k z≤D.mass r k z ∧ D.mass r k z≤M:=by
  obtain ⟨h₁,h₂,h₃⟩:=treeMassWeight_bounds D.T D.S D.leaf D.p D.w D.Λ P.hΛ.le
    (fun i hi=>(P.hp i hi).le) (fun i hi z=>⟨(P.weight_pos i hi z).le,P.weight_le_one i hi z⟩) r k z
  exact ⟨h₁,h₂,h₃.trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi=>(Finset.mem_filter.mp hi).1) (fun i hi _=>(P.hp i hi).le)).trans P.hmass)⟩

theorem node_mass_measurable (r k:ℕ):Measurable (D.mass r k) ∧ Measurable (D.weight r k):=
    treeMassWeight_measurable D.T D.S D.leaf D.p D.w D.Λ P.weight_measurable r k

theorem node_mass_pos (r k:ℕ)(ha:(D.active r k).Nonempty)(z:Plane):0<D.mass r k z ∧ 0<D.weight r k z:=
    treeMassWeight_pos_active D.T D.S D.leaf D.p D.w D.Λ P.hΛ P.hp P.weight_pos r k ha z

theorem freq_in_interval {r k:ℕ}(hr:r≤D.T.depth){i:ι}(hi:i∈D.active r k):
    P.freq i∈D.T.interval r k:=by
  have hi':i∈D.S ∧ D.leaf i∈D.T.block r k:=Finset.mem_filter.mp hi
  exact D.T.leaf_in_block_interval hr hi'.2 (P.hfreq i hi'.1)

theorem freq_bound {i:ι}(hi:i∈D.S):|P.freq i|≤2:=
    D.T.interval_bound (P.hleaf i hi) (P.hfreq i hi)

theorem node_slope_comparable {r k:ℕ}(hr:r≤D.T.depth)(hk:k<D.T.nodeCount r)
    {s l:ℕ}(hsub:D.active s l⊆D.active r k):
    weightComparable (D.mass s l) (1+2*Nbound) (D.slope (D.T.center r k)) (D.T.scale r) D.T.H N ∧
    weightComparable (D.weight s l) (1+2*Nbound) (D.slope (D.T.center r k)) (D.T.scale r) D.T.H N:=by
  apply treeMassWeight_comparable D.T D.S D.leaf D.p D.w D.Λ P.hΛ.le (fun i hi=>(P.hp i hi).le)
    (by linarith [P.Nbound_nonneg]) (D.T.scale_pos r) D.T.H_pos s l
  intro i hi
  have hiS:= (Finset.mem_filter.mp hi).1
  rw [P.hw i hiS,P.hslope]
  apply tubeWeight_comparable (D.T.scale_pos r) D.T.H_pos P.W_ge_H
    (by linarith [P.Nbound_nonneg])
  have hc:=abs_le.mp (D.T.center_bound hk)
  have hν:=abs_le.mp (P.freq_bound hiS)
  have h:=phase_slope_lipschitz (P.hf.of_le (by simp))
    (fun x hx=>P.hφ x hx 2 (by omega))
    (show D.T.center r k∈phaseDomain from ⟨by linarith [hc.1],by linarith [hc.2]⟩)
    (show P.freq i∈phaseDomain from ⟨by linarith [hν.1],by linarith [hν.2]⟩)
  have hdist:=D.T.interval_center_dist (P.freq_in_interval hr (hsub hi))
  calc
    _ ≤ Nbound*|P.freq i-D.T.center r k|:=h
    _ ≤ Nbound*(2/D.T.scale r):=mul_le_mul_of_nonneg_left hdist P.Nbound_nonneg
    _ ≤ _:=by rw [←mul_div_assoc]; apply div_le_div_of_nonneg_right (by linarith [P.Nbound_nonneg]) (D.T.scale_pos r).le

theorem leaf_box {k:ℕ}(hk:k<D.T.nodeCount 0){i:ι}(hi:i∈D.active 0 k):
    ForwardSupport (D.F i) (phaseBox (cyclePhase φ) (D.T.center 0 k/twoPi) D.T.H 4 (R+16*cycleDerivativeBound Nbound 2)):=by
  intro ξ hξ
  have hiS: i∈D.S:=(Finset.mem_filter.mp hi).1
  obtain ⟨hx,hy⟩:=P.hF i hiS hξ
  have hν:=P.freq_bound hiS
  have ha:=twoPi_center_bound D.T hk
  have ha':D.T.center 0 k/twoPi∈phaseDomain:=abs_lt.mp (ha.trans_lt (by norm_num))
  have hx':|ξ 0-P.freq i/twoPi|≤2/D.T.H:=by
    rw [show ξ 0-P.freq i/twoPi=(twoPi*ξ 0-P.freq i)/twoPi by field_simp [twoPi_pos.ne'],abs_div,abs_of_pos twoPi_pos]
    exact (div_le_div_of_nonneg_right hx twoPi_pos.le).trans (div_le_self (div_nonneg (by norm_num) P.H_pos.le) twoPi_one_le)
  have hξd:ξ 0∈phaseDomain:=by
    have h₀:|P.freq i/twoPi|≤2:=by
      rw [abs_div,abs_of_pos twoPi_pos]
      exact (div_le_div_of_nonneg_right hν twoPi_pos.le).trans (div_le_self (by norm_num) twoPi_one_le)
    have h₁:|ξ 0|≤2/D.T.H+2:=by
      rw [show ξ 0=(ξ 0-P.freq i/twoPi)+P.freq i/twoPi by ring]
      exact (abs_add_le _ _).trans (add_le_add hx' h₀)
    have h₂:2/D.T.H≤1/4:=(div_le_iff₀ D.T.H_pos).2 (by linarith [P.hH])
    exact abs_lt.mp (h₁.trans_lt (by linarith))
  have hc:|P.freq i/twoPi-D.T.center 0 k/twoPi|≤2/D.T.H:=by
    rw [←sub_div,abs_div,abs_of_pos twoPi_pos]
    have hh:=D.T.interval_center_dist (P.freq_in_interval (Nat.zero_le _) hi)
    rw [D.T.scale_zero] at hh
    exact (div_le_div_of_nonneg_right hh twoPi_pos.le).trans (div_le_self (div_nonneg (by norm_num) P.H_pos.le) twoPi_one_le)
  apply phase_leaf_box_full_q (A:=D.T.H) ((cyclePhase_smooth P.hf).of_le (by simp)).contDiffOn
    (cycleDerivativeBound_nonneg P.Nbound_nonneg 2) P.hR
    (fun u hu=>cyclePhase_deriv_uniform P.hf P.Nbound_nonneg 2 (fun x hx j hj=>P.hφ x hx j (by omega)) u)
    ha' P.H_pos le_rfl P.hHK ξ hξd ?_ hy
  rw [show ξ 0-D.T.center 0 k/twoPi=(ξ 0-P.freq i/twoPi)+(P.freq i/twoPi-D.T.center 0 k/twoPi) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx' hc)

end CFJLZPhysicalData
end
end R532.Decoupling
