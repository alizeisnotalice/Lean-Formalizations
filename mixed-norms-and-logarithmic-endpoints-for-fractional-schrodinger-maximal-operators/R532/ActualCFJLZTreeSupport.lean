module
public import R532.ActualCFJLZTreePacket

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

theorem center_cycle_dist (T:CFJLZTree){r k j:ℕ}(hr:r+1≤T.depth)(hj:j<T.branching):
    |T.center r (T.child k j)/twoPi-T.center (r+1) k/twoPi|≤2/T.scale (r+1):=by
  have h:=T.center_child_dist (k:=k) hr hj
  rw [←sub_div,abs_div,abs_of_nonneg (zero_le_one.trans twoPi_one_le)]
  exact (div_le_div_of_nonneg_right h (zero_le_one.trans twoPi_one_le)).trans
    (div_le_self (div_nonneg (by norm_num) (T.scale_pos (r+1)).le) twoPi_one_le)

theorem twoPi_center_bound (T:CFJLZTree){r k:ℕ}(hk:k<T.nodeCount r):
    |T.center r k/twoPi|≤2:=by
  rw [abs_div,abs_of_nonneg (zero_le_one.trans twoPi_one_le)]
  exact (div_le_div_of_nonneg_right (T.center_bound hk) (zero_le_one.trans twoPi_one_le)).trans
    (div_le_self (by norm_num) twoPi_one_le)

theorem center_cycle_spacing (T:CFJLZTree){r k i j:ℕ}(hr:r+1≤T.depth)(hij:i≠j):
    (4/twoPi)/(T.scale (r+1)*(T.branching:ℝ))≤|T.center r (T.child k i)/twoPi-T.center r (T.child k j)/twoPi|:=by
  rw [←sub_div,abs_div,abs_of_nonneg (zero_le_one.trans twoPi_one_le)]
  exact (by
    rw [show (4/twoPi)/(T.scale (r+1)*(T.branching:ℝ))=(4/(T.scale (r+1)*(T.branching:ℝ)))/twoPi by ring]
    exact div_le_div_of_nonneg_right (T.center_child_spacing hr hij) (zero_le_one.trans twoPi_one_le))

theorem phaseBox_child_into_parent {φ:ℝ→ℝ}{A L a b X Y M:ℝ}(hA:0<A)(hL:2≤L)
    (hX:0≤X)(hY:0≤Y)(hM:0≤M)(hf:ContDiffOn ℝ 3 φ phaseDomain)
    (h₂:∀x∈phaseDomain,|iteratedDeriv 2 φ x|≤M)(ha:a∈phaseDomain)(hb:b∈phaseDomain)
    (hab:|b-a|≤2/A){ξ:Plane}(hξ:ξ∈phaseBox φ b (A*L) X Y):
    ξ∈phaseBox φ a A (2+X/L) (Y/L^2+4*M+2*M*X/L):=by
  have hLp:0<L:=by linarith
  rcases hξ with ⟨hx,hy⟩
  refine ⟨?_,?_⟩
  · rw [show ξ 0-a=(ξ 0-b)+(b-a) by ring]
    calc
      _ ≤ X/(A*L)+2/A:=(abs_add_le _ _).trans (add_le_add hx hab)
      _ = _:=by field_simp [hA.ne',hLp.ne']; ring
  · have ht:=phase_taylor_second hM hf h₂ ha hb
    have hstep:=ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hab 2) hM)
    have hd:|deriv φ b-deriv φ a|≤2*M/A:=by
      have h:=phase_slope_lipschitz hf h₂ ha hb
      exact h.trans (by calc M*|b-a| ≤ M*(2/A):=mul_le_mul_of_nonneg_left hab hM
                             _ = _:=by ring)
    have hcross:|(deriv φ b-deriv φ a)*(ξ 0-b)|≤(2*M/A)*(X/(A*L)):=by
      rw [abs_mul]
      exact mul_le_mul hd hx (abs_nonneg _) (by positivity)
    rw [show ξ 1-φ a-deriv φ a*(ξ 0-a)=
      (ξ 1-φ b-deriv φ b*(ξ 0-b))+((φ b-φ a-deriv φ a*(b-a))+(deriv φ b-deriv φ a)*(ξ 0-b)) by ring]
    calc
      _ ≤ Y/(A*L)^2+(M*(2/A)^2+(2*M/A)*(X/(A*L))):=(abs_add_le _ _).trans
        (add_le_add hy ((abs_add_le _ _).trans (add_le_add hstep hcross)))
      _ = _:=by field_simp [hA.ne',hLp.ne']; ring

theorem phaseBox_parent_cut {φ:ℝ→ℝ}{a A X Y:ℝ}(hA:0<A){G:Packet}
    (hG:ForwardSupport G (phaseBox φ a A X Y))(E:Set Plane):
    ForwardSupport (indicatorPacket (tubeKernel positiveKernel (deriv φ a) A hA) E G)
      (phaseBox φ a A (X+1) (Y+1)):=by
  intro ξ hξ
  rcases indicatorPacket_forwardSupport E (tubeKernel_forwardSupport positiveKernel_support (deriv φ a) A hA) hG hξ with
    ⟨η,hη,ζ,hζ,rfl⟩
  have h:=phaseBox_add_shear hA hA (show 0≤(0:ℝ) from le_rfl) (by simp) hζ hη
  rw [add_comm ζ η] at h
  simpa [hA.ne'] using h

theorem CFJLZTreeData.Y_support {ι:Type*}(D:CFJLZTreeData ι)(φ:ℝ→ℝ){M R:ℝ}
    (hM:0≤M)(hR:0≤R)(hf:ContDiffOn ℝ 3 φ phaseDomain)
    (h₂:∀x∈phaseDomain,|iteratedDeriv 2 φ x|≤M)
    (hslope:∀r k,k<D.T.nodeCount r→D.slope (D.T.center r k)=deriv φ (D.T.center r k/twoPi))
    (hF:∀k<D.T.nodeCount 0,∀i∈D.active 0 k,
      ForwardSupport (D.F i) (phaseBox φ (D.T.center 0 k/twoPi) D.T.H 4 (R+16*M))):
    ∀r≤D.T.depth,∀k<D.T.nodeCount r,
      ForwardSupport (D.Y r k) (phaseBox φ (D.T.center r k/twoPi) (D.T.scale r) 6 (R+32*M+4)):=by
  intro r
  induction r with
  |zero=>
    intro hr k hk
    have hFsum:ForwardSupport (∑i∈D.active 0 k,D.F i:Packet)
        (phaseBox φ (D.T.center 0 k/twoPi) (D.T.scale 0) 4 (R+16*M)):=by
      rw [D.T.scale_zero]
      exact forwardFreq_sum _ _ _ (hF k hk)
    have hh:=phaseBox_parent_cut (D.T.scale_pos 0) hFsum (D.mask 0 k)
    rw [CFJLZTreeData.Y,CFJLZTreeData.cut,hslope 0 k hk]
    intro ξ hξ
    exact phaseBox_mono (D.T.scale_pos 0) (by norm_num) (by linarith) (hh hξ)
  |succ r ih=>
    intro hr k hk
    let a:=D.T.center (r+1) k/twoPi
    let A:=D.T.scale (r+1)
    let L:ℝ:=D.T.branching
    let Y:=R+32*M+4
    have hA:0<A:=D.T.scale_pos _
    have hL:2≤L:=by dsimp [L]; exact_mod_cast D.T.branching_ge
    have ha:a∈phaseDomain:=by
      have h:=abs_le.mp (twoPi_center_bound D.T hk)
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    have hsum:ForwardSupport (∑j∈Finset.range D.T.branching,D.Y r (D.T.child k j):Packet)
        (phaseBox φ a A 5 (Y-1)):=by
      apply forwardFreq_sum
      intro j hj ξ hξ
      have hj':j<D.T.branching:=Finset.mem_range.mp hj
      have hvalid:=D.T.child_valid hr hk hj'
      have hb:D.T.center r (D.T.child k j)/twoPi∈phaseDomain:=by
        have h:=abs_le.mp (twoPi_center_bound D.T hvalid)
        exact ⟨by linarith [h.1],by linarith [h.2]⟩
      have hchild:=ih (by omega) _ hvalid hξ
      rw [D.T.scale_child hr] at hchild
      have hwide:=phaseBox_child_into_parent hA hL (by norm_num : 0≤(6:ℝ))
        (show 0≤Y from by dsimp [Y]; positivity) hM hf h₂ ha hb (center_cycle_dist D.T hr hj') hchild
      apply phaseBox_mono hA ?_ ?_ hwide
      · have h₁:6/L≤3:=(div_le_iff₀ (by linarith)).2 (by linarith)
        linarith
      · have hLp:0<L:=by linarith
        have hL2:4≤L^2:=by nlinarith
        have h₁:Y/L^2≤Y/4:=div_le_div_of_nonneg_left (by dsimp [Y]; positivity) (by norm_num) hL2
        have h₂':2*M*6/L≤6*M:=(div_le_iff₀ hLp).2 (by nlinarith)
        dsimp [Y] at *
        linarith
    rw [CFJLZTreeData.Y,CFJLZTreeData.cut,hslope _ _ hk]
    have hh:=phaseBox_parent_cut hA hsum (D.mask (r+1) k)
    intro ξ hξ
    have he:=hh hξ
    simpa only [show (5:ℝ)+1=6 by norm_num,sub_add_cancel] using he

end
end R532.Decoupling
