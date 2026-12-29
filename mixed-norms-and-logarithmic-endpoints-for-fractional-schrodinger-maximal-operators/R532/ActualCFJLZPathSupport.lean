module
public import R532.ActualCFJLZPhaseTaylor

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def phaseBox (φ:ℝ→ℝ)(a A X Y:ℝ):Set Plane:=
  {ξ| |ξ 0-a| ≤ X/A ∧ |ξ 1-φ a-deriv φ a*(ξ 0-a)| ≤ Y/A^2}

theorem phaseBox_mono {φ:ℝ→ℝ}{a A X X' Y Y':ℝ}(hA:0 < A)(hx:X ≤ X')(hy:Y ≤ Y'):
    phaseBox φ a A X Y ⊆ phaseBox φ a A X' Y':=by
  intro ξ hξ
  exact ⟨hξ.1.trans (div_le_div_of_nonneg_right hx hA.le),hξ.2.trans (div_le_div_of_nonneg_right hy (by positivity))⟩

/-- Actual F_B support in parent coordinates via the second-order
Taylor bound, with true envelope and Fourier vertical thickness. -/
theorem phase_leaf_box {φ:ℝ→ℝ}{a A H K M R:ℝ}(hf:ContDiffOn ℝ 3 φ phaseDomain)
    (hM:0 ≤ M)(hR:0 ≤ R)(h₂:∀u∈phaseDomain,|iteratedDeriv 2 φ u| ≤ M)
    (ha:a∈phaseDomain)(hA:0 < A)(hAH:A ≤ H)(hHK:H ≤ K)(ξ:Plane)
    (hξ:ξ 0∈phaseDomain)(hx:|ξ 0-a| ≤ 2/A+1/H)(hy:|ξ 1-φ (ξ 0)| ≤ R/K^2):
    ξ∈phaseBox φ a A 3 (R+9*M):=by
  have hH:0 < H:=hA.trans_le hAH
  have hK:0 < K:=hH.trans_le hHK
  have hx':|ξ 0-a| ≤ 3/A:=by
    have hh:=one_div_le_one_div_of_le hA hAH
    linarith [show 2/A+1/A=3/A by ring]
  refine ⟨hx',?_⟩
  have ht:=phase_taylor_second hM hf h₂ ha hξ
  have hsq:=pow_le_pow_left₀ (abs_nonneg (ξ 0-a)) hx' 2
  have hh:|ξ 1-φ a-deriv φ a*(ξ 0-a)| ≤ R/K^2+M*(3/A)^2:=by
    rw [show ξ 1-φ a-deriv φ a*(ξ 0-a)=(ξ 1-φ (ξ 0))+(φ (ξ 0)-φ a-deriv φ a*(ξ 0-a)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hy (ht.trans (mul_le_mul_of_nonneg_left hsq hM)))
  have hKK:A^2 ≤ K^2:=pow_le_pow_left₀ hA.le (hAH.trans hHK) _
  calc
    _ ≤ R/A^2+M*(3/A)^2:=hh.trans (add_le_add (div_le_div_of_nonneg_left hR (sq_pos_of_pos hA) hKK) le_rfl)
    _ = _:=by ring

/-- Translation by a genuine compact Fourier shear cap increases exactly
the two parent-scale budgets. -/
theorem phaseBox_add_shear {φ:ℝ→ℝ}{a A S u X Y M:ℝ}
    (hA:0 < A)(hS:0 < S)(hM:0 ≤ M)(hSlope:|u-deriv φ a| ≤ 2*M/A)
    {ξ η:Plane}(hξ:ξ∈phaseBox φ a A X Y)(hη:η∈shearCap u S (S^2) 1):
    ξ+η∈phaseBox φ a A (X+A/S) (Y+(A/S)^2+2*M*(A/S)):=by
  rcases hξ with ⟨hx,hy⟩
  rcases hη with ⟨hu,hv⟩
  constructor
  · simp only [PiLp.add_apply]
    rw [show ξ 0+η 0-a=ξ 0-a+η 0 by ring]
    calc
      _ ≤ X/A+1/S:=(abs_add_le _ _).trans (add_le_add hx hu)
      _ = _:=by field_simp [hA.ne',hS.ne']
  · simp only [PiLp.add_apply]
    rw [show ξ 1+η 1-φ a-deriv φ a*(ξ 0+η 0-a)=
      (ξ 1-φ a-deriv φ a*(ξ 0-a))+((η 1-u*η 0)+(u-deriv φ a)*η 0) by ring]
    have hm:|(u-deriv φ a)*η 0| ≤ (2*M/A)*(1/S):=by
      rw [abs_mul]
      exact mul_le_mul hSlope hu (abs_nonneg _) (by positivity)
    calc
      _ ≤ Y/A^2+(1/S^2+(2*M/A)*(1/S)):=(abs_add_le _ _).trans
        (add_le_add hy ((abs_add_le _ _).trans (add_le_add hv hm)))
      _ = _:=by field_simp [hA.ne',hS.ne']; ring

structure CutoffPathStep where
  slope:ℝ
  scale:ℝ
  scale_pos:0 < scale
  mask:Set Plane

def cutoffPathPacket (f:Packet):List CutoffPathStep→Packet
  | []=>f
  | p::ps=>indicatorPacket (tubeKernel positiveKernel p.slope p.scale p.scale_pos) p.mask (cutoffPathPacket f ps)

def cutoffPathX (A:ℝ)(ps:List CutoffPathStep):ℝ:=(ps.map fun p=>A/p.scale).sum

def cutoffPathY (A M:ℝ)(ps:List CutoffPathStep):ℝ:=(ps.map fun p=>(A/p.scale)^2+2*M*(A/p.scale)).sum

theorem cutoffPath_forwardSupport {φ:ℝ→ℝ}{a A X Y M:ℝ}(f:Packet)(hA:0 < A)(hM:0 ≤ M)
    (hf:ForwardSupport f (phaseBox φ a A X Y))(ps:List CutoffPathStep)
    (hSlope:∀p∈ps,|p.slope-deriv φ a| ≤ 2*M/A):
    ForwardSupport (cutoffPathPacket f ps) (phaseBox φ a A (X+cutoffPathX A ps) (Y+cutoffPathY A M ps)):=by
  induction ps with
  | nil=>simpa [cutoffPathPacket,cutoffPathX,cutoffPathY] using hf
  | cons p ps ih=>
    have hp:=hSlope p (by simp)
    have ht:=ih (fun q hq=>hSlope q (by simp [hq]))
    have h:=indicatorPacket_forwardSupport p.mask (tubeKernel_forwardSupport positiveKernel_support p.slope p.scale p.scale_pos) ht
    intro ξ hξ
    rcases h hξ with ⟨η,hη,ζ,hζ,rfl⟩
    have hh:=phaseBox_add_shear hA p.scale_pos hM hp hζ hη
    rw [add_comm ζ η] at hh
    simpa [cutoffPathX,cutoffPathY,add_comm,add_left_comm,add_assoc] using hh

theorem cutoffPath_massBudget {A M:ℝ}(hA:0 < A)(hM:0 ≤ M)(ps:List CutoffPathStep)
    (hscale:∀p∈ps,A ≤ p.scale)(hgeom:cutoffPathX A ps ≤ 2):
    cutoffPathY A M ps ≤ 2+4*M:=by
  have hh:cutoffPathY A M ps ≤ (1+2*M)*cutoffPathX A ps:=by
    induction ps with
    | nil=>simp [cutoffPathX,cutoffPathY]
    | cons p ps ih=>
      have hp:0 ≤ A/p.scale:=div_nonneg hA.le p.scale_pos.le
      have hp':A/p.scale ≤ 1:=(div_le_one p.scale_pos).2 (hscale p (by simp))
      have ht:=ih (fun q hq=>hscale q (by simp [hq])) (by
        have he:cutoffPathX A (p::ps)=A/p.scale+cutoffPathX A ps:=rfl
        linarith [show cutoffPathX A (p::ps) ≤ 2 from hgeom])
      have hs:=mul_le_mul_of_nonneg_left hp' hp
      unfold cutoffPathY cutoffPathX at *
      simp only [List.map_cons,List.sum_cons] at *
      nlinarith
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hgeom (show 0 ≤ 1+2*M by positivity)])

end
end R532.Decoupling
