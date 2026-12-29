module
public import R532.ActualRWTubeletHighAggregate
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwResidual_row_card {w:ℝ}(hw:0<w)(V:Finset (ℤ×ℤ))(x:ℤ)(t:ℤ×ℤ)
    {L:ℝ}(hL:0≤L)(hX:∀p∈V,p.1=x)
    (hY:∀p∈V,|rwCornerResidual w p t| ≤L*w):
    (V.card:ℝ)≤4*L+3:=by
  by_cases hV:V.Nonempty
  · obtain ⟨p,hp⟩:=hV
    have hEq: (V.image Prod.snd).card=V.card:=Finset.card_image_of_injOn
      (fun a ha b hb h=>Prod.ext ((hX a ha).trans (hX b hb).symm) h)
    have H:=rwInt_interval_count (V.image Prod.snd) p.2 (show 0≤2*L by positivity) (by
      intro i hi
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hi
      have he:q.1=p.1:=(hX q hq).trans (hX p hp).symm
      have he':w*((q.2:ℝ)-(p.2:ℝ))=rwCornerResidual w q t-rwCornerResidual w p t:=by
        rw [rwCornerResidual,rwCornerResidual,he];ring
      have hP:=hY p hp
      have hQ:=hY q hq
      have hD:=abs_add_le (rwCornerResidual w q t) (-rwCornerResidual w p t)
      rw [←sub_eq_add_neg,abs_neg,←he',abs_mul,abs_of_pos hw] at hD
      apply le_of_mul_le_mul_left _ hw
      linarith only [hD,hP,hQ])
    rw [hEq] at H
    linarith only [H]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hV,Finset.card_empty,Nat.cast_zero]
    positivity

theorem rwTubelet_same_label_near {δ w:ℝ}(hδ:0<δ)(hw:0<w){U:ℕ}(hU:0<U)
    (hUw:(U:ℝ)*w=1)(hDw:δ≤w){B p q:ℤ×ℤ}
    (hB:|((U:ℝ)*δ)*B.1| ≤1)
    (he:rwTubeletLabel δ w U B p=rwTubeletLabel δ w U B q):
    |(δ*p.1)-(δ*q.1)| ≤w ∧ |(δ*p.2)-(δ*q.2)| ≤2*w:=by
  let ρ:ℝ:=(U:ℝ)*δ
  have hρ:0<ρ:=mul_pos (by exact_mod_cast hU) hδ
  let a:=rwTubeletAffine δ U B (rwCellCorner δ p)
  let b:=rwTubeletAffine δ U B (rwCellCorner δ q)
  have ha:a∈rwCell w (rwTubeletLabel δ w U B p):=rwFloorCell_member hw a
  have hb:b∈rwCell w (rwTubeletLabel δ w U B q):=rwFloorCell_member hw b
  rw [he] at ha
  have hD:=rwCell_coordinate_close ha hb
  have hX:|δ*p.1-δ*q.1| ≤w:=hD.1.le
  have hY:|((δ*p.2-δ*q.2)-ρ*B.1*(δ*p.1-δ*q.1))| ≤δ:=by
    have he':a.2-b.2=((δ*p.2-δ*q.2)-ρ*B.1*(δ*p.1-δ*q.1))/ρ:=by
      dsimp[a,b,rwTubeletAffine,rwCellCorner]; change _/ρ-_/ρ=_;ring
    have H:=hD.2.le
    rw [he',abs_div,abs_of_pos hρ,div_le_iff₀ hρ] at H
    have hE:w*ρ=δ:=by dsimp[ρ];calc
      _=δ*((U:ℝ)*w):=by ring
      _=_:=by rw [hUw,mul_one]
    exact H.trans_eq hE
  have hAx:|ρ*B.1*(δ*p.1-δ*q.1)| ≤w:=by
    rw [abs_mul]
    exact (mul_le_mul hB hX (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hZ:=abs_add_le ((δ*p.2-δ*q.2)-ρ*B.1*(δ*p.1-δ*q.1)) (ρ*B.1*(δ*p.1-δ*q.1))
  rw [sub_add_cancel] at hZ
  exact ⟨hX,by linarith only [hZ,hY,hAx,hDw]⟩

/-- Every genuine normalized grid cell is fed by at most eleven original
intermediate spatial patches. This is derived from the affine geometry. -/
theorem rwTubeletPatch_label_multiplicity {δ w:ℝ}(hδ:0<δ)(hw:0<w){U W:ℕ}
    (hU:0<U)(hW:0<W)(hUw:(U:ℝ)*w=1)(hScale:(W:ℝ)*δ=w)
    (P T:Finset (ℤ×ℤ))(B u:ℤ×ℤ)(hB:|((U:ℝ)*δ)*B.1| ≤1):
    ((rwTubeletPatch δ w U W P T B).filter (fun a=>a.2=u)).card≤11:=by
  let F:=(rwTubeletPatch δ w U W P T B).filter (fun a=>a.2=u)
  have hW':1≤(W:ℝ):=by exact_mod_cast hW
  have hDw:δ≤w:=by nlinarith only [hScale,mul_le_mul_of_nonneg_right hW' hδ.le]
  have hRep(a:(ℤ×ℤ)×(ℤ×ℤ))(ha:a∈F):
      ∃p∈P,rwParent W p=a.1∧rwTubeletLabel δ w U B p=u:=by
    obtain ⟨haJ,haU⟩:=Finset.mem_filter.mp ha
    obtain ⟨haI,_⟩:=Finset.mem_filter.mp haJ
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp haI
    exact ⟨p,hp,congrArg Prod.fst he,(congrArg Prod.snd he).trans haU⟩
  have hX(a:(ℤ×ℤ)×(ℤ×ℤ))(ha:a∈F):a.1.1=u.1:=by
    obtain ⟨p,hp,hpQ,hpu⟩:=hRep a ha
    rw [←hpu]
    exact (rwTubeletLabel_x hδ hw hW hScale hpQ).symm
  by_cases hF:F.Nonempty
  · obtain ⟨a,ha⟩:=hF
    let g:((ℤ×ℤ)×(ℤ×ℤ))→ℤ:=fun b=>b.1.2
    have H:=rwInt_interval_count (F.image g) (g a) (show 0≤(4:ℝ) by norm_num) (by
      intro i hi
      obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hi
      obtain ⟨p,hp,hpQ,hpu⟩:=hRep b hb
      obtain ⟨q,hq,hqQ,hqu⟩:=hRep a ha
      have hNear:=rwTubelet_same_label_near hδ hw hU hUw hDw hB (hpu.trans hqu.symm)
      have hP:=rwCell_parent hδ hW p (rwCell_lower_mem hδ p)
      have hQ:=rwCell_parent hδ hW q (rwCell_lower_mem hδ q)
      rw [hScale,hpQ] at hP
      rw [hScale,hqQ] at hQ
      have hE₁:|δ*p.2-w*b.1.2| ≤w:=abs_le.mpr ⟨by linarith [hP.2.1,hw],by linarith [hP.2.2]⟩
      have hE₂:|δ*q.2-w*a.1.2| ≤w:=abs_le.mpr ⟨by linarith [hQ.2.1,hw],by linarith [hQ.2.2]⟩
      have hE:w*((b.1.2:ℝ)-(a.1.2:ℝ))=-(δ*p.2-w*b.1.2)+(δ*p.2-δ*q.2)+(δ*q.2-w*a.1.2):=by ring
      have H₁:=abs_add_le (-(δ*p.2-w*b.1.2)) (δ*p.2-δ*q.2)
      rw [abs_neg] at H₁
      have H₂:=abs_add_le (-(δ*p.2-w*b.1.2)+(δ*p.2-δ*q.2)) (δ*q.2-w*a.1.2)
      rw [←hE,abs_mul,abs_of_pos hw] at H₂
      change |(b.1.2:ℝ)-(a.1.2:ℝ)| ≤4
      apply le_of_mul_le_mul_left _ hw
      linarith only [H₁,H₂,hE₁,hE₂,hNear.2])
    have hC:(F.image g).card=F.card:=by
      apply Finset.card_image_of_injOn
      intro a ha b hb he
      exact Prod.ext (Prod.ext ((hX a ha).trans (hX b hb).symm) he)
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    rw [hC] at H
    norm_num at H
    exact H
  · change F.card≤11
    rw [Finset.not_nonempty_iff_eq_empty.mp hF];simp

end
end R532
