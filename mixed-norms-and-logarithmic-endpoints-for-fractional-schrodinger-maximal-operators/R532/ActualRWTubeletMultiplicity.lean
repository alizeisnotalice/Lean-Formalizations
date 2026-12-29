module
public import R532.ActualRWTubeletLocal

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwTubeletLabel_x {δ w:ℝ}(hδ:0<δ)(hw:0<w){U W:ℕ}(hW:0<W)
    (hScale:(W:ℝ)*δ=w){Q B p:ℤ×ℤ}(hQ:rwParent W p=Q):
    (rwTubeletLabel δ w U B p).1=Q.1:=by
  have hP:=rwCell_parent hδ hW p (rwCell_lower_mem hδ p)
  rw [hScale,hQ] at hP
  change ⌊(δ*p.1)/w⌋=Q.1
  apply Int.floor_eq_iff.mpr
  exact ⟨(le_div_iff₀ hw).2 (by simpa only [mul_comm] using hP.1.1),
    (div_lt_iff₀ hw).2 (by simpa only [mul_comm] using hP.1.2)⟩

theorem rwTubeletLabel_strip {δ w:ℝ}(hδ:0<δ)(hw:0<w){U:ℕ}(hU:0<U)
    (hUw:(U:ℝ)*w=1)(B:ℤ×ℤ){p:ℤ×ℤ}
    (hp:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1):
    rwCell w (rwTubeletLabel δ w U B p)⊆Ico (0:ℝ) 1 ×ˢ (Set.univ:Set ℝ):=by
  let u:=rwTubeletLabel δ w U B p
  let z:=rwTubeletAffine δ U B (rwCellCorner δ p)
  have hZ:z∈rwCell w u:=rwFloorCell_member hw z
  have hP:=hp (rwCell_lower_mem hδ p)
  have hL:0≤u.1:=by
    apply Int.floor_nonneg.mpr
    exact div_nonneg hP.1.1 hw.le
  have hR:u.1<(U:ℤ):=by
    have hX: (δ*p.1)/w<(U:ℝ):=(div_lt_iff₀ hw).2 (by rw [hUw];exact hP.1.2)
    apply Int.floor_lt.mpr
    change (δ*p.1)/w < (U:ℝ)
    exact hX
  have hA:0≤(u.1:ℝ):=by exact_mod_cast hL
  have hB:(u.1:ℝ)+1≤U:=by exact_mod_cast (show u.1+1≤(U:ℤ) by omega)
  intro q hq
  exact ⟨⟨(mul_nonneg hw.le hA).trans hq.1.1,hq.1.2.trans_le ((mul_le_mul_of_nonneg_left hB hw.le).trans_eq (by rw [mul_comm,hUw]))⟩,Set.mem_univ _⟩

theorem rwTubeletLabel_y_bound {w:ℝ}(hw:0<w){U:ℕ}(hU:0<U)
    (hUw:(U:ℝ)*w=1){u t:ℤ×ℤ}
    (hX:0≤w*u.1∧w*u.1≤1)
    (hFine:|rwCornerResidual w u (rwTubeRemainder U t)| ≤15*w):
    -15≤(u.2:ℝ)∧(u.2:ℝ)≤2*(U:ℝ)+15:=by
  let a:=rwTubeRemainder U t
  obtain ⟨ha₁,ha₂,ha₃,ha₄⟩:=rwTubeRemainder_bounds hU t
  have hA₀:0≤w*a.1:=mul_nonneg hw.le (by exact_mod_cast ha₁)
  have hAa:(a.1:ℝ)≤(U:ℝ):=by exact_mod_cast ha₂.le
  have hA₁:w*a.1≤1:=(mul_le_mul_of_nonneg_left hAa hw.le).trans_eq (by rw [mul_comm,hUw])
  have hB₀:0≤w*a.2:=mul_nonneg hw.le (by exact_mod_cast ha₃)
  have hBb:(a.2:ℝ)≤(U:ℝ):=by exact_mod_cast ha₄.le
  have hB₁:w*a.2≤1:=(mul_le_mul_of_nonneg_left hBb hw.le).trans_eq (by rw [mul_comm,hUw])
  have hZ₀:0≤w*a.1*(w*u.1):=mul_nonneg hA₀ hX.1
  have hZ₁:w*a.1*(w*u.1)≤1:=(mul_le_mul hA₁ hX.2 hX.1 zero_le_one).trans_eq (one_mul 1)
  obtain ⟨h₁,h₂⟩:=abs_le.mp hFine
  change -(15*w)≤w*u.2-w*a.1*(w*u.1)-w*a.2 at h₁
  change w*u.2-w*a.1*(w*u.1)-w*a.2≤15*w at h₂
  constructor
  · apply le_of_mul_le_mul_left _ hw
    nlinarith only [h₁,hZ₀,hB₀]
  · apply le_of_mul_le_mul_left _ hw
    rw [mul_add,mul_comm w (2*(U:ℝ)),mul_assoc,hUw]
    nlinarith only [h₂,hZ₁,hB₁]

/-- Uniform finite multiplicity of the genuine localized tubelet
parameter map, not a postulated overlap constant. -/
theorem rwTubeletLocal_multiplicity {U W:ℕ}(hU:0<U)(Q:ℤ×ℤ)
    (V:Finset ((ℤ×ℤ)×(ℤ×ℤ)))
    (hX:∀a∈V,a.2.1=Q.1)
    (hY:∀a∈V,-15≤(a.2.2:ℝ)∧(a.2.2:ℝ)≤2*(U:ℝ)+15)
    (t:ℤ×ℤ):
    ((V.filter (fun a=>rwLocalTubelet U W Q a.1 a.2=t)).card:ℝ)≤67:=by
  let F:=V.filter (fun a=>rwLocalTubelet U W Q a.1 a.2=t)
  by_cases hF:F.Nonempty
  · obtain ⟨a,ha⟩:=hF
    let g:((ℤ×ℤ)×(ℤ×ℤ))→ℤ:=fun b=>b.1.2
    have hG:((F.image g).card:ℝ)≤67:=by
      have hN:1≤(U:ℝ):=by exact_mod_cast hU
      have hU':0<(U:ℝ):=by exact_mod_cast hU
      have H:=rwInt_interval_count (F.image g) (g a) (show 0≤(32:ℝ) by norm_num) (by
        intro i hi
        obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hi
        have he:rwLocalTubelet U W Q b.1 b.2=rwLocalTubelet U W Q a.1 a.2:=
          (Finset.mem_filter.mp hb).2.trans (Finset.mem_filter.mp ha).2.symm
        have h₁:=congrArg Prod.fst he
        have h₂:=congrArg Prod.snd he
        change b.1.1=a.1.1 at h₁
        change (U:ℤ)*b.1.2+b.2.2+b.1.1*Q.1-(W:ℤ)*Q.2=
          (U:ℤ)*a.1.2+a.2.2+a.1.1*Q.1-(W:ℤ)*Q.2 at h₂
        rw [h₁] at h₂
        have hE:(U:ℝ)*((b.1.2:ℝ)-(a.1.2:ℝ))=(a.2.2:ℝ)-(b.2.2:ℝ):=by
          have hb':(U:ℤ)*(b.1.2-a.1.2)=a.2.2-b.2.2:=by rw [mul_sub];omega
          exact_mod_cast hb'
        have hA:=hY a (Finset.mem_filter.mp ha).1
        have hB:=hY b (Finset.mem_filter.mp hb).1
        have hR:|(a.2.2:ℝ)-(b.2.2:ℝ)| ≤32*(U:ℝ):=abs_le.mpr ⟨by linarith only [hA.1,hB.2,hN],by linarith only [hA.2,hB.1,hN]⟩
        change |(b.1.2:ℝ)-(a.1.2:ℝ)| ≤32
        apply le_of_mul_le_mul_left _ hU'
        rw [←abs_of_pos hU',←abs_mul,hE]
        rw [abs_of_pos hU']
        exact hR.trans_eq (mul_comm _ _))
      norm_num at H
      exact_mod_cast H
    have hcard:(F.image g).card=F.card:=by
      apply Finset.card_image_of_injOn
      intro a ha b hb h
      have he:rwLocalTubelet U W Q a.1 a.2=rwLocalTubelet U W Q b.1 b.2:=
        (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
      have h₁:=congrArg Prod.fst he
      change a.1.1=b.1.1 at h₁
      have h₂:=congrArg Prod.snd he
      change (U:ℤ)*a.1.2+a.2.2+a.1.1*Q.1-(W:ℤ)*Q.2=
        (U:ℤ)*b.1.2+b.2.2+b.1.1*Q.1-(W:ℤ)*Q.2 at h₂
      change a.1.2=b.1.2 at h
      rw [h₁,h] at h₂
      exact Prod.ext (Prod.ext h₁ h) (Prod.ext ((hX a (Finset.mem_filter.mp ha).1).trans (hX b (Finset.mem_filter.mp hb).1).symm) (by omega))
    rw [hcard] at hG
    exact hG
  · change (F.card:ℝ)≤_
    rw [Finset.not_nonempty_iff_eq_empty.mp hF,Finset.card_empty,Nat.cast_zero]
    norm_num

end
end R532
