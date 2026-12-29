module
public import R532.ActualRWResidualHighLow

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwTubeRemainder (U:ℕ)(t:ℤ×ℤ):ℤ×ℤ:=(t.1%(U:ℤ),t.2%(U:ℤ))

def rwTubeletAffine (δ:ℝ)(U:ℕ)(B:ℤ×ℤ)(q:ℝ×ℝ):ℝ×ℝ:=
  (q.1,(q.2-((U:ℝ)*δ*B.1)*q.1-((U:ℝ)*δ*B.2))/((U:ℝ)*δ))

def rwFloorCell (w:ℝ)(q:ℝ×ℝ):ℤ×ℤ:=(⌊q.1/w⌋,⌊q.2/w⌋)

def rwTubeletLabel (δ w:ℝ)(U:ℕ)(B p:ℤ×ℤ):ℤ×ℤ:=
  rwFloorCell w (rwTubeletAffine δ U B (rwCellCorner δ p))

theorem rwFloorCell_member {w:ℝ}(hw:0<w)(q:ℝ×ℝ):
    q∈rwCell w (rwFloorCell w q):=by
  have H(x:ℝ):x∈Ico (w*(⌊x/w⌋:ℤ)) (w*((⌊x/w⌋:ℤ)+1)):=by
    have hL:=Int.floor_le (x/w)
    have hU:=Int.lt_floor_add_one (x/w)
    constructor
    · have H := (le_div_iff₀ hw).mp hL
      simpa only [mul_comm] using H
    · have H: x<((⌊x/w⌋:ℤ):ℝ)*w+1*w:=by
        have hU := (div_lt_iff₀ hw).mp hU
        simpa only [add_mul,one_mul] using hU
      push_cast
      nlinarith only [H]
  exact ⟨H q.1,H q.2⟩

theorem rwTubeRemainder_bounds {U:ℕ}(hU:0<U)(t:ℤ×ℤ):
    0≤(rwTubeRemainder U t).1∧(rwTubeRemainder U t).1<(U:ℤ)∧
    0≤(rwTubeRemainder U t).2∧(rwTubeRemainder U t).2<(U:ℤ):=by
  have h:(0:ℤ)<U:=by exact_mod_cast hU
  exact ⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h,
    Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩

theorem rwTubeRemainder_inj {U:ℕ}{B t s:ℤ×ℤ}(ht:rwParent U t=B)(hs:rwParent U s=B)
    (h:rwTubeRemainder U t=rwTubeRemainder U s):t=s:=by
  have h₁:=Int.mul_ediv_add_emod t.1 (U:ℤ)
  have h₂:=Int.mul_ediv_add_emod t.2 (U:ℤ)
  have h₃:=Int.mul_ediv_add_emod s.1 (U:ℤ)
  have h₄:=Int.mul_ediv_add_emod s.2 (U:ℤ)
  have hA:=congrArg Prod.fst (ht.trans hs.symm)
  have hB:=congrArg Prod.snd (ht.trans hs.symm)
  have hC:=congrArg Prod.fst h
  have hD:=congrArg Prod.snd h
  change t.1/(U:ℤ)=s.1/(U:ℤ) at hA
  change t.2/(U:ℤ)=s.2/(U:ℤ) at hB
  change t.1%(U:ℤ)=s.1%(U:ℤ) at hC
  change t.2%(U:ℤ)=s.2%(U:ℤ) at hD
  apply Prod.ext
  · calc
      t.1 = _ := h₁.symm
      _ = _ := by rw [hA,hC]
      _ = s.1 := h₃
  · calc
      t.2 = _ := h₂.symm
      _ = _ := by rw [hB,hD]
      _ = s.2 := h₄

theorem rwTubeRemainder_slope {w:ℝ}{U:ℕ}(hw:0<w)(hU:0<U)
    (hUw:(U:ℝ)*w=1)(t:ℤ×ℤ):
    |w*(rwTubeRemainder U t).1| ≤1:=by
  obtain ⟨h₁,h₂,_,_⟩:=rwTubeRemainder_bounds hU t
  have H₁:0≤((rwTubeRemainder U t).1:ℝ):=by exact_mod_cast h₁
  have H₂:((rwTubeRemainder U t).1:ℝ)≤U:=by exact_mod_cast h₂.le
  rw [abs_of_nonneg (mul_nonneg hw.le H₁)]
  exact (mul_le_mul_of_nonneg_left H₂ hw.le).trans_eq (by rw [mul_comm,hUw])

theorem rwTubeletAffine_residual {δ w:ℝ}(hδ:0<δ){U:ℕ}(hU:0<U)
    (hUw:(U:ℝ)*w=1)(p t:ℤ×ℤ):
    let z:=rwTubeletAffine δ U (rwParent U t) (rwCellCorner δ p)
    let a:=rwTubeRemainder U t
    z.2-w*((a.1:ℝ)*z.1+(a.2:ℝ))=rwCornerResidual δ p t/((U:ℝ)*δ):=by
  dsimp[rwTubeletAffine,rwCellCorner,rwParent,rwTubeRemainder,rwCornerResidual]
  have h₁:=Int.mul_ediv_add_emod t.1 (U:ℤ)
  have h₂:=Int.mul_ediv_add_emod t.2 (U:ℤ)
  have ha: (U:ℝ)*((t.1/(U:ℤ):ℤ):ℝ)+((t.1%(U:ℤ):ℤ):ℝ)=(t.1:ℝ):=by exact_mod_cast h₁
  have hb: (U:ℝ)*((t.2/(U:ℤ):ℤ):ℝ)+((t.2%(U:ℤ):ℤ):ℝ)=(t.2:ℝ):=by exact_mod_cast h₂
  have hU':(U:ℝ)≠0:=by exact_mod_cast hU.ne'
  apply (eq_div_iff (mul_ne_zero hU' hδ.ne')).2
  have hC:((U:ℝ)*δ)≠0:=mul_ne_zero hU' hδ.ne'
  calc
    _=δ*(p.2:ℝ)-(U:ℝ)*δ*((t.1/(U:ℤ):ℤ):ℝ)*(δ*(p.1:ℝ))-
        (U:ℝ)*δ*((t.2/(U:ℤ):ℤ):ℝ)-
          ((U:ℝ)*w)*δ*(((t.1%(U:ℤ):ℤ):ℝ)*(δ*(p.1:ℝ))+((t.2%(U:ℤ):ℤ):ℝ)):=by
            field_simp [hU',hδ.ne'] <;> ring
    _=_:=by rw [hUw]; nlinarith only [congrArg (fun x:ℝ=>δ*(δ*(p.1:ℝ))*x) ha,
       congrArg (fun x:ℝ=>δ*x) hb]

 
theorem rwTubeletLabel_fine {δ w:ℝ}(hδ:0<δ)(hw:0<w){U:ℕ}(hU:0<U)
    (hUw:(U:ℝ)*w=1){p t:ℤ×ℤ}(hFine:|rwCornerResidual δ p t| ≤12*δ):
    |rwCornerResidual w (rwTubeletLabel δ w U (rwParent U t) p) (rwTubeRemainder U t)| ≤15*w:=by
  let B:=rwParent U t
  let z:=rwTubeletAffine δ U B (rwCellCorner δ p)
  let u:=rwTubeletLabel δ w U B p
  let a:=rwTubeRemainder U t
  have hz:z∈rwCell w u:=rwFloorCell_member hw z
  have hA:=rwTubeRemainder_slope hw hU hUw t
  have hC:=rwCornerResidual_close hw hA hz
  have hE:z.2-w*((a.1:ℝ)*z.1+(a.2:ℝ))=rwCornerResidual δ p t/((U:ℝ)*δ):=
    rwTubeletAffine_residual hδ hU hUw p t
  have hP:0<(U:ℝ)*δ:=mul_pos (by exact_mod_cast hU) hδ
  have hR:|z.2-w*((a.1:ℝ)*z.1+(a.2:ℝ))| ≤12*w:=by
    rw [hE,abs_div,abs_of_pos hP,div_le_iff₀ hP]
    rw [show 12*w*((U:ℝ)*δ)=12*δ by calc
      _=12*δ*((U:ℝ)*w):=by ring
      _=_:=by rw [hUw,mul_one]]
    exact hFine
  have H:=abs_sub_abs_le_abs_sub (rwCornerResidual w u a) (z.2-w*((a.1:ℝ)*z.1+(a.2:ℝ)))
  rw [abs_sub_comm (rwCornerResidual w u a)] at H
  linarith only [H,hC,hR,hw]

end
end R532
