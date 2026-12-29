module
public import R532.ActualRWTubeletCoarse

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwLocalPoint (W:ℕ)(Q p:ℤ×ℤ):ℤ×ℤ:=
  (p.1-(W:ℤ)*Q.1,p.2-(W:ℤ)*Q.2)

def rwLocalTubelet (U W:ℕ)(Q B u:ℤ×ℤ):ℤ×ℤ:=
  (B.1,(U:ℤ)*B.2+u.2+B.1*Q.1-(W:ℤ)*Q.2)

theorem rwLocalPoint_injective (W:ℕ)(Q:ℤ×ℤ):Function.Injective (rwLocalPoint W Q):=by
  intro p q h
  have h₁:=congrArg Prod.fst h
  have h₂:=congrArg Prod.snd h
  dsimp[rwLocalPoint] at h₁ h₂
  exact Prod.ext (by omega) (by omega)

theorem rwLocalPoint_box {ρ:ℝ}(hρ:0<ρ){W:ℕ}(hW:0<W)(hWρ:(W:ℝ)*ρ=1)
    {Q p:ℤ×ℤ}(hQ:rwParent W p=Q):
    rwCell ρ (rwLocalPoint W Q p)⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1:=by
  have hW':0<(W:ℤ):=by exact_mod_cast hW
  have hEq₁:=Int.mul_ediv_add_emod p.1 (W:ℤ)
  have hEq₂:=Int.mul_ediv_add_emod p.2 (W:ℤ)
  have hQ₁:=congrArg Prod.fst hQ
  have hQ₂:=congrArg Prod.snd hQ
  change p.1/(W:ℤ)=Q.1 at hQ₁
  change p.2/(W:ℤ)=Q.2 at hQ₂
  have he₁:(rwLocalPoint W Q p).1=p.1%(W:ℤ):=by dsimp[rwLocalPoint];rw [hQ₁] at hEq₁;omega
  have he₂:(rwLocalPoint W Q p).2=p.2%(W:ℤ):=by dsimp[rwLocalPoint];rw [hQ₂] at hEq₂;omega
  have H(k:ℤ):Ico (ρ*((k%(W:ℤ):ℤ):ℝ)) (ρ*(((k%(W:ℤ):ℤ):ℝ)+1))⊆Ico (0:ℝ) 1:=by
    have hK:0≤((k%(W:ℤ):ℤ):ℝ):=by exact_mod_cast Int.emod_nonneg k hW'.ne'
    have hK':((k%(W:ℤ):ℤ):ℝ)+1≤W:=by exact_mod_cast (show k%(W:ℤ)+1≤(W:ℤ) from Int.emod_lt_of_pos k hW')
    intro z hz
    exact ⟨(mul_nonneg hρ.le hK).trans hz.1,hz.2.trans_le ((mul_le_mul_of_nonneg_left hK' hρ.le).trans_eq (by rw [mul_comm,hWρ]))⟩
  intro z hz
  exact ⟨H p.1 (by simpa only [rwCell,he₁] using hz.1),H p.2 (by simpa only [rwCell,he₂] using hz.2)⟩

theorem rwTubeletLocal_residual {δ w:ℝ}(hδ:0<δ)(hw:0<w){U W:ℕ}(hU:0<U)
    (hUw:(U:ℝ)*w=1)(hW:((W:ℝ)*((U:ℝ)*δ))=1)
    (Q B p:ℤ×ℤ):
    |rwCornerResidual ((U:ℝ)*δ) (rwLocalPoint W Q p)
        (rwLocalTubelet U W Q B (rwTubeletLabel δ w U B p))| ≤((U:ℝ)*δ):=by
  let ρ:ℝ:=(U:ℝ)*δ
  let z:=rwTubeletAffine δ U B (rwCellCorner δ p)
  let u:=rwTubeletLabel δ w U B p
  have hρ:0<ρ:=mul_pos (by exact_mod_cast hU) hδ
  have hz:z∈rwCell w u:=rwFloorCell_member hw z
  have hY:|z.2-w*u.2| ≤w:=by
    have H:=rwCell_coordinate_close hz (rwCell_lower_mem hw u)
    exact H.2.le
  have he:rwCornerResidual ρ (rwLocalPoint W Q p) (rwLocalTubelet U W Q B u)=
      (ρ*(U:ℝ))*(z.2-w*u.2):=by
    have h₁:ρ*(W:ℝ)=1:=by rw [mul_comm];exact hW
    have hEu:(U:ℝ)*w=1:=hUw
    calc
      _=ρ*(p.2:ℝ)-ρ*B.1*(ρ*p.1)-ρ*(U:ℝ)*B.2-ρ*u.2:=by
        unfold rwCornerResidual rwLocalPoint rwLocalTubelet
        push_cast
        nlinarith only [congrArg (fun x:ℝ=>ρ*(B.1:ℝ)*(Q.1:ℝ)*x) h₁]
      _=(ρ*(U:ℝ))*(z.2-w*u.2):=by
        dsimp[z,rwTubeletAffine,rwCellCorner]
        change _=(ρ*(U:ℝ))*(((δ*p.2-ρ*B.1*(δ*p.1)-ρ*B.2)/ρ)-w*u.2)
        field_simp [hρ.ne']
        dsimp[ρ]
        nlinarith only [congrArg (fun x:ℝ=>(U:ℝ)*δ*(u.2:ℝ)*x) hEu]
  rw [he,abs_mul,abs_of_nonneg (mul_nonneg hρ.le (Nat.cast_nonneg _))]
  exact (mul_le_mul_of_nonneg_left hY (by positivity)).trans_eq (by rw [mul_assoc,hUw,mul_one])

theorem rwTubeletLocal_six {δ w:ℝ}(hδ:0<δ)(hw:0<w){U W:ℕ}(hU:0<U)
    (hUw:(U:ℝ)*w=1)(hW:((W:ℝ)*((U:ℝ)*δ))=1)
    (Q B p:ℤ×ℤ)(hB:|((U:ℝ)*δ)*B.1| ≤1):
    rwClosedSixIncidence ((U:ℝ)*δ) ((U:ℝ)*δ) (rwLocalPoint W Q p)
      (rwLocalTubelet U W Q B (rwTubeletLabel δ w U B p)):=by
  let ρ:ℝ:=(U:ℝ)*δ
  let p':=rwLocalPoint W Q p
  let t':=rwLocalTubelet U W Q B (rwTubeletLabel δ w U B p)
  have hρ:0<ρ:=mul_pos (by exact_mod_cast hU) hδ
  have hR:=rwTubeletLocal_residual hδ hw hU hUw hW Q B p
  have ht: |ρ*t'.1| ≤1:=hB
  have H:=rwResidual_parent_thickening hρ (S:=1) (by norm_num) (p:=p') (t:=t') ht (R:=6*ρ)
    (by push_cast; simp only [one_mul]; linarith only [hR,hρ])
  have hOne (a:ℤ×ℤ):rwParent 1 a=a:=by cases a;simp [rwParent]
  have H':rwComplexPoint '' rwCell ρ p'⊆Metric.thickening (6*ρ) (rwPhysicalTube ρ t'):=by
    simpa only [Nat.cast_one,one_mul,hOne] using H
  exact H'.trans (Metric.thickening_subset_cthickening _ _)

end
end R532
