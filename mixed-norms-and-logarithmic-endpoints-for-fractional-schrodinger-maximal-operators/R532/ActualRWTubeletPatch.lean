module
public import R532.ActualRWTubeletLocalEnergy

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def rwTubeletPatchAtQ (δ w:ℝ)(U W:ℕ)(P T:Finset (ℤ×ℤ))(Q:ℤ×ℤ):Finset ((ℤ×ℤ)×(ℤ×ℤ)):=
  (T.image (rwParent U)).biUnion (fun B=>((rwTubeletPatch δ w U W P T B).filter (fun a=>a.1=Q)).image
    (fun a=>(B,a.2)))

theorem rwTubeletPatchAtQ_mem {δ w:ℝ}{U W:ℕ}{P T:Finset (ℤ×ℤ)}{Q B u:ℤ×ℤ}:
    (B,u)∈rwTubeletPatchAtQ δ w U W P T Q↔∃p∈P,rwParent W p=Q∧rwTubeletLabel δ w U B p=u ∧
      ∃t∈T,rwParent U t=B ∧ |rwCornerResidual w u (rwTubeRemainder U t)| ≤15*w:=by
  constructor
  · intro h
    obtain ⟨A,hA,h⟩:=Finset.mem_biUnion.mp h
    obtain ⟨a,ha,he⟩:=Finset.mem_image.mp h
    have h₁:=congrArg Prod.fst he
    have h₂:=congrArg Prod.snd he
    change A=B at h₁
    subst A
    obtain ⟨haU,haQ⟩:=Finset.mem_filter.mp ha
    obtain ⟨haP,t,ht,hBt,hFine⟩:=Finset.mem_filter.mp haU
    obtain ⟨p,hp,hpU⟩:=Finset.mem_image.mp haP
    have hpQ:=congrArg Prod.fst hpU
    have hpu:=congrArg Prod.snd hpU
    change rwParent W p=a.1 at hpQ
    change rwTubeletLabel δ w U B p=a.2 at hpu
    change a.2=u at h₂
    exact ⟨p,hp,hpQ.trans haQ,hpu.trans h₂,t,ht,hBt,by rwa [h₂] at hFine⟩
  · rintro ⟨p,hp,hpQ,hpU,t,ht,hBt,hFine⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨B,Finset.mem_image.mpr ⟨t,ht,hBt⟩,Finset.mem_image.mpr ⟨(Q,u),?_,rfl⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,hp,Prod.ext hpQ hpU⟩,t,ht,hBt,hFine⟩,rfl⟩

theorem rwTubeletParent_slope {δ:ℝ}(hδ:0<δ){U W:ℕ}(hU:0<U)
    (hW:0<W)(hWρ:(W:ℝ)*((U:ℝ)*δ)=1){t:ℤ×ℤ}
    (ht:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1):
    -1≤((U:ℝ)*δ)*(rwParent U t).1∧((U:ℝ)*δ)*(((rwParent U t).1:ℝ)+1)≤1:=by
  let ρ:ℝ:=(U:ℝ)*δ
  have hρ:0<ρ:=mul_pos (by exact_mod_cast hU) hδ
  have hU':(U:ℤ)≠0:=by exact_mod_cast hU.ne'
  have hW':(W:ℤ)≤(W:ℤ):=le_rfl
  have hEq:δ*((U*W:ℕ):ℝ)=1:=by
    push_cast
    nlinarith only [hWρ]
  have ha:-(U:ℤ)*(W:ℤ)≤t.1:=by
    have H:-(δ*((U:ℝ)*(W:ℝ)))≤δ*t.1:=by
      have hE:δ*((U:ℝ)*(W:ℝ))=1:=by simpa only [Nat.cast_mul] using hEq
      rw [hE];exact ht.1
    have H':(-((U:ℝ)*(W:ℝ)))≤(t.1:ℝ):=le_of_mul_le_mul_left (by rw [mul_neg];exact H) hδ
    have H'':-((U*W:ℕ):ℤ)≤t.1:=by exact_mod_cast H'
    push_cast at H''
    simpa only [neg_mul] using H''
  have hb:t.1<(U:ℤ)*(W:ℤ):=by
    have H:δ*(t.1:ℝ)<δ*((U:ℝ)*(W:ℝ)):=by
      have hE:δ*((U:ℝ)*(W:ℝ))=1:=by simpa only [Nat.cast_mul] using hEq
      rw [hE];linarith only [ht.2,hδ]
    exact_mod_cast (lt_of_mul_lt_mul_left H hδ.le)
  have hL:-(W:ℤ)≤(rwParent U t).1:=by
    have hUpos:0<(U:ℤ):=by exact_mod_cast hU
    have hH:=Int.mul_ediv_add_emod t.1 (U:ℤ)
    have hM:=Int.emod_lt_of_pos t.1 hUpos
    by_contra h
    have he:t.1/(U:ℤ)+1≤-(W:ℤ):=by change ¬ -(W:ℤ)≤t.1/(U:ℤ) at h;omega
    have H:=mul_le_mul_of_nonneg_left he hUpos.le
    rw [mul_add,mul_one,mul_neg,←neg_mul] at H
    omega
  have hR:(rwParent U t).1+1≤(W:ℤ):=by
    have hUpos:0<(U:ℤ):=by exact_mod_cast hU
    have hH:=Int.mul_ediv_add_emod t.1 (U:ℤ)
    have hM:=Int.emod_nonneg t.1 hU'
    by_contra h
    have he:(W:ℤ)≤t.1/(U:ℤ):=by change ¬ t.1/(U:ℤ)+1≤(W:ℤ) at h;omega
    have H:=mul_le_mul_of_nonneg_left he hUpos.le
    omega
  have H₁:-(W:ℝ)≤((rwParent U t).1:ℝ):=by exact_mod_cast hL
  have H₂:((rwParent U t).1:ℝ)+1≤W:=by exact_mod_cast hR
  constructor
  · have H:=mul_le_mul_of_nonneg_left H₁ hρ.le
    change ρ*-(W:ℝ)≤_ at H
    rw [mul_neg,mul_comm ρ,hWρ] at H
    exact H
  · exact (mul_le_mul_of_nonneg_left H₂ hρ.le).trans_eq (by rw [mul_comm,hWρ])

end
end R532
