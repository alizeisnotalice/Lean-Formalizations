module
public import R532.ActualCFJLZTreeGlobal

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 2000000

abbrev TubeIndex:=ℤ×ℤ

def literalTubeFreq (T:CFJLZTree)(i:TubeIndex):ℝ:=(i.1:ℝ)/T.H

def literalGroupMass (T:CFJLZTree)(J:TubeIndex→Finset ℤ)(c:TubeIndex→ℤ→ℂ)(i:TubeIndex):ℝ:=
    groupedPacketMass T.H (J i) (c i)

def literalTubeWeight (T:CFJLZTree)(φ:ℝ→ℝ)(K:ℝ)(N:ℕ)(i:TubeIndex):Plane→ℝ:=
    tubeWeight (K^2/T.H) (deriv φ (literalTubeFreq T i)) ((i.2:ℝ)*(K^2/T.H)) N

def literalTubePacket (T:CFJLZTree)(q Ω:LinePacket)(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)
    (K R:ℝ)(hK:0<K)(hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2)
    (hΩ:Function.support ((𝓕 Ω:LinePacket):ℝ→ℂ)⊆Icc (-R) R)
    (J:TubeIndex→Finset ℤ)(c:TubeIndex→ℤ→ℂ)(i:TubeIndex):Packet:=
    actualGroupedPhysical q Ω φ hf (literalTubeFreq T i) T.H K R T.H_pos hK hS hΩ (J i) (c i)

def literalTreeData (T:CFJLZTree)(q Ω:LinePacket)(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)
    (K R κ δ:ℝ)(N:ℕ)(hK:0<K)(hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2)
    (hΩ:Function.support ((𝓕 Ω:LinePacket):ℝ→ℂ)⊆Icc (-R) R)
    (J:TubeIndex→Finset ℤ)(c:TubeIndex→ℤ→ℂ)(S:Finset TubeIndex)(leaf:TubeIndex→ℕ):CFJLZTreeData TubeIndex where
  T:=T
  S:=S
  leaf:=leaf
  p:=literalGroupMass T J c
  w:=literalTubeWeight T φ K N
  F:=literalTubePacket T q Ω φ hf K R hK hS hΩ J c
  slope:=deriv φ
  Λ:=T.H^(-1+δ)
  κ:=κ

theorem literalTubeFreq_pair_inj (T:CFJLZTree)(i j:TubeIndex)
    (h:literalTubeFreq T i=literalTubeFreq T j)(hl:i.2=j.2):i=j:=by
  have he:(i.1:ℝ)=(j.1:ℝ):=(div_left_inj' T.H_pos.ne').mp h
  exact Prod.ext (by exact_mod_cast he) hl

/-- Literal finite grouped-packet version of Lemma 2.7. All packet
Fourier support, (2.22) for m=1, leaf rows, N/W/cutoffs, and interior and
exceptional weighted stages are established in the proof. -/
theorem actual_CFJLZ_lemma27_grouped_finite (q Ω:LinePacket)
    (hq:HasCompactSupport (q:ℝ→ℂ))(hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2)
    {ε κ M Nbound R c δ:ℝ}(hε:0<ε)(hκ:0<κ)(hM:0≤M)(hNb:0≤Nbound)(hR:0≤R)(hc:0<c)(hδ:0≤δ)
    (hΩ:Function.support ((𝓕 Ω:LinePacket):ℝ→ℂ)⊆Icc (-R) R){N:ℕ}(hN:1<N):
    ∃n:ℕ,8≤(2:ℝ)^n ∧ ∃C:ℝ,0≤C ∧
    ∀(T:CFJLZTree)(K:ℝ)(hHK:T.H≤K)(hH:8≤T.H)(hL:(T.branching:ℝ)=(2:ℝ)^n)
      (hRatio:K/T.H≤T.branching)(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)
      (hφ:∀x∈phaseDomain,∀j≤max 3 N,|iteratedDeriv j φ x|≤Nbound)
      (hcurv:∀x∈phaseDomain,c≤|iteratedDeriv 2 φ x|)
      (J:TubeIndex→Finset ℤ)(coef:TubeIndex→ℤ→ℂ)(S:Finset TubeIndex)(leaf:TubeIndex→ℕ)
      (hgroup:∀i∈S,∀j∈J i,(i.2:ℝ)*(K^2/T.H)≤tubeTranslation T.H j ∧
        tubeTranslation T.H j≤((i.2:ℝ)+1)*(K^2/T.H))
      (hpos:∀i∈S,0<literalGroupMass T J coef i)
      (hmass:∑i∈S,literalGroupMass T J coef i≤M)
      (hLeaf:∀i∈S,leaf i<T.nodeCount 0)
      (hFreq:∀i∈S,literalTubeFreq T i∈T.interval 0 (leaf i)),
    ∑r∈Finset.range (T.depth+1),treeLevelEnergy
      (literalTreeData T q Ω φ hf K R κ δ N (T.H_pos.trans_le hHK) hS hΩ J coef S leaf) r≤ENNReal.ofReal (C*K^ε):=by
  obtain ⟨Cp,hCp,hpacket⟩:=actualGroupedPhysical_decay q Ω hq hS hNb N
  obtain ⟨n,hn,C,hC,h⟩:=actual_CFJLZ_lemma27_finite hε hκ hM hNb hR hc hCp hN
  refine ⟨n,hn,C,hC,?_⟩
  intro T K hHK hH hL hRatio φ hf hφ hcurv J coef S leaf hgroup hpos hmass hLeaf hFreq
  let D:=literalTreeData T q Ω φ hf K R κ δ N (T.H_pos.trans_le hHK) hS hΩ J coef S leaf
  let P:CFJLZPhysicalData D φ K M Nbound R N:={
    freq:=literalTubeFreq T
    intercept:=Prod.snd
    W:=K^2/T.H
    hH:=hH
    hHK:=hHK
    hW:=rfl
    hΛ:=Real.rpow_pos_of_pos T.H_pos _
    hκ:=hκ
    hp:=hpos
    hmass:=hmass
    hfreq:=hFreq
    hleaf:=hLeaf
    hslope:=rfl
    hw:=fun i hi=>by simp [D,literalTreeData,literalTubeWeight,mul_comm (K^2/T.H)]
    hf:=hf
    hφ:=hφ
    hR:=hR
    hcap:=fun r hr=>by
      change T.H^(-3:ℝ)≤T.H^(-1+δ)*T.scale r^(-1/2:ℝ)
      rw [show (-1/2:ℝ)=-(1/2) by ring]
      exact literal_cap_lower (by linarith) (T.scale_pos r) (T.scale_le_H r) hδ le_rfl
    hF:=fun i hi=>actualGroupedPhysical_support q Ω φ hf (literalTubeFreq T i) T.H K R
      T.H_pos (T.H_pos.trans_le hHK) hS hΩ (J i) (coef i)
  }
  apply h P rfl hL hRatio hcurv Prod.fst (fun i hi=>rfl)
    (fun i hi j hj=>literalTubeFreq_pair_inj T i j)
  intro i hi z
  have hν:=T.interval_bound (hLeaf i hi) (hFreq i hi)
  have hder:∀x∈phaseDomain,∀j:ℕ,2≤j→j≤max 2 N→|iteratedDeriv j φ x|≤Nbound:=
    fun x hx j hj hj' => hφ x hx j (hj'.trans (max_le_max_right N (by norm_num)))
  have hJ:∀j∈J i,(i.2:ℝ)*(K^2/T.H)≤tubeTranslation T.H j ∧
      tubeTranslation T.H j≤(i.2:ℝ)*(K^2/T.H)+(K^2/T.H):=by
    intro j hj
    obtain ⟨ha,hb⟩:=hgroup i hi j hj
    exact ⟨ha,by linarith [hb]⟩
  exact hpacket φ hf (literalTubeFreq T i) T.H K (K^2/T.H) ((i.2:ℝ)*(K^2/T.H)) R hH hHK rfl hν hder hΩ (J i) (coef i) hJ z

end
end R532.Decoupling
