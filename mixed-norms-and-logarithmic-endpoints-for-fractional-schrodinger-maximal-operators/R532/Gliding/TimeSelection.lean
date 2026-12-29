module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace R532
open MeasureTheory Set Finset Filter
open scoped Classical ENNReal Topology BigOperators
noncomputable section

def glideTimeForbidden (u:ℝ → ℝ)(G:ℝ)(p:ℚ × ℤ × ℤ):Set ℝ:=
  Icc (-(p.2.1:ℝ)*u p.1/(p.2.2:ℝ)-G)
      (-(p.2.1:ℝ)*u p.1/(p.2.2:ℝ)+G)

theorem glideTimeForbidden_volume (u:ℝ → ℝ){G:ℝ}(hG:0 ≤ G)(p:ℚ × ℤ × ℤ):
    volume (glideTimeForbidden u G p)=ENNReal.ofReal (2*G):=by
  unfold glideTimeForbidden
  rw [Real.volume_Icc]
  congr 1 <;> ring

theorem glideTimeForbidden_mem (u:ℝ → ℝ){G:ℝ}
    (p:ℚ × ℤ × ℤ){x:ℝ}(hl:p.2.2≠0)
    (h:|(p.2.1:ℝ)*u p.1+(p.2.2:ℝ)*x| ≤ G):
    x ∈ glideTimeForbidden u G p:=by
  have hl':(p.2.2:ℝ)≠0:=by exact_mod_cast hl
  have hL:1 ≤ |(p.2.2:ℝ)|:=by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |p.2.2| from Int.one_le_abs hl)
  have hx:|(p.2.2:ℝ)| * |x-(-(p.2.1:ℝ)*u p.1/(p.2.2:ℝ))| ≤ G:=by
    rw [← abs_mul]
    convert h using 1 <;> (field_simp; ring)
  have hx':|x-(-(p.2.1:ℝ)*u p.1/(p.2.2:ℝ))| ≤ G:=
    (le_mul_of_one_le_left (abs_nonneg _) hL).trans hx
  rw [abs_le] at hx'
  exact ⟨by linarith [hx'.1],by linarith [hx'.2]⟩

theorem glideTime_next (u:ℝ → ℝ)(hu:Continuous u)(hm:StrictMono u)
    {a b G:ℝ}(ha:G<u a)(hG:0<G)
    (T:Finset ℚ)(I:Finset ℤ)
    (hT:∀t ∈ T,(t:ℝ) ∈ Ioo a b)
    (hLen:2*G*(T.card:ℝ)*(I.card:ℝ)^2<u b-u a):
    ∃t:ℚ,(t:ℝ)∈Ioo a b ∧
      ∀q ∈ T,∀k ∈ I,∀l ∈ I,(k,l)≠(0,0) →
        G < |(k:ℝ)*u q+(l:ℝ)*u t|:=by
  let S:=T ×ˢ (I ×ˢ I)
  let bad:=⋃ p ∈ S,glideTimeForbidden u G p
  have hbad:volume bad ≤ ENNReal.ofReal (2*G*(T.card:ℝ)*(I.card:ℝ)^2):=by
    calc
      volume bad ≤ ∑p ∈ S,volume (glideTimeForbidden u G p):=measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal (2*G*(T.card:ℝ)*(I.card:ℝ)^2):=by
        simp only [glideTimeForbidden_volume u hG.le,Finset.sum_const,nsmul_eq_mul,Finset.card_product,S, Nat.cast_mul]
        simp only [← ENNReal.ofReal_natCast]
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
        congr 1 <;> ring
  have hn:¬Ioo (u a) (u b) ⊆ bad:=by
    intro h
    have hh:volume (Ioo (u a) (u b)) ≤ volume bad:=measure_mono h
    rw [Real.volume_Ioo] at hh
    exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hLen)).2 hLen)) (hh.trans hbad)
  obtain ⟨z,hz,hzb⟩:=not_subset.mp hn
  have hab:a<b:=hm.lt_iff_lt.mp (hz.1.trans hz.2)
  obtain ⟨y,hy,hyz⟩:=intermediate_value_Icc hab.le hu.continuousOn ⟨hz.1.le,hz.2.le⟩
  have hy':y∈Ioo a b:=by
    constructor
    · exact hm.lt_iff_lt.mp (hyz ▸ hz.1)
    · exact hm.lt_iff_lt.mp (hyz ▸ hz.2)
  have hClosed:IsClosed bad:=isClosed_biUnion_finset (fun p hp=>isClosed_Icc)
  have hOpen:IsOpen (Ioo a b ∩ u ⁻¹' badᶜ):=isOpen_Ioo.inter (hClosed.isOpen_compl.preimage hu)
  obtain ⟨t,ht⟩:=(Rat.denseRange_cast (𝕜:=ℝ)).exists_mem_open hOpen ⟨y,hy',by simpa only [Set.mem_preimage,mem_compl_iff,hyz] using hzb⟩
  refine ⟨t,ht.1,?_⟩
  intro q hq k hk l hl hNZ
  by_cases hL:l=0
  · have hK:k≠0:=by intro he;exact hNZ (by simp [he,hL])
    have hK':1 ≤ |(k:ℝ)|:=by rw [← Int.cast_abs];exact_mod_cast (show (1:ℤ) ≤ |k| from Int.one_le_abs hK)
    have hU:G<u q:=ha.trans (hm (hT q hq).1)
    rw [hL,Int.cast_zero,zero_mul,add_zero,abs_mul,abs_of_pos (hG.trans hU)]
    exact hU.trans_le (le_mul_of_one_le_left (hG.trans hU).le hK')
  · apply lt_of_not_ge
    intro hFail
    have hp:(q,k,l)∈S:=by simp [S,hq,hk,hl]
    exact ht.2 (mem_iUnion.2 ⟨(q,k,l),mem_iUnion.2 ⟨hp,glideTimeForbidden_mem u (q,k,l) hL hFail⟩⟩)

/-- Actual finite rational times with all pairwise frequencies separated;
the count is the true closed forbidden-interval volume budget. -/
theorem glideTime_simultaneous (u:ℝ → ℝ)(hu:Continuous u)(hm:StrictMono u)
    {a b G:ℝ}(ha:G<u a)(hG:0<G)(I:Finset ℤ)
    (hI:1∈I)(hI':-1∈I)(H:ℕ)
    (hLen:2*G*(H:ℝ)*(I.card:ℝ)^2<u b-u a):
    ∃T:Finset ℚ,T.card=H ∧ (∀t∈T,(t:ℝ)∈Ioo a b) ∧
      ∀q∈T,∀t∈T,q≠t→∀k∈I,∀l∈I,(k,l)≠(0,0)→
        G < |(k:ℝ)*u q+(l:ℝ)*u t|:=by
  induction H with
  | zero=>exact ⟨∅,by simp,by simp,by simp⟩
  | succ H ih=>
    have hLe:2*G*(H:ℝ)*(I.card:ℝ)^2 ≤ 2*G*((H+1:ℕ):ℝ)*(I.card:ℝ)^2:=by gcongr;exact Nat.le_succ H
    obtain ⟨T,hTC,hTI,hT⟩:=ih (hLe.trans_lt hLen)
    obtain ⟨t,ht,hNew⟩:=glideTime_next u hu hm ha hG T I hTI (by rw [hTC];exact hLe.trans_lt hLen)
    have hFresh:t∉T:=by
      intro h
      have hh:=hNew t h 1 hI (-1) hI' (by norm_num)
      norm_num at hh
      linarith
    refine ⟨insert t T,by rw [card_insert_of_notMem hFresh,hTC],?_,?_⟩
    · intro q hq;rcases mem_insert.mp hq with rfl|hq;exact ht;exact hTI q hq
    · intro q hq r hr hne k hk l hl hnz
      by_cases hq':q=t
      · subst q
        have hr':r∈T:=(mem_insert.mp hr).resolve_left hne.symm
        have hh:=hNew r hr' l hl k hk (by intro he;apply hnz;simpa [Prod.mk.injEq,and_comm] using he)
        simpa [add_comm] using hh
      · have hqT:q∈T:=(mem_insert.mp hq).resolve_left hq'
        by_cases hr':r=t
        · subst r;exact hNew q hqT k hk l hl hnz
        · exact hT q hqT r ((mem_insert.mp hr).resolve_left hr') hne k hk l hl hnz

end
end R532
