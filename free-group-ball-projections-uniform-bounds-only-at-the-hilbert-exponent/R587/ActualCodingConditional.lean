module
public import R587.ActualCodingUniformParameters
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The exact integer shift for a gap word, at the single common L. -/
def codingShift {n k:ℕ}(hk:0<k)(L c N d:ℕ)(U:Fin d→Fin n×Bool)
    (g:Fin (d+1)→FreeRankTwo):ℤ:=
  integerAlpha (markedH hk (patternOfGaps (k:=k) d U g).word) L k c N

/-- All sufficiently large integers M and N; the shared length choice
does not depend on the conditioned skeleton or the gap sample. -/
theorem coding_conditional {A₀ C₁ η:ℝ}(hA:0<A₀)(hC:0≤C₁)(hη:0<η):
    ∃ K:ℕ, A₀+1≤(K:ℝ) ∧ ∃ C:ℝ,0<C ∧ ∃ M₀:ℕ,
      ∀ M≥M₀, let n:=codingN M; let k:=codingK A₀ M;
        ∃ hk:0<k, Nonempty (SmallRadialProjection k) ∧
        ∀ (D:SmallRadialProjection k)(c N:ℕ), (c:ℝ)≤C₁*n → C*(M:ℝ)^8≤N →
          ∃ L:ℕ, 0<L ∧
          Function.Injective (prefixLift (prefixFamily n k) (paperExponents L)) ∧
          (∀ (d:ℕ)(U:Fin d→Fin n×Bool)(g:Fin (d+1)→FreeRankTwo),
            skeletonValid d U g → ∀i j:Fin k,
            prefixLift (prefixFamily n k) (paperExponents L)
              (FreeGroup.mk (markedWord i j (patternOfGaps (k:=k) d U g).word))∈freeWordBall 2 N ↔
            (d:ℤ)-(c:ℤ)+codingShift hk L c N d U g≤(i.val:ℤ)-(j.val:ℤ)) ∧
          ∀ (d:ℕ)(U:Fin d→Fin n×Bool), |(d:ℝ)-c|≤(k:ℝ)/4 →
            (gapProduct D d U).real {g|η < |((codingShift hk L c N d U g:ℤ):ℝ)| / (M:ℝ)}≤η/2:=by
  obtain ⟨K,hK₀,hK,hKpow⟩:=coding_K_exists A₀
  let C₂:ℝ:=C₁+K+1
  let U₀:ℝ:=5*(K+1)*gapMeanConstant 7 C₂ (η/2)
  let G:ℝ:=gapConcentrationC 7 C₂ (η/2)*(K+1)*(1+5/A₀)
  let E:ℝ:=4*(10+K)*(C₁+K+2)+G+K*U₀
  let P₀:ℕ:=⌈1+2*(E+C₂)/η⌉₊
  let C:ℝ:=(P₀:ℝ)*C₂+(C₁+1)*U₀
  have hC₂:0<C₂:=by dsimp [C₂]; positivity
  obtain ⟨_,_,hU,hG⟩:=gapConcentration_parameter_bounds (C₀:=7) (by norm_num) hC₂.le (show 0<η/2 by positivity)
  have hU₀:0≤U₀:=by dsimp [U₀];positivity
  have hG₀:0≤G:=by dsimp [G];positivity
  have hE:0≤E:=by dsimp [E];positivity
  have hP':1+2*(E+C₂)/η≤(P₀:ℝ):=Nat.le_ceil _
  have hP:0<P₀:=by
    have hp:0<(P₀:ℝ):=lt_of_lt_of_le (by positivity) hP'
    exact_mod_cast hp
  have hPlarge:2*(E+C₂)≤η*P₀:=by
    have h:= (div_le_iff₀ hη).mp (show 2*(E+C₂)/η≤(P₀:ℝ) by linarith)
    linarith
  have hCp:0<C:=by dsimp [C];positivity
  obtain ⟨M₀,hM₀⟩:=coding_M_exists hA hη
  refine ⟨K,hK,C,hCp,M₀,?_⟩
  intro M hM
  dsimp only
  obtain ⟨hM₂,hMA,hMη⟩:=hM₀ M hM
  have hMp:0<M:=by omega
  let n:=codingN M
  let k:=codingK A₀ M
  have hk₂:2≤k:=codingK_ge_two hA hMp hMA
  have hk:0<k:=by omega
  refine ⟨hk,smallRadialProjection_nonempty hk₂,?_⟩
  intro D c N hc hN
  let μ:=actualGapCenter 7 C₂ (η/2) n D (isolatedLengthReal n k)
  obtain ⟨_,_,hμ,hμb,hdev⟩:=coding_deviation_constants hA hC hη hM₂ hK D
  change 0≤μ at hμ
  change μ≤U₀*(M:ℝ)^2 at hμb
  change gapConcentrationC 7 C₂ (η/2)*n*gapRoot k*(1+Real.log (2*n)/k)≤G*(M:ℝ)^5 at hdev
  have hkreal:(k:ℝ)≤(K:ℝ)*(M:ℝ)^3:=by exact_mod_cast codingK_natUpper hA hMp hK
  have hcreal:(c:ℝ)≤C₁*(M:ℝ)^4:=by simpa [codingN] using hc
  have hNL:((P₀:ℝ)*(K+C₁+1)+(C₁+1)*U₀)*(M:ℝ)^8≤N:=by
    convert hN using 2
    dsimp [C,C₂]
    ring
  let L:=chosenL (((c:ℝ)+1)*μ) k c N
  have hL:0<L:=coding_L_positive hMp hP hμ hμb hU₀ hC (by positivity) hkreal hcreal hNL
  refine ⟨L,hL,prefixLift_injective _ _ (paperExponents_pos hL),?_,?_⟩
  · intro d U g hvalid i j
    let p:=patternOfGaps (k:=k) d U g
    have hp:p.validGaps:=patternOfGaps_valid d U g
    have H:=marked_ball_selector hL hk p.word (patternOfGaps_clean d U g hvalid) (p.middle hp) c N i j
    have hcount:uCount p.word=d:= (p.counts hp).1.trans (patternOfGaps_d d U g)
    rw [hcount] at H
    exact H
  · intro d U hd
    have hd':|(d:ℝ)-c|≤(k:ℝ)/4:=hd
    obtain ⟨hdegree,hdcount,hspread⟩:=coding_good_degree hA hMp hK hc hd'
    have hn₂:2≤n:=by unfold n codingN; nlinarith [Nat.pow_le_pow_left hM₂ 4]
    have hconc:=gapProduct_length_concentration (n:=n) hC₂.le (show 0<η/2 by positivity)
      hn₂ D d hdcount U
    apply le_trans _ hconc
    apply measureReal_mono (h₂:=measure_ne_top _ _)
    intro g hg
    change η < |((codingShift hk L c N d U g:ℤ):ℝ)| / (M:ℝ) at hg
    change gapConcentrationC 7 C₂ (η/2)*n*gapRoot k*(1+Real.log (2*n)/k)<
      |(((patternOfGaps (k:=k) d U g).gaps.map isolatedGapLength).sum:ℝ)-((d:ℝ)+1)*μ|
    by_contra! hgood
    let p:=patternOfGaps (k:=k) d U g
    have hp:p.validGaps:=patternOfGaps_valid d U g
    have hpd:p.d=d:=patternOfGaps_d d U g
    have hw:bitWidth n k≤(4+K)*M:=
      (codingBitWidth_upper hMp (show n=M^4 from rfl) (codingK_natUpper hA hMp hK) hKpow).trans (by nlinarith)
    have hgap:|((p.gaps.map isolatedGapLength).sum:ℝ)-((p.d:ℝ)+1)*μ|≤G*(M:ℝ)^5:=by
      rw [hpd]
      exact hgood.trans hdev
    have hH:=coding_good_H_bound hk hMp p hp μ U₀ G (C₁+K) hμ hμb hU₀ hG₀ (by positivity) hw
      (by rw [hpd];exact hdegree) (by rw [hpd];exact hspread) hgap
    have hH':|(markedH hk p.word:ℝ)-((c:ℝ)+1)*μ|≤E*(M:ℝ)^5:=by
      convert hH using 2 <;> dsimp [E] <;> ring
    have hshift:|((integerAlpha (markedH hk p.word) L k c N:ℤ):ℝ)| / (M:ℝ)≤η:=
      (coding_uniform_rounding hMp hP hη hμ hμb hU₀ hE hC (by positivity) hkreal hcreal hH'
        hMη (by simpa [C₂,add_assoc,add_left_comm,add_comm] using hPlarge) hNL).2
    exact (not_lt_of_ge hshift) hg

end PaperGenerator
end R587
