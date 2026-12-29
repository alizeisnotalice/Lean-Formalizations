module
public import R532.Gliding.MainSingularSmoothingKernel

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem mainPaperSmoothing_iterate {δ γ κ τ C:ℝ}(hC:0<C)
    (H:∀p:ℝ≥0∞,1≤p→∀g:GlideSchwartz,
      eLpNorm (mainPaperWeight (-δ) (-γ) (-κ) (-τ) g) p volume≤ENNReal.ofReal C*eLpNorm g p volume)
    (n:ℕ)(p:ℝ≥0∞)(hp:1≤p)(g:GlideSchwartz):
    eLpNorm (mainPaperWeight (-(n:ℝ)*δ) (-(n:ℝ)*γ) (-(n:ℝ)*κ) (-(n:ℝ)*τ) g) p volume ≤
      (ENNReal.ofReal C)^n*eLpNorm g p volume:=by
  induction n with
  | zero =>
      simp only [Nat.cast_zero,neg_zero,zero_mul,mainPaperWeight_zero,pow_zero,one_mul,le_refl]
  | succ n ih =>
      let f:=mainPaperWeight (-(n:ℝ)*δ) (-(n:ℝ)*γ) (-(n:ℝ)*κ) (-(n:ℝ)*τ) g
      have hE:mainPaperWeight (-(↑(n+1):ℝ)*δ) (-(↑(n+1):ℝ)*γ) (-(↑(n+1):ℝ)*κ) (-(↑(n+1):ℝ)*τ) g=
          mainPaperWeight (-δ) (-γ) (-κ) (-τ) f:=by
        unfold f
        rw [mainPaperWeight_add]
        congr 1 <;> push_cast <;> ring
      rw [hE]
      exact (H p hp f).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by rw [pow_succ'];ring))

/-- Positive-order smoothing with arbitrary fixed real powers of the
three iterated logarithms, all input exponents 1≤p≤∞, on genuine Schwartz
functions. No multiplier theorem or target estimate is assumed. -/
theorem mainPaperSmoothing_all {δ:ℝ}(hδ:0<δ)(γ κ τ:ℝ):
    ∃C>0,∀p:ℝ≥0∞,1≤p→∀g:GlideSchwartz,
      eLpNorm (mainPaperWeight (-δ) (-γ) (-κ) (-τ) g) p volume≤ENNReal.ofReal C*eLpNorm g p volume:=by
  obtain ⟨n,hn⟩:=exists_nat_gt δ
  have hn0:0<(n:ℝ):=hδ.trans hn
  let d:=δ/n
  have hd:0<d:=div_pos hδ hn0
  have hd1:d<1:=(div_lt_one hn0).mpr hn
  obtain ⟨C,hC,hB⟩:=mainPaperSmoothing_small hd hd1 (γ/n) (κ/n) (τ/n)
  refine ⟨C^n,by positivity,?_⟩
  intro p hp g
  have H:=mainPaperSmoothing_iterate hC hB n p hp g
  unfold d at H
  have hE(x:ℝ):-(n:ℝ)*(x/n)= -x:=by field_simp
  rw [hE δ,hE γ,hE κ,hE τ,←ENNReal.ofReal_pow hC.le] at H
  exact H

/-- Strong operator bound for the original all-log weighted-input model. -/
def mainPaperStrongBound (α s γ κ τ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ):Prop:=
  ∃C:ℝ,0<C ∧ ∀g:GlideSchwartz,eLpNorm (actualEndpointMaximal α s γ κ τ g) q (volume.restrict U)≤ENNReal.ofReal C*eLpNorm g p volume

theorem mainPaperStrongBound_zeroLogs (α s γ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ):
    mainPaperStrongBound α s γ 0 0 p q U↔mainSingularStrongBound α s γ p q U:=Iff.rfl

theorem mainPaperStrongBound_transfer {α s γ κ τ s' γ' κ' τ':ℝ}(hs:s<s')
    {p q:ℝ≥0∞}(hp:1≤p){U:Set ℝ}
    (H:mainPaperStrongBound α s γ κ τ p q U):
    mainPaperStrongBound α s' γ' κ' τ' p q U:=by
  obtain ⟨C,hC,hB⟩:=H
  let d:=s'-s
  let a:=γ'-γ
  let b:=κ'-κ
  let c:=τ'-τ
  obtain ⟨D,hD,hL⟩:=mainPaperSmoothing_all (δ:=d) (sub_pos.mpr hs) a b c
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro g
  let f:=mainPaperWeight (-d) (-a) (-b) (-c) g
  have HE:actualEndpointMaximal α s γ κ τ f=actualEndpointMaximal α s' γ' κ' τ' g:=by
    funext x
    unfold f
    rw [mainPaperWeight_maximal_transport]
    simp [d,a,b,c]
  rw [←HE,ENNReal.ofReal_mul hC.le,mul_assoc]
  exact (hB f).trans (mul_le_mul_of_nonneg_left (hL p hp g) (by positivity))

theorem mainPaperStrongBound_restrict {α s γ κ τ:ℝ}{p q:ℝ≥0∞}{U V:Set ℝ}(hUV:U⊆V)
    (H:mainPaperStrongBound α s γ κ τ p q V):mainPaperStrongBound α s γ κ τ p q U:=by
  obtain ⟨C,hC,hB⟩:=H
  refine ⟨C,hC,fun f=>?_⟩
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono hUV le_rfl)).trans (hB f)

end
end R532
