module

public import Gap.Core.RankOne.Primitive
public import Gap.Selection.RankThreeDistributionEndpoint
public import Gap.Geometry.PointwiseRoundBochner

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.RankOne

open YauGap.Geometry YauGap.Selection

variable {n : ℕ}

abbrev SmoothTangent (n : ℕ) : Submodule ℝ (Amb n → Amb n) where
  carrier := {V | ContDiff ℝ ∞ V ∧ Tangent V}
  add_mem' := by
    intro U V hU hV
    rcases hU with ⟨hU,hTU⟩
    rcases hV with ⟨hV,hTV⟩
    refine ⟨hU.add hV,?_⟩
    intro x hx
    change ⟪U x+V x,x⟫_ℝ = 0
    rw [inner_add_left,hTU x hx,hTV x hx,zero_add]
  zero_mem' := by
    refine ⟨contDiff_const,?_⟩
    intro x hx
    exact inner_zero_left _
  smul_mem' := by
    intro a V hV
    rcases hV with ⟨hV,hTV⟩
    refine ⟨hV.const_smul a,?_⟩
    intro x hx
    change ⟪a • V x,x⟫_ℝ = 0
    rw [real_inner_smul_left,hTV x hx,mul_zero]

theorem smoothTangent (V : SmoothTangent n) : ContDiff ℝ ∞ V.val ∧ Tangent V.val := V.property

def smoothEmbed (n : ℕ) : SmoothTangent n →ₗ[ℝ] SmoothRankThreeFields n where
  toFun V := ⟨embed n ∘ V.val,(embed n).toContinuousLinearMap.contDiff.comp (smoothTangent V).1⟩
  map_add' U V := Subtype.ext (funext fun x => (embed n).map_add (U.val x) (V.val x))
  map_smul' a V := Subtype.ext (funext fun x => (embed n).map_smul a (V.val x))

def tangentReduce (hn : 0 < n) : SmoothRankThreeFields n →ₗ[ℝ] SmoothTangent n where
  toFun W := ⟨tangent (reduce n ∘ W.val),tangent_contDiff ((reduce n).contDiff.comp (smoothRankThree W)),
    fun _ hx => proj_tangent hn hx _⟩
  map_add' U V := Subtype.ext (funext fun x => by
    change proj x (reduce n (U.val x+V.val x)) = proj x (reduce n (U.val x))+proj x (reduce n (V.val x))
    rw [map_add,map_add])
  map_smul' a V := Subtype.ext (funext fun x => by
    change proj x (reduce n (a • V.val x)) = a • proj x (reduce n (V.val x))
    rw [map_smul,map_smul])

def tangentEmbedProject (hn : 0 < n) : SmoothRankThreeFields n →ₗ[ℝ] SmoothRankThreeFields n :=
  (smoothEmbed n).comp (tangentReduce hn)

/-- A genuine weak tangent vector source, tested in the ambient tensor
Sobolev closure via its rotation-equivariant isometric embedding. -/
def IsWeakVector (hn : 0 < n) {t : ℝ} (Y : rankThreeSobolevSpace n t) : Prop :=
  ∀ W : SmoothRankThreeFields n,
    ⟪Y,rankThreeSobolevJet n t W⟫_ℝ = ⟪Y,rankThreeSobolevJet n t (tangentEmbedProject hn W)⟫_ℝ

def WeakVectorSupported {t : ℝ} (Y : rankThreeSobolevSpace n t) (S : Set (Amb n)) : Prop :=
  ∀ V : SmoothTangent n, (∀ x ∈ S, V.val =ᶠ[𝓝[sphere (0 : Amb n) (Real.sqrt n)] x] 0) →
    ⟪Y,rankThreeSobolevJet n t (smoothEmbed n V)⟫_ℝ = 0

theorem IsWeakVector.support_to_rankThree (hn : 0 < n) {t : ℝ}
    {Y : rankThreeSobolevSpace n t} {S : Set (Amb n)}
    (hY : IsWeakVector hn Y) (hS : WeakVectorSupported Y S) :
    RankThreeDistributionSupported Y S := by
  intro W hW
  rw [hY W]
  apply hS (tangentReduce hn W)
  intro x hx
  filter_upwards [hW x hx] with z hz
  change proj z (reduce n (W.val z)) = 0
  rw [show W.val z = 0 from hz,map_zero,map_zero]

/-- Any bounded linear functional of the true smooth tangent vector test
jets gives an embedded weak vector distribution in the same dimension. -/
theorem exists_weakVector (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (F : SmoothTangent n →ₗ[ℝ] ℝ) {N : ℝ} (hN : 0 ≤ N)
    (hF : ∀ V, |F V| ≤ N*hOne t V.val) :
    ∃ Y : rankThreeSobolevSpace n t, ‖Y‖ ≤ N*Real.sqrt 2 ∧
      ∀ W : SmoothRankThreeFields n,
        ⟪Y,rankThreeSobolevJet n t W⟫_ℝ = F (tangentReduce hn W) := by
  let j := rankThreeSobolevJet n t
  let f := F.comp (tangentReduce hn)
  refine exists_denseHilbert_dual j (rankThreeSobolevJet_dense n t) f
    (mul_nonneg hN (Real.sqrt_nonneg _)) ?_
  intro W
  change |F (tangentReduce hn W)| ≤ N*Real.sqrt 2*‖j W‖
  rw [rankThreeSobolevJet_norm ht.le W]
  exact (hF _).trans ((mul_le_mul_of_nonneg_left (tangent_reduce_bound hn ht (smoothRankThree W)) hN).trans_eq (by ring))

theorem hOne_zero_of_zero_on_sphere (hn : 0 < n) (t : ℝ)
    {V : Amb n → Amb n} (hV : ContDiff ℝ ∞ V)
    (h0 : ∀ x, ‖x‖ = Real.sqrt n → V x = 0) : hOne t V = 0 := by
  have hval : (fun x => ‖V x‖^2) =ᵐ[round n] (fun _ => (0:ℝ)) :=
    (round_support n).mono (fun x hx => by simp only [h0 x hx,norm_zero,zero_pow two_ne_zero])
  have hgrad : (fun x => hsSq (covD V x)) =ᵐ[round n] (fun _ => (0:ℝ)) := by
    filter_upwards [round_support n] with x hx
    have hd := covD_eqOn_round hn hV (contDiff_const (c := (0 : Amb n))) h0 hx
    have hzero : covD (fun _ : Amb n => (0 : Amb n)) x = 0 := by
      unfold covD
      rw [fderiv_const_apply]
      ext1 a
      change proj x ((0 : End n) (proj x a)) = (0 : End n) a
      rw [show (0 : End n) (proj x a) = 0 from rfl,map_zero]
      rfl
    change hsSq (covD V x) = 0
    rw [hd,hzero,hsSq,map_zero,norm_zero,zero_pow two_ne_zero]
  simp only [hOne,integral_congr_ae hval,integral_congr_ae hgrad,integral_zero,
    mul_zero,add_zero,Real.sqrt_zero]

theorem weakVectorFunctional_sphere_congr (hn : 0 < n) {t N : ℝ}
    (F : SmoothTangent n →ₗ[ℝ] ℝ) (hF : ∀ V, |F V| ≤ N*hOne t V.val)
    {U V : SmoothTangent n} (hEq : ∀ x, ‖x‖ = Real.sqrt n → U.val x = V.val x) : F U = F V := by
  have hW : hOne t (U-V).val = 0 :=
    hOne_zero_of_zero_on_sphere hn t (smoothTangent (U-V)).1 (fun x hx => by
      change U.val x-V.val x = 0
      rw [hEq x hx,sub_self])
  have h := hF (U-V)
  rw [hW,mul_zero,abs_nonpos_iff,F.map_sub,sub_eq_zero] at h
  exact h

theorem tangentReduce_embed_eqOn_sphere (hn : 0 < n) (V : SmoothTangent n)
    (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
    (tangentReduce hn (smoothEmbed n V)).val x = V.val x := by
  change proj x (reduce n (embed n (V.val x))) = V.val x
  rw [reduce_embed]
  exact tangent_eq ((smoothTangent V).2 x hx)

theorem exists_weakVector_supported (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (F : SmoothTangent n →ₗ[ℝ] ℝ) {N : ℝ} (hN : 0 ≤ N)
    (hF : ∀ V, |F V| ≤ N*hOne t V.val) {S : Set (Amb n)}
    (hS : ∀ V : SmoothTangent n, (∀ x ∈ S, V.val =ᶠ[𝓝[sphere (0 : Amb n) (Real.sqrt n)] x] 0) →
      F V = 0) :
    ∃ Y : rankThreeSobolevSpace n t, ‖Y‖ ≤ N*Real.sqrt 2 ∧ IsWeakVector hn Y ∧
      WeakVectorSupported Y S ∧ ∀ V : SmoothTangent n, ⟪Y,rankThreeSobolevJet n t (smoothEmbed n V)⟫_ℝ = F V := by
  obtain ⟨Y,hYn,hY⟩ := exists_weakVector hn ht F hN hF
  have hRep (V : SmoothTangent n) : ⟪Y,rankThreeSobolevJet n t (smoothEmbed n V)⟫_ℝ = F V :=
    (hY (smoothEmbed n V)).trans
      (weakVectorFunctional_sphere_congr hn F hF (tangentReduce_embed_eqOn_sphere hn V))
  refine ⟨Y,hYn,?_,?_,hRep⟩
  · intro W
    change ⟪Y,rankThreeSobolevJet n t W⟫_ℝ =
      ⟪Y,rankThreeSobolevJet n t (smoothEmbed n (tangentReduce hn W))⟫_ℝ
    rw [hRep,hY]
  · intro W hW
    rw [hRep,hS W hW]


theorem IsWeakVector.primitive_moving_band :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ t > 0, ∀ L, ∀ hL : 0 < L, 2*(t+L) ≤ V.limit →
    ∀ (B j : ℝ) (scale : ℝ) (hs : 0 < scale),
    ∀ Y Z : rankThreeSobolevSpace n scale,
      IsWeakVector hn Y → IsWeakVector hn Z →
      WeakVectorSupported Y {x | ‖x‖ = Real.sqrt n ∧ |V.level t x-j| ≤ B} →
      WeakVectorSupported Z {x | ‖x‖ = Real.sqrt n ∧ |V.level t x| ≤ B} →
      let d := max 0 (|j|-2*(max 0 B+4)-144*Real.log ((t+L)/t)-2)
      |⟪Y,rankThreeDistributionPrimitive hn hs hL.le Z⟫_ℝ| ≤
        C*(1+L/scale)*Real.exp (-c*d^2)*‖Y‖*‖Z‖ := by
  obtain ⟨C,c,hC,hc,hEst⟩ := rankThreeDistributionPrimitive_moving_level_bound
  refine ⟨C,c,hC,hc,?_⟩
  intro n hn V t ht L hL hT B j scale hs Y Z hY hZ hSY hSZ
  exact hEst n hn V t ht L hL hT B j scale hs Y Z
    (hY.support_to_rankThree hn hSY) (hZ.support_to_rankThree hn hSZ)

theorem IsWeakVector.endpoint_moving_band :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ t > 0, ∀ L, ∀ hL : 0 < L, 2*(t+L) ≤ V.limit →
    ∀ (B j : ℝ) (scale : ℝ) (hs : 0 < scale),
    ∀ Y Z : rankThreeSobolevSpace n scale,
      IsWeakVector hn Y → IsWeakVector hn Z →
      WeakVectorSupported Y {x | ‖x‖ = Real.sqrt n ∧ |V.level t x-j| ≤ B} →
      WeakVectorSupported Z {x | ‖x‖ = Real.sqrt n ∧ |V.level t x| ≤ B} →
      let d := max 0 (|j|-2*(max 0 B+4)-144*Real.log ((t+L)/t)-2)
      |⟪Y,rankThreeDistributionEnd hn hs hL Z⟫_ℝ| ≤
        C*(1+L/scale)*Real.exp (-c*d^2)*‖Y‖*‖Z‖ := by
  obtain ⟨C,c,hC,hc,hEst⟩ := rankThreeDistributionEnd_moving_level_bound
  refine ⟨C,c,hC,hc,?_⟩
  intro n hn V t ht L hL hT B j scale hs Y Z hY hZ hSY hSZ
  exact hEst n hn V t ht L hL hT B j scale hs Y Z
    (hY.support_to_rankThree hn hSY) (hZ.support_to_rankThree hn hSZ)

end YauGap.RankOne
