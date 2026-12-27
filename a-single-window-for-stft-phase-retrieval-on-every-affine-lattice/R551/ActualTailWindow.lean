module
public import R551.ActualTailRetrieval
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set MeasureTheory
open scoped ENNReal ContDiff

namespace ImplantConfig
variable {d : ℕ} (P : ImplantConfig d)

abbrev AtomIndex := Σ j : ℕ, Fin (P.N j) × Bool

def atomWeight (q : P.AtomIndex) : ℝ := P.α q.1

def atomCenter (w₀ : RawL2 d) (q : P.AtomIndex) : Space d :=
  (if q.2.2 then P.a (Nat.unpair q.1).1 else P.a (Nat.unpair (Nat.unpair q.1).2).1)-
    P.X w₀ q.1 q.2.1

theorem atomWeight_summable : Summable (fun q : P.AtomIndex=>|P.atomWeight q|) := by
  apply (summable_sigma_of_nonneg (fun _=>abs_nonneg _)).mpr
  refine ⟨fun j => summable_of_hasFiniteSupport (Set.toFinite _),?_⟩
  have hsum (j : ℕ) : ∑' (q : Fin (P.N j) × Bool), |P.atomWeight ⟨j,q⟩| =
      2*(P.N j:ℝ)*P.α j := by
    rw [tsum_fintype]
    simp [atomWeight,abs_of_pos (P.αpos j),Fintype.card_prod]
    left; ring
  simp_rw [hsum]
  have hb : Summable P.B := by simpa using (P.Bsum 0).1
  exact Summable.of_nonneg_of_le (fun j=>by positivity [P.αpos j])
    (stageAmplitude_coefficient P.N P.Cnonneg P.ηpos) hb

theorem implant_atom_series (w₀ : RawL2 d) (t : Space d) :
    P.remainder w₀ 0 t = (gaussianMixture P.atomWeight (P.atomCenter w₀) t:ℂ) := by
  classical
  have hsum : Summable (fun q : P.AtomIndex=>P.atomWeight q*Real.exp (-‖t-P.atomCenter w₀ q‖^2)) := by
    apply Summable.of_norm_bounded P.atomWeight_summable
    intro q
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  unfold remainder gaussianMixture
  rw [hsum.tsum_sigma,Complex.ofReal_tsum]
  apply tsum_congr
  intro j
  simp only [zero_add,tsum_fintype]
  have hsum' : (∑ q : Fin (P.N j) × Bool, P.atomWeight ⟨j,q⟩*
      Real.exp (-‖t-P.atomCenter w₀ ⟨j,q⟩‖^2)) =
      ∑ l : Fin (P.N j), P.α j*gaussianTest (P.a (Nat.unpair j).1)
        (P.a (Nat.unpair (Nat.unpair j).2).1) (t+P.X w₀ j l) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro l hl
    simp [atomWeight,atomCenter,Fintype.sum_bool,gaussianTest,gaussianTranslate_apply]
    have h1 : t-(P.a (Nat.unpair (Nat.unpair j).2).1-P.X w₀ j l)=
      t+P.X w₀ j l-P.a (Nat.unpair (Nat.unpair j).2).1 := by abel
    have h2 : t-(P.a (Nat.unpair j).1-P.X w₀ j l)=
      t+P.X w₀ j l-P.a (Nat.unpair j).1 := by abel
    rw [h1,h2]
    ring
  rw [hsum',Complex.ofReal_sum]
  unfold W implantStage U stageTest
  simp_rw [Complex.ofReal_mul,Finset.mul_sum]

theorem remainder_real_nonneg (w₀ : RawL2 d) (t : Space d) :
    0≤gaussianMixture P.atomWeight (P.atomCenter w₀) t :=
  tsum_nonneg (fun q=>mul_nonneg (P.αpos _).le (Real.exp_nonneg _))

theorem real_perturbation_regular (w₀ : RawL2 d) :
    AnalyticOnNhd ℝ (gaussianMixture P.atomWeight (P.atomCenter w₀)) univ ∧
      Integrable (gaussianMixture P.atomWeight (P.atomCenter w₀)) ∧
      ∀ n, MemLp (iteratedFDeriv ℝ n (gaussianMixture P.atomWeight (P.atomCenter w₀))) 2 volume :=
  ⟨gaussianMixture_analytic _ _ P.atomWeight_summable,
    gaussian_mixture_derivatives _ _ P.atomWeight_summable⟩

def baseWindow (d : ℕ) : RawL2 d :=
  ⟨fun t=>(gaussianSchwartz d t:ℂ),((gaussianSchwartz d).memLp 2 (by norm_num)).ofReal⟩

def positiveWindow : Space d→ℝ :=
  fun t=>realGaussian t+gaussianMixture P.atomWeight (P.atomCenter (baseWindow d)) t

theorem positiveWindow_pos (t : Space d) : 0<P.positiveWindow t :=
  add_pos_of_pos_of_nonneg (Real.exp_pos _) (P.remainder_real_nonneg _ t)

theorem positiveWindow_eq (t : Space d) :
    (P.positiveWindow t:ℂ)=P.window (baseWindow d) t := by
  rw [positiveWindow,Complex.ofReal_add,window,Pi.add_apply,implant_atom_series]
  simp [baseWindow,gaussianSchwartz_apply]

theorem realGaussian_analytic {d : ℕ} : AnalyticOnNhd ℝ (realGaussian (d:=d)) univ := by
  have h := gaussianMixture_analytic (ι:=Unit) (fun _=>1) (fun _=>(0:Space d))
    (summable_of_hasFiniteSupport (Set.toFinite _))
  have he : gaussianMixture (fun _ : Unit=>1) (fun _=>(0:Space d))=realGaussian := by
    funext t
    simp [gaussianMixture,tsum_fintype,realGaussian]
  rw [he] at h
  exact h

theorem positiveWindow_regular :
    AnalyticOnNhd ℝ P.positiveWindow univ ∧ Integrable P.positiveWindow ∧
      MemLp P.positiveWindow 2 volume ∧
      ∀ n, MemLp (iteratedFDeriv ℝ n P.positiveWindow) 2 volume := by
  have h := P.real_perturbation_regular (baseWindow d)
  have hg : (realGaussian : Space d→ℝ)=gaussianSchwartz d := funext (fun t=>(gaussianSchwartz_apply t).symm)
  refine ⟨realGaussian_analytic.add h.1,?_ ,?_ ,?_⟩
  · unfold positiveWindow
    rw [hg]
    exact ((gaussianSchwartz d).integrable.add h.2.1)
  · have hm := (P.window_memLp (baseWindow d)).re
    have he : (fun t => (P.window (baseWindow d) t).re)=P.positiveWindow := by
      funext t
      rw [←P.positiveWindow_eq,Complex.ofReal_re]
    change MemLp (fun t => (P.window (baseWindow d) t).re) 2 volume at hm
    rw [he] at hm
    exact hm
  · intro n
    have h1 : ContDiff ℝ ∞ (realGaussian : Space d→ℝ) := by rw [hg]; exact (gaussianSchwartz d).smooth ⊤
    have h2 : ContDiff ℝ ∞ (gaussianMixture P.atomWeight (P.atomCenter (baseWindow d))) :=
      h.1.contDiff
    have he : iteratedFDeriv ℝ n P.positiveWindow =
        iteratedFDeriv ℝ n (realGaussian : Space d→ℝ) +
        iteratedFDeriv ℝ n (gaussianMixture P.atomWeight (P.atomCenter (baseWindow d))) := by
      funext t
      exact iteratedFDeriv_add_apply (h1.contDiffAt.of_le (by simp)) (h2.contDiffAt.of_le (by simp))
    rw [he,hg]
    exact (gaussian_derivative_memLp n).add (h.2.2 n)

theorem positiveWindow_retrieves :
    actualRetrieval (fun t=>(P.positiveWindow t:ℂ)) (timeTailClass P.ε) := by
  rw [show (fun t=>(P.positiveWindow t:ℂ))=P.window (baseWindow d) from funext P.positiveWindow_eq]
  exact implant_window_retrieves P _

end ImplantConfig

def makeImplantConfig {d : ℕ} (hd : 0<d) (ε : ℕ→ℝ) (hp : ∀ n,0<ε n)
    (he : Tendsto ε atTop (𝓝 0)) {δ : ℝ} (hδ : 0<δ) : ImplantConfig d :=
  ⟨hd,TopologicalSpace.denseSeq _,TopologicalSpace.denseRange_denseSeq _,ε,hp,he,δ,hδ⟩

theorem literal_tail_positive_window {d : ℕ} (hd : 0<d) (ε : ℕ→ℝ)
    (hpos : ∀ n,0<ε n) (hlim : Tendsto ε atTop (𝓝 0)) :
    ∃ w : Space d→ℝ, (∀ t,0<w t) ∧ AnalyticOnNhd ℝ w univ ∧ Integrable w ∧
      MemLp w 2 volume ∧ (∀ n,MemLp (iteratedFDeriv ℝ n w) 2 volume) ∧
      actualRetrieval (fun t=>(w t:ℂ)) (timeTailClass ε) := by
  let P := makeImplantConfig hd ε hpos hlim (δ:=1) (by norm_num)
  exact ⟨P.positiveWindow,P.positiveWindow_pos,P.positiveWindow_regular.1,
    P.positiveWindow_regular.2.1,P.positiveWindow_regular.2.2.1,
    P.positiveWindow_regular.2.2.2,P.positiveWindow_retrieves⟩

end R551
