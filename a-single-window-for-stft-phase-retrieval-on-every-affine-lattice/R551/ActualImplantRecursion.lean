module
public import R551.ActualImplantIsolation
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set MeasureTheory
open scoped ENNReal

structure ImplantConfig (d : ℕ) where
  hd : 0<d
  a : ℕ→Space d
  dense : DenseRange a
  ε : ℕ→ℝ
  εpos : ∀ n, 0<ε n
  εlim : Tendsto ε atTop (𝓝 0)
  η : ℝ
  ηpos : 0<η

namespace ImplantConfig

variable {d : ℕ} (P : ImplantConfig d)
def N (j : ℕ) := placementCount P.hd j
def C (_P : ImplantConfig d) : ℝ := baseGaussianNorm d
def B (j : ℕ) := stageAllowance P.N P.C P.η j
def α (j : ℕ) := stageAmplitude P.N P.C P.η j
def U (j : ℕ) := stageTest P.a j

theorem Cnonneg : 0≤P.C := baseGaussianNorm_nonneg d
theorem Bpos (j : ℕ) : 0<P.B j := stageAllowance_pos P.N P.Cnonneg P.ηpos _
theorem αpos (j : ℕ) : 0<P.α j := stageAmplitude_pos P.N P.Cnonneg P.ηpos _
theorem UmemLp (j : ℕ) : MemLp (P.U j) 2 volume := stageTest_memLp _ _
theorem Bsum (j : ℕ) : Summable (fun k=>P.B (j+k)) ∧
    (∑' k,P.B (j+k))≤2*P.B j := stageAllowance_summable P.N P.Cnonneg P.ηpos _
theorem Btail (j : ℕ) : (∑' k,P.B (j+1+k))≤P.α j/(j+1:ℝ) :=
  allowance_tail P.N P.Cnonneg P.ηpos _

def R (j : ℕ) : ℕ :=
  Classical.choose (stageRadius_exists P.ε P.εpos P.εlim j (P.αpos j))

theorem Rspec (j : ℕ) : j≤P.R j ∧ P.ε (P.R j)<1 ∧
    P.ε (P.R j)^(1/(j+1:ℝ))<P.α j/(j+1:ℝ) :=
  Classical.choose_spec (stageRadius_exists P.ε P.εpos P.εlim j (P.αpos j))

abbrev RawL2 (d : ℕ) := {f : Space d→ℂ // MemLp f 2 volume}

def chooseCenters (j : ℕ) (V : RawL2 d) : Fin (P.N j)→Space d :=
  Classical.choose (actual_stage_isolation P.hd (P.UmemLp j) V.property j (P.R j) (P.αpos j))

theorem chooseCenters_spec (j : ℕ) (V : RawL2 d) :
    (∀ i, (j+1:ℝ)<‖P.chooseCenters j V i‖) ∧ placementProperty j (P.chooseCenters j V) ∧
    ∀ i x, ‖x-P.chooseCenters j V i‖<1/(j+1:ℝ) →
      eL2 (fun t=>V.val (t-x) + implantStage (P.α j) (P.U j) (P.chooseCenters j V) (t-x)
        -(P.α j:ℂ)*P.U j (t-x+P.chooseCenters j V i)) (volume.restrict (inside (P.R j)))
        ≤ ENNReal.ofReal (P.α j/(j+1:ℝ)) :=
  Classical.choose_spec (actual_stage_isolation P.hd (P.UmemLp j) V.property j (P.R j) (P.αpos j))

def step (j : ℕ) (V : RawL2 d) : RawL2 d :=
  ⟨V.val+implantStage (P.α j) (P.U j) (P.chooseCenters j V),
    V.property.add (implantStage_memLp (P.UmemLp j) _ _)⟩

def preWindow (w₀ : RawL2 d) (j : ℕ) : RawL2 d := Nat.rec w₀ (fun j V=>P.step j V) j

def X (w₀ : RawL2 d) (j : ℕ) : Fin (P.N j)→Space d :=
  P.chooseCenters j (P.preWindow w₀ j)

def W (w₀ : RawL2 d) (j : ℕ) : Space d→ℂ :=
  implantStage (P.α j) (P.U j) (P.X w₀ j)

theorem prefix_succ (w₀ : RawL2 d) (j : ℕ) : (P.preWindow w₀ (j+1)).val =
    (P.preWindow w₀ j).val+P.W w₀ j := rfl

theorem prefix_eq_sum (w₀ : RawL2 d) (j : ℕ) :
    (P.preWindow w₀ j).val=w₀.val+∑ i∈Finset.range j,P.W w₀ i := by
  induction j with
  | zero => simp [preWindow]
  | succ j ih => rw [prefix_succ,ih,Finset.sum_range_succ,add_assoc]

theorem WmemLp (w₀ : RawL2 d) (j : ℕ) : MemLp (P.W w₀ j) 2 volume :=
  implantStage_memLp (P.UmemLp j) _ _

theorem Wnorm (w₀ : RawL2 d) (j : ℕ) :
    eL2 (P.W w₀ j) volume≤ENNReal.ofReal (P.B j) := by
  calc
    _ ≤ ENNReal.ofReal (P.α j*P.N j)*eL2 (P.U j) volume :=
      implantStage_norm (P.UmemLp j) (P.αpos j).le _
    _ ≤ ENNReal.ofReal (P.α j*P.N j)*ENNReal.ofReal (2*P.C) := by
      gcongr
      exact stageTest_budget P.a j
    _ = ENNReal.ofReal ((2*P.N j*P.α j)*P.C) := by
      rw [←ENNReal.ofReal_mul (by positivity [P.αpos j])]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (stageAmplitude_L2budget P.N P.Cnonneg P.ηpos j)

theorem Wpoint (w₀ : RawL2 d) (j : ℕ) (t : Space d) : ‖P.W w₀ j t‖≤P.B j := by
  have hU (t : Space d) : ‖P.U j t‖≤2 := by
    calc
      _ = gaussianTest (P.a (Nat.unpair j).1) (P.a (Nat.unpair (Nat.unpair j).2).1) t := by
        unfold U stageTest
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gaussianTest_nonneg _ _ _)]
      _ ≤ _ := by
        unfold gaussianTest
        simp only [SchwartzMap.add_apply,gaussianTranslate_apply]
        have h (x : Space d) : Real.exp (-‖t-x‖^2)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith [h (P.a (Nat.unpair j).1), h (P.a (Nat.unpair (Nat.unpair j).2).1)]
  unfold W implantStage
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (P.αpos j)]
  calc
    _ ≤ P.α j * ∑ l : Fin (P.N j), ‖P.U j (t+P.X w₀ j l)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (P.αpos j).le
    _ ≤ P.α j * ∑ _ : Fin (P.N j), (2:ℝ) := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hU _)) (P.αpos j).le
    _ = 2*(P.N j:ℝ)*P.α j := by simp; ring
    _ ≤ _ := stageAmplitude_coefficient P.N P.Cnonneg P.ηpos j

def remainder (w₀ : RawL2 d) (j : ℕ) (t : Space d) : ℂ := ∑' k,P.W w₀ (j+k) t

theorem remainder_summable (w₀ : RawL2 d) (j : ℕ) (t : Space d) :
    Summable (fun k=> P.W w₀ (j+k) t) :=
  Summable.of_norm_bounded (P.Bsum j).1 (fun k=>P.Wpoint w₀ _ _)

theorem remainder_memLp (w₀ : RawL2 d) (j : ℕ) :
    MemLp (P.remainder w₀ j) 2 volume ∧
      eL2 (P.remainder w₀ j) volume≤ENNReal.ofReal (∑' k,P.B (j+k)) := by
  have hf : (∑' k, ENNReal.ofReal (P.B (j+k))) =
      ENNReal.ofReal (∑' k,P.B (j+k)) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun _=>(P.Bpos _).le) (P.Bsum j).1).symm
  have h := memLp_tsum_of_norm_bound (μ:=volume) (p:=2) (by norm_num)
    (fun k=>P.W w₀ (j+k)) (fun k=>ENNReal.ofReal (P.B (j+k)))
    (by rw [hf]; simp) (fun i => (P.WmemLp w₀ _).aestronglyMeasurable)
    (fun i=>P.Wnorm w₀ _) (P.remainder_summable w₀ j)
  rw [hf] at h
  exact h

def window (w₀ : RawL2 d) : Space d→ℂ := w₀.val+P.remainder w₀ 0

theorem window_memLp (w₀ : RawL2 d) : MemLp (P.window w₀) 2 volume :=
  w₀.property.add (P.remainder_memLp w₀ 0).1

theorem window_close (w₀ : RawL2 d) :
    eL2 (P.window w₀-w₀.val) volume≤ENNReal.ofReal (2*P.η) := by
  have he : P.window w₀-w₀.val=P.remainder w₀ 0 := by unfold window; abel
  rw [he]
  exact (P.remainder_memLp w₀ 0).2.trans
    (ENNReal.ofReal_le_ofReal (P.Bsum 0).2)

theorem window_split (w₀ : RawL2 d) (j : ℕ) :
    P.window w₀ = (P.preWindow w₀ (j+1)).val+P.remainder w₀ (j+1) := by
  funext t
  rw [window,Pi.add_apply,prefix_eq_sum]
  simp only [Pi.add_apply,Finset.sum_apply]
  have h := P.remainder_summable w₀ 0 t
  simpa [remainder,add_comm j.succ,add_assoc] using congrArg (w₀.val t+·) (h.sum_add_tsum_nat_add (j+1)).symm

theorem stage_sample (w₀ : RawL2 d) (j : ℕ) : placementProperty j (P.X w₀ j) :=
  (P.chooseCenters_spec j (P.preWindow w₀ j)).2.1

theorem Xfar (w₀ : RawL2 d) (j : ℕ) (i : Fin (P.N j)) : (j+1:ℝ)<‖P.X w₀ j i‖ :=
  (P.chooseCenters_spec j (P.preWindow w₀ j)).1 i

theorem window_isolated (w₀ : RawL2 d) (j : ℕ) (i : Fin (P.N j)) (x : Space d)
    (hx : ‖x-P.X w₀ j i‖<1/(j+1:ℝ)) :
    eL2 (fun t=>P.window w₀ (t-x)-(P.α j:ℂ)*P.U j (t-x+P.X w₀ j i))
      (volume.restrict (inside (P.R j)))≤ENNReal.ofReal (2*P.α j/(j+1:ℝ)) := by
  let μ := volume.restrict (inside (d:=d) (P.R j))
  let f (t : Space d) := (P.preWindow w₀ (j+1)).val (t-x)-(P.α j:ℂ)*P.U j (t-x+P.X w₀ j i)
  let g (t : Space d) := P.remainder w₀ (j+1) (t-x)
  have he : (fun t=>P.window w₀ (t-x)-(P.α j:ℂ)*P.U j (t-x+P.X w₀ j i))=f+g := by
    funext t
    rw [P.window_split w₀ j]
    change (P.preWindow w₀ (j+1)).val (t-x)+P.remainder w₀ (j+1) (t-x)-(P.α j:ℂ)*P.U j (t-x+P.X w₀ j i)=_
    dsimp only [f,g,Pi.add_apply]
    ring
  rw [he]
  have hf : eL2 f μ≤ENNReal.ofReal (P.α j/(j+1:ℝ)) := by
    unfold f
    rw [prefix_succ]
    exact (P.chooseCenters_spec j (P.preWindow w₀ j)).2.2 i x hx
  have hg : eL2 g μ≤ENNReal.ofReal (P.α j/(j+1:ℝ)) := by
    calc
      _ ≤ eL2 g volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eL2 (P.remainder w₀ (j+1)) volume :=
        eL2_shift (P.remainder_memLp w₀ (j+1)).1.aestronglyMeasurable x
      _ ≤ ENNReal.ofReal (∑' k,P.B (j+1+k)) := (P.remainder_memLp w₀ (j+1)).2
      _ ≤ _ := ENNReal.ofReal_le_ofReal (P.Btail j)
  calc
    _ ≤ eL2 f μ+eL2 g μ := eLpNorm_add_le (by norm_num)
    _ ≤ ENNReal.ofReal (P.α j/(j+1:ℝ))+ENNReal.ofReal (P.α j/(j+1:ℝ)) := add_le_add hf hg
    _ = _ := by rw [←ENNReal.ofReal_add (by positivity [P.αpos j]) (by positivity [P.αpos j])]; congr 1; ring

end ImplantConfig
end R551
