module
public import R529.StepDensity
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 4000000

variable {n N:ℕ}

def gridCorner (a:Coord n)(s:ℝ)(b:TensorBits n N):Coord n:=fun i=>a i+s*dyadicLeft (b i)

def gridCell (a:Coord n)(s:ℝ)(b:TensorBits n N):Set (Coord n):=
  cubeRect (gridCorner a s b) (s*dyadicLength N)

def gridRescale (a:Coord n)(s:ℝ)(x:Coord n):Coord n:=fun i=>(x i-a i)/s

lemma gridCell_rescale (a:Coord n){s:ℝ}(hs:0<s)(b:TensorBits n N)(x:Coord n):
    x∈gridCell a s b ↔ gridRescale a s x∈bitBox b:=by
  constructor <;> intro h i hi
  · have H:=h i hi
    change a i+s*dyadicLeft (b i)<x i ∧ x i≤a i+s*dyadicLeft (b i)+s*dyadicLength N at H
    change dyadicLeft (b i)<(x i-a i)/s ∧ (x i-a i)/s≤dyadicLeft (b i)+dyadicLength N
    exact ⟨(lt_div_iff₀ hs).mpr (by linarith [H.1]),(div_le_iff₀ hs).mpr (by linarith [H.2])⟩
  · have H:=h i hi
    change dyadicLeft (b i)<(x i-a i)/s ∧ (x i-a i)/s≤dyadicLeft (b i)+dyadicLength N at H
    change a i+s*dyadicLeft (b i)<x i ∧ x i≤a i+s*dyadicLeft (b i)+s*dyadicLength N
    exact ⟨by linarith [(lt_div_iff₀ hs).mp H.1],by linarith [(div_le_iff₀ hs).mp H.2]⟩

lemma cubeRect_rescale (a:Coord n){s:ℝ}(hs:0<s)(x:Coord n):
    x∈cubeRect a s ↔ gridRescale a s x∈unitCube n:=by
  constructor <;> intro h i hi
  · have H:=h i hi
    change a i<x i ∧ x i≤a i+s at H
    change 0<(x i-a i)/s ∧ (x i-a i)/s≤1
    exact ⟨div_pos (sub_pos.mpr H.1) hs,(div_le_iff₀ hs).mpr (by linarith [H.2])⟩
  · have H:=h i hi
    change 0<(x i-a i)/s ∧ (x i-a i)/s≤1 at H
    change a i<x i ∧ x i≤a i+s
    exact ⟨by linarith [(lt_div_iff₀ hs).mp H.1],by linarith [(div_le_iff₀ hs).mp H.2]⟩

lemma gridCell_subset (a:Coord n){s:ℝ}(hs:0<s)(b:TensorBits n N):gridCell a s b⊆cubeRect a s:=
  fun x hx=>(cubeRect_rescale a hs x).mpr (bitBox_subset b ((gridCell_rescale a hs b x).mp hx))

lemma gridCell_pairwise (a:Coord n){s:ℝ}(hs:0<s):
    Pairwise (fun b c:TensorBits n N=>Disjoint (gridCell a s b) (gridCell a s c)):=by
  intro b c hbc
  rw [Set.disjoint_left]
  intro x hb hc
  exact Set.disjoint_left.mp (bitBox_disjoint hbc) ((gridCell_rescale a hs b x).mp hb) ((gridCell_rescale a hs c x).mp hc)

lemma gridCell_cover (a:Coord n){s:ℝ}(hs:0<s):
    (⋃b:TensorBits n N,gridCell a s b)=cubeRect a s:=by
  ext x
  constructor
  · rintro hx
    obtain ⟨b,hb⟩:=mem_iUnion.mp hx
    exact gridCell_subset a hs b hb
  · intro hx
    have H:= (cubeRect_rescale a hs x).mp hx
    rw [←bitBox_cover n N] at H
    obtain ⟨b,hb⟩:=mem_iUnion.mp H
    exact mem_iUnion.mpr ⟨b,(gridCell_rescale a hs b x).mpr hb⟩

lemma gridCell_corner_mem (a:Coord n){s:ℝ}(hs:0<s)(b:TensorBits n N):
    gridCorner a s b∈closedCubeRect a s:=by
  constructor
  · intro i;change a i≤a i+s*dyadicLeft (b i);linarith [mul_nonneg hs.le (dyadicLeft_bounds (b i)).1]
  · intro i;change a i+s*dyadicLeft (b i)≤a i+s
    have H:= (dyadicLeft_bounds (b i)).2
    linarith [mul_le_mul_of_nonneg_left (show dyadicLeft (b i)≤1 by linarith [H,dyadicLength_pos N]) hs.le]

lemma gridCell_dist_corner (a:Coord n){s:ℝ}(hs:0<s)(b:TensorBits n N){x:Coord n}(hx:x∈gridCell a s b):
    dist x (gridCorner a s b)≤s*dyadicLength N:=by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (mul_nonneg hs.le (dyadicLength_pos N).le)]
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  have H:=hx i (Set.mem_univ _)
  change gridCorner a s b i<x i ∧ x i≤gridCorner a s b i+s*dyadicLength N at H
  exact abs_le.mpr ⟨by linarith [H.1,mul_pos hs (dyadicLength_pos N)],by linarith [H.2]⟩

lemma gridCell_measure (a:Coord n){s:ℝ}(hs:0<s)(b:TensorBits n N):
    volume (gridCell a s b)=ENNReal.ofReal ((s*dyadicLength N)^n):=
  cubeRect_volume _ (mul_nonneg hs.le (dyadicLength_pos N).le)

lemma gridCell_integral_sum (a:Coord n){s:ℝ}(hs:0<s){g:Coord n→ℝ}(hg:IntegrableOn g (cubeRect a s) volume):
    (∫x in cubeRect a s,g x)=∑b:TensorBits n N,∫x in gridCell a s b,g x:=by
  rw [←gridCell_cover (N:=N) a hs]
  exact integral_iUnion_fintype (fun _=>cubeRect_measurable _ _) (gridCell_pairwise a hs) (fun b=>hg.mono_set (gridCell_subset a hs b))

end
end R529
