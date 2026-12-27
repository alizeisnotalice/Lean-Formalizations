module
public import R551.ActualLiteralBoxScope
public import R551.StatementFacade
@[expose] public section
noncomputable section
namespace PTZ.R551
open _root_.R551Public
open Set MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 2000000

theorem theorem_1_1 : literalStatement_theorem_1_1 := by
  intro d hd
  exact _root_.R551.literal_explicit_window hd

theorem theorem_1_2_exists : literalStatement_theorem_1_2_exists := by
  intro d hd ε hpos hlim
  exact _root_.R551.literal_tail_positive_window hd ε hpos hlim

theorem theorem_1_2_category : literalStatement_theorem_1_2_category := by
  intro d hd ε hpos hlim
  exact _root_.R551.literal_tail_dense_Gdelta hd ε hpos hlim

theorem proposition_4_1_guarantee : literalStatement_proposition_4_1_guarantee := by
  intro d p hp hpinj A b
  exact _root_.R551.literal_prime_projection_guarantee p hp hpinj A b

theorem proposition_4_1_optimal : literalStatement_proposition_4_1_optimal := by
  intro d S hS
  exact _root_.R551.literal_projection_optimal S hS

theorem theorem_5_1 : literalStatement_theorem_5_1 := by
  intro d K w hw e z
  exact _root_.R551.literal_supported_gram K w hw e z

theorem theorem_5_1_null : literalStatement_theorem_5_1_null := by
  intro d K hK w z
  exact _root_.R551.supportedRetrieval_null hK w z

/-- The two statement-only and mathematical box records have the same rational
standard-matrix centre and widths, with exactly the same positivity condition. -/
def publicBox {d : ℕ} (J : _root_.R551.RationalBox d) : RationalBox d :=
  ⟨J.center,J.width,J.positive⟩

def mathematicalBox {d : ℕ} (J : RationalBox d) : _root_.R551.RationalBox d :=
  ⟨J.center,J.width,J.positive⟩

theorem publicBox_mathematicalBox {d : ℕ} (J : RationalBox d) :
    publicBox (mathematicalBox J)=J := by
  cases J
  rfl

theorem mathematicalBox_publicBox {d : ℕ} (J : _root_.R551.RationalBox d) :
    mathematicalBox (publicBox J)=J := by
  cases J
  rfl

theorem publicBox_carrier {d : ℕ} (J : _root_.R551.RationalBox d) :
    (publicBox J).carrier=J.carrier := by
  cases J
  rfl

theorem mathematicalBox_carrier {d : ℕ} (J : RationalBox d) :
    (mathematicalBox J).carrier=J.carrier := by
  cases J
  rfl

theorem publicBox_retained {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    (e : HilbertBasis ℕ ℂ (SupportHilbert K)) (k : ℕ→Fin (2*d)→ℤ)
    (u : ℕ→SchwartzMap (Space d) ℂ) (R : ℝ) (m : ℕ) (J : _root_.R551.RationalBox d) :
    retainedBox K w e k u R m (publicBox J) ↔
      _root_.R551.retainedBox K w e k u R m J := by
  cases J
  rfl

theorem mathematicalBox_retained {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    (e : HilbertBasis ℕ ℂ (SupportHilbert K)) (k : ℕ→Fin (2*d)→ℤ)
    (u : ℕ→SchwartzMap (Space d) ℂ) (R : ℝ) (m : ℕ) (J : RationalBox d) :
    _root_.R551.retainedBox K w e k u R m (mathematicalBox J) ↔
      retainedBox K w e k u R m J := by
  cases J
  rfl

theorem proposition_5_2 : literalStatement_proposition_5_2 := by
  intro d K w e k u hu R hR hK
  have H := _root_.R551.literal_nested_boxes K w e k u hu hR hK
  constructor
  · intro h
    obtain ⟨J,hJ,hsub⟩ := H.mp h
    refine ⟨fun n=>publicBox (J n),fun n=>?_,fun n=>?_⟩
    · exact (publicBox_retained K w e k u R (n+1) (J n)).mpr (hJ n)
    · simpa only [publicBox_carrier] using hsub n
  · intro ⟨J,hJ,hsub⟩
    apply H.mpr
    refine ⟨fun n=>mathematicalBox (J n),fun n=>?_,fun n=>?_⟩
    · exact (mathematicalBox_retained K w e k u R (n+1) (J n)).mpr (hJ n)
    · simpa only [mathematicalBox_carrier] using hsub n

theorem proposition_5_2_countable_family : literalStatement_proposition_5_2_countable_family := by
  intro d K w e k R hR hK
  obtain ⟨u,hu,_⟩ := _root_.R551.literal_box_fixed_countable_family K w e k hR hK
  exact ⟨u,hu,proposition_5_2 K w e k u hu hR hK⟩

end PTZ.R551
