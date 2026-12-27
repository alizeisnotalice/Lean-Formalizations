module

public import R466.ActualCDSymmetricQuilt
public import R466.ActualCDCrossScale

@[expose] public section

/-! Actual recursively chosen compressed symmetric quilt scales. Every
interaction between distinct levels is controlled in *both* directions
simultaneously for all p∈[1,2], with a summable global majorant. -/
namespace R466.CD
noncomputable section
open Classical Set Complex
open scoped BigOperators ENNReal ComplexConjugate

abbrev QuiltIndex := Σ n:ℕ,SymQuiltLabel n

def quiltN (n:ℕ) : ℝ := Fintype.card (SymQuiltLabel n)

lemma quiltN_pos (n:ℕ) : 0<quiltN n := by
  unfold quiltN SymQuiltLabel
  rw [Fintype.card_prod,quiltLabel_card]
  positivity

lemma quiltN_one_le (n:ℕ) : 1≤quiltN n := by
  have h0:=quiltN_pos n
  unfold quiltN at h0 ⊢
  have h:0<Fintype.card (SymQuiltLabel n):=by exact_mod_cast h0
  exact_mod_cast (show 1≤Fintype.card (SymQuiltLabel n) by omega)

lemma quiltN_formula (n:ℕ) : quiltN n=4*(2:ℝ)^remainingDepth n:=by
  unfold quiltN SymQuiltLabel
  rw [Fintype.card_prod,quiltLabel_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

lemma quiltN_mono {i n:ℕ} (hi:i≤n):quiltN i≤quiltN n:=by
  rw [quiltN_formula,quiltN_formula]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_right₀ (by norm_num)
  unfold remainingDepth
  have h:2^i≤2^n:=Nat.pow_le_pow_right (by norm_num) hi
  omega

def scaleBudget (n:ℕ) : ℝ :=
  (2:ℝ)⁻¹^(2*n+10)/(quiltN n)^2

lemma scaleBudget_pos (n:ℕ) : 0<scaleBudget n:=by
  unfold scaleBudget
  exact div_pos (by positivity) (sq_pos_of_pos (quiltN_pos n))

lemma scaleBudget_bound {i n:ℕ} (hi:i≤n) :
    scaleBudget n≤(2:ℝ)⁻¹^(i+n+10)/(quiltN i*quiltN n):=by
  have hP:quiltN i*quiltN n≤(quiltN n)^2:=by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (quiltN_mono hi) (quiltN_pos n).le
  have hPow:(2:ℝ)⁻¹^(2*n+10)≤(2:ℝ)⁻¹^(i+n+10):=
    (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mpr (by omega)
  unfold scaleBudget
  exact (div_le_div_of_nonneg_right hPow (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (mul_pos (quiltN_pos _) (quiltN_pos _)) hP)

lemma quiltNode_weight_small {ε v:ℝ} (hε:0<ε) (hε1:ε≤1/16)
    (hev:ε≤v) (n:ℕ) (l:SymQuiltLabel n):
    cdWeight (symmetricQuiltNode ε n l)≤v:=by
  rw [symmetricQuilt_weight hε hε1]
  have hP:(2:ℝ)⁻¹^remainingDepth n≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  calc
    _≤(ε/2)^2*1:=mul_le_mul_of_nonneg_left hP (by positivity)
    _≤ε:=by nlinarith [mul_nonneg hε.le (show 0≤1-ε by linarith)]
    _≤v:=hev

def crossControls (L:ℕ) (η:ℝ) (z w:CDPoint) : Prop :=
  cdGramSq z w≤η ∧ cdGramSq w z≤η ∧
    ∀p:ℝ,1≤p→p≤2→evalAbs L p z w≤η ∧ evalAbs L p w z≤η

lemma crossControls_symm {L:ℕ} {η:ℝ} {z w:CDPoint} (h:crossControls L η z w):
    crossControls L η w z:=⟨h.2.1,h.1,fun p hp hp2=>(h.2.2 p hp hp2).symm⟩

def prefixGood (L:ℕ) {n:ℕ} (e:Fin n→ℝ) : Prop :=
  (∀i,0<e i ∧ e i≤1/16) ∧
  ∀i j:Fin n,i<j→∀l:SymQuiltLabel i.val,∀m:SymQuiltLabel j.val,
    crossControls L (scaleBudget j.val) (symmetricQuiltNode (e i) i.val l) (symmetricQuiltNode (e j) j.val m)

lemma prefixGood_extend (L:ℕ) (hL:2≤L) {n:ℕ} (e:Fin n→ℝ) (he:prefixGood L e):
    ∃v:ℝ,prefixGood L (Fin.snoc e v):=by
  let old:(Σ i:Fin n,SymQuiltLabel i.val)→CDPoint :=
    fun i=>symmetricQuiltNode (e i.1) i.1.val i.2
  have hOld:∀i,cdDisk (old i):=fun i=>symmetricQuilt_disk (he.1 i.1).1 (he.1 i.1).2 _ _
  obtain ⟨w,hw,hw1,hCross⟩:=crossScale_choose_weight old hOld L hL (scaleBudget_pos n)
  let v:=min w (1/16)
  have hv:0<v:=lt_min hw (by norm_num)
  have hv1:v≤1/16:=min_le_right _ _
  refine ⟨v,?_⟩
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa using And.intro hv hv1
    · simpa using he.1 j
  · intro i j hij l m
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j',rfl⟩|rfl
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨i',rfl⟩|rfl
      · have h := he.2 i' j' (by simpa using hij) l m
        simpa using h
      · exact (not_lt_of_ge (Fin.le_last j'.castSucc) hij).elim
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨i',rfl⟩|rfl
      · have hD:=symmetricQuilt_disk hv hv1 n m
        have hW:=quiltNode_weight_small hv hv1 (min_le_left _ _) n m
        have h:=hCross _ hD hW ⟨i',l⟩
        simpa [old,crossControls] using h
      · exact (lt_irrefl _ hij).elim

def scaleNext (L:ℕ) (hL:2≤L) {n:ℕ}
    (e:{e:Fin n→ℝ // prefixGood L e}):ℝ:=
  Classical.choose (prefixGood_extend L hL e.val e.property)

def scalePrefix (L:ℕ) (hL:2≤L) : (n:ℕ)→{e:Fin n→ℝ // prefixGood L e}
  | 0=>⟨Fin.elim0,⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩⟩
  | n+1=>
    let e:=scalePrefix L hL n
    ⟨Fin.snoc e.val (scaleNext L hL e),Classical.choose_spec (prefixGood_extend L hL e.val e.property)⟩

def selectedScale (L:ℕ) (hL:2≤L) (n:ℕ):ℝ:=
  (scalePrefix L hL (n+1)).val (Fin.last n)

lemma scalePrefix_old (L:ℕ) (hL:2≤L) (n:ℕ) (i:Fin n):
    (scalePrefix L hL (n+1)).val i.castSucc=(scalePrefix L hL n).val i:=by
  simp only [scalePrefix,Fin.snoc_castSucc]

lemma selectedScale_in_prefix (L:ℕ) (hL:2≤L) {n:ℕ} (i:Fin n):
    (scalePrefix L hL n).val i=selectedScale L hL i.val:=by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    refine Fin.lastCases ?_ (fun j=>?_) i
    · rfl
    · rw [scalePrefix_old]
      exact ih j

lemma selectedScale_range (L:ℕ) (hL:2≤L) (n:ℕ):
    0<selectedScale L hL n ∧ selectedScale L hL n≤1/16:=
  (scalePrefix L hL (n+1)).property.1 (Fin.last n)

def selectedQuilt (L:ℕ) (hL:2≤L) (i:QuiltIndex):CDPoint:=
  symmetricQuiltNode (selectedScale L hL i.1) i.1 i.2

lemma selectedQuilt_disk (L:ℕ) (hL:2≤L) (i:QuiltIndex):cdDisk (selectedQuilt L hL i):=
  symmetricQuilt_disk (selectedScale_range L hL _).1 (selectedScale_range L hL _).2 _ _

theorem selectedQuilt_cross (L:ℕ) (hL:2≤L) {i j:QuiltIndex} (h:i.1<j.1):
    crossControls L (scaleBudget j.1) (selectedQuilt L hL i) (selectedQuilt L hL j):=by
  let a:Fin (j.1+1):=⟨i.1,by omega⟩
  let b:Fin (j.1+1):=Fin.last j.1
  have hab:a<b:=h
  have hh:=(scalePrefix L hL (j.1+1)).property.2 a b hab i.2 j.2
  rw [selectedScale_in_prefix,selectedScale_in_prefix] at hh
  exact hh

end
end R466.CD
