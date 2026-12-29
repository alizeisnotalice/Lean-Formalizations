module
public import R532.ActualSPBlockProjectionWeight
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

structure SPAmpLayer where
  m : ℕ
  r : ℕ
  diameter : ℝ
  separation : ℝ

def SPAmpLayer.M (L:SPAmpLayer):ℕ:=2^L.m
def SPAmpLayer.R (L:SPAmpLayer):ℕ:=2^L.r
def SPAmpLayer.degree (L:SPAmpLayer):ℕ:=L.R*L.M

theorem SPAmpLayer.M_pos (L:SPAmpLayer):0<L.M:=by unfold SPAmpLayer.M;positivity
theorem SPAmpLayer.R_pos (L:SPAmpLayer):0<L.R:=by unfold SPAmpLayer.R;positivity
theorem SPAmpLayer.degree_eq (L:SPAmpLayer):L.degree=2^(L.r+L.m):=by simp [SPAmpLayer.degree,SPAmpLayer.R,SPAmpLayer.M,pow_add]

/-- Exact actual leaf sets, at a common finite branching profile. -/
inductive SPAmpTree : List SPAmpLayer→Type
  | leaf (S:Finset ℕ):SPAmpTree []
  | node (L:SPAmpLayer)(rest:List SPAmpLayer)(child:Fin L.degree→SPAmpTree rest):SPAmpTree (L::rest)

def spAmpCarrier : {sh:List SPAmpLayer}→SPAmpTree sh→Finset ℕ
  | _, .leaf S=>S
  | _, .node L rest child=>Finset.univ.biUnion (fun i=>spAmpCarrier (child i))

def spAmpChildCarrier {L:SPAmpLayer}{rest:List SPAmpLayer}
    (child:Fin L.degree→SPAmpTree rest)(i:ℕ):Finset ℕ:=
  if h:i<L.degree then spAmpCarrier (child ⟨i,h⟩) else ∅

theorem spAmpChildCarrier_fin {L:SPAmpLayer}{rest:List SPAmpLayer}
    (child:Fin L.degree→SPAmpTree rest)(i:Fin L.degree):
    spAmpChildCarrier child i.val=spAmpCarrier (child i):=by simp [spAmpChildCarrier,i.isLt]

theorem spAmpCarrier_node {L:SPAmpLayer}{rest:List SPAmpLayer}
    (child:Fin L.degree→SPAmpTree rest):
    spAmpCarrier (.node L rest child)=spAllUnion L.degree (spAmpChildCarrier child):=by
  ext z
  simp only [spAmpCarrier,spAllUnion,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_range]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.val,i.isLt,by rwa [spAmpChildCarrier_fin]⟩
  · rintro ⟨i,hi,hz⟩
    exact ⟨⟨i,hi⟩,by rwa [spAmpChildCarrier,dif_pos hi] at hz⟩

def spAmpGood (leafCount:ℕ): {sh:List SPAmpLayer}→SPAmpTree sh→Prop
  | _, .leaf S => S.Nonempty∧leafCount≤ S.card
  | _, .node L rest child =>
    (∀i,spAmpGood leafCount (child i))∧
    ∃a:ℕ→ℝ,(∀i<L.degree,∀j<L.degree,i<j→a i+L.separation≤ a j)∧
      ∀i<L.degree,∀x∈spAmpChildCarrier child i,|(x:ℝ)-a i|≤ L.diameter

def SPPath : List SPAmpLayer→Type
  | []=>PUnit
  | L::rest=>Fin L.degree × SPPath rest

instance (sh:List SPAmpLayer):Fintype (SPPath sh):=by
  induction sh with
  |nil=>change Fintype PUnit;infer_instance
  |cons L rest ih=>change Fintype (Fin L.degree × SPPath rest);infer_instance

def spAmpLeaf : {sh:List SPAmpLayer}→SPAmpTree sh→SPPath sh→Finset ℕ
  | _, .leaf S,_=>S
  | _, .node L rest child,p=>spAmpLeaf (child p.1) p.2

theorem spAmpLeaf_good {sh:List SPAmpLayer}(A:SPAmpTree sh){leafCount:ℕ}
    (hA:spAmpGood leafCount A)(p:SPPath sh):
    (spAmpLeaf A p).Nonempty∧leafCount≤ (spAmpLeaf A p).card:=by
  induction sh with
  |nil=>cases A;exact hA
  |cons L rest ih=>
    cases A with
    |node _ _ child=>exact ih (child p.1) (hA.1 p.1) p.2

def spAmpBase : List SPAmpLayer→ℕ
  | []=>0
  | L::rest=>L.r+2+spAmpBase rest

def spAmpBudget : List SPAmpLayer→ℕ
  | []=>0
  | L::rest=>L.m+2+spAmpBudget rest

def spAmpLeafExp : List SPAmpLayer→ℕ
  | []=>0
  | L::rest=>L.m+L.r+spAmpLeafExp rest

theorem spAmpPath_card (sh:List SPAmpLayer):Fintype.card (SPPath sh)=2^spAmpLeafExp sh:=by
  induction sh with
  |nil=>simp [SPPath,spAmpLeafExp]
  |cons L rest ih=>
    change Fintype.card (Fin L.degree × SPPath rest)=_
    rw [Fintype.card_prod,Fintype.card_fin,SPAmpLayer.degree_eq,ih]
    simp only [spAmpLeafExp,pow_add]
    ring

end
end R532
