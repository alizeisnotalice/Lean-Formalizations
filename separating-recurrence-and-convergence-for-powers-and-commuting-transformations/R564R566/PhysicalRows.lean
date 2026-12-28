module
public import R564R566.PathInitialWord
public import R564R566.OrderedRelative
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace PTZ.R564R566

abbrev PhysicalRow (d:ℕ) := Lattice d × (Fin (d+1) × ℤ)

def physicalStep {d:ℕ} (e:PhysicalRow d) : Lattice d := e.2.2 • pathDirection d e.2.1

def physicalLetter {d:ℕ} (a:ℕ) (e:PhysicalRow d) : Lattice d := e.1 + a • physicalStep e

def physicalZero (d:ℕ) : PhysicalRow d := (0,0,0)

theorem physicalLetter_zero (d a:ℕ) : physicalLetter a (physicalZero d)=0 := by simp [physicalLetter,physicalZero,physicalStep]

def physicalOfPath {d k:ℕ} (e:SignedPathRow d k) : PhysicalRow d :=
  (vandermondeL k • signedPathBase e,e.1,vandermondeL k*(e.2.1.val:ℤ))

theorem physicalOfPath_step {d k:ℕ} (e:SignedPathRow d k) :
    physicalStep (physicalOfPath e)=vandermondeL k • signedPathStep e := by
  ext j; simp [physicalStep,physicalOfPath,signedPathStep,nsmul_eq_mul,mul_assoc]

theorem physicalOfPath_letter {d k:ℕ} (e:SignedPathRow d k) (a:ℕ) :
    physicalLetter a (physicalOfPath e)=vandermondeL k • signedPathLetter a e := by
  rw [physicalLetter,physicalOfPath_step,signedPathLetter]
  ext j; simp [physicalOfPath,nsmul_eq_mul]; ring

def physicalProj (d:ℕ) (a:ℕ) :
    FreeGroup (PhysicalRow d) →* FreeGroup {z:Lattice d // z≠0} :=
  normalizedProjection 0 (physicalLetter a)

def normScale (d:ℕ) (L:ℤ) :
    FreeGroup {z:Lattice d // z≠0} →* FreeGroup {z:Lattice d // z≠0} :=
  FreeGroup.lift fun z=>normalizedLetter 0 (L • z.val)

theorem normScale_letter {d:ℕ} (L:ℤ) (z:Lattice d) :
    normScale d L (normalizedLetter 0 z)=normalizedLetter 0 (L • z) := by
  classical
  by_cases h:z=0
  · subst z; simp [normalizedLetter_base]
  · rw [show normalizedLetter 0 z=FreeGroup.of ⟨z,h⟩ by simp [normalizedLetter,h]]
    simp [normScale]

theorem physicalProj_path {d k:ℕ} (a:ℕ) :
    (physicalProj d a).comp (FreeGroup.map (physicalOfPath (d:=d) (k:=k))) =
      (normScale d (vandermondeL k)).comp (normalizedProjection 0 (signedPathLetter a)) := by
  apply FreeGroup.ext_hom
  intro e
  simp [physicalProj,normalizedProjection,physicalOfPath_letter,normScale_letter]

def physicalLabel (p:ℕ) [Fact p.Prime] :
    FreeGroup (PhysicalRow (2*p-2)) →* Multiplicative (ZMod p) :=
  FreeGroup.lift fun e=>Multiplicative.ofAdd (labelQ p (physicalStep e))

theorem physicalLabel_path (p k:ℕ) [Fact p.Prime] :
    (physicalLabel p).comp (FreeGroup.map (physicalOfPath (d:=2*p-2) (k:=k)))=pathLabelHom p k := by
  apply FreeGroup.ext_hom; intro e
  simp [physicalLabel,pathLabelHom,physicalOfPath_step]

theorem difference_dvd_vandermonde {k:ℕ} (i j:Fin (k+1)) (hij:i≠j) :
    ((i.val:ℤ)-j.val) ∣ vandermondeL k := by
  classical
  by_cases h : j < i
  · unfold vandermondeL
    have h1 : ((i.val:ℤ)-j.val) ∣ ∏ a ∈ univ.filter (fun a:Fin (k+1)=>j < a),((a.val:ℤ)-j.val) :=
      dvd_prod_of_mem _ (by simp [h])
    exact h1.trans (dvd_prod_of_mem _ (mem_univ j))
  · have h' : i < j := lt_of_le_of_ne (le_of_not_gt h) hij
    have hh : ((j.val:ℤ)-i.val) ∣ vandermondeL k := by
      unfold vandermondeL
      have h1 : ((j.val:ℤ)-i.val) ∣ ∏ a ∈ univ.filter (fun a:Fin (k+1)=>i < a),((a.val:ℤ)-i.val) :=
        dvd_prod_of_mem _ (by simp [h'])
      exact h1.trans (dvd_prod_of_mem _ (mem_univ i))
    have he : (i.val:ℤ)-j.val = -((j.val:ℤ)-i.val) := by ring
    rwa [he,neg_dvd]

end PTZ.R564R566
