module
public import R532.ActualCFJLZAffineFourier

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

/-- The exact true local decoupling plus weighted Hölder inequality after
an arbitrary invertible affine normalization of the actual Fourier caps.
The common Lebesgue factor is proved and cancels, rather than assumed. -/
theorem affine_weighted_local_L6 {R Q sep ρ:ℝ}
    (hR:0 ≤ R)(hQ:0 ≤ Q)(hsep:0 <sep)(hρ:0 <ρ):
    ∃K:ℝ,0 <K ∧ ∀n (A:Plane≃L[ℝ]Plane)(b:Plane){ι:Type*}
      (S:Finset ι)(c:ι → ℝ)(G:ι → Packet)(w:ι → ℝ),
      S.Nonempty  →  (∀i ∈ S,0 <w i)  → 
      (∀i ∈ S,∀j ∈ S,i ≠ j → sep*gridWidth 1 n ≤ |c i-c j|)  → 
      (∀i ∈ S,Function.support (fun x:Plane=>𝓕 (affinePacket A b (G i)) x) ⊆ 
        localizedCap R Q (gridWidth 1 n) (c i))  → 
      energy6 (∑i ∈ S,G i)/(∑i ∈ S,w i)^2 ≤ 
        K*(2:ℝ)^(ρ*(n:ℝ))*∑i ∈ S,energy6 (G i)/(w i)^2:=by
  obtain ⟨K,hK,h⟩:=actual_CFJLZ_parabola_L6 hR hQ hsep hρ
  refine ⟨K,hK,?_⟩
  intro n A b ι S c G w hS hw hs hf
  let d:=affineEnergyFactor A
  have hd:0 <d:=affineEnergyFactor_pos A
  have hN:0 <∑i ∈ S,w i:=Finset.sum_pos' (fun i hi=>(hw i hi).le)
    ⟨hS.choose,hS.choose_spec,hw _ hS.choose_spec⟩
  have hmain:=h n S c (fun i=>affinePacket A b (G i)) hs hf
  have hW:=weighted_cube S (fun i=>mass6 (affinePacket A b (G i))) w
    (fun i hi=>mass6_nonneg _) hw
  simp only [mass6_cube,affinePacket_energy6] at hW
  have htot:d*energy6 (∑i ∈ S,G i) ≤ 
      K*(2:ℝ)^(ρ*(n:ℝ))*((∑i ∈ S,w i)^2*∑i ∈ S,d*energy6 (G i)/(w i)^2):=by
    rw [←affinePacket_sum,affinePacket_energy6] at hmain
    exact hmain.trans (mul_le_mul_of_nonneg_left hW (by positivity))
  have hs':(∑i ∈ S,d*energy6 (G i)/(w i)^2)=d*∑i ∈ S,energy6 (G i)/(w i)^2:=by
    simp only [Finset.mul_sum,mul_div_assoc]
  rw [hs'] at htot
  apply (div_le_iff₀ (sq_pos_of_pos hN)).2
  apply le_of_mul_le_mul_left _ hd
  convert htot using 1 <;> ring

/-- Exact local packet made by translating the actual Schwartz kernel and
multiplying the physical input. The inputs here are Schwartz; later
compact-support approximations or temperate smooth arguments produce the
same local Schwartz packets for global bounded-derivative inputs. -/
def physicalLocalPacket (ψ f:Packet)(u:Plane):Packet:=
  packetMul (ψ.compSubConstCLM ℂ u) f

@[simp] theorem physicalLocalPacket_apply (ψ f:Packet)(u x:Plane):
    physicalLocalPacket ψ f u x=ψ (x-u)*f x:=by simp [physicalLocalPacket]

@[simp] theorem physicalLocalPacket_sum {ι:Type*}(S:Finset ι)(ψ:Packet)(f:ι → Packet)(u:Plane):
    physicalLocalPacket ψ (∑i ∈ S,f i) u=∑i ∈ S,physicalLocalPacket ψ (f i) u:=by
  ext x
  simp [Finset.mul_sum]

/-- Weighted pointwise-in-localization-center inequality, with literal
Fourier support of the normalized localized Schwartz packets.
This is the analytic hlocal interface for actual Tonelli. -/
theorem localized_weighted_L6 {R Q sep ρ:ℝ}
    (hR:0 ≤ R)(hQ:0 ≤ Q)(hsep:0 <sep)(hρ:0 <ρ):
    ∃K:ℝ,0 <K ∧ ∀n (A:Plane≃L[ℝ]Plane)(b:Plane){ι:Type*}
      (S:Finset ι)(c:ι → ℝ)(ψ:Packet)(Y:ι → Packet)(W:ι → Plane → ℝ),
      S.Nonempty  →  (∀i ∈ S,∀u,0 <W i u)  → 
      (∀i ∈ S,∀j ∈ S,i ≠ j → sep*gridWidth 1 n ≤ |c i-c j|)  → 
      (∀u,∀i ∈ S,Function.support (fun x:Plane=>𝓕 (affinePacket A b (physicalLocalPacket ψ (Y i) u)) x) ⊆ 
        localizedCap R Q (gridWidth 1 n) (c i))  → 
      ∀u,localSix ψ (∑i ∈ S,Y i:Packet) u*weightInv (fun z=>∑i ∈ S,W i z) u ≤ 
        ENNReal.ofReal (K*(2:ℝ)^(ρ*(n:ℝ)))*
          ∑i ∈ S,localSix ψ (Y i) u*weightInv (W i) u:=by
  obtain ⟨K,hK,h⟩:=affine_weighted_local_L6 hR hQ hsep hρ
  refine ⟨K,hK,?_⟩
  intro n A b ι S c ψ Y W hS hw hs hf u
  have hh:=h n A b S c (fun i=>physicalLocalPacket ψ (Y i) u) (fun i=>W i u)
    hS (fun i hi=>hw i hi u) hs (hf u)
  have hN:0 <∑i ∈ S,W i u:=Finset.sum_pos' (fun i hi=>(hw i hi u).le)
    ⟨hS.choose,hS.choose_spec,hw _ hS.choose_spec u⟩
  rw [←physicalLocalPacket_sum] at hh
  simp only [localSix_packet,weightInv]
  have hleft:ENNReal.ofReal (energy6 (physicalLocalPacket ψ (∑i ∈ S,Y i) u))*
      ENNReal.ofReal (1/(∑i ∈ S,W i u)^2)=
      ENNReal.ofReal (energy6 (physicalLocalPacket ψ (∑i ∈ S,Y i) u)/(∑i ∈ S,W i u)^2):=by
    rw [←ENNReal.ofReal_mul (energy6_nonneg _)]
    congr 1
    ring
  change ENNReal.ofReal (energy6 (physicalLocalPacket ψ (∑i ∈ S,Y i) u)) *
      ENNReal.ofReal (1/(∑i ∈ S,W i u)^2) ≤
      ENNReal.ofReal (K*(2:ℝ)^(ρ*(n:ℝ)))*∑i ∈ S,
        ENNReal.ofReal (energy6 (physicalLocalPacket ψ (Y i) u))*ENNReal.ofReal (1/(W i u)^2)
  rw [hleft]
  apply (ENNReal.ofReal_le_ofReal hh).trans_eq
  rw [ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [←ENNReal.ofReal_mul (energy6_nonneg _)]
    congr 1
    ring
  · exact fun i hi=>div_nonneg (energy6_nonneg _) (sq_nonneg _)

end
end R532.Decoupling
