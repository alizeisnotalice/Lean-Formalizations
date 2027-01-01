module
public import AngularChallengeVocabulary
@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter Polynomial
open scoped Classical ENNReal BigOperators
noncomputable section

def actualGraphVectors {n d:ℕ}(J:Matrix (Fin n) (Fin d) ℝ)(i:Fin d):Ambient n:=
  WithLp.toLp 2 (fun j=>J j i)

def actualGraphLinear {n d:ℕ}(J:Matrix (Fin n) (Fin d) ℝ):Ambient d→L[ℝ] Ambient n:=
  formalLinear (actualGraphVectors J)

def planeChartDirections {n d:ℕ}(Z:Set (PlaneMatrix n))(e:Fin d↪Fin n)(ω:Ambient d):Set (Ambient n):=
  {v|∃P∈Z,∃J:Matrix (Fin n) (Fin d) ℝ,ActualPlaneGraphChart P e J∧v=actualGraphLinear J ω}

theorem actual_plane_angular_theorem_upper (n:ℕ):
    ∃M:ℕ,1≤M∧∀d k j D N:ℕ,0<d→d<n→j≤k→2≤D→1≤N→∀Z:Set (PlaneMatrix n),
      PlaneCarrier d k D Z→
      (∀e:Fin d↪Fin n,∀ᵐ ω:sphere (0:Ambient d) 1 ∂(volume:Measure (Ambient d)).toSphere,
        realDimensionLE (planeChartDirections Z e (ω:Ambient d)) j)→
      worstSubsetNorm Z N (planeMaximal d) 2≤
        (M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi j N):= by sorry

end
end R604
