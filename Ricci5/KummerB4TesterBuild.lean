import Ricci5.KummerB4Raise

/-! # Construct the testing density and its jets from the volume, inverse and kernel tensor -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Testing
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
variable {κ : Type*} [Fintype κ]
open Green
variable {J U I : Type*} (a : Frame X ι)
variable {b : Field J U (Sharp X)} {z : Field J U (Form X)} {ρ : Field J U ℝ}
    {g : Mesh I (J × U)}

def weightAction : Lin ℝ (Lin (Dual (Form X)) (Dual (Form X))) :=
  ContinuousLinearMap.lsmul ℝ ℝ

def test (b : Field J U (Sharp X)) (ρ : Field J U ℝ) (z : Field J U (Form X)) :
    Field J U (Dual (Form X)) :=
  (ρ.linear (weightAction (X:=X))).apply
    ((((b.linear (raiseBoth a)).apply b).apply z))

theorem test_val (j : J) (x : U) (u : Frame X κ) (v : Ortho u (b.val j x)) (h : Form X) :
    (test a b ρ z).val j x h = ρ.val j x • inner u h (z.val j x) := by
  change ρ.val j x • (raiseBoth a (b.val j x) (b.val j x) (z.val j x) h) = _
  rw [raise_ortho a u _ _ _ v]

theorem test_bound (p : Order g 1 b) (q : Order g 1 ρ) (r : Order g Scale.mode z) :
    Tester g (test a b ρ z) := by
  have h : Order g (1*((1*1)*Scale.mode)) (test a b ρ z) :=
    (q.linear (weightAction (X:=X))).apply
      (((p.linear (raiseBoth a)).apply p).apply r)
  simp only [one_mul] at h
  exact ⟨h.val,h.time,h.axial,h.square⟩

variable [MeasurableSpace U] {μ : MeasureTheory.Measure U} {t q : J → ℝ → J}

theorem test_motion (p : Motion μ t q b) (r : Motion μ t q ρ) (s : Motion μ t q z) :
    Motion μ t q (test a b ρ z) :=
  (r.linear (weightAction (X:=X))).apply
    (((p.linear (raiseBoth a)).apply p).apply s)

theorem test_moment {w : Field J U (Form X)} (p : Motion μ t q b) (r : Motion μ t q ρ)
    (s : Motion μ t q z) (u : Motion μ t q w)
    (m : ∀ j, pairing μ (test a b ρ z).val w.val j = 0) :
    Moment μ (test a b ρ z) w :=
  ⟨⟨t,q,test_motion a p r s,u⟩,m⟩
end Testing

end Ricci5.Kummer.Residual
