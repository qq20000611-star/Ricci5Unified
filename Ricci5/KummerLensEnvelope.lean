import Ricci5.KummerLensConstruct
import Ricci5.KummerLensTempo
import Ricci5.KummerCylinderStationary

/-! # Uniform parabolic estimates under a convergent sequence of zooms -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Lens

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

variable {m : I → Map} {w : Y}

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {a : I → P} {b : P}
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

variable {φ : P → E → E} {u v : I → ℝ}

variable {X : I → E} {d : I → ℝ}

theorem factors (k : Fraction α) (e : Tendsto d l (𝓝 s)) (T : ℝ) (z : Y) :
    JetBound l T α (fun i _ => d i) z :=
  static_jet T (k:=k) (H:=fun m _ => m) (z:=z) e contDiffAt_fst

theorem zoom_envelope (k : Fraction α) (q : 0 < T)
    (e : Tendsto d l (𝓝 s)) (c : Tendsto u l (𝓝 t)) (b : Tendsto v l (𝓝 r))
    (a : Tendsto X l (𝓝 x)) (m : lands l T S u (fun i => v i ^ 2) z)
    (h : Envelope l S α f ((zoom t r x).act z)) :
    Envelope l T α (fun i => inspect (d i) (u i) (v i) (X i) (f i)) z :=
  ((factors k e T z).mul ((zooms k c b a m).jet (h.bound k) k q) q k).envelope

theorem full (a : ∀ᶠ i in l, 0 ≤ u i ∧ u i + v i^2*T ≤ S) :
    lands l T S u (fun i => v i^2) z := by
  unfold lands
  filter_upwards [joint_fst.eventually a,joint_snd.eventually self_mem_nhdsWithin] with v h m
  exact (zoom_inside h.1 h.2 v.2 0).self_of_nhdsWithin m

end Ricci5.Lens
