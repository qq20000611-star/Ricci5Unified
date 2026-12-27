import Ricci5.KummerHorizonSurface
import Ricci5.KummerMicroscopeReduced

/-! # Local exterior regimes with collapsed twisting region -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Horizon

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open ProductAtlas BaseMetric Mark Collar
open AtlasHeat Parametrix
variable [FlatShape] {x y : E} {t r a b S T α : ℝ} {q w : C2} {v u : Spin} {j : J} {z : Y}

open Outside (ρ Above component close)
open Upgrade Cylinder Tracking
open Lens (inspectAll)
variable {d : Bool} {b₀ : Tip} {s : Fits S} {m : E} {Z : Y}

variable {I : Type*} {l : Filter I} {σ δ : I → ℝ} {V : I → Y → Spin}
  {X X' : I → E} {q₀ : I → C2}

structure Zone (l : Filter I) (T α : ℝ) (δ : I → ℝ) (V : I → Y → Spin) (z : Y) : Prop where
  fraction : Fraction α
  pos : ∀ᶠ i in l, 0 < δ i
  band : ∀ᶠ y in joint l T z, Mark.Band (V y.1 y.2)
  small : Tendsto (fun y : I × Y => Mark.scale (V y.1 y.2) / δ y.1^2) (joint l T z) (𝓝 0)
  tracked : Track l T α (fun n w => (δ n^2)⁻¹ • V n w) z 0

def fieldJet (s : Fits S) (V : I → Y → Spin) (σ δ : I → ℝ) (X : I → E)
    (n : I) (z : Y) : State :=
  packet s (V n z) (σ n) (δ n) (X n) z

theorem of_wide {L : Main.Setup} {A : I → Panel.Stage L} {f : ∀ n, Microscope.Focus (A n)}
    (m : Microscope.Wide l f σ δ T z) :
    Zone l T L.p.α δ (fun n => Microscope.actual (f n) (σ n) (δ n)) z :=
  ⟨L.p.holder,m.pos,Eventually.of_forall fun y => (A y.1).valid.ready.band _ _,m.collapse,m.track⟩

theorem transfer (s : Fits S) (h : Track l T α (fieldJet s V σ δ X) z frozen)
    (a : ∀ᶠ i in l, close (X i) (X' i)) :
    Track l T α (fieldJet s V σ δ X') z frozen :=
  h.congr ((joint_fst.eventually a).mono fun _ e => packet_close s e _ _ _ _) rfl

omit [FlatShape] in
theorem chart_coord (k : Tendsto q₀ l (𝓝 q)) (T : ℝ) (z : Y) :
    Tendsto (fun p : I × Y => flatNorm (q₀ p.1+lateral p.2.2)) (joint l T z)
      (𝓝 (flatNorm (q+lateral z.2))) := by
  have j : Continuous (fun v : C2 × E => flatNorm (v.1 + lateral v.2)) := by
    simp only [flatNorm,Complex.normSq_eq_norm_sq,lateral]; fun_prop
  exact j.continuousAt.tendsto.comp ((k.comp joint_fst).prodMk_nhds
    (continuous_snd.continuousAt.tendsto.comp (joint_snd.mono_right nhdsWithin_le_nhds)))

end Ricci5.Horizon
