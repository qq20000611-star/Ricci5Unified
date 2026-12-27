import Ricci5.KummerB4ModeIntegral
import Ricci5.KummerB4Mesh

/-! # Axial comparison on the transverse subcylinders -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Testing
variable {U I J : Type*} [MeasurableSpace U] {μ : MeasureTheory.Measure U} {α K : ℝ}
open MeasureTheory Real

structure Rows (I U J : Type*) where
  point : Points I → J
  p : I → Scale
  r : I → U → Scale
  dist : I → ℝ
  nn : ∀ i, 0 ≤ dist i
  c : ℝ
  pos : 0 < c

namespace Rows
variable {y : Rows I U J} 
variable (y : Rows I U J)
def gap (α : ℝ) (i : I) := (y.dist i/(y.p i).L)^α
def short (α : ℝ) (i : I) (x : U) := (y.dist i/(y.r i x).s)^α
def near (i : I) (x : U) := y.dist i ≤ y.c * (y.r i x).s

def large (α : ℝ) : Grid I where
  gap := y.gap α
  nonneg i := rpow_nonneg (div_nonneg (y.nn _) (y.p i).length.le) _

def samples (α : ℝ) : Mesh (I × U × Bool) (J × U) := by
  classical
  exact ⟨⟨fun t => y.short α t.1 t.2.1, fun t =>
    rpow_nonneg (div_nonneg (y.nn _) (y.r _ _).s0.le) _⟩,
    fun t => (y.point (t.1.1,if y.near t.1.1 t.1.2.1 then t.2 else t.1.2.2),t.1.2.1),
    fun t => y.r t.1 t.2.1⟩

def weight (α : ℝ) (i : I) := (y.p i).target α
structure Geometry (μ : Measure U) (K : ℝ) : Prop where
  shells : ∀ i, Annuli μ (y.p i) (y.r i) K
  constant : 1 ≤ K

variable {y} (g : y.Geometry μ K)
include g
theorem factor (e : 0 ≤ α) (i : I) (x : U) :
    y.short α i x ≤ (y.p i).loss α * y.gap α i := by
  have h := (g.shells i).lower x
  have a := (y.p i).pos
  have b := (y.p i).length
  rw [short,Scale.loss,gap,←mul_rpow (div_pos b a).le (div_nonneg (y.nn i) b.le)]
  apply rpow_le_rpow (div_nonneg (y.nn _) (y.r i x).s0.le) _ e
  convert div_le_div_of_nonneg_left (y.nn i) a h using 1
  field_simp
end Rows
end Testing

end Ricci5.Kummer.Residual
