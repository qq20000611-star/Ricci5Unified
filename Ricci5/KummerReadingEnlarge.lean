import Ricci5.KummerReadingBounded

/-! # Adding all exterior probes to any additional family of cap reads -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter ℕ} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

open Panel
open Stage (Scope Series)
variable {A : Scope a K} {X : ∀ a : Stage L, Scope a K}

def enlarge (A : Scope a K) (d : 0 ≤ c+1) : Scope a (Probe a ⊕ K) where
  read := Sum.elim (fun v => v.reader c) A.read
  length := Sum.elim Probe.radius A.length
  positive
    | .inl v => v.valid.admits.pos
    | .inr k => A.positive k
  smooth U h
    | .inl v => v.valid.smooth h c
    | .inr k => A.smooth U h k
  finite U h := by
    obtain ⟨M,m⟩ := Probe.bounded_norm h d
    obtain ⟨N,n⟩ := A.finite U h
    refine ⟨max M N,?_⟩
    rintro (v|k)
    · exact (m v).mono (le_max_left _ _)
    exact (n k).mono (le_max_right _ _)

def pull {D : Type} (A : Scope a K) (f : D → K) : Scope a D where
  read := A.read ∘ f
  length := A.length ∘ f
  positive i := A.positive (f i)
  smooth U h i := A.smooth U h (f i)
  finite U h := (A.finite U h).imp fun _ b i => b (f i)

theorem enough {D : Type} (A : Scope a K) (d : 0 ≤ c+1) (f : D → Probe a ⊕ K)
    (e : Function.Surjective f) : Includes (pull (enlarge A d) f) c := by
  intro t x m
  obtain ⟨i,h⟩ := e (.inl ⟨t,x,m⟩)
  simp only [pull,Function.comp_apply]
  exact ⟨i,by rw [h]; rfl,by rw [h]; rfl,by rw [h]; exact fun _ _ => rfl⟩

end Ricci5.Reading
