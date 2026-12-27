import Ricci5.KummerB4Source
import Ricci5.KummerB4Count

/-! # Regular source and scale-weighted tail in the flat chart -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {I : Type*} {d : Grid I} {ε t : I → ℝ}

variable (a : Frame V ι) (x y : V) (f : Form V) (b : Sharp V)
    {h v : Points I → Jet V} {k : Points I → ℝ} {r s : Points I → Sharp V}
theorem H.regular_data (a₀ : H d 1 h) (p : H d 1 k) (u : H d 1 r) :
    H d 1 (fun i => regularData f b (h i) (k i) (r i)) :=
  (H.const d (Jet.const f)).pair ((H.const d b).pair
    (((H.const d f).add a₀.fst).pair (u.pair p)))

theorem regular_bound (he : Small ε) (p : H d 1 k) (q : H d ε (fun i => k i-1))
    (c : H d ε h) (u : H d 1 r) :
    H d (ε^2) (fun i => regularQ a f b (h i) (k i) (r i) x y) := by
  have e := (source_degree a x y).bound (H.regular_data f b (c.bounded he.le) p u) (q.pair c)
  exact e.congr fun _ => source_identity _ _ _ _ _ _ _ _

theorem regular_tail (he : Small ε) (p : H d 1 k) (q : H d ε (fun i => k i-1))
    (c : H d ε h) (e : H d ε v) (u : H d 1 r) (l : H d 1 s)
    (m : ∀ i, DualAt (f+(h i).val) (r i)) (n : ∀ i, DualAt (f+(v i).val) (s i))
    (z : H d t (fun i => v i-h i)) :
    H d (ε*t) (fun i => regularQ a f b (v i) (k i) (s i) x y -
      regularQ a f b (h i) (k i) (r i) x y) := by
  have hc : Nearby d t v h := ⟨e.bounded he.le,c.bounded he.le,z⟩
  have f₀ := (Nearby.refl (H.const d f) z.nonneg).add hc.fst
  have j := f₀.inverse l u n m
  have pair : Nearby d t (fun i => regularData f b (v i) (k i) (s i))
      (fun i => regularData f b (h i) (k i) (r i)) :=
    (Nearby.refl (H.const d (Jet.const f)) z.nonneg).pair
      ((Nearby.refl (H.const d b) z.nonneg).pair
        (f₀.pair (j.pair (Nearby.refl p z.nonneg))))
  have r₀ := ((Nearby.refl (q.bounded he.le) z.nonneg).pair hc).dist
  have s₀ := (source_degree a x y).quadratic pair (q.pair e) (q.pair c) r₀ he.le
  refine s₀.congr fun i => ?_
  rw [source_identity,source_identity]

end Ricci5.Kummer.Residual
