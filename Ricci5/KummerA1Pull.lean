import Ricci5.KummerA1Speed

/-! # Hölder pullback under a time-preserving spatial substitution -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {φ : Position} {D D' : Set Y} {a : ℝ} {F : Scalar} {S T R : ℝ}

theorem B.compose (f : B D' F) (p : MapsTo (lift φ) D D') : B D (F ∘ lift φ) := by
  obtain ⟨M,m,b⟩ := f
  exact ⟨M,m,fun _ v => b _ (p v)⟩

theorem C0.compose (f : C0 D' a F) (v : MapsTo (lift φ) D D') (s : Speed D φ)
    (p : Fraction a) : C0 D a (F ∘ lift φ) := by
  obtain ⟨C,c,j⟩ := s
  obtain ⟨M,m,g⟩ := f.h
  have b := f.b.compose v
  refine ⟨b,short_osc p.pos (C:=M*(2*C+1)^a) (by positivity) b ?_⟩
  intro z x y l h d u t
  have q : Near (lift φ z) (lift φ y) ((2*C+1)*h) := by
    constructor
    · exact (j z x y l).trans (by
        have r := mul_le_mul_of_nonneg_left (add_le_add t.space t.time) c.le
        nlinarith [mul_le_mul_of_nonneg_left (show h^2 ≤ h by nlinarith) c.le])
    · exact t.time.trans (pow_le_pow_left₀ d.le (by nlinarith) _)
  have e := g (v x) (v l) (by positivity) q
  rw [Real.mul_rpow (by positivity) d.le,←mul_assoc] at e
  exact e

theorem pull_tick (f : Reg (cyl S T R) a 1 F) (v : MapsTo (lift φ) D (cyl S T R))
    (s : Speed D φ) (p : Fraction a) : Kt D a (F ∘ lift φ) := by
  obtain ⟨C,c,j⟩ := s
  obtain ⟨M,m,g⟩ := f.tick (by decide)
  obtain ⟨A,u,q⟩ := bdd_family (fun i => (f.dx i).b)
  apply short_tick p (C:=5*A*C+M) (by positivity) (f.b.compose v)
  intro z x y l h d b t k
  have y₀ := v l
  have z₀ := v x
  have i : (y.1,φ z) ∈ cyl S T R := ⟨y₀.1,z₀.2⟩
  have r := f.smooth.space (cyl_convex _ _ _) i y₀ rfl
    (fun _ w n => q n _ (path_in (cyl_convex _ _ _) i y₀ w))
  have f₀ := g z₀ i d ⟨by simpa [lift] using d.le,t.time⟩ rfl
  have j₀ := j z x y l
  rw [k,sub_self,norm_zero,zero_add] at j₀
  apply (abs_sub_le _ (F (y.1,φ z)) _).trans
  rw [add_mul,mul_assoc (5*A)]
  exact add_le_add (r.trans (mul_le_mul_of_nonneg_left
    (j₀.trans (mul_le_mul_of_nonneg_left (t.time.trans (small_two p d b)) c.le))
    (by positivity))) f₀

end Ricci5.Kummer.AxisChart
