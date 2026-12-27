import Ricci5.KummerA1FirstNorm

/-! # From pointwise decay of the jets to scaled Schauder estimates -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p q c r h S T R U : ℝ} {F G : Scalar} {k n : ℕ}
  {z y x : Y} {w : Word}



theorem Reg.norm_decay (f : Reg D a k F) (l : q ≤ k+a)
    (b : ∀ w, degree w ≤ k → AtScale D (q-degree w) (jet F w)) : Scales D a k q F := by
  obtain ⟨C,c,m⟩ := f.norm
  obtain ⟨M,d,h⟩ := word_constant (k:=k) (P:=fun w M => ∀ z, Good D z →
    Bdd (back z) (jet F w) (M*rad z^(q-degree w)))
    (fun _ _ _ v o z g => (v z g).mono (product_mono g o))
    (fun w e => (b w e).imp fun _ j => j.2)
  refine ⟨M+C,by positivity,fun z g => ?_⟩
  have t : C ≤ (M+C)*rad z^(q-k-a) :=
    (by linarith : C ≤ M+C).trans (g.nonpos (by linarith) (by positivity))
  exact ⟨fun w e => (h w e z g).mono (product_mono g (by linarith)),
    fun w e => ((m.top w e).restrict g.inside).mono t,
    fun w e => ((m.time w e).restrict g.inside).mono t⟩

theorem Flat.norm (v : Flat (cyl S T R) F) (f : Reg (cyl S T R) a 2 F)
    (t : 0 ≤ q) (u : q ≤ a)
    (d : ∀ w, degree w = 2 → Decay (cyl S T R) q (jet F w)) :
    Scales (cyl S T R) a 2 (2+q) F := by
  have g (i : Ix) : Decay (cyl S T R) (q+1) (X i F) :=
    (v.grad i).integrate (f.dx i).smooth t (fun j => d [some j,some i] rfl)
  apply f.norm_decay (by push_cast; linarith)
  intro w e
  rcases e.eq_or_lt with l|l
  · rw [l,Nat.cast_ofNat,add_sub_cancel_left]
    exact (d w l).b t
  by_cases n : degree w = 1
  · rw [n,Nat.cast_one,show 2+q-1=q+1 by ring]
    obtain ⟨i,rfl⟩ := singleton_of_degree n
    exact (g i).b (by linarith)
  rw [nil_of_degree (w:=w) (by omega),degree_nil,Nat.cast_zero,sub_zero,
    show 2+q=q+1+1 by ring]
  exact (v.val.integrate f.smooth (by linarith : 0 ≤ q+1) g).b (by linarith)

theorem Flat.quadratic (v : Flat (cyl S T R) F) (p : Fraction a)
    (f : Reg (cyl S T R) a 2 F) : Scales (cyl S T R) a 2 2 F := by
  simpa only [add_zero] using v.norm f le_rfl p.pos.le (fun w e => (f.base w e.le).b.decay)

theorem Flat.improved (v : Flat (cyl S T R) F) (p : Fraction a)
    (f : Reg (cyl S T R) a 2 F) (h : ∀ w, degree w=2 → Vanish (cyl S T R) (jet F w)) :
    Scales (cyl S T R) a 2 (2+a) F :=
  v.norm f p.pos.le le_rfl (fun w e => (h w e).frac (f.base w e.le).h)

end Ricci5.Kummer.AxisChart
