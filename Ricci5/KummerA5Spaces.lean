import Ricci5.KummerA5ClosedNorm
import Ricci5.KummerA5ClosedJets

/-! # The Banach spaces of weighted forcing and compatible classical jets -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable (p : Params) (b : Pattern)

def sourceGlobal : Reading Unit where
  test v M := GlobalF p (v ()) M
  zero := Source.zero _ _ _ _
  mono a := Source.mono a zero_lt_one
  add a d := Source.add a d
  smul a c := Source.smul a c
  closed {u _ _ _} e d h := closed_source (F:=fun n => u n ()) (e ()) d h

def sourceNear : Reading Unit where
  test v L := BothF p b (v ()) p.γ L
  zero := fun _ _ _ _ => Source.zero _ _ _ _
  mono a := a.mono
  add a d := fun _ e _ h => (a _ e h).add (d _ e h)
  smul a c := fun _ e _ h => (a _ e h).smul c
  closed {u _ _ _} e d h := closed_localF (F:=fun n => u n ()) (e ()) d h

def targetGlobal : Reading Slot where
  test v M := GlobalU p v M
  zero := Full.zero _ _ _ _
  mono a := Full.mono a zero_lt_one
  add a d := Full.add a d
  smul a c := Full.smul a c
  closed e d h := closed_full e d h

def targetNear : Reading Slot where
  test v L := BothU p b v p.w L
  zero := fun _ _ _ _ => Full.zero _ _ _ _
  mono a := a.mono
  add a d := fun _ e _ h => (a _ e h).add (d _ e h)
  smul a c := fun _ e _ h => (a _ e h).smul c
  closed e d h := closed_localU e d h

def sourceLaws : Submodule ℝ (Fields Unit) where
  carrier := {v | outside p (v ()) ∧ periodic p (v ()) ∧ b.Sym p (v ())}
  zero_mem' := ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  add_mem' a d := ⟨fun x h => by simp [a.1 x h,d.1 x h],a.2.1.add d.2.1,
    fun w x h => congrArg₂ (·+·) (a.2.2 w x h) (d.2.2 w x h)⟩
  smul_mem' c _ a := ⟨fun x h => by simp [a.1 x h],a.2.1.smul c,
    fun w x h => congrArg (c * ·) (a.2.2 w x h)⟩

def targetLaws : Submodule ℝ (Fields Slot) where
  carrier := {v | (∀ i, outside p (v i)) ∧ Classical p v ∧ periodic p (v .v) ∧ b.Sym p (v .v)}
  zero_mem' := ⟨fun _ _ _ => rfl,Classical.zero _,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  add_mem' a d := ⟨fun i x h => by simp [a.1 i x h,d.1 i x h],a.2.1.add d.2.1,
    a.2.2.1.add d.2.2.1,fun w x h => congrArg₂ (·+·) (a.2.2.2 w x h) (d.2.2.2 w x h)⟩
  smul_mem' c _ a := ⟨fun i x h => by simp [a.1 i x h],a.2.1.smul c,a.2.2.1.smul c,
    fun w x h => congrArg (c * ·) (a.2.2.2 w x h)⟩

def sourceSpec : Spec Unit where
  laws := sourceLaws p b
  outer := sourceGlobal p
  inner := sourceNear p b
  control {v M} a m h i x := by
    cases i; by_cases j : x ∈ p.strip
    · exact GlobalF.sup h _ j
    rw [a.1 _ j,abs_zero]; exact m
  stable {u v} d a _ :=
    ⟨closed_outside (F:=fun n => u n ()) (a ()) (fun n => (d n).1),
      closed_periodic (F:=fun n => u n ()) (a ()) (fun n => (d n).2.1),
      closed_sym (F:=fun n => u n ()) (a ()) (fun n => (d n).2.2)⟩

def targetSpec : Spec Slot where
  laws := targetLaws p b
  outer := targetGlobal p
  inner := targetNear p b
  control {v M} a m h i x := by
    by_cases j : x ∈ p.strip
    · exact GlobalU.sup h i _ j
    rw [a.1 _ _ j,abs_zero]; exact m
  stable {u v} d a t :=
    ⟨fun i => closed_outside (F:=fun n => u n i) (a i) (fun n => (d n).1 i),
      closed_jets (fun n => (d n).2.1) a t,
      closed_periodic (F:=fun n => u n .v) (a .v) (fun n => (d n).2.2.1),
      closed_sym (F:=fun n => u n .v) (a .v) (fun n => (d n).2.2.2)⟩

/-- Forcing Banach space with the global and both weighted α readings. -/
abbrev Y := Space (sourceSpec p b)
/-- The strong norm, including the time Hölder reading of the axial derivative. -/
abbrev X := Space (targetSpec p b)

example : CompleteSpace (X p b) := inferInstance
example : CompleteSpace (Y p b) := inferInstance

end Ricci5.Kummer.Terminal
