module
public import StreamsProofs.Top.Over
import all FictionetInterfaceStreams.Groups.over_Over_new
@[expose] public section

/-! # Effect lemma for `over.Over.new` -/

open Aeneas Aeneas.Std Result fictionet_interface_streams

namespace Http1EngineOverPipe

/-- Field-wise postcondition of `over.Over.new`. -/
structure OverNewPost {B S : Type} (s : S) (seg : Usize) (o : over.Over S B) : Prop where
  slot : o.slot = s
  out : o.out = none
  control : o.control = none
  done : o.done = 0#usize
  segment : o.segment = seg
  sending : o.sending = over.Sending.Open
  told : o.told = over.Told.Nothing
  finish : o.finish = over.Finish.Untold

/-- Exact two-way effect lemma for `over.Over.new`. -/
theorem over_new_iff {B S : Type}
    (aR : core.convert.AsRef B (Slice U8)) (cB : core.clone.Clone B)
    (s : S) (seg : Usize) (o : over.Over S B) :
    over.Over.new aR cB s seg = ok o ↔ OverNewPost s seg o := by
  constructor
  · intro h
    unfold over.Over.new at h
    rw [Result.ok.injEq] at h
    subst h
    exact { slot := rfl, out := rfl, control := rfl, done := rfl,
            segment := rfl, sending := rfl, told := rfl, finish := rfl }
  · intro hp
    unfold over.Over.new
    cases o
    have h1 := hp.slot; have h2 := hp.out; have h3 := hp.control; have h4 := hp.done
    have h5 := hp.segment; have h6 := hp.sending; have h7 := hp.told; have h8 := hp.finish
    simp_all

/-- `Over::new` sets `slot` to the given end and leaves `out` empty. -/
theorem over_new_post {B S : Type}
    (aR : core.convert.AsRef B (Slice U8)) (cB : core.clone.Clone B)
    (s : S) (seg : Usize) (o : over.Over S B)
    (h : over.Over.new aR cB s seg = ok o) : o.slot = s ∧ o.out = none := by
  have hp := (over_new_iff aR cB s seg o).mp h
  exact ⟨hp.slot, hp.out⟩

end Http1EngineOverPipe
