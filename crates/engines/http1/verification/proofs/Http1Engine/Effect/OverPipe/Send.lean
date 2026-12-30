import Http1Engine.Effect.OverPipe.Copy
import Http1Engine.Effect.OverPipe.Cut

open Aeneas Aeneas.Std Result fictionet_engine_http1 fictionet_interface_streams
open Http1EngineReturns Streams.Pipe
set_option autoImplicit false

namespace Http1EngineOverPipe

variable {B H K C M : Type} {HEAD LINES PENDING USER WIRE N : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (cB : core.clone.Clone B)
  {p : pipe.Pipe N} (o : over.Over pipe.End B) (t : fictionet_core.Time)
local notation "endpoint" => pipe.Status.Insts.Fictionet_interface_streamsOverEnding

/-- A control takes one turn. A partial write either ends the loop, clears
the span or increases the number already sent. -/
def work (adapter : over.Over pipe.End B) : Nat :=
  if adapter.out.isSome then Usize.max - adapter.done.val + 2 else adapter.control.isSome.toNat

def Advances (o : over.Over pipe.End B)
    (call : Result (Bool × over.Over pipe.End B × pipe.Pipe N)) : Prop :=
  ∃ answer, call = ok answer ∧ (answer.1 = true → work answer.2.1 < work o)

private theorem sent_more {out} {i : Usize} (full : o.out = some out) (larger : o.done.val < i.val) :
    work {o with out := some out, done := (i : Usize)} < work o := by
  have : i.val ≤ Usize.max := by scalar_tac
  simp only [work, full, Option.isSome_some, ↓reduceIte]
  omega

private theorem cleared {out i} (full : o.out = some out) :
    work (B := B) {o with out := none, done := i} < work o := by
  simp only [work, full, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  cases o.control <;> simp

theorem write_returns (past : Connected p) (read : ∀ b, Returns (aR.as_ref b))
    {out} (full : o.out = some out) :
    Advances o (over.Over.write_some aR cB (inPlace N) (calls N) o p t) := by
  obtain ⟨_, valid⟩ := past.inv
  obtain ⟨bytes, view⟩ := bytes_returns aR read out
  unfold over.Over.write_some
  simp only [full, view, lift, bind_ok, uncurry_apply_pair]
  split
  · exact ⟨_, rfl, fun _ => cleared o full⟩
  obtain ⟨⟨room,back⟩, writable⟩ := pipe_write valid o.slot
  change pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.writable_front_mut _ _ = _ at writable
  rw [writable, bind_ok, uncurry_apply_pair]
  cases room with
  | none =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    exact ⟨_, rfl, by simp⟩
  | some target =>
    obtain ⟨⟨n,filled⟩, copied⟩ := copy_returns target bytes o.done
    have post := Streams.Over.copy_part_ok copied
    have valid' := inv_write (o' := some filled) valid writable
      (by intro _ eq; cases eq; exact ⟨_,rfl,post.1⟩) (by simp)
    simp only [bind_ok, copied, uncurry_apply_pair]
    split
    · exact ⟨_, rfl, by simp⟩
    rename_i nonzero
    have fit := post.2.2.1 (by scalar_tac)
    obtain ⟨i, add, value⟩ := add_ok (N := bytes.len) o.done n (by scalar_tac)
    obtain ⟨⟨answer,q⟩, send⟩ := pipe_call valid' t o.slot (.Send (UScalar.cast .U64 n) ())
    change pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError.call _ t _ _ = _ at send
    simp only [bind_ok, send, uncurry_apply_pair]
    cases answer
    case Taken =>
      simp only [add, bind_ok]
      split
      · exact ⟨_, rfl, fun _ => cleared o full⟩
      · exact ⟨_, rfl, fun _ => sent_more o full (by scalar_tac)⟩
    all_goals exact ⟨_, rfl, by simp⟩

theorem control_returns (past : Connected p) (free : o.out = none)
    {control} (full : o.control = some control) :
    Advances o (over.Over.carry_control aR cB (inPlace N) (calls N) o p t) := by
  obtain ⟨_, valid⟩ := past.inv
  obtain ⟨⟨x,_⟩, close⟩ := pipe_call valid t o.slot .Close
  obtain ⟨⟨y,_⟩, abort⟩ := pipe_call valid t o.slot .Abort
  change pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError.call _ t _ _ = _ at close
  change pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError.call _ t _ _ = _ at abort
  unfold over.Over.carry_control
  rw [full]
  cases control <;> simp only [bind_ok] <;>
    first | rw [close, bind_ok, uncurry_apply_pair]; cases x
          | rw [abort, bind_ok, uncurry_apply_pair]; cases y
  all_goals exact ⟨_, rfl, by simp [work, free, full]⟩

end Http1EngineOverPipe
