import FictionetLayerTcp.Groups.output_Conn_resume_wait
import TcpLayer.Effect.Output.FinGoes
import TcpLayer.Effect.Output.WaitFrom

/-! # `Conn::resume_wait`, the one place proofs read it

A pull finds what has waited for the window since before it. Behind a closed
window it waits since `una_since`; what the layer below put off, and no longer
fits an open window, waits since `retry_since`. The persist timer then runs out no
later than its time after that (`waitedFrom`). Any other row stays as it was.

`resume_wait_effect` states a run as `ResumeWaitRun`; `ResumeWaitRun.sooner`
says that only `persist` and `wake` can change, and `persist` only to an
earlier time. This is the only file that unfolds `output.Conn.resume_wait`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Since when what was put off, and no longer fits, has waited for the window. -/
def heldSince (self : conn.Conn B E) : U64 :=
  if self.incarnation.send.window = 0#u64 then self.incarnation.retrans.una_since
  else self.incarnation.retrans.retry_since

/-- What a run of `resume_wait` answers. -/
inductive ResumeWaitRun (self : conn.Conn B E) : conn.Conn B E → Prop
  /-- The window is closed, and nothing was put off. -/
  | closed (window : self.incarnation.send.window = 0#u64)
      (none_ : self.incarnation.retrans.first_handoff = .None) :
      ResumeWaitRun self (waitedFrom self self.incarnation.retrans.una_since)
  /-- The window is open, and nothing was put off. -/
  | nothing (window : self.incarnation.send.window ≠ 0#u64)
      (none_ : self.incarnation.retrans.first_handoff = .None) : ResumeWaitRun self self
  /-- A segment was put off, and text or the FIN still fits the window. -/
  | fits {mss count : U64} (put_off : self.incarnation.retrans.first_handoff = .Deferred)
      (mss_ok : output.Conn.data_mss iR iM eR eM self = ok mss)
      (count_ok : output.Conn.sendable_unsent iR iM eR eM self (unsentOf self) mss = ok count)
      (some_ : count = 0#u64 → finGoesValue self 0#u64 (unsentOf self) = true) : ResumeWaitRun self self
  /-- A segment was put off, and nothing fits the window now. -/
  | held {mss : U64} (put_off : self.incarnation.retrans.first_handoff = .Deferred)
      (mss_ok : output.Conn.data_mss iR iM eR eM self = ok mss)
      (count_ok : output.Conn.sendable_unsent iR iM eR eM self (unsentOf self) mss = ok 0#u64)
      (no_fin : finGoesValue self 0#u64 (unsentOf self) = false) :
      ResumeWaitRun self (waitedFrom self (heldSince self))

/-- `resume_wait` with the answers of the calls that always answer. -/
private theorem resume_wait_eq (self : conn.Conn B E) :
    output.Conn.resume_wait iR iM eR eM self =
      match self.incarnation.retrans.first_handoff with
      | .None =>
        if self.incarnation.send.window = 0#u64 then ok (waitedFrom self self.incarnation.retrans.una_since)
        else ok self
      | .Deferred => (do
        let mss ← output.Conn.data_mss iR iM eR eM self
        let count ← output.Conn.sendable_unsent iR iM eR eM self (unsentOf self) mss
        if count = 0#u64 then
          if finGoesValue self 0#u64 (unsentOf self) then ok self else ok (waitedFrom self (heldSince self))
        else ok self) := by
  unfold output.Conn.resume_wait heldSince
  cases handoff : self.incarnation.retrans.first_handoff <;>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] <;>
    rw [← handoff] <;>
    simp only [conn.Conn.unsent_eq, fin_goes_eq, wait_from_eq, bind_ok]
  by_cases window : self.incarnation.send.window = 0#u64 <;> simp only [window, ↓reduceIte]

/-- The effect lemma of `resume_wait`, the only proof that unfolds it. -/
theorem resume_wait_effect (self out : conn.Conn B E) :
    output.Conn.resume_wait iR iM eR eM self = ok out ↔ ResumeWaitRun iR iM eR eM self out := by
  rw [resume_wait_eq]
  constructor
  · intro run
    split at run
    · split at run
      · exact Library.ok_inj run ▸ .closed ‹_› ‹_›
      · exact Library.ok_inj run ▸ .nothing ‹_› ‹_›
    · obtain ⟨mss, mss_ok, run⟩ := Library.bind_ok_inv run
      obtain ⟨count, count_ok, run⟩ := Library.bind_ok_inv run
      split at run
      · next none_ =>
        split at run
        · next fin => exact Library.ok_inj run ▸ .fits ‹_› mss_ok count_ok fun _ => fin
        · next fin =>
          exact Library.ok_inj run ▸ .held ‹_› mss_ok (none_ ▸ count_ok) (Bool.eq_false_of_not_eq_true fin)
      · next some_ => exact Library.ok_inj run ▸ .fits ‹_› mss_ok count_ok fun none_ => absurd none_ some_
  · rintro (⟨window, none_⟩ | ⟨window, none_⟩ | ⟨put_off, mss_ok, count_ok, some_⟩ |
      ⟨put_off, mss_ok, count_ok, no_fin⟩)
    · simp only [none_, window, ↓reduceIte]
    · simp only [none_, window, ↓reduceIte]
    · simp only [put_off, mss_ok, count_ok, bind_ok]
      split
      · next none_ => simp only [some_ none_, ↓reduceIte]
      · rfl
    · simp only [put_off, mss_ok, count_ok, no_fin, bind_ok, Bool.false_eq_true, ↓reduceIte]

variable {iR iM eR eM}

/-- `resume_wait` answers, if the two calls it makes on a segment put off do. -/
theorem resume_wait_answers {self : conn.Conn B E}
    (fits : self.incarnation.retrans.first_handoff = .Deferred →
      ∃ mss count, output.Conn.data_mss iR iM eR eM self = ok mss ∧
        output.Conn.sendable_unsent iR iM eR eM self (unsentOf self) mss = ok count) :
    ∃ out, output.Conn.resume_wait iR iM eR eM self = ok out := by
  rw [resume_wait_eq]
  split
  · split <;> exact ⟨_, rfl⟩
  · obtain ⟨mss, count, mss_ok, count_ok⟩ := fits ‹_›
    rw [mss_ok, bind_ok, count_ok, bind_ok]
    split
    · split <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- A run of `resume_wait` changes nothing but the persist timer, to an earlier time, and the wake time. -/
theorem ResumeWaitRun.sooner {self out : conn.Conn B E} (run : ResumeWaitRun iR iM eR eM self out) :
    PersistSooner self out := by
  cases run with
  | closed | held => exact persistSooner_waitedFrom
  | nothing | fits => exact .inl rfl

/-- A run of `resume_wait` leaves the row with only its persist timer and its wake time new. -/
theorem resume_wait_shape {self out : conn.Conn B E} (run : output.Conn.resume_wait iR iM eR eM self = ok out) :
    ∃ persist wake, out =
      { self with incarnation := { self.incarnation with
          timers := { self.incarnation.timers with persist := persist, wake := wake } } } := by
  rcases ((resume_wait_effect iR iM eR eM self out).mp run).sooner with rfl | ⟨_, -, -, rfl⟩ <;> exact ⟨_, _, rfl⟩

end TcpEffect
