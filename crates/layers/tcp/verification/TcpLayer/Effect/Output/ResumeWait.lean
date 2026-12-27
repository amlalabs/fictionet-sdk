import FictionetLayerTcp.Groups.output_Conn_resume_wait
import TcpLayer.Effect.Output.WaitFrom

/-! # `Conn::resume_wait`, the one place proofs read it

A pull finds what has waited for the window since before it. Behind a closed
window it waits since `una_since`; text the layer below put off that no longer
fits the window waits since `retry_since`. The persist timer then runs out no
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

/-- The layer below put a first segment off, and text is still unsent. -/
def textPutOff (self : conn.Conn B E) : Bool :=
  match self.incarnation.retrans.first_handoff with
  | .None => false
  | .Deferred => decide (unsentOf self > 0#u64)

/-- What a run of `resume_wait` answers. -/
inductive ResumeWaitRun (self : conn.Conn B E) : conn.Conn B E → Prop
  /-- The window is closed. -/
  | closed (window : self.incarnation.send.window = 0#u64) :
      ResumeWaitRun self (waitedFrom self self.incarnation.retrans.una_since)
  /-- The window is open, and no text was put off. -/
  | nothing (window : self.incarnation.send.window ≠ 0#u64) (none_ : textPutOff self = false) :
      ResumeWaitRun self self
  /-- Text was put off, and some of it still fits the window. -/
  | fits {mss count : U64} (window : self.incarnation.send.window ≠ 0#u64) (put_off : textPutOff self = true)
      (mss_ok : output.Conn.data_mss iR iM eR eM self = ok mss)
      (count_ok : output.Conn.sendable_unsent iR iM eR eM self (unsentOf self) mss = ok count)
      (some_ : count ≠ 0#u64) : ResumeWaitRun self self
  /-- Text was put off, and none of it fits the window now. -/
  | held {mss : U64} (window : self.incarnation.send.window ≠ 0#u64) (put_off : textPutOff self = true)
      (mss_ok : output.Conn.data_mss iR iM eR eM self = ok mss)
      (count_ok : output.Conn.sendable_unsent iR iM eR eM self (unsentOf self) mss = ok 0#u64) :
      ResumeWaitRun self (waitedFrom self self.incarnation.retrans.retry_since)

/-- `resume_wait` with the answers of `unsent` and `wait_from`, which always answer. -/
private theorem resume_wait_eq (self : conn.Conn B E) :
    output.Conn.resume_wait iR iM eR eM self =
      if self.incarnation.send.window = 0#u64 then ok (waitedFrom self self.incarnation.retrans.una_since)
      else if textPutOff self then do
        let mss ← output.Conn.data_mss iR iM eR eM self
        let count ← output.Conn.sendable_unsent iR iM eR eM self (unsentOf self) mss
        if count = 0#u64 then ok (waitedFrom self self.incarnation.retrans.retry_since) else ok self
      else ok self := by
  unfold output.Conn.resume_wait textPutOff
  split
  · exact wait_from_eq iR iM eR eM self _
  cases handoff : self.incarnation.retrans.first_handoff <;>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, decide_eq_true_eq, ↓reduceIte] <;>
    rw [← handoff]
  simp only [conn.Conn.unsent_eq, wait_from_eq, bind_ok]

/-- The effect lemma of `resume_wait`, the only proof that unfolds it. -/
theorem resume_wait_effect (self out : conn.Conn B E) :
    output.Conn.resume_wait iR iM eR eM self = ok out ↔ ResumeWaitRun iR iM eR eM self out := by
  rw [resume_wait_eq]
  constructor
  · intro run
    split at run
    case isTrue window => exact Library.ok_inj run ▸ .closed window
    rename_i window
    split at run
    case isFalse none_ => exact Library.ok_inj run ▸ .nothing window (Bool.eq_false_of_not_eq_true none_)
    rename_i put_off
    obtain ⟨mss, mss_ok, run⟩ := Library.bind_ok_inv run
    obtain ⟨count, count_ok, run⟩ := Library.bind_ok_inv run
    split at run
    case isTrue none_ => exact Library.ok_inj run ▸ .held window put_off mss_ok (none_ ▸ count_ok)
    case isFalse some_ => exact Library.ok_inj run ▸ .fits window put_off mss_ok count_ok some_
  · intro run
    cases run with
    | closed window => simp only [window, ↓reduceIte]
    | nothing window none_ => simp only [window, none_, Bool.false_eq_true, ↓reduceIte]
    | fits window put_off mss_ok count_ok some_ =>
      simp only [window, put_off, mss_ok, count_ok, some_, bind_ok, ↓reduceIte]
    | held window put_off mss_ok count_ok => simp only [window, put_off, mss_ok, count_ok, bind_ok, ↓reduceIte]

variable {iR iM eR eM}

/-- `resume_wait` answers, if the two calls it makes on text put off do. -/
theorem resume_wait_answers {self : conn.Conn B E}
    (fits : self.incarnation.send.window ≠ 0#u64 → textPutOff self = true →
      ∃ mss count, output.Conn.data_mss iR iM eR eM self = ok mss ∧
        output.Conn.sendable_unsent iR iM eR eM self (unsentOf self) mss = ok count) :
    ∃ out, output.Conn.resume_wait iR iM eR eM self = ok out := by
  rw [resume_wait_eq]
  split
  · exact ⟨_, rfl⟩
  split
  · obtain ⟨mss, count, mss_ok, count_ok⟩ := fits ‹_› ‹_›
    rw [mss_ok, bind_ok, count_ok, bind_ok]
    split <;> exact ⟨_, rfl⟩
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
