import FictionetLayerTcp
import ReceiveBufferProofs
import TcpLayer.Effect.User.TextHeld

/-! # `Conn::send_written_urgent`, the one place proofs read it

`send_written_urgent` is SEND of `count` octets the user wrote in place in
the send buffer's free room, with the URGENT flag `urgent` (RFC 9293
sections 3.8.5 and 3.10.2). A SEND the connection refuses
(`send_refusal`), one past the sequence limit (`send_past_limit`) and one
larger than the room answer the refusal and leave the row as it was.
Otherwise the buffer holds the `count` octets (`Ring::commit`); if there
were any, `text_held` notes them. With the
URGENT flag the urgent mark moves to the end of the held text, past
`max(SND.UNA, ISS + 1)`, and is active while text is held; the cold mask is
then refreshed. The row owes a segment when it owed one before, when the
SEND held new octets, or when it moved the urgent mark: a SEND of no octets
that leaves the mark where it was owes nothing new.

`send_written_urgent_effect` states a run as `SendWrittenUrgentRun`. It is
the only proof that unfolds `user.Conn.send_written_urgent`. Read a run
with `cases (send_written_urgent_effect …).mp h with | refused refusal => …`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open ReceiveBufferProofs (bind_ok_inv)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The end of the urgent mark after the SEND: the start of the text,
`textStart`, plus the octets the buffer `held` holds. -/
abbrev urgentEnd (textStart : U64) (held : ring.Ring B) : U64 :=
  core.num.U64.saturating_add textStart (UScalar.cast .U64 held.len)

/-- Whether a taken SEND leaves the row owing a segment: it owed one, or the
SEND held new octets. -/
abbrev sendOwes (self : conn.Conn B E) (count : Usize) : Bool :=
  self.owes || decide (count > 0#usize)

/-- Whether an urgent SEND that leaves `held` in the buffer, with the text
starting at `textStart`, moves the urgent mark: its end or whether it is
active changes. -/
abbrev urgentMoved (self : conn.Conn B E) (textStart : U64) (held : ring.Ring B) : Bool :=
  (urgentEnd textStart held != self.incarnation.send_cold.urgent) ||
    (decide (held.len > 0#usize) != self.incarnation.send_cold.urgent_active)

/-- The row a plain SEND leaves: the buffer `held`, owing as `sendOwes` says, its idle timer armed again if new
octets wait for a closed window. -/
abbrev plainRow (self : conn.Conn B E) (count : Usize) (held : ring.Ring B) : conn.Conn B E :=
  rearmedIf (decide (count > 0#usize) && takesOver { self with send_buffer := held })
    { self with owes := sendOwes self count, send_buffer := held }

/-- The row `refresh_cold_mask` gets after an urgent SEND: the buffer `held`,
the urgent mark at its end and active while text is held, owing as
`sendOwes` says or when the mark moved. -/
abbrev urgentRow (self : conn.Conn B E) (count : Usize) (textStart : U64) (held : ring.Ring B) :
    conn.Conn B E :=
  { plainRow self count held with
    owes := sendOwes self count || urgentMoved self textStart held
    incarnation := { (plainRow self count held).incarnation with
      send_cold := { self.incarnation.send_cold with
        urgent := urgentEnd textStart held
        urgent_active := decide (held.len > 0#usize) } } }

/-- `text_held` runs when the SEND held new octets: the plain row. -/
private theorem text_held_if (self : conn.Conn B E) (count : Usize) (held : ring.Ring B) :
    (if count > 0#usize then user.Conn.text_held iR iM eR eM { self with send_buffer := held }
      else ok { self with send_buffer := held }) = ok (plainRow self count held) := by
  by_cases some_ : count > 0#usize
  · simp only [some_, ↓reduceIte, text_held_eq, plainRow, sendOwes, decide_true, Bool.true_and, Bool.or_true]
  · simp only [some_, ↓reduceIte, plainRow, sendOwes, decide_false, Bool.false_and, Bool.or_false, rearmedIf,
      Bool.false_eq_true]

/-- What a run of `send_written_urgent` answered. -/
inductive SendWrittenUrgentRun (self : conn.Conn B E) (count : Usize) :
    Bool → core.result.Result Unit user.CallError × conn.Conn B E → Prop
  /-- The connection refuses the SEND: the refusal, and the row as it was. -/
  | refused {urgent : Bool} {e : user.CallError}
      (refusal : user.Conn.send_refusal self = ok (some e)) :
      SendWrittenUrgentRun self count urgent (.Err e, self)
  /-- The SEND would pass the sequence limit: refused, the row as it was. -/
  | pastLimit {urgent : Bool}
      (refusal : user.Conn.send_refusal self = ok none)
      (sendPastLimit : user.Conn.send_past_limit iR iM eR eM self = ok true) :
      SendWrittenUrgentRun self count urgent (.Err .InsufficientResources, self)
  /-- The room holds fewer than `count` octets: refused, the row as it was. -/
  | noRoom {urgent : Bool} {room : Usize}
      (refusal : user.Conn.send_refusal self = ok none)
      (sendPastLimit : user.Conn.send_past_limit iR iM eR eM self = ok false)
      (ringRoom : ring.Ring.room iR iM self.send_buffer = ok room)
      (over : count > room) :
      SendWrittenUrgentRun self count urgent (.Err .InsufficientResources, self)
  /-- A SEND without the URGENT flag is taken: the buffer holds the octets. -/
  | taken {room : Usize} {held : ring.Ring B}
      (refusal : user.Conn.send_refusal self = ok none)
      (sendPastLimit : user.Conn.send_past_limit iR iM eR eM self = ok false)
      (ringRoom : ring.Ring.room iR iM self.send_buffer = ok room)
      (fits : ¬ count > room)
      (ringCommit : ring.Ring.commit iR iM self.send_buffer count = ok held) :
      SendWrittenUrgentRun self count false (.Ok (), plainRow self count held)
  /-- A SEND with the URGENT flag is taken: the buffer holds the octets, the
  urgent mark moves to their end, the cold mask is refreshed. -/
  | takenUrgent {room : Usize} {held : ring.Ring B} {textStart : U64} {refreshed : conn.Conn B E}
      (refusal : user.Conn.send_refusal self = ok none)
      (sendPastLimit : user.Conn.send_past_limit iR iM eR eM self = ok false)
      (ringRoom : ring.Ring.room iR iM self.send_buffer = ok room)
      (fits : ¬ count > room)
      (ringCommit : ring.Ring.commit iR iM self.send_buffer count = ok held)
      (max64 : seq.max64 self.incarnation.send.una
        (core.num.U64.saturating_add self.incarnation.send.iss 1#u64) = ok textStart)
      (refreshColdMask : conn.Conn.refresh_cold_mask iR iM eR eM
        (urgentRow self count textStart held) = ok refreshed) :
      SendWrittenUrgentRun self count true (.Ok (), refreshed)

theorem send_written_urgent_to_run {self : conn.Conn B E} {count : Usize} {urgent : Bool}
    {r : core.result.Result Unit user.CallError × conn.Conn B E}
    (h : user.Conn.send_written_urgent iR iM eR eM self count urgent = ok r) :
    SendWrittenUrgentRun iR iM eR eM self count urgent r := by
  unfold user.Conn.send_written_urgent at h
  obtain ⟨o, refusal, h⟩ := bind_ok_inv h
  cases o with
  | some e =>
    cases Result.ok_injective h
    exact .refused refusal
  | none =>
    obtain ⟨b, sendPastLimit, h⟩ := bind_ok_inv h
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      cases Result.ok_injective h
      exact .pastLimit refusal sendPastLimit
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨room, ringRoom, h⟩ := bind_ok_inv h
      by_cases over : count > room
      · simp only [eq_true over, ↓reduceIte] at h
        cases Result.ok_injective h
        exact .noRoom refusal sendPastLimit ringRoom over
      · simp only [eq_false over, ↓reduceIte] at h
        obtain ⟨held, ringCommit, h⟩ := bind_ok_inv h
        rw [text_held_if, bind_ok] at h
        cases urgent with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases Result.ok_injective h
          exact .taken refusal sendPastLimit ringRoom over ringCommit
        | true =>
          simp only [↓reduceIte, lift, bind_ok] at h
          obtain ⟨textStart, max64, h⟩ := bind_ok_inv h
          obtain ⟨refreshed, refreshColdMask, h⟩ := bind_ok_inv h
          cases Result.ok_injective h
          exact .takenUrgent refusal sendPastLimit ringRoom over ringCommit max64 refreshColdMask

theorem send_written_urgent_of_run {self : conn.Conn B E} {count : Usize} {urgent : Bool}
    {r : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : SendWrittenUrgentRun iR iM eR eM self count urgent r) :
    user.Conn.send_written_urgent iR iM eR eM self count urgent = ok r := by
  unfold user.Conn.send_written_urgent
  cases run with
  | refused refusal => simp only [refusal, bind_ok]
  | pastLimit refusal sendPastLimit => simp only [refusal, sendPastLimit, bind_ok, ↓reduceIte]
  | noRoom refusal sendPastLimit ringRoom over =>
    simp only [refusal, sendPastLimit, bind_ok, Bool.false_eq_true, ↓reduceIte, ringRoom,
      eq_true over]
  | taken refusal sendPastLimit ringRoom fits ringCommit =>
    simp only [refusal, sendPastLimit, bind_ok, Bool.false_eq_true, ↓reduceIte, ringRoom,
      eq_false fits, ringCommit, text_held_if]
  | takenUrgent refusal sendPastLimit ringRoom fits ringCommit max64 refreshColdMask =>
    simp only [urgentRow, sendOwes, urgentMoved, urgentEnd] at refreshColdMask
    simp only [refusal, sendPastLimit, bind_ok, Bool.false_eq_true, ↓reduceIte, ringRoom,
      eq_false fits, ringCommit, text_held_if, lift, max64, refreshColdMask]

/-- `send_written_urgent`, stated once: a run answers `r` exactly when
`SendWrittenUrgentRun` says so. -/
theorem send_written_urgent_effect (self : conn.Conn B E) (count : Usize) (urgent : Bool)
    (r : core.result.Result Unit user.CallError × conn.Conn B E) :
    user.Conn.send_written_urgent iR iM eR eM self count urgent = ok r ↔
      SendWrittenUrgentRun iR iM eR eM self count urgent r :=
  ⟨send_written_urgent_to_run iR iM eR eM, send_written_urgent_of_run iR iM eR eM⟩

end TcpEffect
