import RfcFormTcpReading
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Inv.TopInv.OfFrame

/-! # Since when a row waits for the window: the row clause and its frame

With nothing in flight, what waits behind a closed window counts its timeout from the time the window
closed (RFC 9293 3.8.6.1), and text held back for a larger window counts the override timeout from the
segment or the poll that left it waiting (3.8.6.2.1). `WindowWaits` says that the persist timer of the row
runs out no later than that. Three things put it off: the row owes a segment or was put off below, the hold
of an ECN-Echo (RFC 3168 6.1.2), and text that was put off before its first timeout was over, which counts
from there again, once.

`since` and `counted` are what a poll reads: `una_since` moves only with SND.UNA or as the window closes, and the
octets counted for this millisecond (RFC 7323 5.4) went before it. `retried` and `put_off` are what a segment
that changes nothing reads: it starts no wait for text that the layer below put off, so that text has its time already.
`timed` says the same of all other text, whatever it waits from: new text finds no timer that runs for longer.
These five leave TIME-WAIT out: nothing waits there, and the row reads no window any more.

A step that adds entries to the log takes the clause by `WindowWaits.append`: it answers for the entries it
adds. A step that leaves something in flight takes it by `WindowWaits.of_idle`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type} {M : Type}

/-- Data or a FIN waits, and nothing is in flight. -/
def DataWaits (a : Agreed) (log : List (Entry M)) : Prop :=
  established a (proj log) = true ∧ (sndState a (proj log)).una = (sndState a (proj log)).nxt ∧
    (0 < queued a log ∨ (log.any Entry.closeCall = true ∧ ourFinSeq (proj log) = none))

/-- The connection stands with nothing in flight. -/
def Rested (a : Agreed) (log : List (Entry M)) : Prop :=
  established a (proj log) = true ∧ (sndState a (proj log)).una = (sndState a (proj log)).nxt

/-- With nothing in flight, the window is closed (`shut`) or open. -/
def RestedWith (shut : Bool) (a : Agreed) (log : List (Entry M)) : Prop :=
  Rested a log ∧ zeroWindowRegime a (proj log) = shut

/-- What waits does so behind a closed window. -/
def WaitsClosed (a : Agreed) (log : List (Entry M)) : Prop :=
  DataWaits a log ∧ zeroWindowRegime a (proj log) = true

/-- Text waits, and the window is open. -/
def TextWaits (a : Agreed) (log : List (Entry M)) : Prop :=
  DataWaits a log ∧ 0 < queued a log ∧ zeroWindowRegime a (proj log) = false

/-- `P` held of the log from its first `k` entries on. -/
def StoodFrom (P : List (Entry M) → Prop) (log : List (Entry M)) (k : Nat) : Prop :=
  k ≤ log.length ∧ ∀ j, k ≤ j → j ≤ log.length → P (log.take j)

/-- The hold of an ECN-Echo keeps the persist timer until it ends, when the retransmission timer runs out
(RFC 3168 6.1.2). -/
def PersistHeld (row : conn.Conn Bf Rn) : Prop :=
  row.ecn.timer_hold = true ∧ row.timers.persist.val ≤ row.timers.retransmit.val

/-- What the row has behind a closed window goes when its timeout, counted from `una_since`, is over. -/
def ClosedDue (row : conn.Conn Bf Rn) : Prop :=
  RowReadyOrDeferred row ∨ PersistHeld row ∨
    row.timers.persist.val ≤ row.retrans.una_since.val + (TcpEffect.rtoMs row).val

/-- The text of the row has waited since `since` at the latest. Text that was put off waits again from
`retry_since`, or for the end of the hold of an ECN-Echo that came after. -/
def TextWaitsFrom (row : conn.Conn Bf Rn) (since : Nat) : Prop :=
  row.timers.persist.val ≤ max row.now.val (since + output.SWS_OVERRIDE_MS.val) ∨ PersistHeld row ∨
    (row.retrans.first_handoff = .Deferred ∧ row.retrans.retry_since.val ≤ since + output.SWS_OVERRIDE_MS.val ∧
      (RowReadyOrDeferred row ∨ row.ecn.timer_hold = true ∨
        row.timers.persist.val ≤ row.retrans.retry_since.val + output.SWS_OVERRIDE_MS.val))

theorem TextWaitsFrom.later {row : conn.Conn Bf Rn} {since later : Nat} (from_ : TextWaitsFrom row since)
    (le : since ≤ later) : TextWaitsFrom row later :=
  have due := Nat.add_le_add_right le output.SWS_OVERRIDE_MS.val
  from_.imp (·.trans (max_le_max_left _ due)) (.imp_right fun put_off =>
    ⟨put_off.1, put_off.2.1.trans due, put_off.2.2⟩)

/-- With the window open the persist timer runs out one override timeout from now at the latest, or it stands still and
the row owes the text that waits. -/
def WaitTimed (row : conn.Conn Bf Rn) (a : Agreed) (log : List (Entry M)) : Prop :=
  (row.timers.persist = seq.FAR ∧ (TextWaits a log → row.owes = true)) ∨ TextWaitsFrom row row.now.val

/-- The row's timers against its log. In TIME-WAIT nothing waits, and the row reads no window. -/
structure WindowWaits (row : conn.Conn Bf Rn) (a : Agreed) (log : List (Entry M)) : Prop where
  since : row.state ≠ .TimeWait → ∀ shut k e, StoodFrom (RestedWith shut a) log (k + 1) → log[k]? = some e →
    row.retrans.una_since.val ≤ e.time
  counted : row.state ≠ .TimeWait → Rested a log → row.send_cold.ts_bytes_at.val ≤ row.retrans.una_since.val
  closed : WaitsClosed a log → ClosedDue row
  text : ∀ k x m, StoodFrom (TextWaits a) log (k + 1) → log[k]? = some (.received x m) → TextWaitsFrom row x.t
  retried : row.state ≠ .TimeWait → Rested a log → row.retrans.first_handoff = .Deferred → row.retrans.retry_since.val ≤ row.now.val
  put_off : row.state ≠ .TimeWait → TextWaits a log → row.retrans.first_handoff = .Deferred → TextWaitsFrom row row.now.val
  timed : row.state ≠ .TimeWait → RestedWith false a log → row.retrans.first_handoff = .None → WaitTimed row a log

/-- Text that was put off by `since`, on a row that owes a segment. -/
theorem TextWaitsFrom.of_ready {row : conn.Conn Bf Rn} {since : Nat} (ready : RowReadyOrDeferred row)
    (put_off : row.retrans.first_handoff = .Deferred) (retried : row.retrans.retry_since.val ≤ since) :
    TextWaitsFrom row since :=
  .inr (.inr ⟨put_off, retried.trans (Nat.le_add_right _ _), .inl ready⟩)

/-- What stood over a longer log stood over its first part. -/
theorem StoodFrom.of_append {P : List (Entry M) → Prop} {log es : List (Entry M)} {k : Nat}
    (stood : StoodFrom P (log ++ es) k) (inside : k ≤ log.length) : StoodFrom P log k :=
  ⟨inside, fun j low high => by
    have at_ := stood.2 j low (high.trans (by rw [List.length_append]; exact Nat.le_add_right _ _))
    rwa [List.take_append_of_le_length high] at at_⟩

/-- What stood up to now holds now. -/
theorem StoodFrom.now {P : List (Entry M) → Prop} {log : List (Entry M)} {k : Nat} (stood : StoodFrom P log k) :
    P log := by
  have at_ := stood.2 _ stood.1 le_rfl
  rwa [List.take_length] at at_

/-- What stood over the longer log from an entry of the first part stood at the end of that part. -/
theorem StoodFrom.at_join {P : List (Entry M) → Prop} {log es : List (Entry M)} {k : Nat}
    (stood : StoodFrom P (log ++ es) k) (inside : k ≤ log.length) : P log :=
  (stood.of_append inside).now

/-- With something in flight, or before the connection stands, nothing waits for the window. -/
theorem WindowWaits.of_idle {row : conn.Conn Bf Rn} {a : Agreed} {log : List (Entry M)}
    (idle : ¬ Rested a log) : WindowWaits row a log where
  since _ _ _ _ stood _ := absurd stood.now.1 idle
  counted _ rested := absurd rested idle
  closed waits := absurd ⟨waits.1.1, waits.1.2.1⟩ idle
  text _ _ _ stood _ := absurd ⟨stood.now.1.1, stood.now.1.2.1⟩ idle
  retried _ rested := absurd rested idle
  put_off _ waits := absurd ⟨waits.1.1, waits.1.2.1⟩ idle
  timed _ rested := absurd rested.1 idle

/-- Frame: the entries `es` are added. The step answers for a wait that starts at an entry it adds, and for one
that stands before it and after it. -/
theorem WindowWaits.append {before after : conn.Conn Bf Rn} {a : Agreed}
    {log es : List (Entry M)}
    (kept : WindowWaits before a log)
    (since : after.state ≠ .TimeWait → ∀ shut, RestedWith shut a log → RestedWith shut a (log ++ es) →
      before.state ≠ .TimeWait ∧ after.retrans.una_since.val ≤ before.retrans.una_since.val)
    (counted : after.state ≠ .TimeWait → Rested a (log ++ es) → after.send_cold.ts_bytes_at.val ≤ after.retrans.una_since.val)
    (closed : WaitsClosed a (log ++ es) → ClosedDue after)
    (text : TextWaits a log → TextWaits a (log ++ es) → ∀ since, TextWaitsFrom before since → TextWaitsFrom after since)
    (new_since : ∀ shut i e, es[i]? = some e → StoodFrom (RestedWith shut a) (log ++ es) (log.length + i + 1) →
      after.retrans.una_since.val ≤ e.time)
    (new_text : ∀ i x m, es[i]? = some (.received x m) →
      StoodFrom (TextWaits a) (log ++ es) (log.length + i + 1) → TextWaitsFrom after x.t)
    (retried : after.state ≠ .TimeWait → Rested a (log ++ es) → after.retrans.first_handoff = .Deferred →
      after.retrans.retry_since.val ≤ after.now.val)
    (put_off : after.state ≠ .TimeWait → TextWaits a (log ++ es) → after.retrans.first_handoff = .Deferred → TextWaitsFrom after after.now.val)
    (timed : after.state ≠ .TimeWait → RestedWith false a (log ++ es) → after.retrans.first_handoff = .None →
      WaitTimed after a (log ++ es)) :
    WindowWaits after a (log ++ es) where
  since live shut k e stood at_ := by
    by_cases old : k < log.length
    · rw [List.getElem?_append_left old] at at_
      obtain ⟨live, le⟩ := since live shut (stood.at_join old) stood.now
      exact le.trans (kept.since live shut k e (stood.of_append old) at_)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt old)
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at at_
      exact new_since shut i e at_ stood
  counted := counted
  closed := closed
  text k x m stood at_ := by
    by_cases old : k < log.length
    · rw [List.getElem?_append_left old] at at_
      exact text (stood.at_join old) stood.now _ (kept.text k x m (stood.of_append old) at_)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt old)
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at at_
      exact new_text i x m at_ stood
  retried := retried
  put_off := put_off
  timed := timed

/-- The hold is kept by a step that keeps it, moves its end to no earlier time and the persist timer to no later. -/
theorem PersistHeld.of_frame {before after : conn.Conn Bf Rn} (held : PersistHeld before)
    (hold : after.ecn.timer_hold = before.ecn.timer_hold)
    (retransmit : before.timers.retransmit.val ≤ after.timers.retransmit.val)
    (persist : after.timers.persist.val ≤ before.timers.persist.val) : PersistHeld after :=
  ⟨hold.trans held.1, persist.trans (held.2.trans retransmit)⟩

theorem ClosedDue.of_frame {before after : conn.Conn Bf Rn} (due : ClosedDue before)
    (ready : RowReadyOrDeferred before → RowReadyOrDeferred after)
    (una_since : after.retrans.una_since = before.retrans.una_since := by rfl)
    (rto : (TcpEffect.rtoMs before).val ≤ (TcpEffect.rtoMs after).val := by exact le_rfl)
    (hold : after.ecn.timer_hold = before.ecn.timer_hold := by rfl)
    (retransmit : before.timers.retransmit.val ≤ after.timers.retransmit.val := by exact le_rfl)
    (persist : after.timers.persist.val ≤ before.timers.persist.val := by exact le_rfl) : ClosedDue after :=
  due.imp ready (.imp (·.of_frame hold retransmit persist) fun due => by
    rw [una_since]
    exact persist.trans (due.trans (Nat.add_le_add_left rto _)))

theorem TextWaitsFrom.of_frame {before after : conn.Conn Bf Rn} {since : Nat}
    (waits : TextWaitsFrom before since)
    (ready : RowReadyOrDeferred before → RowReadyOrDeferred after)
    (now : before.now.val ≤ after.now.val := by exact le_rfl)
    (hold : after.ecn.timer_hold = before.ecn.timer_hold := by rfl)
    (retransmit : before.timers.retransmit.val ≤ after.timers.retransmit.val := by exact le_rfl)
    (persist : after.timers.persist.val ≤ before.timers.persist.val := by exact le_rfl)
    (first : after.retrans.first_handoff = before.retrans.first_handoff := by rfl)
    (retry : after.retrans.retry_since = before.retrans.retry_since := by rfl) : TextWaitsFrom after since :=
  waits.imp (fun due => persist.trans (due.trans (max_le_max_right _ now)))
    (.imp (·.of_frame hold retransmit persist) fun put_off => by
      rw [first, retry]
      exact ⟨put_off.1, put_off.2.1, put_off.2.2.imp ready (.imp hold.trans persist.trans)⟩)

/-- Frame: the persist timer is kept, and the row still owes what it owed. -/
theorem WaitTimed.of_frame {before after : conn.Conn Bf Rn} {a a' : Agreed} {log grown : List (Entry M)}
    (timed : WaitTimed before a log)
    (owes : (TextWaits a log → before.owes = true) → TextWaits a' grown → after.owes = true)
    (from_ : TextWaitsFrom before before.now.val → TextWaitsFrom after after.now.val)
    (persist : after.timers.persist = before.timers.persist := by rfl) : WaitTimed after a' grown :=
  timed.imp (fun still => ⟨persist.trans still.1, owes still.2⟩) from_

/-- Frame: a step over the same log that keeps what the wait reads, or moves the persist timer to an earlier time. -/
theorem WindowWaits.of_frame {before after : conn.Conn Bf Rn} {a : Agreed} {log : List (Entry M)}
    (kept : WindowWaits before a log)
    (ready : RowReadyOrDeferred before → RowReadyOrDeferred after)
    (now : before.now.val ≤ after.now.val := by exact le_rfl)
    (una_since : after.retrans.una_since = before.retrans.una_since := by rfl)
    (rto : (TcpEffect.rtoMs before).val ≤ (TcpEffect.rtoMs after).val := by exact le_rfl)
    (hold : after.ecn.timer_hold = before.ecn.timer_hold := by rfl)
    (retransmit : before.timers.retransmit.val ≤ after.timers.retransmit.val := by exact le_rfl)
    (persist : after.timers.persist = before.timers.persist ∨
      (after.timers.persist.val ≤ before.timers.persist.val ∧
        (after.state ≠ .TimeWait → RestedWith false a log → TextWaitsFrom after after.now.val)) := by exact .inl rfl)
    (first : after.retrans.first_handoff = before.retrans.first_handoff := by rfl)
    (retry : after.retrans.retry_since = before.retrans.retry_since := by rfl)
    (counted : after.send_cold.ts_bytes_at = before.send_cold.ts_bytes_at := by rfl)
    (over : before.state = .TimeWait → after.state = .TimeWait := by exact id)
    (owes : before.owes = true → after.owes = true := by exact id) : WindowWaits after a log :=
  have sooner : after.timers.persist.val ≤ before.timers.persist.val :=
    persist.elim (fun same => (congrArg UScalar.val same).le) (·.1)
  have from_ {since : Nat} (waits : TextWaitsFrom before since) : TextWaitsFrom after since :=
    waits.of_frame ready now hold retransmit sooner first retry
  { since := fun live shut k e stood at_ => una_since ▸ kept.since (live ∘ over) shut k e stood at_
    counted := fun live rested => by rw [counted, una_since]; exact kept.counted (live ∘ over) rested
    closed := fun waits => (kept.closed waits).of_frame ready una_since rto hold retransmit sooner
    text := fun k x m stood at_ => from_ (kept.text k x m stood at_)
    retried := fun live rested put => by
      rw [retry]; exact (kept.retried (live ∘ over) rested (first.symm.trans put)).trans now
    put_off := fun live waits put => (from_ (kept.put_off (live ∘ over) waits (first.symm.trans put))).later now
    timed := fun live rested none_ => persist.elim
      (fun same => (kept.timed (live ∘ over) rested (first.symm.trans none_)).of_frame (owes ∘ ·)
        (fun waits => (from_ waits).later now) same)
      fun moved => .inr (moved.2 live rested) }

end TcpLayerTopInv
