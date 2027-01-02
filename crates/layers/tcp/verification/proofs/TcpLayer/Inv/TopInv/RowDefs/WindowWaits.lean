import RfcFormTcpReading
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowDefs.R2Blocked
import TcpLayer.Lemmas.Log.ProbeTimedOut
import TcpLayer.Top.Wake.WholeRto

/-! # Since when a row waits for the window: the row clause and its frame

With nothing in flight, what waits behind a closed window counts its timeout from the time the window
closed (RFC 9293 3.8.6.1), and after a probe from that probe (`ProbesTimed`). Text held back for a larger window counts
the override timeout from the segment or the poll that left it waiting (3.8.6.2.1). `WindowWaits` says that the persist
timer of the row runs out no later than that. Three things put it off: the row owes a segment or was put off below, the hold
of an ECN-Echo (RFC 3168 6.1.2), and text that was put off before its first timeout was over, which counts
from there again, once.

`since` and `counted` are what a poll reads: `una_since` moves only with SND.UNA or as the window closes, and the
octets counted for this millisecond (RFC 7323 5.4) went before it. `retried` and `put_off` are what a segment
that changes nothing reads: it starts no wait for text that the layer below put off, so that text has its time already.
`timed` says the same of all other text, whatever it waits from: new text finds no timer that runs for longer.
`asked` says that the probes of an earlier wait went by `una_since`, and `calm` that nothing runs for a probe until
something waits, and `opening` that no persist timer runs in SYN-SENT.
All but `text` leave TIME-WAIT out: nothing waits there, and the row reads no window any more.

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

/-- When the window probes of the log went, the last one first. -/
def probesOf (a : Agreed) (log : List (Entry M)) : List Nat :=
  ((prefixes log).filterMap fun pe => match pe.2 with
    | .sent x _ => if isWindowProbe a pe.1 x.seg then some x.t else none
    | _ => none).reverse

/-- When the probes of the closed window went since something began to wait behind it, the last one first. -/
def probesSince (a : Agreed) (log : List (Entry M)) : List Nat :=
  (prefixes log).foldl (fun since pe =>
    if windowWaits a (pe.1 ++ [pe.2]) then
      match pe.2 with
      | .sent x _ => if isWindowProbe a pe.1 x.seg then x.t :: since else since
      | _ => since
    else []) []

/-- What the row has behind a closed window goes by `due`, or the hold of an ECN-Echo ends first and the row is polled
then, or R2 stops the probe. -/
def ClosedDue (row : conn.Conn Bf Rn) (due : Nat) : Prop :=
  RowReadyOrDeferred row ∨ row.ecn.timer_hold = true ∨ row.timers.persist.val ≤ due ∨ ProbeStopped row row.now

/-- The probes timed out at an entry of the log while the window was closed (`probeTimedOut`), and `at_` is no later than the
timeout after it. -/
def AgainBy (a : Agreed) (log : List (Entry M)) (at_ : U64) : Prop :=
  ∃ i t : Nat, windowWaits a (log.take i) = true ∧ probeTimedOut a log i t ∧
    (at_.val : Rat) ≤ t + TcpLayerRtoWhole.wholeRto HostCalls.tcpEndpointConfig.rto a (log.take (i + 1))

theorem AgainBy.append {a : Agreed} {log : List (Entry M)} {at_ : U64} (again : AgainBy a log at_) (es : List (Entry M)) :
    AgainBy a (log ++ es) at_ := by
  obtain ⟨i, t, waits, timeout, soon⟩ := again
  have inside := timeout.inside
  exact ⟨i, t, by rwa [List.take_append_of_le_length inside.le], (probeTimedOut_append inside).mpr timeout,
    by rwa [List.take_append_of_le_length inside]⟩

theorem AgainBy.sooner {a : Agreed} {log : List (Entry M)} {at_ earlier : U64} (again : AgainBy a log at_)
    (le : earlier.val ≤ at_.val) : AgainBy a log earlier :=
  have ⟨i, t, waits, timeout, soon⟩ := again
  ⟨i, t, waits, timeout, le_trans (by exact_mod_cast le) soon⟩

/-- `at_` is a whole RTO after `start`, or never. -/
def WholeRtoAt (row : conn.Conn Bf Rn) (start : Nat) (at_ : U64) : Prop :=
  at_ = seq.FAR ∨ (TcpEffect.rtoMs row).val ≤ at_.val - start

theorem WholeRtoAt.past {row : conn.Conn Bf Rn} {start : Nat} {at_ : U64} (whole : WholeRtoAt row start at_)
    (set_ : at_.val < seq.FAR.val) : (TcpEffect.rtoMs row).val ≤ at_.val - start :=
  whole.resolve_left fun off => absurd (off ▸ set_) (Nat.lt_irrefl _)

theorem WholeRtoAt.sooner {row : conn.Conn Bf Rn} {start earlier : Nat} {at_ : U64} (whole : WholeRtoAt row start at_)
    (le : earlier ≤ start) : WholeRtoAt row earlier at_ :=
  whole.imp_right (·.trans (Nat.sub_le_sub_left le _))

/-- The first probe goes when the RTO is over after `una_since`, and none is owed before (`TcpEffect.probeAt`). The
retransmission timer of what was put off below may double the RTO while the probe is owed, but no sooner than a
whole RTO after `una_since` (`backoff`), so when the probe goes at least half of the RTO is over (`over`). While none is
owed a timer that runs has no more than one RTO to go (`timer`). When the probe was put off after others had gone
(`went`), one is owed (`restarted`), and its RTO counts from the last of them. The last minute of the clock says
nothing of that. -/
structure FirstProbeWaits (row : conn.Conn Bf Rn) (went : List Nat) : Prop where
  restarted : ∀ last ∈ went.head?, row.retrans.probe_owed ≠ .No ∧ last ≤ row.now.val ∧
    row.retrans.una_since.val < row.now.val
  due : ClosedDue row (row.retrans.una_since.val + (TcpEffect.rtoMs row).val)
  over : (TcpEffect.rtoMs row).val ≤ 2 * (row.now.val - went.headD row.retrans.una_since.val) ∨
    row.retrans.probe_owed = .No ∨ (went ≠ [] ∧ seq.FAR.val ≤ row.now.val + 60000)
  backoff : (TcpEffect.rtoMs row).val ≤ row.now.val - went.headD row.retrans.una_since.val ∨ row.retrans.probe_owed = .No ∨
    WholeRtoAt row (went.headD row.retrans.una_since.val) row.timers.retransmit
  timer : row.retrans.probe_owed = .No → PersistHeld row ∨ row.timers.persist = seq.FAR ∨
    row.timers.persist.val ≤ row.now.val + (TcpEffect.rtoMs row).val

/-- The next probe goes when `probe_ms` is over after the last one, at `last`, and not before. That wait is the RTO
after the first probe, and from then on at most twice the time between the last two (RFC 9293 3.8.6.1, SHLD-30); it is at
least half of the RTO (`least`). A wait that ends past the last time of the clock says nothing: the persist timer stands still, and starts again at a poll. In
any other wait a timer that stands still means that the wait is over. While no probe is owed the timer runs out with the
wait, or it has run out (`timer`). No probe goes as the window closes (`later`). -/
structure ProbeWaits (row : conn.Conn Bf Rn) (last : Nat) (earlier : List Nat) : Prop where
  due : ClosedDue row (last + row.retrans.probe_ms.val)
  over : last + row.retrans.probe_ms.val < seq.FAR.val → last + row.retrans.probe_ms.val ≤ row.now.val ∨
    (row.retrans.probe_owed = .No ∧ last + row.retrans.probe_ms.val ≤ row.timers.persist.val ∧
      row.timers.persist.val < seq.FAR.val)
  capped : row.retrans.probe_ms.val ≤ 60000
  least : (TcpEffect.rtoMs row).val ≤ 2 * row.retrans.probe_ms.val
  spaced : last + 60000 < seq.FAR.val → match earlier with
    | [] => row.retrans.probe_ms.val ≤ (TcpEffect.rtoMs row).val ∧
        row.retrans.probe_ms.val ≤ 2 * (last - row.retrans.una_since.val)
    | before :: _ => row.retrans.probe_ms.val ≤ 2 * (last - before)
  timer : row.retrans.probe_owed = .No → PersistHeld row ∨
    row.timers.persist.val ≤ max row.now.val (last + row.retrans.probe_ms.val)
  later : row.retrans.una_since.val < row.now.val

/-- The retransmission timer has run out for a probe that the layer below put off. -/
def CountsPutOff (row : conn.Conn Bf Rn) : Prop :=
  row.retrans.first_handoff = .Deferred ∧ row.retrans.probe_since ≠ seq.FAR ∧ 0 < row.retrans.retransmissions.val

/-- The step counts no such timeout, starts no hold after one, and moves the timer to no later time. -/
def PutOffKept (before after : conn.Conn Bf Rn) : Prop :=
  CountsPutOff after → CountsPutOff before ∧ (before.ecn.timer_hold = false →
    after.ecn.timer_hold = false ∧ after.timers.retransmit.val ≤ before.timers.retransmit.val)

theorem PutOffKept.of_same {before after : conn.Conn Bf Rn} (retrans : after.retrans = before.retrans)
    (hold : after.ecn.timer_hold = before.ecn.timer_hold)
    (sooner : after.timers.retransmit.val ≤ before.timers.retransmit.val) : PutOffKept before after := fun counts =>
  ⟨by unfold CountsPutOff at counts ⊢; rwa [retrans] at counts, fun off => ⟨hold.trans off, sooner⟩⟩

/-- What waits behind a closed window waits for the first probe or for the next one. While a later one is owed the timer
runs out again within the timeout after it last did (`again`), and so does the retransmission timer once it has run out
for a probe that was put off (`put_off`): a probe that R2 stops waits for that. -/
structure ProbesTimed (row : conn.Conn Bf Rn) (a : Agreed) (log : List (Entry M)) : Prop where
  first : row.retrans.probe_ms = 0#u64 → FirstProbeWaits row (probesSince a log)
  next : row.retrans.probe_ms ≠ 0#u64 →
    ∃ last earlier, probesSince a log = last :: earlier ∧ ProbeWaits row last earlier
  again : row.retrans.probe_ms ≠ 0#u64 → row.retrans.probe_owed ≠ .No → AgainBy a log row.timers.persist
  put_off : CountsPutOff row → row.ecn.timer_hold = false ∧ AgainBy a log row.timers.retransmit

/-- The row runs no timer for a probe, and owes none. -/
structure Calm (row : conn.Conn Bf Rn) : Prop where
  persist : row.timers.persist = seq.FAR
  owed : row.retrans.probe_owed = .No
  ms : row.retrans.probe_ms = 0#u64
  uncounted : ¬ CountsPutOff row

/-- One RTO after `since`, a time not before `start`, a whole RTO is over. -/
theorem WholeRtoAt.of_since {row : conn.Conn Bf Rn} {start : Nat} {since at_ : U64} (from_ : start ≤ since.val)
    (later : (core.num.U64.saturating_add since (TcpEffect.rtoMs row)).val ≤ at_.val) : WholeRtoAt row start at_ := by
  rw [core.num.U64.saturating_add_val_eq] at later
  have far := seq.FAR_val
  have := at_.hBounds
  by_cases off : at_ = seq.FAR
  · exact .inl off
  · have : at_.val ≠ seq.FAR.val := fun same => off (UScalar.eq_of_val_eq same)
    exact .inr (by scalar_tac)

/-- What begins to wait now waits for the first probe. -/
theorem ProbesTimed.of_start {row : conn.Conn Bf Rn} {a : Agreed} {log : List (Entry M)} (none_ : probesSince a log = [])
    (ms : row.retrans.probe_ms = 0#u64) (owed : row.retrans.probe_owed = .No)
    (timer : row.timers.persist = seq.FAR ∨ row.timers.persist.val ≤ row.now.val + (TcpEffect.rtoMs row).val)
    (due : ClosedDue row (row.retrans.una_since.val + (TcpEffect.rtoMs row).val)) (uncounted : ¬ CountsPutOff row) :
    ProbesTimed row a log where
  first _ := ⟨by rw [none_]; nofun, due, .inr (.inl owed), .inr (.inl owed), fun _ => .inr timer⟩
  next some_ := absurd ms some_
  again some_ := absurd ms some_
  put_off counts := absurd counts uncounted

/-- What begins to wait on a calm row that owes a segment waits for the first probe. -/
theorem ProbesTimed.of_calm {row : conn.Conn Bf Rn} {a : Agreed} {log : List (Entry M)} (calm : Calm row)
    (ready : RowReadyOrDeferred row) (none_ : probesSince a log = []) : ProbesTimed row a log :=
  .of_start none_ calm.ms calm.owed (.inl calm.persist) (.inl ready) calm.uncounted

/-- With the window closed and nothing in flight, the probes of earlier waits went by `una_since`. -/
def EarlierProbes (row : conn.Conn Bf Rn) (a : Agreed) (log : List (Entry M)) : Prop :=
  RestedWith true a log → ∃ older, probesOf a log = probesSince a log ++ older ∧
    ∀ t ∈ older, t ≤ row.retrans.una_since.val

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
  closed : row.state ≠ .TimeWait → WaitsClosed a log → ProbesTimed row a log
  asked : row.state ≠ .TimeWait → EarlierProbes row a log
  calm : row.state ≠ .TimeWait → RestedWith true a log → ¬ DataWaits a log → Calm row
  text : ∀ k x m, StoodFrom (TextWaits a) log (k + 1) → log[k]? = some (.received x m) → TextWaitsFrom row x.t
  retried : row.state ≠ .TimeWait → Rested a log → row.retrans.first_handoff = .Deferred → row.retrans.retry_since.val ≤ row.now.val
  put_off : row.state ≠ .TimeWait → TextWaits a log → row.retrans.first_handoff = .Deferred → TextWaitsFrom row row.now.val
  timed : row.state ≠ .TimeWait → RestedWith false a log → row.retrans.first_handoff = .None → WaitTimed row a log
  opening : row.state = .SynSent → row.timers.persist = seq.FAR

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
    (idle : ¬ Rested a log) (opening : row.state = .SynSent → row.timers.persist = seq.FAR) : WindowWaits row a log where
  since _ _ _ _ stood _ := absurd stood.now.1 idle
  counted _ rested := absurd rested idle
  closed _ waits := absurd ⟨waits.1.1, waits.1.2.1⟩ idle
  asked _ rested := absurd rested.1 idle
  calm _ rested := absurd rested.1 idle
  text _ _ _ stood _ := absurd ⟨stood.now.1.1, stood.now.1.2.1⟩ idle
  retried _ rested := absurd rested idle
  put_off _ waits := absurd ⟨waits.1.1, waits.1.2.1⟩ idle
  timed _ rested := absurd rested.1 idle
  opening := opening

/-- Frame: the entries `es` are added. The step answers for a wait that starts at an entry it adds, and for one
that stands before it and after it. -/
theorem WindowWaits.append {before after : conn.Conn Bf Rn} {a : Agreed}
    {log es : List (Entry M)}
    (kept : WindowWaits before a log)
    (since : after.state ≠ .TimeWait → ∀ shut, RestedWith shut a log → RestedWith shut a (log ++ es) →
      before.state ≠ .TimeWait ∧ after.retrans.una_since.val ≤ before.retrans.una_since.val)
    (counted : after.state ≠ .TimeWait → Rested a (log ++ es) → after.send_cold.ts_bytes_at.val ≤ after.retrans.una_since.val)
    (closed : after.state ≠ .TimeWait → WaitsClosed a (log ++ es) → ProbesTimed after a (log ++ es))
    (asked : after.state ≠ .TimeWait → EarlierProbes after a (log ++ es))
    (calm : after.state ≠ .TimeWait → RestedWith true a (log ++ es) → ¬ DataWaits a (log ++ es) → Calm after)
    (text : TextWaits a log → TextWaits a (log ++ es) → ∀ since, TextWaitsFrom before since → TextWaitsFrom after since)
    (new_since : ∀ shut i e, es[i]? = some e → StoodFrom (RestedWith shut a) (log ++ es) (log.length + i + 1) →
      after.retrans.una_since.val ≤ e.time)
    (new_text : ∀ i x m, es[i]? = some (.received x m) →
      StoodFrom (TextWaits a) (log ++ es) (log.length + i + 1) → TextWaitsFrom after x.t)
    (retried : after.state ≠ .TimeWait → Rested a (log ++ es) → after.retrans.first_handoff = .Deferred →
      after.retrans.retry_since.val ≤ after.now.val)
    (put_off : after.state ≠ .TimeWait → TextWaits a (log ++ es) → after.retrans.first_handoff = .Deferred → TextWaitsFrom after after.now.val)
    (timed : after.state ≠ .TimeWait → RestedWith false a (log ++ es) → after.retrans.first_handoff = .None →
      WaitTimed after a (log ++ es))
    (opening : after.state = .SynSent → after.timers.persist = seq.FAR) :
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
  asked := asked
  calm := calm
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
  opening := opening

/-- The hold of an ECN-Echo stays, and ends no earlier. -/
def HoldKept (before after : conn.Conn Bf Rn) : Prop :=
  before.ecn.timer_hold = true → after.ecn.timer_hold = true ∧ before.timers.retransmit.val ≤ after.timers.retransmit.val

/-- The hold is kept by a step that moves the persist timer to no later time. -/
theorem PersistHeld.of_frame {before after : conn.Conn Bf Rn} (held : PersistHeld before)
    (hold : HoldKept before after)
    (persist : after.timers.persist.val ≤ before.timers.persist.val) : PersistHeld after :=
  ⟨(hold held.1).1, persist.trans (held.2.trans (hold held.1).2)⟩

/-- Frame: the row reads the same clock of the probes. A hold stays, and the retransmission timer runs out no earlier or
starts again at `before`'s time or later; or that timer has run out on a row that is ready now. Before the first probe the persist timer may start or stop.
A probe that R2 stops stays stopped, or the row is ready. -/
structure ProbeClockKept (before after : conn.Conn Bf Rn) : Prop where
  ready : RowReadyOrDeferred before → RowReadyOrDeferred after
  now : before.now.val ≤ after.now.val := by exact le_rfl
  una_since : after.retrans.una_since = before.retrans.una_since := by rfl
  rto : TcpEffect.rtoMs after = TcpEffect.rtoMs before := by rfl
  hold : (HoldKept before after ∧
      (before.timers.retransmit.val ≤ after.timers.retransmit.val ∨
        (before.retrans.una_since.val ≤ before.now.val ∧ WholeRtoAt after before.now.val after.timers.retransmit))) ∨
    (RowReadyOrDeferred after ∧ before.timers.retransmit.val ≤ after.now.val ∧
      before.timers.retransmit.val < seq.FAR.val) := by exact .inl ⟨fun on => ⟨on, le_rfl⟩, .inl le_rfl⟩
  persist : after.timers.persist = before.timers.persist ∨ (before.retrans.probe_ms = 0#u64 ∧
    (after.timers.persist = seq.FAR ∨ after.timers.persist.val ≤ after.now.val + (TcpEffect.rtoMs after).val) ∧
    (after.timers.persist.val ≤ before.timers.persist.val ∨
      ClosedDue after (after.retrans.una_since.val + (TcpEffect.rtoMs after).val))) := by exact .inl rfl
  ms : after.retrans.probe_ms = before.retrans.probe_ms := by rfl
  owed : after.retrans.probe_owed = .No ↔ before.retrans.probe_owed = .No := by exact Iff.rfl
  stopped : ProbeStopped before before.now → ProbeStopped after before.now ∨ RowReadyOrDeferred after := by exact .inl
  put_off : PutOffKept before after := by exact fun counts => ⟨counts, fun off => ⟨off, le_rfl⟩⟩

theorem ClosedDue.frame {before after : conn.Conn Bf Rn} {due : Nat} (kept : ClosedDue before due)
    (same : ProbeClockKept before after) (persist : after.timers.persist.val ≤ before.timers.persist.val) :
    ClosedDue after due := by
  rcases kept with ready | on | soon | stopped
  · exact .inl (same.ready ready)
  · exact same.hold.elim (fun hold => .inr (.inl (hold.1 on).1)) (.inl ·.1)
  · exact .inr (.inr (.inl (persist.trans soon)))
  · exact (same.stopped stopped).elim (fun stops => .inr (.inr (.inr (stops.imp_right (·.mono same.now))))) .inl

theorem FirstProbeWaits.frame {before after : conn.Conn Bf Rn} {went : List Nat} (waits : FirstProbeWaits before went)
    (same : ProbeClockKept before after) : FirstProbeWaits after went where
  restarted last at_ := (waits.restarted last at_).imp same.owed.not.mpr fun ⟨went, later⟩ =>
    ⟨went.trans same.now, same.una_since ▸ later.trans_le same.now⟩
  due := by
    have kept := waits.due.frame same
    rw [← same.una_since, ← same.rto] at kept
    exact same.persist.elim (fun still => kept (congrArg UScalar.val still).le) (·.2.2.elim kept id)
  over := by
    rw [same.una_since, same.rto, same.owed]
    exact waits.over.imp (·.trans (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right same.now _)))
      (.imp_right (.imp_right (·.trans (Nat.add_le_add_right same.now _))))
  backoff := by
    rcases waits.backoff with whole | unowed | whole
    · rw [same.una_since, same.rto]
      exact .inl (whole.trans (Nat.sub_le_sub_right same.now _))
    · exact .inr (.inl (same.owed.mpr unowed))
    rcases same.hold with ⟨-, later | ⟨begun, again⟩⟩ | ⟨-, past, set_⟩
    rotate_left
    · refine .inr (.inr (again.sooner ?_))
      cases went with
      | nil => exact same.una_since ▸ begun
      | cons last => exact (waits.restarted last rfl).2.1
    all_goals unfold WholeRtoAt; rw [same.una_since, same.rto]
    rotate_left
    · refine .inr (.inr (whole.imp (fun off => UScalar.eq_of_val_eq ?_) (·.trans (Nat.sub_le_sub_right later _))))
      have far := seq.FAR_val
      have := after.timers.retransmit.hBounds
      rw [off] at later
      scalar_tac
    · exact .inl ((whole.past set_).trans (Nat.sub_le_sub_right past _))
  timer unowed := by
    rcases same.persist with still | ⟨-, timer, -⟩
    · have le := (congrArg UScalar.val still).le
      rw [same.rto]
      rcases waits.timer (same.owed.mp unowed) with held | off | soon
      · exact same.hold.imp (held.of_frame ·.1 le) fun ended =>
          .inr (le.trans (held.2.trans (ended.2.1.trans (Nat.le_add_right _ _))))
      · exact .inr (.inl (still.trans off))
      · exact .inr (.inr (le.trans (soon.trans (Nat.add_le_add_right same.now _))))
    · exact .inr timer

theorem ProbeWaits.frame {before after : conn.Conn Bf Rn} {last : Nat} {earlier : List Nat}
    (waits : ProbeWaits before last earlier) (same : ProbeClockKept before after) (probed : before.retrans.probe_ms ≠ 0#u64) :
    ProbeWaits after last earlier where
  due := by
    rw [same.ms]
    exact waits.due.frame same (congrArg UScalar.val (same.persist.resolve_right fun started => probed started.1)).le
  over := by
    rw [same.ms, same.owed, same.persist.resolve_right fun started => probed started.1]
    exact fun ends => (waits.over ends).imp_left (·.trans same.now)
  capped := same.ms ▸ waits.capped
  least := by rw [same.ms, same.rto]; exact waits.least
  spaced := by rw [same.ms, same.rto, same.una_since]; exact waits.spaced
  timer unowed := by
    have still := (congrArg UScalar.val (same.persist.resolve_right fun started => probed started.1)).le
    rw [same.ms]
    rcases waits.timer (same.owed.mp unowed) with held | runs
    · exact same.hold.imp (held.of_frame ·.1 still) fun ended =>
        still.trans (held.2.trans (ended.2.1.trans (le_max_left _ _)))
    · exact .inr (still.trans (runs.trans (max_le_max_right _ same.now)))
  later := same.una_since ▸ waits.later.trans_le same.now

/-- Frame: the log shows the same probes. -/
theorem ProbesTimed.frame {before after : conn.Conn Bf Rn} {a a' : Agreed} {log grown : List (Entry M)}
    (timed : ProbesTimed before a log) (probes : probesSince a' grown = probesSince a log)
    (same : ProbeClockKept before after) (again : ∀ {at_}, AgainBy a log at_ → AgainBy a' grown at_ := by exact id) :
    ProbesTimed after a' grown where
  first none_ := probes ▸ (timed.first (same.ms.symm.trans none_)).frame same
  next some_ :=
    have ⟨last, earlier, went, waits⟩ := timed.next (same.ms ▸ some_)
    ⟨last, earlier, probes.trans went, waits.frame same (same.ms ▸ some_)⟩
  again some_ owed := by
    rw [same.ms] at some_
    rw [same.persist.resolve_right fun started => some_ started.1]
    exact again (timed.again some_ (same.owed.not.mp owed))
  put_off counts :=
    have ⟨was, kept⟩ := same.put_off counts
    have ⟨off, soon⟩ := timed.put_off was
    ⟨(kept off).1, again (soon.sooner (kept off).2)⟩

/-- The retransmission timer of what was put off below ran out and doubled the RTO. -/
theorem ProbesTimed.backed_off {before after : conn.Conn Bf Rn} {a : Agreed} {log grown : List (Entry M)}
    (timed : ProbesTimed before a log) (went : probesSince a grown = probesSince a log) (ready : RowReadyOrDeferred after)
    (past : before.timers.retransmit.val ≤ after.now.val ∧ before.timers.retransmit.val < seq.FAR.val)
    (now : before.now.val ≤ after.now.val)
    (grows : (TcpEffect.rtoMs before).val ≤ (TcpEffect.rtoMs after).val)
    (twice : (TcpEffect.rtoMs after).val ≤ 2 * (TcpEffect.rtoMs before).val)
    (begun : before.retrans.una_since.val ≤ before.now.val)
    (next : WholeRtoAt after before.now.val after.timers.retransmit) (unprobed : before.retrans.probe_ms = 0#u64)
    (put_off : CountsPutOff after → after.ecn.timer_hold = false ∧ AgainBy a grown after.timers.retransmit)
    (una_since : after.retrans.una_since = before.retrans.una_since := by rfl)
    (persist : after.timers.persist = before.timers.persist := by rfl)
    (ms : after.retrans.probe_ms = before.retrans.probe_ms := by rfl)
    (owed : after.retrans.probe_owed = before.retrans.probe_owed := by rfl) : ProbesTimed after a grown where
  first _ := by
    rw [went]
    obtain ⟨restarted, -, -, backoff, timer⟩ := timed.first unprobed
    have start : (probesSince a log).headD before.retrans.una_since.val ≤ before.now.val := by
      cases went : probesSince a log with
      | nil => exact begun
      | cons last => exact (restarted last (by rw [went]; rfl)).2.1
    refine ⟨fun last at_ => (restarted last at_).imp (owed ▸ ·) fun ⟨went, later⟩ =>
      ⟨went.trans now, una_since ▸ later.trans_le now⟩,
      .inl ready, ?_, .inr (.inr (next.sooner (una_since ▸ start))), fun unowed => .inr ?_⟩
    rotate_left
    · rw [persist]
      exact (timer (owed.symm.trans unowed)).elim (fun held => .inr (held.2.trans (by omega))) (.imp_right (by omega))
    rw [una_since, owed]
    rcases backoff with whole | unowed | whole
    · exact .inl (by omega)
    · exact .inr (.inl unowed)
    · have := whole.past past.2
      exact .inl (by omega)
  next probed := absurd (ms.trans unprobed) probed
  again probed := absurd (ms.trans unprobed) probed
  put_off := put_off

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
    (.imp (·.of_frame (fun on => ⟨hold.trans on, retransmit⟩) persist) fun put_off => by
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
    (rto : TcpEffect.rtoMs after = TcpEffect.rtoMs before := by rfl)
    (hold : after.ecn.timer_hold = before.ecn.timer_hold := by rfl)
    (retransmit : before.timers.retransmit.val ≤ after.timers.retransmit.val := by exact le_rfl)
    (persist : after.timers.persist = before.timers.persist ∨
      (after.timers.persist.val ≤ before.timers.persist.val ∧
        (after.state ≠ .TimeWait → WaitsClosed a log → ProbesTimed after a log) ∧
        (after.state ≠ .TimeWait → RestedWith true a log → ¬ DataWaits a log → Calm after) ∧
        (after.state ≠ .TimeWait → RestedWith false a log → TextWaitsFrom after after.now.val)) := by exact .inl rfl)
    (first : after.retrans.first_handoff = before.retrans.first_handoff := by rfl)
    (retry : after.retrans.retry_since = before.retrans.retry_since := by rfl)
    (ms : after.retrans.probe_ms = before.retrans.probe_ms := by rfl)
    (owed : after.retrans.probe_owed = before.retrans.probe_owed := by rfl)
    (counted : after.send_cold.ts_bytes_at = before.send_cold.ts_bytes_at := by rfl)
    (over : before.state = .TimeWait → after.state = .TimeWait := by exact id)
    (owes : before.owes = true → after.owes = true := by exact id)
    (opening : after.state = .SynSent → before.state = .SynSent ∧
      (after.timers.persist = before.timers.persist ∨ after.timers.persist = seq.FAR) := by exact fun opens => ⟨opens, .inl rfl⟩)
    (stopped : ProbeStopped before before.now → ProbeStopped after before.now ∨ RowReadyOrDeferred after := by exact .inl)
    (counts : PutOffKept before after := by exact fun counts => ⟨counts, fun off => ⟨off, le_rfl⟩⟩) :
    WindowWaits after a log :=
  have sooner : after.timers.persist.val ≤ before.timers.persist.val :=
    persist.elim (fun same => (congrArg UScalar.val same).le) (·.1)
  have from_ {since : Nat} (waits : TextWaitsFrom before since) : TextWaitsFrom after since :=
    waits.of_frame ready now hold retransmit sooner first retry
  { since := fun live shut k e stood at_ => una_since ▸ kept.since (live ∘ over) shut k e stood at_
    counted := fun live rested => by rw [counted, una_since]; exact kept.counted (live ∘ over) rested
    closed := fun live waits => persist.elim
      (fun same => (kept.closed (live ∘ over) waits).frame rfl ⟨ready, now, una_since, rto,
        .inl ⟨fun on => ⟨hold.trans on, retransmit⟩, .inl retransmit⟩, .inl same, ms, iff_of_eq (congrArg (· = .No) owed),
        stopped, counts⟩)
      (·.2.1 live waits)
    asked := fun live => by unfold EarlierProbes; rw [una_since]; exact kept.asked (live ∘ over)
    calm := fun live rested none_ => persist.elim
      (fun same => have was := kept.calm (live ∘ over) rested none_
        ⟨same.trans was.persist, owed.trans was.owed, ms.trans was.ms, was.uncounted ∘ (counts · |>.1)⟩)
      (·.2.2.1 live rested none_)
    text := fun k x m stood at_ => from_ (kept.text k x m stood at_)
    retried := fun live rested put => by
      rw [retry]; exact (kept.retried (live ∘ over) rested (first.symm.trans put)).trans now
    put_off := fun live waits put => (from_ (kept.put_off (live ∘ over) waits (first.symm.trans put))).later now
    timed := fun live rested none_ => persist.elim
      (fun same => (kept.timed (live ∘ over) rested (first.symm.trans none_)).of_frame (owes ∘ ·)
        (fun waits => (from_ waits).later now) same)
      fun moved => .inr (moved.2.2.2 live rested)
    opening := fun opens => have ⟨before, still⟩ := opening opens
      still.elim (·.trans (kept.opening before)) id }

end TcpLayerTopInv
