import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Calm.Tail.SlotInvTickTail
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Effect.Output.ProbingFinNotSent
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 4 (`TcpLayerTopTimersTickCalm`): a row tick that logs nothing keeps the slot facts

`TickPlain row now` names the branches of `output.Conn.tick` (`layers/tcp/src/output.rs`
`fn tick`) whose main step logs nothing (`PlainMain`), and `TickCalm row now` those with no
window probe due either, which log nothing at all:
* the early return: the wake is not reached and TIME-WAIT is not due;
* the wake is reached, TIME-WAIT is not due, `idle_due` does not close the row (the
  user timeout is not reached and the `now = FAR` user-timeout branch does not apply),
  and the retransmission timer is not reached.

The ECN branch with `ecn.timer_hold = true` releases a hold that `RowMatchesInc.ecn_sync`
ties to the log (a reaction to ECE with no `timerExpired` after it), so it logs a
`timerExpired` entry and is not covered here; neither is `retransmit_timeout`.

`slotInv_plain_main`: `SlotInv` holds for the row the main step leaves, which keeps the
fields `rel_of_slot_update` (Frame A) asks for, and every incarnation the row matched it
still matches.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickCalmTail
open TcpLayerTopTimersTickRow (idleUtAtFar KeepAliveAbortDue)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickCalm

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The branches of `output.Conn.tick` at `now` whose main step logs nothing (see the module
docstring), as conditions on the row before the tick. -/
structure TickPlain {B E : Type} (row : conn.Conn B E) (now : U64) : Prop where
  timeWait : ¬ (row.state = conn.State.TimeWait ∧
    ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.incarnation.tw_at_far = true)))
  timers : TcpEffect.tickWakeDue row now = true →
    ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
    ¬ idleUtAtFar row now ∧
    ¬ KeepAliveAbortDue row now ∧
    ¬ (row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
  orphan : TcpEffect.isFinWait2Due row now ≠ true

/-- A plain tick that finds no window probe due. -/
structure TickCalm {B E : Type} (row : conn.Conn B E) (now : U64) : Prop
    extends TickPlain row now where
  /-- A reached persist deadline finds no closed window to probe (`probing`: window zero,
  nothing outstanding, SYN acknowledged, text or the FIN waiting). -/
  quiet : TcpEffect.tickWakeDue row now = true →
    (row.timers.persist.val ≤ now.val ∧ row.timers.persist.val < seq.FAR.val) →
    ¬ (row.send.window = 0#u64 ∧ row.send.max = row.send.una ∧
      row.send.iss.val < row.send.una.val ∧ TcpLayerTopTimersWaits.Waits row)

theorem TickPlain.withNow {B E : Type} {row : conn.Conn B E} {now : U64}
    (plain : TickPlain row now) (clock : U64) : TickPlain { row with now := clock } now :=
  ⟨plain.timeWait, plain.timers, plain.orphan⟩

theorem TickCalm.withNow {B E : Type} {row : conn.Conn B E} {now : U64}
    (calm : TickCalm row now) (clock : U64) : TickCalm { row with now := clock } now :=
  ⟨calm.toTickPlain.withNow clock, calm.quiet⟩

/-- The row the main step of a plain tick leaves: the row with its clock set, when nothing is
due, or else the row after the idle step (`idle`) with the tail's timers. -/
def PlainMain {Bf Rn : Type} (row main : conn.Conn Bf Rn) (now : U64) : Prop :=
  main = { row with now := now } ∨
  ∃ (idle : conn.Conn Bf Rn) (ack : Bool) (ackAt persist wake : U64),
    IdleKept { row with now := now, owes := true } idle now ∧
    (if idle.timers.ack.val ≤ now.val ∧ idle.timers.ack.val < seq.FAR.val
      then ack = true ∧ ackAt = seq.FAR
      else ack = idle.ack_owed ∧ ackAt = idle.timers.ack) ∧
    (persist = seq.FAR ∧ TcpLayerNothingLeft.Stopped idle ∨ persist = idle.timers.persist) ∧
    wake.val = min idle.timers.retransmit.val
      (min ackAt.val (min idle.timers.time_wait.val (min persist.val idle.timers.idle.val))) ∧
    main = { idle with
      incarnation.ack_owed := ack,
      incarnation.timers := { idle.timers with ack := ackAt, persist := persist, wake := wake } }

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}

/-- **The main step of a plain tick.** Slot `i` holds `row` with a four-tuple and the tick runs
at the host clock (`now = clk`). Then the main step's row `main` satisfies `SlotInv`, keeps
generation, four-tuple, binding, state, reset, reports, advice flag and deferred bit, and
matches every incarnation `row` matched. When the delayed-ACK timer fires, the newly owed ACK
is backed by `RowMatchesInc.ack_timer_unacked`. -/
theorem slotInv_plain_main
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row main : conn.Conn Bf Rn} {now : U64}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (hft : HasFourTuple row.state)
    (hnow : now = clk)
    (plain : PlainMain row main now) :
    SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i main ∧
    main.state = row.state ∧ main.generation = row.generation ∧ main.ends = row.ends ∧
    main.bound = row.bound ∧ main.reset = row.reset ∧ main.reports = row.reports ∧
    main.retrans.negative_advice_owed = row.retrans.negative_advice_owed ∧
    (main.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) main inc) := by
  subst hnow
  have hle : row.now.val ≤ now.val := h.row_now_le
  have h0 := slotInv_now_bump h hle (Nat.le_refl _)
  rcases plain with rfl | ⟨idle, ack, ackAt, persist, wake, hk, acks, persists, wakes, rfl⟩
  · exact ⟨h0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun inc hm => TcpLayerTopTimersTickRfc.rmi_now_bump hm hle⟩
  have keepFrom := (h.slot_wf.connected hft).keep_alive_from
  have hB := slotInv_idle_kept (deviceMtu := deviceMtu) (slotInv_owes_true h0 hft) hft rfl rfl hk
  have kept := idleKept_fields hk
  have hT := slotInv_tick_tail hB (by rw [kept.state]; exact hft) kept.owes (tick_ack_cases acks)
    (persists.imp_right .inl) wakes
  exact ⟨hT, kept.state, kept.generation, kept.ends, kept.bound, kept.reset, kept.reports,
    congrArg conn.RetransLimits.negative_advice_owed kept.retrans, by rw [kept.cold_mask],
    fun inc hm => rmi_tick_tail_of (rmi_idle_kept
      (TcpLayerTopTimersTickRfc.rmi_owes_true (TcpLayerTopTimersTickRfc.rmi_now_bump hm hle))
      rfl (fun _ => Nat.le_trans keepFrom hle)
      (fun hoff => (h.idle_deadlines_exact.2.2.1 hoff).1)
      (fun hon => (h.idle_deadlines_exact.2.2.2.1 hon).1) hk)
      (tick_ack_cases acks)⟩

/-- What the main step of a plain tick keeps: the timers past a row that was put off, what the retransmission timer
runs for, and the recorded handoff. -/
structure PlainMainFrame {B E : Type} (row main : conn.Conn B E) : Prop where
  retransmit : main.timers.retransmit = row.timers.retransmit
  send : main.send = row.send
  retrans : main.retrans = row.retrans
  deadline : main.timers.time_wait = row.timers.time_wait
  atFar : main.tw_at_far = row.tw_at_far
  probe : ∀ at_, ProbePast at_ row → ProbePast at_ main
  reopen : main.reopen = row.reopen

theorem PlainMain.frame {row main : conn.Conn Bf Rn} {now : U64} (plain : PlainMain row main now) :
    PlainMainFrame row main := by
  rcases plain with rfl | ⟨idle, _, _, _, _, kept, _, persists, _, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => id, rfl⟩
  · have same := idleKept_fields kept
    refine ⟨same.timers_retransmit, same.send, same.retrans, same.timers_time_wait, same.tw_at_far, fun _ past => ?_, same.reopen⟩
    rcases persists with ⟨far, -⟩ | stays
    · exact .of_far far
    · exact past.frame same.state (TcpEffect.probing_frame same.send (congrArg (·.len) same.send_buffer)).symm.trans
        (congrArg (·.probe_ms) same.retrans) (congrArg (·.una_since) same.retrans)
        (TcpEffect.rtoMs_congr same.rtt) (.inl (stays.trans same.timers_persist))

/-- The main step of a plain tick keeps the memory of the row. -/
theorem PlainMain.places {row main : conn.Conn Bf Rn} {now : U64} (plain : PlainMain row main now) :
    TcpLayerTopStart.placesOf laws main = TcpLayerTopStart.placesOf laws row := by
  rcases plain with rfl | ⟨idle, _, _, _, _, kept, _, _, _, rfl⟩
  · rfl
  · exact (idleKept_fields kept).places

end

#print axioms slotInv_plain_main

end TcpLayerTopTimersTickCalm
