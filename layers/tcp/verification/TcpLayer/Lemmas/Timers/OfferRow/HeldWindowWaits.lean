import TcpLayer.Lemmas.Late.Window.Open
import TcpLayer.Lemmas.Timers.OfferRow.HeldTextKept
import TcpLayer.Lemmas.Timers.OfferRow.HeldWaits

/-! # A row the offer holds keeps `WindowWaits`

What waits in the log waits in the row, and the window is closed in the one when it is in the other. So the times
of `HeldRun.closed` and `HeldRun.text` are those of the clause. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot (SlotInv ActiveAt)

set_option autoImplicit false

namespace TcpLayerTopTimersOfferRow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {i : Usize} {row after : conn.Conn Bf Rn} {clock : U64} {reports advice : Bool}

/-- What waits in the log of a held row waits in the row. -/
theorem idleWaits_of_held {inc : Inc Msg}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (slot : SlotInv laws config key cookieKey deviceMtu cs l clock reports advice i row)
    (active : ActiveAt deviceMtu laws cs l i row inc) (mssPos : TcpLayerTopRowReads.MssPos row)
    (held : TcpLayerTopTimersWake.planOf mem row = ok .Held)
    (waits : DataWaits inc.agreed (entries inc.log)) :
    IdleWaits row ∧ queued inc.agreed (entries inc.log) = row.send_buffer.len.val := by
  have four := (plan_held_four_tuple mem row held).2.2.2.2
  have matched := active.2.2
  have wf := slot.slot_wf.connected four
  obtain ⟨stands, idle, what⟩ := waits
  obtain ⟨acked, una, buffered⟩ :=
    TcpLayerNothingLeft.row_acked matched four wf (Bool.and_eq_true_iff.mp stands).2 idle
  refine ⟨{
    acked := acked
    una := una
    next := UScalar.eq_of_val_eq (by
      have := wf.una_le_next; have := wf.next_le_max; have := congrArg UScalar.val una
      simp only [conn.Conn.send] at *
      omega)
    waits := what.imp (buffered ▸ ·) fun fin => TcpLayerNothingLeft.row_fin_queued matched four fin.1 fin.2
    notFast := (rest_of_held reads slot active held acked una).2
    mssPos := (mssPos four).trans_le (matched.smss_le_send_mss four)
    initial := slot.slot_wf.initial_none }, buffered⟩

/-- **`hold` keeps the clause on what waits for the window.** -/
theorem windowWaits_held {persist wake : U64} {inc : Inc Msg}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (slot : SlotInv laws config key cookieKey deviceMtu cs l clock reports advice i row)
    (active : ActiveAt deviceMtu laws cs l i row inc) (mssPos : TcpLayerTopRowReads.MssPos row)
    (held : TcpLayerTopTimersWake.planOf mem row = ok .Held) (atTime : row.now = clock)
    (resumed : output.Conn.resume_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok row)
    (holding : output.Conn.hold mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.owesNothing row) clock =
        ok { row with owes := false, incarnation.wait_v6 := 0#u128, incarnation.timers := { row.timers with persist := persist, wake := wake } })
    (spent : TcpLayerTopTimersPlan.StampSpent row → persist.val ≤ clock.val + 1)
    (wakes : persist ≠ seq.FAR → (row.send.max = row.send.una ∧ TcpLayerTopTimersWaits.Waits row) ∨ persist.val ≤ clock.val + 1) :
    WindowWaits { row with owes := false, incarnation.wait_v6 := 0#u128, incarnation.timers := { row.timers with persist := persist, wake := wake } }
      inc.agreed (entries inc.log) := by
  subst atTime
  obtain ⟨_, _, _, notTimeWait, four⟩ := plan_held_four_tuple mem row held
  have wf := slot.slot_wf.connected four
  have kept := slot.window_waits inc active
  have rests := idleWaits_of_held reads slot active mssPos held
  have shut (idle : IdleWaits row) := regime active.2.2 four wf notTimeWait idle.acked
  have run (idle : IdleWaits row) : HeldRun _ _ _ _ row persist :=
    { resumed := resumed
      left_ := TcpLayerTopTimersEmitRow.persistLeft_of_hold holding idle.una.symm idle.toWaits
      spent := spent
      due := fun probe => TcpLayerTopTimersPlan.held_due probe (runsLaw laws) slot.slot_wf.sack_board
        wf.congestion_wf.1 slot.slot_wf.flight.bounds.retry_end_le held
      fits := fun goes => TcpLayerTopTimersPlan.held_fits goes (runsLaw laws) slot.slot_wf.sack_board
        wf.congestion_wf.1 slot.slot_wf.flight.bounds.retry_end_le held }
  have text {since : Nat} (waits : TextWaits inc.agreed (entries inc.log)) (unaSince : row.retrans.una_since.val ≤ since)
      (from_ : TextWaitsFrom row since) := by
    have ⟨idle, buffered⟩ := rests waits.1
    exact (run idle).text (wake := wake) idle (of_decide_eq_false ((shut idle).symm.trans waits.2.2))
      (waits.2.1.trans_eq buffered) (kept.counted notTimeWait ⟨waits.1.1, waits.1.2.1⟩) unaSince from_
  exact
    { since := kept.since
      counted := kept.counted
      closed := fun waits =>
        have idle := (rests waits.1).1
        (run idle).closed idle (of_decide_eq_true ((shut idle).symm.trans waits.2))
          (kept.counted notTimeWait ⟨waits.1.1, waits.1.2.1⟩) ((by decide : 1 ≤ 1000).trans wf.rto_min)
      text := fun k x m stood at_ =>
        text stood.now
          (kept.since notTimeWait false k _ ⟨stood.1, fun j low high =>
            have before := stood.2 j low high
            ⟨⟨before.1.1, before.1.2.1⟩, before.2.2⟩⟩ at_)
          (kept.text k x m stood at_)
      retried := kept.retried
      put_off := fun _ waits put => text waits wf.una_since (kept.put_off notTimeWait waits put)
      timed := fun _ rested none_ => by
        by_cases waits : TcpLayerTopTimersWaits.Waits row
        · have idle := (TcpLayerNothingLeft.row_acked active.2.2 four wf (Bool.and_eq_true_iff.mp rested.1.1).2 rested.1.2).2.1
          rcases TcpLayerTopTimersEmitRow.runs_of_hold holding idle.symm waits with new | held | ⟨runs, sooner⟩
          · exact .inr (.inl ((new.trans (Nat.add_le_add_left
              (TcpEffect.persistMsOf_open (rested.window active.2.2 four wf notTimeWait) _) _)).trans (le_max_right _ _)))
          · exact .inr (.inr (.inl held))
          · rcases (kept.timed notTimeWait rested none_).resolve_left fun still => runs still.1 with due | held | put_off
            · exact .inr (.inl (sooner.trans due))
            · exact .inr (.inr (.inl ⟨held.1, sooner.trans held.2⟩))
            · exact nomatch none_.symm.trans put_off.1
        · by_cases far : persist = seq.FAR
          · exact .inl ⟨far, fun text => absurd (rests text.1).1.toWaits waits⟩
          · exact .inr (.inl ((((wakes far).resolve_left fun rest => waits rest.2).trans (Nat.add_le_add_left
              (by rw [output.SWS_OVERRIDE_MS_val]; decide : 1 ≤ output.SWS_OVERRIDE_MS.val) _)).trans (le_max_right _ _))) }

end TcpLayerTopTimersOfferRow
