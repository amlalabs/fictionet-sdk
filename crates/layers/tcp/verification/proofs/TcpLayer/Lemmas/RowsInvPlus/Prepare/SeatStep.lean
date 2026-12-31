import TcpLayer.Effect.Output.Probing
import TcpLayer.Effect.User.SynUnsent
import TcpLayer.Lemmas.RowsInvPlus.Prepare.SeatRow
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.OfferRow.SlotInvHeld
import TcpLayer.Lemmas.Timers.OfferRow.SlotInvSeatSynIss

/-! # Choosing the number of an owed SYN keeps every invariant

`seat_syn_iss_step`: one row owes a SYN whose number is still to be chosen. After `seat_syn_iss` the row keeps its
slot's clauses, and any host that differs from the old one in this row alone keeps the relation and the records. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopTimersTickFrame (SlotUpdate)
open TcpLayerTopTimersTickSlot (SlotInv)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

theorem seat_syn_iss_step {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {i : Usize} {row seated : conn.Conn Bf Rn} {micros : U64}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s i row) (records : LastRecords deviceMtu (runsLaw laws) row (cs (slotRecordId i row)))
    (owes : row.owes = true) (unsent : TcpEffect.synUnsent row = true) (atClock : row.now = s.clock)
    (run : seat_syn_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key micros s.clock =
        ok seated) :
    SlotInv laws (config.places (slotRecordId i row)) key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed i seated ∧
      ∀ s', SlotUpdate mem s s' i seated → s'.reports_owed = s.reports_owed → s'.advice_owed = s.advice_owed →
        TcpTopRel mem laws config key cookieKey deviceMtu s' l h ∧
          RecordsStep mem laws config key cookieKey deviceMtu s cs s' l := by
  obtain ⟨isDue, opening, maxIss⟩ := (TcpEffect.synUnsent_true _).mp unsent
  have four : HasFourTuple row.state := by
    rcases opening with e | e <;> rw [show row.state = _ from e] <;> trivial
  obtain ⟨inc, last, matched, _⟩ := ((rows.slot_wf i row slot).connected four).matched
  have lastOk := fun inc (known : (cs (slotRecordId i row)).getLast? = some inc) =>
    (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? known)
  have finUnsent : ∀ at', row.send.fin ≠ .Sent at' :=
    have ⟨_, _, _, trace⟩ := lastOk inc last
    fin_unsent_of_seat matched opening maxIss trace.events_ok
  rw [← atClock, rel.clock_inv.key_eq] at run
  have ⟨clauses, wf, kept⟩ := seated_row (rows.rows i row slot) (rows.slot_wf i row slot) records lastOk unsent
    (fun reopened => (rows.reopen_saved_sync i row inc
      ⟨slot, TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four, last, matched⟩ reopened).2.1) run
  have fresh := fun ordinary => (TcpLayerTopTimersEmitRow.freshIssSelected_of_seat _ _ _ _ ordinary run).1
  obtain ⟨_, start, _, ran, _, _, _, _, past, shape⟩ :=
    TcpLayerTopTimersEmitRow.seat_syn_iss_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key micros row.now
  obtain rfl := ok_inj (run.symm.trans ran)
  subst shape
  have seatedInv := TcpLayerTopTimersOfferRow.slotInv_seat_syn_iss (eff := s.clock) (micros := micros)
    (TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore due slot) owes opening maxIss
    le_rfl past finUnsent (by rw [← atClock]) clauses wf fresh
  refine ⟨seatedInv, fun s' update reports advice => ?_⟩
  obtain ⟨rel', rows', notBefore', due'⟩ := TcpLayerTopTimersTickFrame.rel_of_slot_update_observed_unreopened
    (hdtw := fun _ far _ _ _ => far.frame rfl rfl rfl (runs := Or.imp_left (absurd · (Nat.lt_irrefl _)))
      (probe := fun _ _ _ on => absurd (TcpEffect.probing_iff.mp on).2.2.1 (Nat.lt_irrefl _)))
    rel reads rows notBefore due slot update (by rw [reports]; exact id) (by rw [advice]; exact id)
    rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl id
    (fun inc held matched => by
      obtain ⟨_, known, seats, _⟩ := (wf.connected four).matched
      rw [TcpLayerTopTimersOfferRow.last_of_matched reads matched held] at known
      exact Option.some.inj known ▸ seats)
    (fun _ => TcpLayerTopTimersTickFrame.slotInv_host seatedInv update.clock (by rw [reports]; exact id)
      (by rw [advice]; exact id))
    (.inl rfl)
  exact ⟨rel', cs, reads, rows', notBefore', due', fun old =>
    TcpLayerTopRowsInvPlusSteps.recordsInv_of_slotUpdate old update slot (fun _ _ => rfl) fun _ => kept⟩

end TcpLayerTopRowsInvPlusPrepare
