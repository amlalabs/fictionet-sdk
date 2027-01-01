import TcpLayer.Effect.Conn.SetMemory
import TcpLayer.Inv.TopInv.ActiveOfOpen
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitEmpty
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.PathRetry.Keeps
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # A row in TIME-WAIT with other memory

`Rehoused laws row next`: `next` is `row`, or `row` rests and `next` is `row` with other memory and nothing in the tables.
Nothing is left to send on a row that rests, and the peer's FIN is taken, so the row with other memory matches the same
log (`Waits.matches`), is well formed (`Waits.slot`) and keeps its records (`Waits.records`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopStart
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath
open TcpLayerSackInv (boardOf)

set_option autoImplicit false

namespace TcpLayerSettle

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {i : Usize}
  {row : conn.Conn Bf Rn} {inc : Inc Msg} {replacement : memory.RowMemory Bf Rn}

/-- `row` on the memory `replacement`, its numbers kept and nothing in the tables. -/
abbrev rehouse (row : conn.Conn Bf Rn) (replacement : memory.RowMemory Bf Rn) : conn.Conn Bf Rn :=
  { row with
    recv_buffer.storage := replacement.receive
    send_buffer.storage := replacement.send
    early := { rows := replacement.early, len := 0#usize, dropped := 0#u64 }
    sacked := { rows := replacement.scoreboard, len := 0#usize, dropped := 0#u64 }
    flight := TcpEffect.flightNew (some replacement.flights) }

/-- `next` is `row`, or `row` rests and `next` is `row` on other memory. -/
inductive Rehoused (laws : TcpStorageLaws mem) (row : conn.Conn Bf Rn) : conn.Conn Bf Rn → Prop
  | same : Rehoused laws row row
  | moved {replacement : memory.RowMemory Bf Rn} (rests : TcpEffect.Rests row) (fits : BuffersFit (placesOf laws (rehouse row replacement))) :
    Rehoused laws row (rehouse row replacement)

/-- What a row in TIME-WAIT has done: all it sent is acknowledged, and it took the peer's FIN. -/
structure Waits (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  rests : TcpEffect.Rests row
  sent : row.send.una = row.send.max
  empty : row.send_buffer.len = 0#usize
  fin : row.recv.fin = true
  queue : ∀ rs, receiveState inc.agreed inc.proto = some rs → rs.queued = []

theorem Waits.of_rests
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s i row) (rests : TcpEffect.Rests row) {nm : Nat} (member : inc ∈ cs nm)
    (is : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc) : Waits row inc := by
  have state : row.state = .TimeWait := rests.2
  obtain ⟨_, active, -⟩ := active_of_open rows slot (by rw [state]; nofun)
  obtain ⟨sent, -, empty, -, -, fin, -⟩ := TcpLayerTopCloseArriveCommon.timeWait_send_clean reads rows notBefore active state
  refine ⟨rests, sent, empty, fin, fun rs received => ?_⟩
  obtain ⟨_, received', -, done, -⟩ := is.rcv_sync (by rw [state]; trivial) (by rw [state]; nofun)
  cases received.symm.trans received'
  obtain ⟨_, -, -, trace⟩ := (reads.1 _ is.in_names).2.2.2.2.2.2.2.2 inc member
  exact TcpLayerTopCloseArriveTwSpec.receiveState_queued_empty_of_finDone trace.events_ok received (done.trans fin)

theorem rehoused_clauses {places : RowPlaces} (old : RowClauses laws places key row) :
    RowClauses laws places key (rehouse row replacement) :=
  { old with
    cold_mask_sound := ⟨fun cold => old.cold_mask_sound.1 (by simp only [coldTx] at cold ⊢; grind),
      fun cold => old.cold_mask_sound.2 (by simp only [coldRx] at cold ⊢; grind)⟩
    pre_sync_clean := ⟨old.pre_sync_clean.1, old.pre_sync_clean.2.1, fun sent =>
      have ⟨fin, empty, sentOnce, shift, _⟩ := old.pre_sync_clean.2.2 sent
      ⟨fin, empty, sentOnce, shift, rfl⟩⟩ }

namespace Waits

variable (waits : Waits row inc)
include waits

theorem state : row.state = .TimeWait := waits.rests.2

theorem «matches» {nm : Nat} (old : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm (rehouse row replacement) inc :=
  { old with
    rcv_sync := fun four sent => by
      obtain ⟨rs, is, next, done, fin, taken, acks, window, -⟩ := old.rcv_sync four sent
      exact ⟨rs, is, next, done, fin, taken, acks, window, by rw [waits.queue rs is]; nofun⟩
    send_buf_bytes := fun four => ⟨(old.send_buf_bytes four).1, fun k low => by
      rw [show (rehouse row replacement).send_buffer.len = 0#usize from waits.empty] at low
      exact absurd low (Nat.not_lt_zero k)⟩
    recv_buf_bytes := fun four sent =>
      have ⟨count, next, consumed, _⟩ := old.recv_buf_bytes four sent
      ⟨count, next, consumed, fun held => (held ⟨waits.rests.1, .inl waits.state⟩).elim⟩
    recv_early_bytes := fun _ _ r member => by simp [boardOf] at member
    early_above_next := fun _ r member => by simp [boardOf] at member
    kept_fin_backed := fun _ kept => by
      rw [show keptPeerFin (rehouse row replacement) = none from ite_eq_right fun fresh => nomatch fresh.1.symm.trans waits.fin] at kept
      cases kept
    early_last_newest := fun _ held => absurd held (Nat.not_lt_zero 0)
    window_probe_sync := .of_off fun _ other => other waits.state }

theorem slot {places : RowPlaces} {matched : Prop} (fits : BuffersFit (placesOf laws (rehouse row replacement)))
    (old : RowSlotWfWith laws places matched row) : RowSlotWfWith laws places matched (rehouse row replacement) :=
  { old with
    stored := ⟨fits, fun held => (held ⟨waits.rests.1, .inl waits.state⟩).elim⟩
    sack_board := ⟨Nat.zero_le _, trivial, fun _ member => by simp [boardOf] at member⟩
    early_runs := ⟨Nat.zero_le _, trivial, fun _ member => by simp [boardOf] at member⟩
    connected := fun four => { old.connected four with }
    flight := .of_new _ _ _ _ _ _ }

theorem records {L : List (Inc Msg)} (last : L.getLast? = some inc) (old : LastRecords deviceMtu (runsLaw laws) row L) :
    LastRecords deviceMtu (runsLaw laws) (rehouse row replacement) L := by
  have four : HasFourTuple row.state := by rw [waits.state]; trivial
  refine ⟨fun inc' is => ?_, old.orphan_deadline, fun _ inc' is => ?_, old.expiry⟩ <;> cases last.symm.trans is
  · obtain ⟨recovery, rowReads, path, sack⟩ := old.last inc last
    refine ⟨rowRecovery_frame recovery [.pathRetry] (by rr_parts_by []) RFld.all (fun f _ => RFld.logKept_same rfl f) ?_,
      RowReads.frame rowReads [.recvEarly, .sendBuffer, .recvBuffer] (by parts_same) [] (by xparts_same) RObs.all (RObs.kept_of_eq rfl _) allStates
        (mem_allStates _) ?_,
      path.of_same (RowPathCong.same_state rfl) rfl rfl rfl rfl (fun _ => rfl),
      .of_waiting waits.state rfl (sack.hist_nil_of_una_eq_max four (by rw [waits.sent])) waits.sent
        (sack.sack_dups_idle four (by rw [waits.sent])) { (sack.cursor four).toSendMark with }⟩
    · rr_fields
      exact { recovery.r1 with
        advice := fun tuple may => recovery.r1.advice tuple (may.imp_right fun owes => owes.of_le rfl .rfl (.inl rfl)) }
    · reads_rest
      · exact rowReads.closing_no_text
      · exact fun _ => rfl
  · exact .of_idle ⟨fun _ low high => absurd (waits.sent ▸ low) (Nat.not_le_of_lt high),
      fun _ _ inside => absurd inside (Nat.not_lt_zero _), fun _ _ _ stored => absurd rfl stored⟩ rfl rfl (.of_empty rfl)

end Waits

end TcpLayerSettle
