import RfcFormTcpTimerFront
import TcpLayer.Lemmas.Data.Reclaim.Core.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Late.OtherReading
import TcpLayer.Lemmas.Late.SameEvents
import TcpLayer.Lemmas.Late.Scale
import TcpLayer.Lemmas.NothingLeft.OpenRow

/-! # A row's own log and the log of any reading show the sender the same

Of a connection that holds a TCB, under every reading of the log: the same events, and one tail after a front that
starts no timer (`fronts_alike`). Where the reading takes the host's Window Scale, both logs show the sender the same
all along the tail (`row_log_alike`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo

set_option autoImplicit false

namespace TcpLayerLate

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {own cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv}

/-- What two readings count to a connection before the same tail shows the sender the same. -/
theorem fronts_view {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net₁ net₂ : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a₁ a₂ : Agreed} {front₁ front₂ rest₁ rest₂ : List (Entry Msg)}
    {again₁ again₂ : Bool} {offer₁ offer₂ : Nat → List (Option Bool)} {handed₁ handed₂ cookie₁ cookie₂ : Bool}
    (trace₁ : EndpointTraceUntimed cfgOf secret net₁ tolPpm cfg a₁ (front₁ ++ rest₁) again₁ offer₁ handed₁ cookie₁)
    (trace₂ : EndpointTraceUntimed cfgOf secret net₂ tolPpm cfg a₂ (front₂ ++ rest₂) again₂ offer₂ handed₂ cookie₂)
    (one : Uniq.Front front₁) (two : Uniq.Front front₂) : SameView a₁ a₂ front₁ front₂ := by
  obtain ⟨-, -, -, -, -, -, -, -, samples₁, -⟩ := id trace₁
  obtain ⟨-, -, -, -, -, -, -, -, samples₂, -⟩ := id trace₂
  exact (front_view (a₂ := a₁) samples₁ trace₁.loss_detected trace₁.congestion_records one).trans
    (front_view (a₂ := a₁) samples₂ trace₂.loss_detected trace₂.congestion_records two).symm

/-- The last logs of two readings have the same events. They end with one tail, after fronts that start no timer and
show the sender the same. -/
theorem fronts_alike (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads₀ : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc₀ inc : Inc Msg} (last₀ : (own nm).getLast? = some inc₀)
    (last : (cs nm).getLast? = some inc) (tcb₀ : Uniq.tcbsOf inc₀ ≠ []) (tcb : Uniq.tcbsOf inc ≠ []) :
    inc₀.proto = inc.proto ∧ ∃ front₁ front₂ tail, entries inc₀.log = front₁ ++ tail ∧
      entries inc.log = front₂ ++ tail ∧ Uniq.Front front₁ ∧ Uniq.Front front₂ ∧
      SameView inc₀.agreed inc.agreed front₁ front₂ := by
  obtain ⟨_, _, _, trace₀⟩ := (reads₀.1 _ named).2.2.2.2.2.2.2.2 inc₀ (List.mem_of_getLast? last₀)
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ named).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? last)
  have clean := Uniq.listenClean_every_reading (reads₀.1 _ named) (reads.1 _ named)
    (rows.reopen_no_syn_data _ named) (rows.listen_start_clean _ named)
  obtain ⟨-, front₁, front₂, tail, log₁, log₂, one, two⟩ := Uniq.cut_alike (reads₀.1 _ named) (reads.1 _ named)
    (rows.reopen_no_syn_data _ named) (rows.listen_start_clean _ named)
    clean (rel.opened.first _) (Uniq.passiveFirst_of_hostRules reads.2 _)
    (Uniq.activeNoPassiveIcmp_of_hostReads reads named (rel.opened.first _)) (rel.opened.timer _)
    last₀ last (.inl tcb₀) (.inl tcb)
  exact ⟨same_events (reads₀.1 _ named) (reads.1 _ named) (TcpLayerReceiveGives.stays_of_logged reads rel.only_logged _)
      (rows.reopen_no_syn_data _ named) (rows.listen_start_clean _ named) clean (rel.opened.first _)
      (Uniq.passiveFirst_of_hostRules reads.2 _) last₀ last (.inl tcb₀) (.inl tcb),
    front₁, front₂, tail, log₁, log₂, one, two,
    fronts_view (log₁ ▸ trace₀) (log₂ ▸ trace) one two⟩

/-- The connection has a row. The row's log has the events of `inc`'s, the same text sent and the same CLOSE called, and
both shift the window alike. -/
theorem row_same_events (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads₀ : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (tcb : Uniq.tcbsOf inc ≠ [])
    {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option inc.agreed inc.proto) :
    ∃ at_ row inc₀, ActiveRowInc deviceMtu mem laws s own l at_ row inc₀ ∧ slotRecordId at_ row = nm ∧
      HasFourTuple row.state ∧ Uniq.tcbsOf inc₀ ≠ [] ∧ inc₀.proto = inc.proto ∧
      (windowScaleSeen inc₀.proto = true → inc₀.agreed.sndShift = inc.agreed.sndShift) ∧
      sendStream (entries inc₀.log) = sendStream (entries inc.log) ∧
      (entries inc₀.log).any Entry.closeCall = (entries inc.log).any Entry.closeCall := by
  obtain ⟨at_, row, inc₀, active, rfl, four, -, sends, closes⟩ :=
    TcpLayerNothingLeft.row_of_open rel reads₀ rows reads named member live tcb
  have last := TcpLayerTopTimersFinished.getLast?_of_not_ended (reads.1 _ named).2.1 member live
  have member₀ := List.mem_of_getLast? active.2.2.1
  have tcb₀ : Uniq.tcbsOf inc₀ ≠ [] := by
    rwa [← Uniq.recordAt_tcbs (reads₀.1 _ named) active.2.2.1, ← recordAt_same_reading rel reads₀ rows reads named,
      Uniq.recordAt_tcbs (reads.1 _ named) last]
  obtain ⟨_, _, _, trace₀⟩ := (reads₀.1 _ named).2.2.2.2.2.2.2.2 inc₀ member₀
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ named).2.2.2.2.2.2.2.2 inc member
  have same := (fronts_alike rel reads₀ rows reads named active.2.2.1 last tcb₀ tcb).1
  have allowed : AgreedOk _ _ inc.proto inc.agreed :=
    TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed trace.valid_trace
  rw [← same] at allowed took
  exact ⟨at_, row, inc₀, active, rfl, four, tcb₀, same, TookScale.same trace₀.events_ok active.2.2.2.our_syns_ws
    (TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed trace₀.valid_trace) allowed
    (.of_first trace₀.events_ok (rows.first_values _ named inc₀ member₀) first) took, sends, closes⟩

/-- The log of the connection's row and `inc`'s end with one tail, and both show the sender the same after as much of
it. -/
theorem log_alike_of_row (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads₀ : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (tcb : Uniq.tcbsOf inc ≠ [])
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc₀ : Inc Msg} (active : ActiveRowInc deviceMtu mem laws s own l at_ row inc₀)
    (is_ : slotRecordId at_ row = nm) (tcb₀ : Uniq.tcbsOf inc₀ ≠ []) (same : inc₀.proto = inc.proto)
    (scale : windowScaleSeen inc₀.proto = true → inc₀.agreed.sndShift = inc.agreed.sndShift)
    (sends : sendStream (entries inc₀.log) = sendStream (entries inc.log)) :
    ∃ front₁ front₂ tail, entries inc₀.log = front₁ ++ tail ∧
      entries inc.log = front₂ ++ tail ∧ Uniq.Front front₁ ∧ Uniq.Front front₂ ∧
      ∀ n, SameProto inc₀.agreed inc.agreed (proj (front₁ ++ tail.take n)) (proj (front₂ ++ tail.take n)) ∧
        SameView inc₀.agreed inc.agreed (front₁ ++ tail.take n) (front₂ ++ tail.take n) := by
  subst is_
  have last := TcpLayerTopTimersFinished.getLast?_of_not_ended (reads.1 _ named).2.1 member live
  obtain ⟨-, front₁, front₂, tail, log₁, log₂, one, two, start⟩ :=
    fronts_alike rel reads₀ rows reads named active.2.2.1 last tcb₀ tcb
  rw [log₁, log₂, SendStream.sendStream_append, SendStream.sendStream_append] at sends
  exact ⟨front₁, front₂, tail, log₁, log₂, one, two,
    views_along (log₁ ▸ scale) (log₁ ▸ log₂ ▸ same) (List.append_cancel_right sends) start⟩

/-- The connection has a row, and `log_alike_of_row` holds of it. -/
theorem row_log_alike (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads₀ : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (tcb : Uniq.tcbsOf inc ≠ [])
    {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option inc.agreed inc.proto) :
    ∃ at_ row inc₀, ActiveRowInc deviceMtu mem laws s own l at_ row inc₀ ∧ slotRecordId at_ row = nm ∧
      HasFourTuple row.state ∧ Uniq.tcbsOf inc₀ ≠ [] ∧ ∃ front₁ front₂ tail, entries inc₀.log = front₁ ++ tail ∧
        entries inc.log = front₂ ++ tail ∧ Uniq.Front front₁ ∧ Uniq.Front front₂ ∧
        ∀ n, SameProto inc₀.agreed inc.agreed (proj (front₁ ++ tail.take n)) (proj (front₂ ++ tail.take n)) ∧
          SameView inc₀.agreed inc.agreed (front₁ ++ tail.take n) (front₂ ++ tail.take n) := by
  obtain ⟨at_, row, inc₀, active, rfl, four, tcb₀, same, scale, sends, -⟩ :=
    row_same_events rel reads₀ rows reads named member live tcb first took
  exact ⟨at_, row, inc₀, active, rfl, four, tcb₀,
    log_alike_of_row rel reads₀ rows reads named member live tcb active rfl tcb₀ same scale sends⟩

end TcpLayerLate
