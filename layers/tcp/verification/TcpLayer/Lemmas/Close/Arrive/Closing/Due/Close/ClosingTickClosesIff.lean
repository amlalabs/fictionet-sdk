import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.R2.Row
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopAssembly TcpLayerTopCloseArriveUntaken
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopTimersTickRtoOk (TickDeferredDue TickHeldDeferred DeferredDeadlineDue)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingDueClose

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The waiting-deferred-first-send conditions under which `output.Conn.tick`
enters `output.Conn.retransmit_timeout` with `SND.UNA = SND.MAX`: either the
retransmission timer fires with no ECN hold (`TickDeferredDue`), or an ECN
timer hold releases a retained first handoff whose restored deadline is already
reached (`TickHeldDeferred ∧ DeferredDeadlineDue`). -/
def ClosingDeferredDue {B E : Type} (row : conn.Conn B E) (eff : U64) : Prop :=
  TickDeferredDue row eff ∨ (TickHeldDeferred row eff ∧ DeferredDeadlineDue row eff)

/-- The row-level condition under which `output.Conn.tick` (and hence
`Tcp.tick_row_for_take`) closes a `CLOSING` or `LAST-ACK` row at `eff`. -/
def ClosingTickCloses {B E : Type} (row : conn.Conn B E) (eff : U64) : Prop :=
  (row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val) ∧
  ((((row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      idleUtAtFar row eff) ∨ TcpLayerTopTimersTickRow.KeepAliveAbortDue row eff) ∨
   (TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff ∧
      (row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val) ∧
      row.send.una.val < row.send.max.val ∧ R2Hit row eff) ∨
   (ClosingDeferredDue row eff ∧ R2Hit row eff))

variable {M Bf Rn Rw Ow : Type}

/-- On any related `LAST-ACK` slot, our FIN has been emitted and is not yet
acknowledged (`lastAck_fin_position`), so `SND.UNA < SND.MAX` holds. -/
theorem lastAck_una_lt_max
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (slot : SlotSome mem s i row) (state : row.state = .LastAck) :
    row.send.una.val < row.send.max.val := by
  obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
  have four : HasFourTuple row.state := by rw [state]; trivial
  have hiss_le_una := ((rows.slot_wf i row slot).connected four).iss_le_una
  have huna_le_nxt := ((rows.slot_wf i row slot).connected four).una_le_next
  have hnxt_le_max := ((rows.slot_wf i row slot).connected four).next_le_max
  have hfin_wf := ((rows.slot_wf i row slot).connected four).fin_sent
  obtain ⟨inc, hlast, hm, _⟩ := ((rows.slot_wf i row slot).connected four).matched
  obtain ⟨_, -, -, het0⟩ :=
    (reads.1 (slotRecordId i row) hm.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? hlast)
  have hmax_buf := rows.send_max_le_buf i row slot four
  obtain ⟨at', _, huna_le_at, hmax_eq, _⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.lastAck_fin_position hm state het0
      hiss_le_una (Nat.le_trans huna_le_nxt hnxt_le_max) hfin_wf hmax_buf
  omega

/-- Every `idle_due` close (`user_timeout_at` reached or `idleUtAtFar`) on a
related slot satisfies either `SND.UNA < SND.MAX` or both user-timeout and
keep-alive configured. -/
theorem idle_close_control_guard
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (slot : SlotSome mem s i row)
    (idle : ((row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      idleUtAtFar row eff) ∨ TcpLayerTopTimersTickRow.KeepAliveAbortDue row eff) :
    row.send.una.val < row.send.max.val ∨
      ((row.user_timeout_ms ≠ seq.FAR ∨ 2 ≤ row.probes_unanswered.val) ∧ row.keep_alive_ms ≠ seq.FAR) := by
  rcases idle with (⟨_, hlt⟩ | hfar) | hka
  · obtain ⟨_, _, _, notBefore, _⟩ := rel.witness
    have hne : row.user_timeout_at ≠ seq.FAR := fun he => by
      rw [he] at hlt
      exact Nat.lt_irrefl _ hlt
    obtain ⟨hut_ms, _, hflight_or_ka⟩ := notBefore.user_timeout_valid i row slot hne
    rcases hflight_or_ka with hmax | ⟨hka_ms, _⟩
    · exact .inl hmax
    · exact .inr ⟨.inl hut_ms, hka_ms⟩
  · exact .inl hfar.2.2.2.2.2.2.1
  · obtain ⟨_, _, rows, notBefore, _⟩ := rel.witness
    obtain ⟨e1, _, e3, e4, -⟩ := notBefore.idle_deadlines_exact i row slot
    have hms := (TcpLayerTopTimersTickRow.keepAliveAbortRow_info row eff hka
      ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩).2.2.2.2.2.1
    have hprobes_min := (rows.slot_wf i row slot).keep_alive_probes_ok.1
    have hprobes := hka.2.2.2
    change row.settings.keep_alive_probes.val ≤ row.probes_unanswered.val at hprobes
    exact .inr ⟨.inr (Nat.le_trans hprobes_min hprobes), hms⟩

/-- A non-reset segment targeting a `CLOSING` or `LAST-ACK` row is `controlOnly`
on the pre-arrival log whenever the row's current incarnation has an RTO
position (`earliestRtoPosition ... .isSome = true`, covering both wire-outstanding
data/FIN and a lower-layer-deferred first send) or has both user-timeout and
keep-alive configured. -/
theorem closing_due_controlOnly_of_log
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (guard : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l →
      ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
        (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true ∨
        (((userTimeoutNow (entries inc.log)).isSome = true ∨
          2 ≤ keepAlivesUnanswered inc.agreed (proj (entries inc.log))) ∧
         (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true))
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (addr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (selected : SlotSome mem s i row)
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
  have four : HasFourTuple row.state := by rcases state with h0 | h0 <;> rw [h0] <;> trivial
  obtain ⟨inc, last, matched, _⟩ := ((rows.slot_wf i row selected).connected four).matched
  have records : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] := by
    have nonempty : cs (slotRecordId i row) ≠ [] := by
      intro empty
      rw [empty] at last
      cases last
    rw [List.getLast?_eq_some_getLast nonempty] at last
    exact ⟨_, ((List.dropLast_append_getLast nonempty).symm.trans
      (congrArg (fun c => _ ++ [c]) (Option.some.inj last)))⟩
  obtain ⟨pre, split⟩ := records
  obtain ⟨localPort, remotePort, directions⟩ :=
    find_for_conn_ends mem s net decoded.fields.source_port decoded.fields.destination_port i row find selected four
  have reversed : NetMatches net row.ends.network := by
    cases netEq : net <;> cases rowNet : row.ends.network <;> rw [netEq, rowNet] at directions <;>
      unfold NetMatches at directions ⊢ <;>
      first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
  obtain ⟨_, _, _, addresses, readFamily, _, _, families⟩ := dg_addresses_ok dg
  rw [addr] at addresses
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses)
  rw [network] at readFamily
  obtain rfl := Option.some.inj (Result.ok_injective readFamily)
  obtain ⟨remote, local_, _⟩ :=
    TcpLayerTopCloseArriveCommon.pair_addrs_and_network_of_match families reversed
  let pair := matched.pair_eq four
  obtain ⟨spec, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept spec) := by
    cases net <;> exact received
  obtain ⟨_, _, _, offset, _⟩ := decode_received_ok_hdr_facts decode
  obtain ⟨readSeg, read, _, _, flags, _⟩ := seg_of_spec decoded bytes offset
  rw [segment] at read
  obtain rfl := Result.ok_injective read
  have nativeRst := TcpLayerArrive.has_rst seg.flags
  rw [TcpLayerHas.has_eq, noReset] at nativeRst
  have rstFalse : spec.header.flags.rst = false := by
    rw [header, ← flags]
    exact (Result.ok_injective nativeRst).symm
  have wireSwap := TcpLayerTopCloseArriveCommon.received_netSwap wire
  obtain ⟨input, belowEq, dataRead, _⟩ :=
    TcpLayerTopCloseArriveUntaken.below_transport_eq h proto dg addr network data
  have headerEq : parseHeader input.bytes = spec.header := by
    rw [dataRead]
    exact wireSwap.2.2.2.2.2.1.symm
  let nm := slotRecordId i row
  have readers := reads.1 nm matched.in_names
  have currentRow : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) := by
    have total : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm) := by
      simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length readers.2.2.2.2.2.1
    rw [total, split, TcpLayerTopHandshakeHostLog.current_end]
    rfl
  have reason :
      (((phase inc.agreed (proj (entries inc.log)) = .synSent ∨
          phase inc.agreed (proj (entries inc.log)) = .synReceived ∨
          (phase inc.agreed (proj (entries inc.log)) = .start ∧ activeOpen inc.log = true)) ∧
        (parseHeader input.bytes).flags.ack = true) ∨
       timeWait inc.agreed (proj (entries inc.log)) = true ∨
       (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true ∨
       (((userTimeoutNow (entries inc.log)).isSome = true ∨
         2 ≤ keepAlivesUnanswered inc.agreed (proj (entries inc.log))) ∧
        (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true) ∨
       (finWait2 inc.agreed (proj (entries inc.log)) = true ∧
        ∃ t, Entry.user t .release ∈ entries inc.log)) := by
    rcases guard cs reads rows inc last matched with rto | idle
    · exact Or.inr (Or.inr (Or.inl rto))
    · exact Or.inr (Or.inr (Or.inr (Or.inl idle)))
  rw [belowEq]
  exact ⟨cs, reads, Or.inr (Or.inr ⟨by rw [headerEq]; exact rstFalse,
    nm, matched.in_names, inc, inc.log, currentRow, matched.not_ended,
    pair ▸ local_, pair ▸ remote,
    by rw [headerEq, ← pair, header]; unfold endsToPair; rw [localPort],
    by rw [headerEq, ← pair, header]; unfold endsToPair; rw [remotePort],
    reason⟩)⟩

/-- A non-reset segment targeting a `CLOSING` or `LAST-ACK` row is `controlOnly`
on the pre-arrival log whenever `SND.UNA < SND.MAX` or both user-timeout and
keep-alive are configured. -/
theorem closing_due_controlOnly
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (guard : row.send.una.val < row.send.max.val ∨
      ((row.user_timeout_ms ≠ seq.FAR ∨ 2 ≤ row.probes_unanswered.val) ∧ row.keep_alive_ms ≠ seq.FAR))
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (addr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (selected : SlotSome mem s i row)
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  refine closing_due_controlOnly_of_log rel state (fun _ _ rows0 inc0 _ matched0 => ?_)
    addr network data decode segment find selected noReset
  have four : HasFourTuple row.state := by rcases state with h0 | h0 <;> rw [h0] <;> trivial
  have hiss_le_una := ((rows0.slot_wf i row selected).connected four).iss_le_una
  have huna_le_nxt := ((rows0.slot_wf i row selected).connected four).una_le_next
  have hnxt_le_max := ((rows0.slot_wf i row selected).connected four).next_le_max
  have hflight := ((rows0.slot_wf i row selected).connected four).send_room
  rcases guard with hlt | ⟨hut, hka⟩
  · have heo := TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched0 four
      hiss_le_una (Nat.le_trans huna_le_nxt hnxt_le_max) (span_of_room hflight)
    change earliestOutstanding inc0.agreed (proj (entries inc0.log)) =
      if row.send.una.val < row.send.max.val then some (UInt32.ofNat row.send.una.val) else none at heo
    rw [ite_eq_left hlt] at heo
    exact .inl (by unfold earliestRtoPosition; rw [heo]; rfl)
  · have hut_or_ka : (userTimeoutNow (entries inc0.log)).isSome = true ∨
        2 ≤ keepAlivesUnanswered inc0.agreed (proj (entries inc0.log)) := by
      rcases hut with hut | hprobes
      · exact .inl (by rw [matched0.settings_sync.2.2.2.1, ite_eq_right hut]; rfl)
      · have hcounts := (matched0.alive_sync four).1
        change row.probes_unanswered.val ≤ keepAlivesUnanswered inc0.agreed inc0.proto at hcounts
        exact .inr (Nat.le_trans hprobes hcounts)
    have hka_true : (keepAliveNow tcpEndpointConfig (entries inc0.log)).1 = true := by
      rw [matched0.settings_sync.2.2.2.2.1]
      exact bne_iff_ne.mpr hka
    exact .inr ⟨hut_or_ka, hka_true⟩

private theorem ite_incarnation_state {Bf Rn : Type} {P : Prop} {inst : Decidable P}
    {a b : conn.Conn Bf Rn} {s : conn.State}
    (ha : a.incarnation.state = s) (hb : b.incarnation.state = s) :
    (@ite _ P inst a b).incarnation.state = s := by
  cases inst with
  | isFalse _ => exact hb
  | isTrue _ => exact ha

private theorem retransmit_timeout_not_r2_state {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (rowI row2 : conn.Conn Bf Rn) (eff : U64)
    (una : rowI.send.una.val ≤ rowI.send.max.val)
    (flight : rowI.send.max.val - rowI.send.una.val ≤ 1073741826)
    (mss : rowI.congestion.mss.val ≤ 65535)
    (cfg : rowI.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                               minimum := 1000#u64, maximum := some 60000#u64 })
    (valid : (RttProofs.config rowI.rtt_config).Valid)
    (bounded : (RttProofs.tcp rowI.rtt).Bounded)
    (floor : 1000 ≤ rowI.rtt.rto.val) (cap : rowI.rtt.rto.val ≤ 60000)
    (notR2 : ¬ R2Hit rowI eff)
    (run : output.Conn.retransmit_timeout bR bM eR eM rowI eff = ok row2) :
    row2.state = rowI.state := by
  dsimp only [R2Hit] at notR2
  obtain ⟨row2', hok2, _, hBackoff⟩ :=
    TcpLayerTopTimersTickRto.retransmit_timeout_spec bR bM eR eM rowI eff
      una flight mss cfg valid bounded floor cap
  obtain rfl := ok_inj (run.symm.trans hok2)
  change row2.incarnation.state = rowI.incarnation.state
  rcases hBackoff notR2 with ⟨_, _, _, _, _, _, _, _, _, waitingShape⟩ | ⟨_, sent⟩
  · rcases waitingShape with ⟨_, afterEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, afterEq⟩ <;>
      rw [afterEq] <;> exact ite_incarnation_state rfl rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterEq, _⟩ := sent
    have hho_cases : ∀ r : conn.Conn Bf Rn,
        TcpLayerTopTimersTickRto.halfOpenArmed r = TcpEffect.armed r ∨
        TcpLayerTopTimersTickRto.halfOpenArmed r = r := fun r => by
      unfold TcpLayerTopTimersTickRto.halfOpenArmed
      cases (TcpEffect.halfOpenPassive r && TcpLayerIdleOn.idleOn r) <;> simp
    rw [afterEq]
    rcases hho_cases _ with h | h <;> rw [h]
    · unfold TcpEffect.armed; exact ite_incarnation_state rfl rfl
    · exact ite_incarnation_state rfl rfl

/-- Exact bidirectional characterization of when `Tcp.tick_row_for_take` closes
a related `CLOSING` or `LAST-ACK` row (`closed = true ↔ ClosingTickCloses row eff`). -/
theorem closing_tick_closes_iff
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {eff : U64} {closed : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (slot : SlotSome mem s i row)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (tick : Tcp.tick_row_for_take mem s i eff = ok (closed, after)) :
    closed = true ↔ ClosingTickCloses row eff := by
  obtain ⟨_, _, rows, notBefore, dueBefore⟩ := rel.witness
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore slot
  have four : HasFourTuple row.state := by rcases state with h0 | h0 <;> rw [h0] <;> trivial
  have notClosed : row.state ≠ .Closed := by
    rcases state with h0 | h0 <;> rw [h0] <;> exact conn.State.noConfusion
  have notTw : row.state ≠ .TimeWait := by
    rcases state with h0 | h0 <;> rw [h0] <;> exact conn.State.noConfusion
  have notSynRecv : row.state ≠ .SynReceived := by
    rcases state with h0 | h0 <;> rw [h0] <;> exact conn.State.noConfusion
  have notFinWait2 : row.state ≠ .FinWait2 := by
    rcases state with h0 | h0 <;> rw [h0] <;> exact conn.State.noConfusion
  have noOrphan : TcpEffect.isFinWait2Due row eff ≠ true :=
    TcpEffect.not_fin_wait_2_due_of_state notFinWait2
  have twFarFalse : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only i row slot ⟨notTw, Or.inl notFinWait2⟩).2
  have notFar : ¬ (eff = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, hfar⟩
    rw [twFarFalse] at hfar
    cases hfar
  have notTwDue : ¬ TcpLayerTopTimersTickReturnRun.TwDue row eff := fun tw => notTw tw.1
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have ⟨_, _, _, slotRead⟩ := slot
  rw [slotRead] at read
  obtain rfl := ok_inj read
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
    TcpLayerTopTimersTickCloseRow.tick_premises inv four
  obtain ⟨row', htick, _, _, _, hwk⟩ := TcpLayerTopTimersTickRto.output_tick_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row eff p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  have bumped := (TcpLayerTopTimersTickHost.output_tick_bumped
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row eff).trans htick
  constructor
  · intro isClosed
    have wake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val := by
      by_contra notWake
      let row0 : conn.Conn Bf Rn := { row with now := if eff > row.now then eff else row.now }
      have run0 : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row eff row0 := by
        unfold TickRun
        rw [ite_eq_right (fun d => d.elim notWake notFar)]
      have spec0 := tick_row_for_take_spec mem s i eff row row0 back readMut run0
      have closedEq := isClosed.symm.trans (Prod.mk.inj (ok_inj (tick.symm.trans spec0))).1
      exact notClosed ((stateClosed_iff row0.state).mp closedEq.symm)
    have run1 : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row eff row' := by
      unfold TickRun
      rw [ite_eq_left (Or.inl wake)]
      exact bumped
    have spec1 := tick_row_for_take_spec mem s i eff row row' back readMut run1
    have row'Closed : row'.state = .Closed :=
      (stateClosed_iff row'.state).mp
        ((Prod.mk.inj (ok_inj (tick.symm.trans spec1))).1.symm.trans isClosed)
    refine ⟨wake, ?_⟩
    by_cases idle : (row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
        idleUtAtFar row eff
    · exact .inl (.inl idle)
    · right
      have noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff :=
        ⟨fun x => idle (.inl x), fun x => idle (.inr x),
         TcpLayerTopTimersTickRow.not_keepAliveAbortDue_of_not_eligible
           (fun hel => by
             rcases state with hs | hs <;>
               (change row.incarnation.state = _ at hs; rcases hel with e | e | e <;> rw [hs] at e <;> cases e)) p10⟩
      obtain ⟨closedIdle, rowI, hidl, _, hcf⟩ := hwk ⟨TcpEffect.tickWakeDue_iff.mpr (Or.inl wake), notTwDue, noOrphan⟩
      obtain ⟨closedIdle', rowI', hI, hct', hcf'⟩ := TcpLayerTopTimersTickRow.idle_due_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { ({ row with now := if row.now.val < eff.val then eff else row.now } : conn.Conn Bf Rn) with
          owes := true } eff p1 p10
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidl.symm.trans hI))
      have hcf0 : closedIdle = false := by
        cases hc : closedIdle
        · rfl
        · exfalso
          obtain ⟨hreach, _⟩ := hct' hc
          rcases hreach with ⟨hru | hfar, _⟩ | ⟨hka, _⟩
          · exact noIdle.1 ⟨hru.2.1, hru.2.2.1⟩
          · exact noIdle.2.1 hfar
          · exact noIdle.2.2 hka
      obtain ⟨_, hshape⟩ := hcf' hcf0
      obtain ⟨_, _, _, _, _, -, hIeq⟩ := TcpLayerTopTimersTickCloseR2Row.idle_kept_shape hshape
      obtain ⟨row2, hrow2_spec, _, _, _, _, _, _, _, hrow'⟩ := hcf hcf0
      have row2Closed : row2.state = .Closed := by
        have stEq : row'.state = row2.state := by rw [hrow']
        exact stEq.symm.trans row'Closed
      have rowI_notClosed : rowI.state ≠ .Closed := by
        rw [hIeq]
        exact notClosed
      have retransmitI : rowI.incarnation.timers.retransmit.val ≤ eff.val ∧
          rowI.incarnation.timers.retransmit.val < seq.FAR.val := by
        by_contra notRet
        rw [ite_eq_right notRet] at hrow2_spec
        exact rowI_notClosed (hrow2_spec ▸ row2Closed)
      have retransmit : row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val := by
        simpa [hIeq] using retransmitI
      rw [ite_eq_left retransmitI] at hrow2_spec
      by_cases hold : (decide (rowI.send.max = rowI.send.una) && rowI.incarnation.ecn.timer_hold) = true
      · rw [ite_eq_left hold] at hrow2_spec
        have holdParts := Bool.and_eq_true_iff.mp hold
        have maxEqI : rowI.send.max = rowI.send.una := of_decide_eq_true holdParts.1
        have maxEq : row.send.max = row.send.una := by rwa [hIeq] at maxEqI
        have notOut : ¬ row.send.una.val < row.send.max.val := by
          rw [maxEq]
          exact Nat.lt_irrefl _
        have holdRow : row.ecn.timer_hold = true := by
          have hI := holdParts.2
          rwa [hIeq] at hI
        cases hfh : row.retrans.first_handoff with
        | None =>
          have hfhI : rowI.retrans.first_handoff = .None := by rw [hIeq]; exact hfh
          rw [TcpLayerTopTimersTickRto.tickEcnRelease_no_handoff
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            rowI eff hfhI] at hrow2_spec
          obtain ⟨mask, hmask, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            { rowI with
              incarnation.timers.retransmit := seq.FAR,
              incarnation.ecn := TcpLayerTier1.releasedEcn rowI }
          have sameRow2 := ok_inj (hrow2_spec.symm.trans hmask)
          have stEq : row2.state = rowI.state := by rw [sameRow2]
          exact False.elim (rowI_notClosed (stEq.symm.trans row2Closed))
        | Deferred =>
          have hfhI : rowI.retrans.first_handoff = .Deferred := by rw [hIeq]; exact hfh
          obtain ⟨mask, deadline, hdead, hrel⟩ :=
            TcpLayerTopTimersTickRto.tickEcnRelease_deferred
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              rowI eff hfhI
          rw [hrel] at hrow2_spec
          let ready : conn.Conn Bf Rn := { rowI with
            incarnation.ecn := TcpLayerTopTimersTickRto.deferredReleaseEcn rowI deadline eff,
            incarnation.timers.retransmit := deadline,
            incarnation.cold_mask := mask }
          have dueDead : deadline.val ≤ eff.val ∧ deadline.val < seq.FAR.val := by
            by_contra notDue
            rw [ite_eq_right notDue] at hrow2_spec
            have sameRow2 : row2 = ready := ok_inj hrow2_spec.symm
            have stEq : row2.state = rowI.state := by rw [sameRow2]
            exact rowI_notClosed (stEq.symm.trans row2Closed)
          rw [ite_eq_left dueDead] at hrow2_spec
          have readyNotClosed : ready.state ≠ .Closed := rowI_notClosed
          have hr2Ready : R2Hit ready eff := by
            by_contra notR2
            have stEq := retransmit_timeout_not_r2_state
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              ready row2 eff
              (by dsimp only [ready]; rw [hIeq]; exact p2)
              (by dsimp only [ready]; rw [hIeq]; exact p3)
              (by dsimp only [ready]; rw [hIeq]; exact p4)
              (by dsimp only [ready]; rw [hIeq]; exact p5)
              (by dsimp only [ready]; rw [hIeq]; exact p6)
              (by dsimp only [ready]; rw [hIeq]; exact p7)
              (by dsimp only [ready]; rw [hIeq]; exact p8)
              (by dsimp only [ready]; rw [hIeq]; exact p9)
              notR2 hrow2_spec
            exact readyNotClosed (stEq.symm.trans row2Closed)
          have hr2 : R2Hit row eff := by
            change R2Hit rowI eff at hr2Ready
            rw [hIeq] at hr2Ready
            exact hr2Ready
          have hdeadRow : deadline.val = min (row.retrans.retry_since.val + row.rtt.rto.val) seq.FAR.val := by
            rw [hIeq] at hdead
            exact hdead
          have defDead : DeferredDeadlineDue row eff := by
            unfold DeferredDeadlineDue
            omega
          have release : TcpLayerTopTimersTickEcnShape.TickEcnRelease row eff :=
            { time_wait_not_due := notTwDue, wake_due := wake, user_timeout_not_due := noIdle.1,
              keep_alive_abort_not_due := noIdle.2.2, retransmit_due := retransmit, no_outstanding := notOut, timer_held := holdRow, orphan_not_due := noOrphan }
          exact .inr ⟨.inr ⟨⟨release, hfh⟩, defDead⟩, hr2⟩
      · rw [ite_eq_right hold] at hrow2_spec
        have hr2I : R2Hit rowI eff := by
          by_contra notR2
          have stEq := retransmit_timeout_not_r2_state
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            rowI row2 eff (by rw [hIeq]; exact p2) (by rw [hIeq]; exact p3) (by rw [hIeq]; exact p4)
            (by rw [hIeq]; exact p5) (by rw [hIeq]; exact p6) (by rw [hIeq]; exact p7)
            (by rw [hIeq]; exact p8) (by rw [hIeq]; exact p9) notR2 hrow2_spec
          exact rowI_notClosed (stEq.symm.trans row2Closed)
        have hr2 : R2Hit row eff := by rw [hIeq] at hr2I; exact hr2I
        by_cases outstanding : row.send.una.val < row.send.max.val
        · exact .inl ⟨noIdle, retransmit, outstanding, hr2⟩
        · have unaEq : row.send.max = row.send.una :=
            UScalar.eq_of_val_eq (by omega)
          have noHold : row.ecn.timer_hold = false := by
            cases hhold : row.ecn.timer_hold
            · rfl
            · exfalso
              apply hold
              rw [hIeq]
              change (decide (row.send.max = row.send.una) && row.ecn.timer_hold) = true
              simp [unaEq, hhold]
          have unheld : TcpLayerTopTimersTickRtoOk.TickDeferredDue row eff :=
            { time_wait_not_due := notTwDue, wake_due := wake, idle_kept := noIdle,
              retransmit_due := retransmit, no_outstanding := outstanding, timer_unheld := noHold, orphan_not_due := noOrphan }
          exact .inr ⟨.inl unheld, hr2⟩
  · rintro ⟨wake, reason⟩
    have run1 : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row eff row' := by
      unfold TickRun
      rw [ite_eq_left (Or.inl wake)]
      exact bumped
    have spec1 := tick_row_for_take_spec mem s i eff row row' back readMut run1
    have closedEq := (Prod.mk.inj (ok_inj (tick.symm.trans spec1))).1
    rw [closedEq, stateClosed_iff]
    obtain ⟨closedIdle, rowI, hidl, hct, hcf⟩ := hwk ⟨TcpEffect.tickWakeDue_iff.mpr (Or.inl wake), notTwDue, noOrphan⟩
    obtain ⟨closedIdle', rowI', hI, hct', hcf'⟩ := TcpLayerTopTimersTickRow.idle_due_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { ({ row with now := if row.now.val < eff.val then eff else row.now } : conn.Conn Bf Rn) with
        owes := true } eff p1 p10
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidl.symm.trans hI))
    rcases reason with idle | r2Branch
    · have hc1 : closedIdle = true := by
        cases hc : closedIdle
        · exfalso
          obtain ⟨⟨hn1, hn2, hn3⟩, _⟩ := hcf' hc
          exact idle.elim (fun h => h.elim hn1 hn2) hn3
        · rfl
      rw [hct hc1]
      obtain ⟨_, _, _, hrowI⟩ := hct' hc1
      rw [hrowI]
    · have noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff :=
        r2Branch.elim (fun h0 => h0.1) (fun h0 => h0.1.elim (fun d => d.idle_kept)
          (fun d => ⟨d.1.1.user_timeout_not_due, fun hfar => d.1.1.no_outstanding hfar.2.2.2.2.2.2.1,
          TcpLayerTopTimersTickRow.not_keepAliveAbortDue_of_not_eligible
            (fun hel => by
              rcases state with hs | hs <;> rcases hel with e | e | e <;>
                change row.incarnation.state = _ at hs <;> rw [hs] at e <;> cases e) p10⟩))
      have retransmit : row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val :=
        r2Branch.elim (fun h0 => h0.2.1) (fun h0 => h0.1.elim (fun d => d.retransmit_due) (fun d => d.1.1.retransmit_due))
      have hr2 : R2Hit row eff :=
        r2Branch.elim (fun h0 => h0.2.2.2) (fun h0 => h0.2)
      have hcf0 : closedIdle = false := by
        cases hc : closedIdle
        · rfl
        · exfalso
          obtain ⟨hreach, _⟩ := hct' hc
          rcases hreach with ⟨hru | hfar, _⟩ | ⟨hka, _⟩
          · exact noIdle.1 ⟨hru.2.1, hru.2.2.1⟩
          · exact noIdle.2.1 hfar
          · exact noIdle.2.2 hka
      obtain ⟨_, hshape⟩ := hcf' hcf0
      obtain ⟨_, _, _, _, _, -, hIeq⟩ := TcpLayerTopTimersTickCloseR2Row.idle_kept_shape hshape
      obtain ⟨row2, hrow2_spec, _, _, _, _, _, _, _, hrow'⟩ := hcf hcf0
      have retransmitI : rowI.incarnation.timers.retransmit.val ≤ eff.val ∧
          rowI.incarnation.timers.retransmit.val < seq.FAR.val := by
        rw [hIeq]; exact retransmit
      rw [ite_eq_left retransmitI] at hrow2_spec
      rcases r2Branch with ⟨_, _, outstanding, _⟩ | ⟨defDue | ⟨⟨ecnRel, hfh⟩, defDead⟩, _⟩
      · have neMax : rowI.send.max ≠ rowI.send.una := by
          rw [hIeq]
          intro eq
          exact (Nat.ne_of_lt outstanding) (congrArg UScalar.val eq).symm
        have notHold : ¬ ((decide (rowI.send.max = rowI.send.una) && rowI.incarnation.ecn.timer_hold) = true) := by
          simp [neMax]
        rw [ite_eq_right notHold] at hrow2_spec
        obtain ⟨row2', hok2, hR2, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          rowI eff (by rw [hIeq]; exact p2) (by rw [hIeq]; exact p3) (by rw [hIeq]; exact p4)
          (by rw [hIeq]; exact p5) (by rw [hIeq]; exact p6) (by rw [hIeq]; exact p7)
          (by rw [hIeq]; exact p8) (by rw [hIeq]; exact p9)
        obtain rfl := ok_inj (hrow2_spec.symm.trans hok2)
        dsimp only [R2Hit] at hr2
        obtain ⟨_, habort⟩ := hR2 (by rw [hIeq]; exact hr2)
        obtain ⟨_, _, hrow2⟩ := habort (by
          rw [hIeq]
          rintro ⟨hsr, _⟩
          exact notSynRecv hsr)
        rw [hrow', hrow2]
      · have noHold : rowI.incarnation.ecn.timer_hold = false := by
          rw [hIeq]; exact defDue.timer_unheld
        have notHold : ¬ ((decide (rowI.send.max = rowI.send.una) && rowI.incarnation.ecn.timer_hold) = true) := by
          simp [noHold]
        rw [ite_eq_right notHold] at hrow2_spec
        obtain ⟨row2', hok2, hR2, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          rowI eff (by rw [hIeq]; exact p2) (by rw [hIeq]; exact p3) (by rw [hIeq]; exact p4)
          (by rw [hIeq]; exact p5) (by rw [hIeq]; exact p6) (by rw [hIeq]; exact p7)
          (by rw [hIeq]; exact p8) (by rw [hIeq]; exact p9)
        obtain rfl := ok_inj (hrow2_spec.symm.trans hok2)
        dsimp only [R2Hit] at hr2
        obtain ⟨_, habort⟩ := hR2 (by rw [hIeq]; exact hr2)
        obtain ⟨_, _, hrow2⟩ := habort (by
          rw [hIeq]
          rintro ⟨hsr, _⟩
          exact notSynRecv hsr)
        rw [hrow', hrow2]
      · have notOut := ecnRel.no_outstanding
        have unaEq : row.send.max = row.send.una := UScalar.eq_of_val_eq (by omega)
        have hold : (decide (rowI.send.max = rowI.send.una) && rowI.incarnation.ecn.timer_hold) = true := by
          rw [hIeq]
          change (decide (row.send.max = row.send.una) && row.ecn.timer_hold) = true
          simp [unaEq, ecnRel.timer_held]
        rw [ite_eq_left hold] at hrow2_spec
        have hfhI : rowI.retrans.first_handoff = .Deferred := by rw [hIeq]; exact hfh
        obtain ⟨mask, deadline, hdead, hrel⟩ :=
          TcpLayerTopTimersTickRto.tickEcnRelease_deferred
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            rowI eff hfhI
        rw [hrel] at hrow2_spec
        have hdeadRow : deadline.val = min (row.retrans.retry_since.val + row.rtt.rto.val) seq.FAR.val := by
          rw [hIeq] at hdead
          exact hdead
        have dueDead : deadline.val ≤ eff.val ∧ deadline.val < seq.FAR.val := by
          unfold DeferredDeadlineDue at defDead
          omega
        rw [ite_eq_left dueDead] at hrow2_spec
        let ready : conn.Conn Bf Rn := { rowI with
          incarnation.ecn := TcpLayerTopTimersTickRto.deferredReleaseEcn rowI deadline eff,
          incarnation.timers.retransmit := deadline,
          incarnation.cold_mask := mask }
        obtain ⟨row2', hok2, hR2, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          ready eff
          (by dsimp only [ready]; rw [hIeq]; exact p2)
          (by dsimp only [ready]; rw [hIeq]; exact p3)
          (by dsimp only [ready]; rw [hIeq]; exact p4)
          (by dsimp only [ready]; rw [hIeq]; exact p5)
          (by dsimp only [ready]; rw [hIeq]; exact p6)
          (by dsimp only [ready]; rw [hIeq]; exact p7)
          (by dsimp only [ready]; rw [hIeq]; exact p8)
          (by dsimp only [ready]; rw [hIeq]; exact p9)
        obtain rfl := ok_inj (hrow2_spec.symm.trans hok2)
        have hr2Ready : R2Hit ready eff := by
          change R2Hit rowI eff
          rw [hIeq]
          exact hr2
        obtain ⟨_, habort⟩ := hR2 hr2Ready
        obtain ⟨_, _, hrow2⟩ := habort (by
          dsimp only [ready]
          rw [hIeq]
          rintro ⟨hsr, _⟩
          exact notSynRecv hsr)
        rw [hrow', hrow2]

#print axioms lastAck_una_lt_max
#print axioms idle_close_control_guard
#print axioms closing_due_controlOnly_of_log
#print axioms closing_due_controlOnly
#print axioms closing_tick_closes_iff
end TcpLayerTopCloseArriveClosingDueClose
