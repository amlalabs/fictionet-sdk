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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.TakeGeneral.RowsEquiv
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Due.SettleListenEquiv
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopDataGeneralRxBridge
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopCloseArriveUntaken (NetMatches SameRows find_for_conn_ends below_transport_eq find_for_congr_ok)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvDue

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

/-- A non-reset arrival on the selected SYN-RECEIVED row is control-only
when its current log has an earliest retransmission position or the arrival
carries ACK. The position can come from an outstanding SYN or a deferred retry. -/
theorem synRecv_controlOnly_of_rto_or_ack
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn}
    {cs : Nat → List (Inc Msg)} {inc : Inc Msg}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynReceived)
    (last : (cs (slotRecordId slot row)).getLast? = some inc)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (addr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (control : (∃ pos, earliestRtoPosition inc.agreed (entries inc.log) = some pos) ∨
      ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨pre, split⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨localPort, remotePort, directions⟩ :=
    find_for_conn_ends mem s net
      decoded.fields.source_port decoded.fields.destination_port slot row find selected four
  have reversed : NetMatches net row.ends.network := by
    cases netEq : net <;> cases rowNet : row.ends.network <;> rw [netEq, rowNet] at directions <;>
      unfold NetMatches at directions ⊢ <;>
      first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
  obtain ⟨_, _, _, addresses, readFamily, _, _, families⟩ :=
    TcpLayerTopCloseArriveUntaken.dg_addresses_ok dg
  rw [addr] at addresses
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses)
  rw [network] at readFamily
  obtain rfl := Option.some.inj (Result.ok_injective readFamily)
  obtain ⟨remote, local_, _⟩ :=
    TcpLayerTopCloseArriveCommon.pair_addrs_and_network_of_match families reversed
  have pairEq := matched.pair_eq four
  obtain ⟨spec, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept spec) := by
    cases net <;> exact received
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
  obtain ⟨readSeg, read, _, _, flags, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  rw [segment] at read
  obtain rfl := Result.ok_injective read
  have nativeRst := TcpLayerArrive.has_rst seg.flags
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, noReset] at nativeRst
  have noRstSpec : spec.header.flags.rst = false := by
    rw [header, ← flags]
    exact (Result.ok_injective nativeRst).symm
  obtain ⟨input, readBelow, dataRead, _⟩ :=
    below_transport_eq h proto dg addr network data
  have parsed : parseHeader input.bytes = spec.header := by
    rw [dataRead]
    exact (TcpLayerTopCloseArriveCommon.received_netSwap wire).2.2.2.2.2.1.symm
  let nm := slotRecordId slot row
  have readers := reads.1 nm matched.in_names
  have currentRow : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) := by
    have total : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm) := by
      simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length readers.2.2.2.2.2.1
    rw [total, split, TcpLayerTopHandshakeHostLog.current_end]
    rfl
  rw [readBelow]
  refine ⟨cs, reads, Or.inr (Or.inr ⟨by rw [parsed]; exact noRstSpec,
    nm, matched.in_names, inc, inc.log, currentRow, matched.not_ended,
    pairEq ▸ local_, pairEq ▸ remote,
    by rw [parsed, ← pairEq, header]; unfold endsToPair; rw [localPort],
    by rw [parsed, ← pairEq, header]; unfold endsToPair; rw [remotePort],
    ?_⟩)⟩
  rcases control with ⟨pos, rto⟩ | ack
  · exact Or.inr (Or.inr (Or.inl (by rw [rto]; rfl)))
  · have nativeAck := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, ack] at nativeAck
    have ackSpec : spec.header.flags.ack = true := by
      rw [header, ← flags]
      exact (Result.ok_injective nativeAck).symm
    have phaseEq : phase inc.agreed inc.proto = .synReceived := by
      rw [matched.phase_eq, rowPhase, state]
    exact Or.inl ⟨Or.inr (Or.inl phaseEq), by rw [parsed]; exact ackSpec⟩

/-! ## Section 2: Pure Aeneas `TcpRowsEquiv` transfer for open ticks (`closed = false`) -/

theorem rowsInv_of_rowsEquiv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (heq : TcpRowsEquiv mem s0 s) (hrows : RowsInv mem laws config key s cs l) :
    RowsInv mem laws config key s0 cs l := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcnt, hrow, hgen⟩ := heq
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := by
    intro i r; simp only [SlotSome, hcnt, hrow]
  have hact_iff : ∀ i r inc, ActiveRowInc mem laws s0 cs l i r inc ↔ ActiveRowInc mem laws s cs l i r inc := by
    intro i r inc; simp only [ActiveRowInc, hslot_iff]
  have hown_iff : ∀ nm inc, ActiveRowOwns mem laws s0 l nm inc ↔ ActiveRowOwns mem laws s l nm inc := by
    intro nm inc; simp only [ActiveRowOwns, hslot_iff]
  exact
    (hrows.keep (gen := hgen) (fun i g hg => by exact hg)
    { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt.trans h1, h2⟩
      cold_mask_sound := fun i r hs => hrows.cold_mask_sound i r ((hslot_iff i r).mp hs)
      live_no_reset := fun i r hs => hrows.live_no_reset i r ((hslot_iff i r).mp hs)
      live_no_close_report := fun i r hs => hrows.live_no_close_report i r ((hslot_iff i r).mp hs)
      est_fin_none := fun i r hs => hrows.est_fin_none i r ((hslot_iff i r).mp hs)
      est_recv_fin := fun i r hs => hrows.est_recv_fin i r ((hslot_iff i r).mp hs)
      rx_shift_eq := fun i r hs => hrows.rx_shift_eq i r ((hslot_iff i r).mp hs)
      retrans_limits_wf := fun i r hs => hrows.retrans_limits_wf i r ((hslot_iff i r).mp hs)
      syn_una_iss_sync := fun i r hs => hrows.syn_una_iss_sync i r ((hslot_iff i r).mp hs)
      ts_offset_sync := fun i r hs => hrows.ts_offset_sync i r ((hslot_iff i r).mp hs)
      receive_shift_sync := fun i r hs => hrows.receive_shift_sync i r ((hslot_iff i r).mp hs)
      pre_sync_clean := fun i r hs => hrows.pre_sync_clean i r ((hslot_iff i r).mp hs)
      send_max_le_buf := fun i r hs => hrows.send_max_le_buf i r ((hslot_iff i r).mp hs)
      reopen_no_syn_data := hrows.reopen_no_syn_data
      listen_start_clean := hrows.listen_start_clean
      all_syns_ws := hrows.all_syns_ws
      slot_wf := fun i r hs => hrows.slot_wf i r ((hslot_iff i r).mp hs)
      closed_inc_ended := fun nm hnm inc hinc hna =>
        hrows.closed_inc_ended nm hnm inc hinc (fun h => hna ((hown_iff nm inc).mpr h))
      unique_tcb := fun i j r1 r2 hne hs1 hs2 =>
        hrows.unique_tcb i j r1 r2 hne ((hslot_iff i r1).mp hs1) ((hslot_iff j r2).mp hs2)
      unique_listen := fun i j r1 r2 hne hs1 hs2 =>
        hrows.unique_listen i j r1 r2 hne ((hslot_iff i r1).mp hs1) ((hslot_iff j r2).mp hs2)
      reopen_saved_sync := fun i r inc ha => hrows.reopen_saved_sync i r inc ((hact_iff i r inc).mp ha) })

theorem notBeforeInv_of_rowsEquiv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s0 s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (heq : TcpRowsEquiv mem s0 s) (hnb : NotBeforeInv mem laws s cs l) :
    NotBeforeInv mem laws s0 cs l := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hclk, hcnt, hrow, _⟩ := heq
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := by
    intro i r; simp only [SlotSome, hcnt, hrow]
  have hact_iff : ∀ i r inc, ActiveRowInc mem laws s0 cs l i r inc ↔ ActiveRowInc mem laws s cs l i r inc := by
    intro i r inc; simp only [ActiveRowInc, hslot_iff]
  exact
    { rto_floor := fun i r inc ha => hnb.rto_floor i r inc ((hact_iff i r inc).mp ha)
      persist_floor := fun i r inc ha => hnb.persist_floor i r inc ((hact_iff i r inc).mp ha)
      persist_at_una := fun i r inc ha => by rw [hclk]; exact hnb.persist_at_una i r inc ((hact_iff i r inc).mp ha)
      time_wait_exact := fun i r inc ha => hnb.time_wait_exact i r inc ((hact_iff i r inc).mp ha)
      time_wait_only := fun i r hs => hnb.time_wait_only i r ((hslot_iff i r).mp hs)
      user_timeout_valid := fun i r hs => hnb.user_timeout_valid i r ((hslot_iff i r).mp hs)
      idle_positive_and_eligible := fun i r hs => hnb.idle_positive_and_eligible i r ((hslot_iff i r).mp hs)
      idle_deadlines_exact := fun i r hs => hnb.idle_deadlines_exact i r ((hslot_iff i r).mp hs)
      rtt_min_floor := fun i r hs => hnb.rtt_min_floor i r ((hslot_iff i r).mp hs)
      timers_wake_eq := fun i r hs => hnb.timers_wake_eq i r ((hslot_iff i r).mp hs) }

theorem dueInv_of_rowsEquiv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s0 s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (heq : TcpRowsEquiv mem s0 s) (hdue : DueInv mem laws s cs l) :
    DueInv mem laws s0 cs l := by
  obtain ⟨_, _, _, _, _, _, _, hrep, _, _, _, hclk, hcnt, hrow, _⟩ := heq
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := by
    intro i r; simp only [SlotSome, hcnt, hrow]
  have hact_iff : ∀ i r inc, ActiveRowInc mem laws s0 cs l i r inc ↔ ActiveRowInc mem laws s cs l i r inc := by
    intro i r inc; simp only [ActiveRowInc, hslot_iff]
  exact
    { owed_conn_replies := fun i r inc ha => hdue.owed_conn_replies i r inc ((hact_iff i r inc).mp ha)
      active_open_syn_due := fun i r inc ha => by
        rw [hclk]; exact hdue.active_open_syn_due i r inc ((hact_iff i r inc).mp ha)
      ack_deadline_armed := fun i r inc idx rx ha => by
        rw [hclk]; exact hdue.ack_deadline_armed i r inc idx rx ((hact_iff i r inc).mp ha)
      unacked_rto_armed := fun i r inc t0 ha => by
        rw [hclk]; exact hdue.unacked_rto_armed i r inc t0 ((hact_iff i r inc).mp ha)
      unacked_retransmit_armed := fun i r inc ha => by
        rw [hclk]; exact hdue.unacked_retransmit_armed i r inc ((hact_iff i r inc).mp ha)
      zwp_armed := fun i r inc b ha => by
        rw [hclk]; exact hdue.zwp_armed i r inc b ((hact_iff i r inc).mp ha)
      fin_queued_progress := fun i r inc ha => by
        rw [hclk]; exact hdue.fin_queued_progress i r inc ((hact_iff i r inc).mp ha)
      fin_queued_ready := fun i r inc ha => hdue.fin_queued_ready i r inc ((hact_iff i r inc).mp ha)
      unsent_progress := fun i r inc ha => by
        rw [hclk]; exact hdue.unsent_progress i r inc ((hact_iff i r inc).mp ha)
      pending_reset_tracked := fun i r hs => hdue.pending_reset_tracked i r ((hslot_iff i r).mp hs)
      pending_report_pullable := fun i r inc ha hnp => by
        rw [hrep]; exact hdue.pending_report_pullable i r inc ((hact_iff i r inc).mp ha) hnp }

/-- Pure Aeneas `TcpRowsEquiv` transfer across an open tick (`closed = false`):
if `tick_row_for_take mem s0 slot eff = ok (false, after)` and `after0` is
`TcpRowsEquiv` to `after` with `current` quiet at `eff`, then any run of
`Tcp.take_general mem after0 net bytes sy ce eff = ok (res, final_after)`
induces `Tcp.take_general mem s0 net bytes sy ce eff = ok (res, final_s0)` with
`TcpRowsEquiv mem final_s0 final_after`. -/
theorem take_general_obsEq_of_open_tick
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {s0 after after0 final_after : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {eff : U64} {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {slot : Usize} {res : Arrived}
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (hobs : TcpRowsEquiv mem after0 after)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_s0 : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hfind_after : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_after0 : ∃ after1, Tcp.tick_row_for_take mem after0 slot eff = ok (false, after1) ∧
      TcpRowsEquiv mem after1 after)
    (htg_after0 : Tcp.take_general mem after0 net bytes sy ce eff = ok (res, final_after)) :
    ∃ final_s0, Tcp.take_general mem s0 net bytes sy ce eff = ok (res, final_s0) ∧
      TcpRowsEquiv mem final_s0 final_after := by
  obtain ⟨after1, htick1, hobs1⟩ := htick_after0
  have hafter0_clk : Tcp.step_clock mem after0 eff = ok (eff, after0) := by
    have hc0 : after0.clock = eff := hobs.2.2.2.2.2.2.2.2.2.2.2.1.trans hafter_clk
    exact TcpLayerStepClock.step_clock_at_clock mem hc0
  have hfind0 : Tcp.find_for mem after0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) := by
    have hrowsSame : SameRows mem after0.rows after.rows :=
      ⟨hobs.2.2.2.2.2.2.2.2.2.2.2.2.1, hobs.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    exact find_for_congr_ok mem hrowsSame net _ _ hfind_after
  have hobsA : TcpRowsEquiv mem after after1 := tcpRowsEquiv_symm hobs1
  cases TcpLayerTakeGeneral.to_run mem htg_after0 with
  | dropped clock decode => cases Result.ok_injective (hdec.symm.trans decode)
  | ignored clock decode seg ignore =>
    cases Result.ok_injective (hdec.symm.trans decode)
    cases Result.ok_injective (hseg.symm.trans seg)
    cases Result.ok_injective (hign.symm.trans ignore)
  | kept clock decode seg keep found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hafter0_clk.symm.trans clock))
    cases Result.ok_injective (hdec.symm.trans decode)
    cases Result.ok_injective (hseg.symm.trans seg)
    cases found with
    | untaken find => cases Result.ok_injective (hfind0.symm.trans find)
    | closed find => cases Result.ok_injective (hfind0.symm.trans find)
    | row find tick atRow =>
      obtain rfl := Option.some.inj (Result.ok_injective (hfind0.symm.trans find))
      obtain rfl := (Prod.mk.inj (Result.ok_injective (htick1.symm.trans tick))).2
      obtain ⟨final_s0, atRow0, equiv⟩ := TcpLayerTakeGeneral.atRow_of_rowsEquiv laws hobsA atRow
      exact ⟨final_s0, TcpLayerTakeGeneral.of_run mem
        (.kept hs0_clk hdec hseg hign (.row hfind_s0 htick_s0 atRow0)), equiv⟩
    | gone find tick =>
      obtain rfl := Option.some.inj (Result.ok_injective (hfind0.symm.trans find))
      cases (Prod.mk.inj (Result.ok_injective (htick1.symm.trans tick))).1
    | goneClosed find tick =>
      obtain rfl := Option.some.inj (Result.ok_injective (hfind0.symm.trans find))
      cases (Prod.mk.inj (Result.ok_injective (htick1.symm.trans tick))).1
    | moved find tick =>
      obtain rfl := Option.some.inj (Result.ok_injective (hfind0.symm.trans find))
      cases (Prod.mk.inj (Result.ok_injective (htick1.symm.trans tick))).1

#print axioms synRecv_controlOnly_of_rto_or_ack
#print axioms take_general_obsEq_of_open_tick
end TcpLayerTopHandshakeSynRecvDue
