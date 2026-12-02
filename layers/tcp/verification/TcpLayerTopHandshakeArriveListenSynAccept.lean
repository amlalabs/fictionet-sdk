import TcpLayerTopHandshakeListenSynTrace
import TcpLayerCalls
import TcpLayerTopTimersEmitRow
import TcpLayerDispatch
import TcpLayerTopHandshakeTickTrace
import TcpLayerTopHandshakeTakeRow
import TcpLayerTopHandshakeSynRecvToListen
import TcpLayerTopRecoverableHostLists
import TcpLayerTopRecoverableEndpointFinish
import TcpLayerTopDataRelOnTime
import TcpLayerTopCloseHelpers
import TcpLayerTopDataTake
import TcpLayerTopTimersTickFrame
import TcpLayerTopHandshakeArriveListenSynStep
import TcpLayerTopHandshakeArriveListenSynRowWf
import TcpLayerTopHandshakeArriveListenSynRowMatch
import TcpLayerTopHandshakeArriveListenSynHost

/-! # TcpLayerTopHandshakeArriveListenSyn: the complete ArriveObl for LISTEN + SYN to SYN-RECEIVED -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeListenSynTrace
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveListenSyn
open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## Part 5: Complete `ArriveObl` for `Listen + SYN → SynReceived` -/

theorem listen_syn_not_before {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s s2 : Tcp M Bf Rn Rw Ow}
    {cs cs' : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {he : HostEv Msg}
    {at_ : Usize} {finalRow : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hnb : NotBeforeInv mem laws s cs l)
    (clock : s.clock.val ≤ s2.clock.val)
    (hact_cases : ∀ j rj c0, ActiveRowInc mem laws s2 cs' (l ++ [.host he]) j rj c0 →
      (at_ = j ∧ finalRow = rj ∧ inc' = c0) ∨ (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0))
    (hslot2_cases : ∀ j rj, SlotSome mem s2 j rj ↔
      (at_ = j ∧ finalRow = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj))
    (hr'_st : finalRow.state = .SynReceived)
    (hnb_row' : AcceptedSynTimers finalRow) : NotBeforeInv mem laws s2 cs' (l ++ [.host he]) :=
    { rto_floor := fun j rj c0 ha hrt => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact absurd hnb_row'.1 hrt
        · exact hnb.rto_floor j rj c0 ha0 hrt
      persist_floor := fun j rj c0 ha hpt => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact absurd hnb_row'.2.1 hpt
        · exact hnb.persist_floor j rj c0 ha0 hpt
      persist_at_una := fun j rj c0 ha hpt => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact (hpt hnb_row'.2.1).elim
        · exact (hnb.persist_at_una j rj c0 ha0).clock_mono clock hpt
      time_wait_exact := fun j rj c0 ha htw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hr'_st] at htw; cases htw
        · exact hnb.time_wait_exact j rj c0 ha0 htw
      time_wait_only := fun j rj hsj hne => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact ⟨hnb_row'.2.2.1, hnb_row'.2.2.2.2.2.2.2.2.1⟩
        · exact hnb.time_wait_only j rj hs_old hne
      user_timeout_valid := fun j rj hsj hut => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact absurd hnb_row'.2.2.2.2.2.2.1 hut
        · exact hnb.user_timeout_valid j rj hs_old hut
      idle_positive_and_eligible := fun j rj hsj hid => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact absurd hnb_row'.2.2.2.2.1 hid
        · exact hnb.idle_positive_and_eligible j rj hs_old hid
      idle_deadlines_exact := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · refine ⟨by rw [hnb_row'.2.2.2.2.1, hnb_row'.2.2.2.2.2.1, hnb_row'.2.2.2.2.2.2.1]; simp,
                  fun _ => hnb_row'.2.2.2.2.2.2.2.1,
                  fun _ => ⟨hnb_row'.2.2.2.2.2.1, hnb_row'.2.2.2.2.2.2.1, hnb_row'.2.2.2.2.2.2.2.1⟩,
                  fun _ => ⟨by
                              rw [hnb_row'.2.2.2.2.2.1]
                              exact hnb_row'.2.2.2.2.2.2.2.2.2.2.1.symm,
                            by
                              rw [hnb_row'.2.2.2.2.2.2.1]
                              exact hnb_row'.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩,
                  KaOwedDue.of_no hnb_row'.2.2.2.2.2.2.2.1⟩
        · exact hnb.idle_deadlines_exact j rj hs_old
      rtt_min_floor := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact ⟨hnb_row'.2.2.2.2.2.2.2.2.2.2.2.2.1, hnb_row'.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        · exact hnb.rtt_min_floor j rj hs_old
      timers_wake_eq := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hnb_row'.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        · exact hnb.timers_wake_eq j rj hs_old }

theorem dueInv_after_listen_syn
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s s2 : Tcp M Bf Rn Rw Ow}
    {cs cs' : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {he : HostEv Msg}
    {at_ : Usize} {finalRow : conn.Conn Bf Rn} {inc' : Inc Msg} {rx : Rx}
    {eff : U64}
    (hdue : DueInv mem laws s cs l)
    (hact_cases : ∀ j rj c0, ActiveRowInc mem laws s2 cs' (l ++ [.host he]) j rj c0 →
      (at_ = j ∧ finalRow = rj ∧ inc' = c0) ∨
        (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0))
    (hslot2_cases : ∀ j rj, SlotSome mem s2 j rj ↔
      (at_ = j ∧ finalRow = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj))
    (hr'_owes : finalRow.owes = true)
    (hr'_rst : finalRow.reset = conn.Reset.None)
    (noPending : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
      (entries inc'.log) inc'.start.isReopened)
    (hproto' : inc'.proto = [.received rx])
    (noAck : needsAck inc'.agreed [] rx = false)
    (finalClock : s2.clock = eff) (hclk_le : s.clock.val ≤ eff.val)
    (finalReports : s2.reports_owed = s.reports_owed)
    (finalFlight : finalRow.send.una = finalRow.send.max) :
    DueInv mem laws s2 cs' (l ++ [.host he]) := by
  have rowReady : RowReadyOrDeferred finalRow := Or.inl hr'_owes
  exact
    { owed_conn_replies := fun j rj c0 ha how => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact Or.inl hr'_owes
        · exact hdue.owed_conn_replies j rj c0 ha0 how
      active_open_syn_due := fun j rj c0 ha hst hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact Or.inl (Or.inl hr'_owes)
        · exact (hdue.active_open_syn_due j rj c0 ha0 hst hne).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by rw [finalClock]; omega)⟩)
      ack_deadline_armed := fun j rj c0 idx r0 ha hi hna hno => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hproto'] at hi
          cases idx with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hi
            subst hi
            have hnf := noAck
            simp only [List.take_zero] at hna; rw [hnf] at hna; cases hna
          | succ _ => simp at hi
        · rcases hdue.ack_deadline_armed j rj c0 idx r0 ha0 hi hna hno with ⟨h1, h2, h3, h4⟩
          refine ⟨h1, h2, h3, ?_⟩
          rcases h4 with h4a | ⟨h4b1, h4b2, h4b3⟩ | h4c
          · exact Or.inl h4a
          · refine Or.inr (Or.inl ⟨h4b1, h4b2, ?_⟩)
            rcases h4b3 with hdb | hle
            · exact Or.inl (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdb)
            · exact Or.inr (by rw [finalClock]; exact Nat.le_trans hle hclk_le)
          · exact Or.inr (Or.inr h4c)
      unacked_rto_armed := fun j rj c0 t0 ha heo => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hproto'] at heo
          simp [earliestOutstanding, sndState, SndState.init, withPrefix, withPrefixAux, sndStep] at heo
        · obtain ⟨h1, h2⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
          refine ⟨h1, ?_⟩
          rcases h2 with h2a | h2b | h2c
          · exact Or.inl h2a
          · exact Or.inr (Or.inl h2b)
          · exact Or.inr (Or.inr (h2c.clock_mono (by rw [finalClock]; exact hclk_le)))
      unacked_retransmit_armed := fun j rj c0 ha hlt => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [finalFlight] at hlt; exact absurd hlt (Nat.lt_irrefl _)
        · exact (hdue.unacked_retransmit_armed j rj c0 ha0 hlt).imp id
            (fun h => h.imp (fun hfar => hfar.clock_mono (by rw [finalClock]; exact hclk_le)) id)
      zwp_armed := fun j rj c0 b ha hpw hb => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact ⟨fun _ => Or.inl rowReady, fun _ => Or.inl rowReady⟩
        · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hb
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases h1 h with ha1 | hb1 | hrt_zwp | hc1
            · exact Or.inl ha1
            · exact Or.inr (Or.inl hb1)
            · exact Or.inr (Or.inr (Or.inl hrt_zwp))
            · exact Or.inr (Or.inr (Or.inr (hc1.clock_mono (by rw [finalClock]; exact hclk_le))))
          · rcases h2 h with ha1 | hb1 | hc1
            · exact Or.inl ha1
            · exact Or.inr (Or.inl hb1)
            · exact Or.inr (Or.inr (hc1.clock_mono (by rw [finalClock]; exact hclk_le)))
      fin_queued_progress := fun j rj c0 ha hfq => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact Or.inl rowReady
        · rcases hdue.fin_queued_progress j rj c0 ha0 hfq with h1 | h2 | h3 | h4
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (by rw [finalClock]; omega)))
      fin_queued_ready := fun j rj c0 ha queued acknowledged empty hfree => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact Or.inl hr'_owes
        · exact hdue.fin_queued_ready j rj c0 ha0 queued acknowledged empty hfree
      unsent_progress := fun j rj c0 ha hft hns hb hu => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact Or.inl rowReady
        · rcases hdue.unsent_progress j rj c0 ha0 hft hns hb hu with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (by rw [finalClock]; omega))
      pending_reset_tracked := fun j rj hsj hrstj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact absurd hr'_rst hrstj
        · exact hdue.pending_reset_tracked j rj hs_old hrstj
      pending_report_pullable := fun j rj c0 ha hnp => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact False.elim (hnp noPending)
        · rw [finalReports]; exact hdue.pending_report_pullable j rj c0 ha0 hnp }

/-- The selected listener's native acceptance and the exact record replacement. -/
def ListenSynAcceptFacts {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s s' : Tcp M Bf Rn Rw Ow) (cs cs' : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (at_ : Usize) (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) : Prop :=
  ∃ (row' : conn.Conn Bf Rn) (sg : arrive.Seg) (ends : conn.Ends) (eff : U64) (tsOff : U32)
    (init : List (Inc Msg)) (inc inc' : Inc Msg) (rx : Rx) (more : RecvMore),
    user.Conn.accept_syn mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff }
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff =
      ok row' ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
    (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := tsOff } }) ∧
    cs (slotRecordId at_ row) = init ++ [inc] ∧
    cs' (slotRecordId at_ row) = init ++ [inc'] ∧
    (∀ n, n ≠ slotRecordId at_ row → n ∈ names (toHostLog l) → cs' n = cs n) ∧
    (∀ e ∈ entries inc.log, ListenEntryOk row.bound e) ∧
    inc.proto = [] ∧ entries inc'.log = entries inc.log ++ [.received rx more] ∧
    inc'.proto = [.received rx] ∧
    (row.now.val ≤ eff.val ∧ row'.now = eff) ∧
    row'.agreed.send_mss ≠ 0#u64

/-- The taken listener arrival carries the exact post-step witness for the
selected record update. -/
def ListenSynAcceptResult {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) (at_ : Usize) (row : conn.Conn Bf Rn)
    (decoded : fictionet_proto_tcp.segment.Decoded) : Prop :=
  let r := tcpHostForm config.receive_bytes key
  ∃ s' es cs', (tcpTakes mem).arrive s now b = ok (.Done, s') ∧
    TcpTopRel mem laws config key s' (l ++ es) (h ++ .below b :: answer .Done) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
    (HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key s' cs' (l ++ es) ∧
      NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es)) ∧
    ListenSynAcceptFacts mem s s' cs cs' l at_ row decoded

theorem ListenSynAcceptResult.arriveObl {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (accepted : ListenSynAcceptResult mem laws config key s cs l h now b at_ row decoded) :
    ArriveObl mem laws config key s l h now b := by
  obtain ⟨s', es, _, arrived, rel, atTime, onTime, _, _⟩ := accepted
  refine ⟨.Done, s', arrived, trivial, Or.inl ⟨es, rel, atTime, onTime, ?_, ?_⟩⟩
  · intro impossible
    cases impossible
  · intro _ impossible
    cases impossible

theorem arrive_transport_listen_syn_with_records {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hrst : seg.header.flags.rst = false)
    (hack : seg.header.flags.ack = false)
    (hsyn : seg.header.flags.syn = true)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hmss_oc : TcpProtoSpec.OptionChoice seg.mssValues (decoded.options.mss.map (·.val)))
    (hws_oc : TcpProtoSpec.OptionChoice seg.wsValues (decoded.options.window_scale.map (·.val)))
    (hts_oc : TcpProtoSpec.OptionChoice seg.tsValues
      (decoded.options.timestamps.map fun ts => (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)))
    (hsp_oc : TcpSegmentRfc.isYes decoded.options.sack_permitted = seg.hasSackPermitted)
    (hsegIn_bytes : segIn.bytes = tcpOcts bytes.val)
    (hsegIn_loc : segIn.ip.localAddress = tcpToAddr dstA)
    (hsegIn_opts : segIn.ip.ipOptions = [])
    (hsourceMatch : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hsegIn_ret : segIn.facts.returnRoute = none)
    (hdisc_false : TcpProtoSpec.discardsSyn
      ({ segment := seg, broadcastDestination := segIn.facts.broadcastDestination,
         sourceValid := segIn.facts.sourceValid, more := segIn.facts.more,
         ce := segIn.facts.ce, returnRoute := segIn.facts.returnRoute,
         sourceUnspecified := unspecifiedSource (tcpToAddr srcA) } : TcpProtoSpec.Arrival) = false)
    (hnotGroup : segIn.facts.broadcastDestination = false)
    (hloc_grp_false : (netSwap (netOf net)).localGroup = false)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (usableMss : ListenSynMssUsable row decoded)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (pre : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
      RowsInv mem laws config key s cs l ∧ NotBeforeInv mem laws s cs l ∧ DueInv mem laws s cs l) :
    ListenSynAcceptResult mem laws config key s cs l h now (.Upward (.Transport proto dg)) at_ row decoded := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  have hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := by
    intro entry member time recorded
    have before := hRel.clock_inv.host_time_le entry member time recorded
    rw [hRel.clock_inv.clock_eq] at before
    exact Nat.le_trans before (Nat.le_max_right _ _)
  obtain ⟨eff, ts_off, s2, row', sg, ends, heff, harr, -, hsg_seq, hsg_flags, hsg_window, hsg_stamps, -, hhel, hher,
      hhen, htsOffset, hacc, finalOwed, finalOwedStart, finalOwedLen, finalKey, finalTurn, finalReports,
      finalAdvice, finalDeferred, finalDeferredAt, finalClock, finalCount, finalSelected, finalOther⟩ :=
    arrive_listen_syn_step now proto dg net bytes syns ce decoded seg at_ row hRel hdec hign hfind hslot hlis
      hrst hack hsyn hrec_raw hseg_hdr usableMss htake_arr
  obtain ⟨hreads, hrows, hnb, hdue⟩ := pre
  have hwf_at := hrows.slot_wf at_ row hslot
  obtain ⟨-, inc, hlast_inc, hrm_old, hgen_pos⟩ := hwf_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hlast_inc
  have hrec_nm := hreads.1 (slotRecordId at_ row) hrm_old.in_names
  rw [hcs_nm] at hrec_nm
  have hfl : inc.start = .fresh ∨ inc.start = .listen :=
    inc_start_fresh_or_listen hrec_nm (hrm_old.listen_sync hlis).2.2.1
  have hnot_reop : inc.start ≠ .reopened := by rcases hfl with h1 | h1 <;> rw [h1] <;> decide
  have hinc_ok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    hrec_nm.2.2.2.2.2.2.2.2 inc (by simp)
  have hls := hrm_old.listen_sync hlis
  have hent_ok : ∀ e ∈ entries inc.log, ListenEntryOk row.bound e := by
    intro e he
    have known := hls.2.2.2.2.1 e he
    cases e with
    | user _ call =>
      cases call with
      | receive data => cases data <;> exact known
      | _ => exact known
    | refused _ call _ => cases call <;> exact known
    | _ => exact known
  have hno_addr : ∀ e ∈ inc.own, e.addressed = false ∧ e.ends = none := by
    intro e member
    let tagged := subLog (slotRecordId at_ row) (toHostLog l)
    let prior := (init.map fun c => c.own).flatten
    have events : tagged.map Tagged.ev = prior ++ inc.own := by
      simpa [tagged, prior, List.map_append, List.flatten_append] using hrec_nm.2.2.2.2.2.1
    obtain ⟨k, inOwn, indexed⟩ := List.getElem_of_mem member
    let i := prior.length + k
    have inLog : i < tagged.length := by
      have lengths := congrArg List.length events
      simp [i] at lengths ⊢
      omega
    have read : tagged[i]? = some tagged[i] := List.getElem?_eq_getElem inLog
    obtain ⟨_, _, tagOk⟩ := hrec_nm.2.2.2.2.2.2.2.1 i _ read
    have same : tagged[i].ev = e := by
      have mapped : (tagged.map Tagged.ev)[i]? = some tagged[i].ev := by
        rw [List.getElem?_map, read]; rfl
      rw [events, List.getElem?_append_right (by dsimp [i]; omega)] at mapped
      simp only [i, Nat.add_sub_cancel_left] at mapped
      rw [List.getElem?_eq_getElem inOwn, indexed, Option.some.injEq] at mapped
      exact mapped.symm
    have noPair : tagged[i].pair = none := by
      apply hls.2.2.2.2.2
      have offset : tagged.length - inc.own.length = prior.length := by
        have lengths := congrArg List.length events
        simp at lengths
        omega
      change tagged[i] ∈ tagged.drop (tagged.length - inc.own.length)
      rw [offset]
      apply List.mem_of_getElem? (i := k)
      rw [List.getElem?_drop]
      exact read
    have unaddressed : e.addressed = false := by
      cases addressed : e.addressed with
      | false => rfl
      | true =>
        have hp := tagOk.2.1 (by rwa [same])
        rw [noPair] at hp
        cases hp
    refine ⟨unaddressed, ?_⟩
    cases e with
    | entry x => cases x <;> simp [Ev.addressed, Ev.ends] at unaddressed ⊢
    | dropped _ _ _ => simp [Ev.addressed] at unaddressed
    | reset _ _ _ => simp [Ev.addressed] at unaddressed
  have hclean : ListenClean l (slotRecordId at_ row) row.bound inc :=
    ⟨hls.2.2.1, hno_addr, hent_ok, hls.2.2.2.2.2⟩
  -- The carried listener events keep their original host times.
  have ht_le : ∀ e ∈ entries inc.log, e.time ≤ t :=
    TcpLayerTopDataRelOnTime.inc_entries_time_le_of_host_le hreads hhost_le hrm_old.in_names
      inc (by rw [hcs_nm]; simp)
  -- `hloc_bound` from `find_for` matching `at_`
  obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
  obtain ⟨res_f, hres_f, hsome_f, -⟩ := find_for_spec laws.rows s n_cnt hcnt net
    decoded.fields.source_port decoded.fields.destination_port
  rw [hfind] at hres_f; obtain rfl := ok_inj hres_f
  obtain ⟨row_f, ⟨_, _, _, hrf_at⟩, hm_f⟩ := hsome_f at_ rfl
  have hrow_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrf_eq : row_f = row := Option.some.inj (ok_inj (hrf_at.symm.trans hrow_at))
  rw [hrf_eq] at hm_f
  have hml : MatchesPeerListen row net decoded.fields.destination_port ∧
      ∀ j r', SlotSome mem s j r' → ¬ MatchesPeerConn r' net decoded.fields.source_port decoded.fields.destination_port := by
    rcases hm_f with hc | hl
    · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, hlis] at hc)
    · exact hl
  have hloc_bound : ∀ a, boundToAddr row.bound = some a → (netSwap (netOf net)).localAddress = a := by
    intro a ha
    have hbd := hml.1.2.2
    cases hrb : row.bound with
    | Any => rw [hrb] at ha; cases ha
    | V4 b4 =>
      rw [hrb] at ha hbd
      cases hnn : net with
      | V4 s4 d4 =>
        rw [hnn] at hbd
        simp [boundToAddr] at ha
        subst a
        simp only [hbd, netSwap, netOf, TcpProtoSpec.Network.localAddress, boundToAddr]
      | V6 _ _ => rw [hnn] at hbd; cases hbd
    | V6 b6 =>
      rw [hrb] at ha hbd
      cases hnn : net with
      | V4 _ _ => rw [hnn] at hbd; cases hbd
      | V6 s6 d6 =>
        rw [hnn] at hbd
        simp [boundToAddr] at ha
        subst a
        simp only [hbd, netSwap, netOf, TcpProtoSpec.Network.localAddress, boundToAddr]
  -- Build `arr`, `rx`, `more`, `agreed'`, `inc'`, `he`, `cs'`
  let pair' : Lookup.Pair AddressesRoutes.Address :=
    ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
     ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  have ht_eff : t = eff.val := by
    rw [heff, hRel.clock_inv.clock_eq]
    show max now.val (r.latest l) = max (r.latest l) now.val; exact Nat.max_comm _ _
  have rowFacts :=
    @accept_syn_row_wf M Bf Rn Rw Ow mem laws config key s cs l at_ row row'
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff hrows hnb hslot hlis hacc
  have hcms' := rowFacts.1
  have hr'_st := rowFacts.2.1
  have hr'_gen := rowFacts.2.2.1
  have hr'_rst := rowFacts.2.2.2.1
  have hr'_rep := rowFacts.2.2.2.2.1
  have hr'_rep_cl := rowFacts.2.2.2.2.2.1
  have hr'_owes := rowFacts.2.2.2.2.2.2.1
  have hr'_cm_def := rowFacts.2.2.2.2.2.2.2.1
  have hr'_nega := rowFacts.2.2.2.2.2.2.2.2.1
  have bufferFacts := rowFacts.2.2.2.2.2.2.2.2.2
  have hr'_rxsh := bufferFacts.1
  have hr'_smax := bufferFacts.2.1
  have hring_r' := bufferFacts.2.2.1
  have hring_s' := bufferFacts.2.2.2.1
  have hrb_len' := bufferFacts.2.2.2.2.1
  have hsb_len' := bufferFacts.2.2.2.2.2.1
  have her_len' := bufferFacts.2.2.2.2.2.2.1
  have hsk_len' := bufferFacts.2.2.2.2.2.2.2.1
  have hsk_inv' := bufferFacts.2.2.2.2.2.2.2.2.1
  have her_inv' := bufferFacts.2.2.2.2.2.2.2.2.2.1
  have timerFacts := bufferFacts.2.2.2.2.2.2.2.2.2.2
  have had' := timerFacts.1
  have hch' := timerFacts.2.1
  have hka_b' := timerFacts.2.2.1
  have hut_b' := timerFacts.2.2.2.1
  have hidle_iff' := timerFacts.2.2.2.2.1
  have hft_wf' := timerFacts.2.2.2.2.2.1
  have hnb_row' := timerFacts.2.2.2.2.2.2.1
  have retransLimits := timerFacts.2.2.2.2.2.2.2.1
  have receiveShift := timerFacts.2.2.2.2.2.2.2.2
  let rx : Rx :=
    { t := t, arrival := arr.arrival, bytes := tcpOcts bytes.val,
      d := { action := .process, verdict := .accept, inWindow := true, invalidate := false,
             queued := [], rttSampleTicks := none,
             tsVal := decoded.options.timestamps.map (fun ts => UInt32.ofNat ts.value.val),
             rstEcho := none, ceHonored := false, rcvNxt := 0, rcvWnd := 0 } }
  let more : RecvMore := { localAddress := tcpToAddr dstA, ipOptions := [] }
  let net' : TcpProtoSpec.Network := netSwap (netOf net)
  let agreed' : Agreed :=
    { sendMss := match decoded.options.mss with | none => defaultSendMss net'.version | some m => m.val
      rcvShift := row'.agreed.receive_shift.val
      sndShift := row'.agreed.send_shift.val
      tsOk := match row'.agreed.stamps with | .On => true | .Off => false
      pawsEnabled := true }
  let inc' : Inc Msg := { inc with pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] }
  let nm := slotRecordId at_ row
  let he : HostEv Msg := .conn nm ⟨some pair', none, .entry (.received rx more)⟩
  have pairEq : arr.pair = pair' := by
    simp [arr, pair', HostForm.Arriving.pair, hseg_hdr]
  have acceptedIncarnation :
      inc'.proto = [.received rx] ∧
      inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row' inc' := by
    have matched :=
      accept_syn_rowMatchesInc_core (mem := mem) (laws := laws) (config := config)
        (key := key) (arr := arr) hrm_old hclean hlis hnet_of
        hhel (hhel.trans hml.1.2.1.symm) hher hhen hsg_seq hsg_flags hsg_stamps hsg_window hacc
        hinc_ok hnot_reop hfl ht_le hloc_bound ⟨rfl, hsegIn_ret⟩
        pairEq hrec_raw hseg_hdr hmss_oc hws_oc hts_oc hsp_oc
        hdisc_false hloc_grp_false hrst hack hsyn ht_eff
    dsimp only at matched
    rw [pairEq] at matched
    exact matched
  obtain ⟨hproto', hinc'_ok, hrm_new⟩ := acceptedIncarnation
  let cs' : Nat → List (Inc Msg) :=
    fun n => if n = nm then init ++ [inc'] else if n ∈ names (toHostLog l) then cs n else []
  let xs : List LayerEv := .below (.Upward (.Transport proto dg)) :: answer .Done
  have acceptedFacts : row'.now = eff ∧ row'.ends = ends := by
    obtain ⟨actual, accepted, -, -, endsEq, -, nowEq, -⟩ :=
      accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (bufLaw laws) { row with now := eff } decoded.options.mss decoded.options.window_scale
        decoded.options.sack_permitted sg ends eff
    rw [hacc] at accepted
    have same : row' = actual := ok_inj accepted
    rw [same]
    exact ⟨nowEq, endsEq⟩
  obtain ⟨hr'_now, hr'_ends⟩ := acceptedFacts
  let finalRow : conn.Conn Bf Rn :=
    { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
  have matchedFinalRow : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm finalRow inc' := by
    exact { hrm_new with }
  have offsetValue : ts_off.val = (tcpTsOffset key
      (match ends.network with
        | .V4 source destination => TcpProtoSpec.Network.ipv4 source.bv destination.bv
        | .V6 source destination => TcpProtoSpec.Network.ipv6 source.bv destination.bv)
      (UInt16.ofNat ends.local_port.val) (UInt16.ofNat ends.remote_port.val)) % 4294967296 := by
    obtain ⟨computed, evaluated, value⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec s.key ends
    rw [htsOffset] at evaluated
    have equal := ok_inj evaluated
    rw [equal, ← hRel.clock_inv.key_eq]
    calc
      computed.val = computed.val % 4294967296 :=
        (Nat.mod_eq_of_lt (show computed.val < 4294967296 from computed.hBounds)).symm
      _ = _ := congrArg (fun n => n % 4294967296) value
  obtain ⟨hkept', hclk_inv', hqueue', hreads', hAt, hOnTime_of_rows⟩ :=
    arrive_listen_syn_host_and_ontime (s2 := s2) (row' := finalRow) now eff proto dg srcA dstA net bytes segIn decoded seg rx more agreed'
      hRel hreads hrows hslot hlis hcs_nm hclean hfind hnet_of heff hhost_le rfl rfl hsegIn_bytes.symm rfl rfl
      rfl rfl hsegIn_loc hsegIn_opts hsourceMatch hseg_hdr hdisc_false hnotGroup hrst hack hsyn hbelow_eq hinc'_ok
      finalOwed finalOwedStart finalOwedLen finalKey finalTurn finalReports finalAdvice finalDeferred finalDeferredAt finalClock finalCount finalSelected finalOther
      hr'_st hr'_gen hr'_now hr'_rst hr'_rep hr'_cm_def hr'_nega
      (by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr'_hold, -⟩ :=
          accept_syn_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            (bufLaw laws) { row with now := eff } row' decoded.options.mss decoded.options.window_scale
            decoded.options.sack_permitted sg ends eff hlis hacc
        exact hr'_hold)
      (by
        obtain ⟨c', hc, -⟩ := TcpLayerTopHandshakeConnOps.accept_syn_full_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) { row with now := eff } decoded.options.mss decoded.options.window_scale
          decoded.options.sack_permitted sg ends eff
        have same : c' = row' := by
          have := hc.1.symm.trans hacc
          simpa using this
        subst same
        exact hc.2.2.2.2.2.2.2.2.2.2.1)
  -- Helper lemmas for `RowsInv`, `NotBeforeInv`, `DueInv` on `s2`
  have ⟨n_s, hn_s, hlt_s, _⟩ := hslot
  have hslot2_cases : ∀ j rj, SlotSome mem s2 j rj ↔
      (at_ = j ∧ finalRow = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n1, hn1, hlt1, hr1⟩
      by_cases hja : j = at_
      · subst hja; rw [finalSelected] at hr1; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr1)⟩
      · rw [finalOther j hja] at hr1; exact Or.inr ⟨hja, n1, finalCount.symm.trans hn1, hlt1, hr1⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n1, hn1, hlt1, hr1⟩)
      · exact ⟨n_s, finalCount.trans hn_s, hlt_s, finalSelected⟩
      · exact ⟨n1, finalCount.trans hn1, hlt1, by rw [finalOther j hne]; exact hr1⟩
  have hrid : slotRecordId at_ finalRow = nm := by simp [slotRecordId, nm, finalRow, hr'_gen]
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm := fun j rj hja _ heq =>
    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hthl : toHostLog (l ++ [.host he]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hnames' : ∀ n, n ∈ names (toHostLog (l ++ [.host he])) ↔ n ∈ names (toHostLog l) := by
    intro n; rw [hthl, TcpLayerTopHandshakeHostLog.names_append]
    simp only [names, he, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h1 => h1.elim id (fun h2 => by rw [h2]; exact hrm_old.in_names), Or.inl⟩
  have hostSuffix : toHostLog (l ++ [.host he]) = toHostLog l ++
      ([⟨some pair', none, .entry (.received rx more)⟩] : List (Tagged Msg)).map (HostEv.conn nm) :=
    hthl
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) n r0 c0 :=
    fun _ _ _ different matched =>
      TcpLayerTopCloseHelpers.rmi_other_slot (laws := laws) different hostSuffix matched
  have hrm_other_back : ∀ n r0 c0, n ≠ nm →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 :=
    fun _ _ _ different matched =>
      TcpLayerTopCloseHelpers.rmi_other_slot_back (laws := laws) different hostSuffix matched
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s2 cs' (l ++ [.host he]) j rj c0 →
      (at_ = j ∧ finalRow = rj ∧ inc' = c0) ∨ (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0) := by
    clear *- hslot2_cases hrid hslot_ne_nm hnames' hrm_other_back
    intro j rj c0 ⟨hsj, hne, hgl, hm⟩
    rcases (hslot2_cases j rj).mp hsj with ⟨sameSlot, sameRow⟩ | ⟨hja, hs_old⟩
    · have sameName : slotRecordId j rj = nm := by rw [← sameSlot, ← sameRow, hrid]
      rw [sameName] at hgl
      simp only [cs', ↓reduceIte, List.getLast?_append_of_ne_nil init (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hgl
      exact Or.inl ⟨sameSlot, sameRow, hgl⟩
    · have hnm_ne := hslot_ne_nm j rj hja hs_old
      have hnm_l := (hnames' _).mp hm.in_names
      simp only [cs', hnm_ne, hnm_l, ↓reduceIte] at hgl
      exact Or.inr ⟨hja, hs_old, hne, hgl, hrm_other_back _ _ _ hnm_ne hm⟩
  have reopenNoSynData : ∀ n ∈ names (toHostLog (l ++ [.host he])), ∀ c ∈ cs' n,
      ∀ y m, (c.start = .reopened ∧
        c.carried.getLast? = some (.entry (.received y m))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro n hn c0 hc0 y m hcar
    have hn_l := (hnames' n).mp hn
    by_cases hnn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with h1 | rfl
      · exact hrows.reopen_no_syn_data nm hn_l c0 (by rw [hcs_nm]; exact List.mem_append_left _ h1) y m hcar
      · exact hrows.reopen_no_syn_data nm hn_l inc (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)) y m hcar
    · simp only [cs', hnn, hn_l, ↓reduceIte] at hc0
      exact hrows.reopen_no_syn_data n hn_l c0 hc0 y m hcar
  have listenStartClean : ∀ n ∈ names (toHostLog (l ++ [.host he])), ∀ c ∈ cs' n,
      nextStart c.toConn = .listen → proj (entries (startPrefix c.agreed c.log)) = [] := by
    intro n hn c0 hc0 next
    have named := (hnames' n).mp hn
    by_cases same : n = nm
    · subst n
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with prior | rfl
      · exact hrows.listen_start_clean nm named c0
          (by rw [hcs_nm]; exact List.mem_append_left _ prior) next
      · have proto : inc'.toConn.proto = [.received rx] := hproto'
        simp [nextStart, proto, rx] at next
    · simp only [cs', same, named, ↓reduceIte] at hc0
      exact hrows.listen_start_clean n named c0 hc0 next
  have allSynsWindowScale : ∀ n ∈ names (toHostLog (l ++ [.host he])), ∀ c ∈ cs' n,
      crossingSyns c.proto = false →
      (∀ a ∈ ourSyns c.proto, ∀ b ∈ ourSyns c.proto, a.wsValues.isEmpty = b.wsValues.isEmpty) ∧
      (∀ a ∈ peerSyns c.proto, ∀ b ∈ peerSyns c.proto, a.wsValues.isEmpty = b.wsValues.isEmpty) := by
    intro n hn c0 hc0 hnc
    have hn_l := (hnames' n).mp hn
    by_cases hnn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with h1 | rfl
      · exact hrows.all_syns_ws nm hn_l c0 (by rw [hcs_nm]; exact List.mem_append_left _ h1) hnc
      · have emptySent : ourSyns inc'.proto = [] := by rw [hproto']; rfl
        have peer : peerSyns inc'.proto = [seg] := by
          rw [hproto']
          have rxSeg : rx.seg = seg := rfl
          have initial : rx.seg.isInitialSyn = true := by
            rw [rxSeg]
            simp [Segment.isInitialSyn, Segment.isSyn, hsyn, hrst, hack]
          have notAck : rx.seg.isSynAck = false := by
            rw [rxSeg]
            simp [Segment.isSynAck, Segment.isSyn, hsyn, hrst, hack]
          simp only [rxSeg] at initial notAck
          have action : rx.d.action = .process := rfl
          simp [peerSyns, withPrefix, withPrefixAux, rxs, Event.rx?,
            initial, notAck, rxSeg, action]
        constructor
        · intro sent member
          rw [emptySent] at member
          cases member
        · intro first firstMember second secondMember
          rw [peer, List.mem_singleton] at firstMember secondMember
          rw [firstMember, secondMember]
    · simp only [cs', hnn, hn_l, ↓reduceIte] at hc0
      exact hrows.all_syns_ws n hn_l c0 hc0 hnc
  have hrows' : RowsInv mem laws config key s2 cs' (l ++ [.host he]) :=
    { count_ok := by obtain ⟨n0, h1, h2⟩ := hrows.count_ok; exact ⟨n0, finalCount.trans h1, h2⟩
      gen_mono := fun j rj g hsj hmem => by
        have hmem_l := (hnames' _).mp hmem
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · rw [hr'_gen]; exact hrows.gen_mono at_ row g hslot hmem_l
        · exact hrows.gen_mono j rj g hs_old hmem_l
      cold_mask_sound := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hcms'
        · exact hrows.cold_mask_sound j rj hs_old
      live_no_reset := fun j rj hsj hne => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hr'_rst
        · exact hrows.live_no_reset j rj hs_old hne
      live_no_close_report := fun j rj hsj hne => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hr'_rep_cl
        · exact hrows.live_no_close_report j rj hs_old hne
      est_fin_none := fun j rj hsj established => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · rw [hr'_st] at established; cases established
        · exact hrows.est_fin_none j rj hs_old established
      est_recv_fin := fun j rj hsj established => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · rw [hr'_st] at established; cases established
        · exact hrows.est_recv_fin j rj hs_old established
      rx_shift_eq := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hr'_rxsh
        · exact hrows.rx_shift_eq j rj hs_old
      pre_sync_clean := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rw [hr'_st] at h <;> cases h
        · exact hrows.pre_sync_clean j rj hs_old
      send_max_le_buf := fun j rj hsj hft => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hr'_smax
        · exact hrows.send_max_le_buf j rj hs_old hft
      retrans_limits_wf := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, prior⟩
        · exact retransLimits
        · exact hrows.retrans_limits_wf j rj prior
      ts_offset_sync := fun j rj hsj hft => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, prior⟩
        · dsimp only [finalRow]
          rw [hr'_ends]
          exact offsetValue
        · exact hrows.ts_offset_sync j rj prior hft
      receive_shift_sync := fun j rj hsj hft => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, prior⟩
        · dsimp only [finalRow]
          rw [hr'_st]
          cases scaling : row'.agreed.scaling <;>
            simpa only [scaling] using receiveShift
        · exact hrows.receive_shift_sync j rj prior hft
      syn_una_iss_sync := fun j rj hsj hft => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · have seated : finalRow.send.una = finalRow.send.iss := by
            obtain ⟨actual, accepted, -, -, -, -, -, -, -, -, -, -, -, -, iss, una, -⟩ :=
              accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst
                (bufLaw laws) { row with now := eff } decoded.options.mss
                decoded.options.window_scale decoded.options.sack_permitted sg ends eff
            rw [hacc] at accepted
            have same : row' = actual := ok_inj accepted
            change row'.send.una = row'.send.iss
            rw [same]
            exact una.trans iss.symm
          exact ⟨fun _ => seated, fun _ => Or.inr (Or.inl hr'_st)⟩
        · exact hrows.syn_una_iss_sync j rj hs_old hft
      reopen_no_syn_data := reopenNoSynData
      listen_start_clean := listenStartClean
      all_syns_ws := allSynsWindowScale
      slot_wf := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hs_old⟩
        · have noClosed : finalRow.state ≠ .Closed := fun closed => by rw [hr'_st] at closed; cases closed
          have noListen : finalRow.state ≠ .Listen := fun listen => by rw [hr'_st] at listen; cases listen
          refine ⟨hring_r', hring_s', hrb_len', hsb_len', her_len', hsk_len', hsk_inv', her_inv',
            had', hch', hka_b', hut_b', hidle_iff',
            fun hcl => (noClosed hcl).elim, fun hl => (noListen hl).elim, fun _ => ?_⟩
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29⟩ := hft_wf'
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
            a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
            inc', by rw [hrid]; simp [cs'], (by simpa only [hrid] using matchedFinalRow), by rw [hr'_gen]; exact hgen_pos⟩
        · have hw := hrows.slot_wf j rj hs_old
          have hnm_ne := hslot_ne_nm j rj hja hs_old
          refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
          · intro hl
            obtain ⟨hwk, c0, hgl, hm, hg⟩ := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
            exact ⟨hwk, c0, by simp [cs', hnm_ne, hm.in_names, hgl], hrm_other _ _ _ hnm_ne hm, hg⟩
          · intro hft
            obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
                a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hgl, hm, hg⟩ :=
              hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
              c0, by simp [cs', hnm_ne, hm.in_names, hgl], hrm_other _ _ _ hnm_ne hm, hg⟩
      closed_inc_ended := fun n hn c0 hc0 hnot => by
        have hn_l := (hnames' n).mp hn
        have hc_old : c0 ∈ cs n := by
          by_cases hnn : n = nm
          · subst n
            simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with h1 | rfl
            · rw [hcs_nm]; exact List.mem_append_left _ h1
            · apply False.elim
              apply hnot
              refine ⟨at_, finalRow, (hslot2_cases at_ finalRow).mpr (Or.inl ⟨rfl, rfl⟩),
                ?_, hrid, matchedFinalRow⟩
              rw [hr'_st]
              intro impossible
              cases impossible
          · simp only [cs', hnn, hn_l, ↓reduceIte] at hc0; exact hc0
        have hnot_old : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨j, rj, hsj, hne_cl, hid, hrmj⟩
          by_cases hja : j = at_
          · subst hja
            have rj_eq : rj = row := by
              obtain ⟨_, _, _, h1⟩ := hsj; exact Option.some.inj (ok_inj (h1.symm.trans hrow_at))
            subst rj_eq
            have hn_eq : n = nm := hid.symm
            subst hn_eq
            simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with h1 | rfl
            · have hlk := hrec_nm.2.1
              have := ended_of_mem_init_linked init inc hlk c0 h1
              rw [hrmj.not_ended] at this; cases this
            · have differentLength : inc'.own.length ≠ inc.own.length := by simp [inc']
              have incarnationEq : inc' = inc := by
                rw [hcs_nm] at hc_old
                rcases List.mem_append.mp hc_old with previous | last
                · have endedOld := ended_of_mem_init_linked init inc hrec_nm.2.1 inc' previous
                  rw [hrmj.not_ended] at endedOld
                  cases endedOld
                · exact List.mem_singleton.mp last
              exact differentLength (congrArg (fun z : Inc Msg => z.own.length) incarnationEq)
          · have hnm_ne := hslot_ne_nm j rj hja hsj
            rw [hid] at hnm_ne
            exact hnot ⟨j, rj, (hslot2_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne_cl, hid,
              hrm_other n rj c0 hnm_ne hrmj⟩
        obtain ⟨ended, endpointTrace, -⟩ := hrows.closed_inc_ended n hn_l c0 hc_old hnot_old
        refine ⟨ended, endpointTrace, fun recoverable => ?_⟩
        exact TcpLayerTopCloseHelpers.closed_inc_ack_of_recoverable hreads'
          (reopenNoSynData n hn) (listenStartClean n hn)
          (allSynsWindowScale n hn c0 hc0)
          (fun e member t time => by
            rw [← hclk_inv'.clock_eq]
            exact hclk_inv'.host_time_le e member t time)
          recoverable hn hc0 ended
      unique_tcb := fun i j r1 r2 hij hs1 hs2 hft1 hft2 => by
        have hno_match_ends : ∀ k rk, SlotSome mem s k rk → HasFourTuple rk.state → rk.ends ≠ ends := by
          intro k rk hsk hftk heq
          apply hml.2 k rk hsk
          refine ⟨hftk, by rw [heq, hhel], by rw [heq, hher], ?_⟩
          rw [heq, hhen]; cases net <;> simp [swapNet]
        rcases (hslot2_cases i r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1'⟩ <;>
        rcases (hslot2_cases j r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2'⟩
        · exact False.elim (hij rfl)
        · rw [hr'_ends]; exact (hno_match_ends j r2 hs2' hft2).symm
        · rw [hr'_ends]; exact hno_match_ends i r1 hs1' hft1
        · exact hrows.unique_tcb i j r1 r2 hij hs1' hs2' hft1 hft2
      unique_listen := fun i j r1 r2 hij hs1 hs2 hl1 hl2 hp => by
        rcases (hslot2_cases i r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1'⟩ <;>
        rcases (hslot2_cases j r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2'⟩
        · exact False.elim (hij rfl)
        · rw [hr'_st] at hl1; cases hl1
        · rw [hr'_st] at hl2; cases hl2
        · exact hrows.unique_listen i j r1 r2 hij hs1' hs2' hl1 hl2 hp
      reopen_saved_sync := fun j rj c0 ha hftw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hja, ha0⟩
        · rw [hnb_row'.2.2.2.2.2.2.2.2.2.1] at hftw; cases hftw
        · have h0 := hrows.reopen_saved_sync j rj c0 ha0 hftw
          have hnm_ne := hslot_ne_nm j rj hja ha0.1
          have hnm_l := (hnames' _).mp (hrm_other _ _ _ hnm_ne ha0.2.2.2).in_names
          simpa [cs', hnm_ne, hnm_l] using h0 }
  have hnb' := listen_syn_not_before hnb (by rw [finalClock]; exact hclk_le)
    hact_cases hslot2_cases hr'_st hnb_row'
  have hdue' : DueInv mem laws s2 cs' (l ++ [.host he]) :=
    dueInv_after_listen_syn hdue hact_cases hslot2_cases hr'_owes hr'_rst
      matchedFinalRow.no_pending_obl hproto' (needsAck_listen_syn agreed' rx rfl rfl)
      finalClock hclk_le finalReports
      (by
        obtain ⟨actual, accepted, -, -, -, -, -, -, -, -, -, -, -, -, -, una, -, maxEq, -⟩ :=
          accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            (bufLaw laws) { row with now := eff } decoded.options.mss
            decoded.options.window_scale decoded.options.sack_permitted sg ends eff
        rw [hacc] at accepted
        have same : row' = actual := ok_inj accepted
        change row'.send.una = row'.send.max
        rw [same]
        exact una.trans maxEq.symm)
  have hRel2 : TcpTopRel mem laws config key s2 (l ++ [.host he]) (h ++ xs) :=
    ⟨hkept', hclk_inv', hqueue', ⟨cs', hreads', hrows', hnb', hdue'⟩,
      hRel.no_wire_close.appendCalls (NoWireClose.conn (by intro _ equal; cases equal)), hRel.no_rtt_cleared.appendCalls (NoRttClearLog.conn (by intro _ equal; cases equal)),
      hRel.open_first.appendCalls (NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal))⟩
  refine ⟨s2, [.host he], cs', harr, hRel2, hAt, hOnTime_of_rows hrows',
    ⟨hreads', hrows', hnb', hdue'⟩, ?_⟩
  refine ⟨row', sg, ends, eff, ts_off, init, inc, inc', rx, more, hacc, finalCount, finalOther,
    finalSelected, hcs_nm, by simp [cs', nm], ?_, hent_ok, hls.2.2.1, ?_, hproto',
    ⟨Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) hclk_le, hr'_now⟩,
    accept_syn_send_mss_ne_zero _ _ _ _ _ _ _ _ _ sg ends eff hacc
      (by rw [hsg_stamps, Option.isSome_map]; exact usableMss)⟩
  · intro n different named
    simp [cs', nm, different, named]
  · show entries (inc.carried ++ (inc.own ++ [.entry (.received rx more)])) = _
    rw [← List.append_assoc, entries_append_ev]
    rfl

theorem arrive_transport_listen_syn {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hrst : seg.header.flags.rst = false)
    (hack : seg.header.flags.ack = false)
    (hsyn : seg.header.flags.syn = true)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hmss_oc : TcpProtoSpec.OptionChoice seg.mssValues (decoded.options.mss.map (·.val)))
    (hws_oc : TcpProtoSpec.OptionChoice seg.wsValues (decoded.options.window_scale.map (·.val)))
    (hts_oc : TcpProtoSpec.OptionChoice seg.tsValues
      (decoded.options.timestamps.map fun ts => (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)))
    (hsp_oc : TcpSegmentRfc.isYes decoded.options.sack_permitted = seg.hasSackPermitted)
    (hsegIn_bytes : segIn.bytes = tcpOcts bytes.val)
    (hsegIn_loc : segIn.ip.localAddress = tcpToAddr dstA)
    (hsegIn_opts : segIn.ip.ipOptions = [])
    (hsourceMatch : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hsegIn_ret : segIn.facts.returnRoute = none)
    (hdisc_false : TcpProtoSpec.discardsSyn
      ({ segment := seg, broadcastDestination := segIn.facts.broadcastDestination,
         sourceValid := segIn.facts.sourceValid, more := segIn.facts.more,
         ce := segIn.facts.ce, returnRoute := segIn.facts.returnRoute,
         sourceUnspecified := unspecifiedSource (tcpToAddr srcA) } : TcpProtoSpec.Arrival) = false)
    (hnotGroup : segIn.facts.broadcastDestination = false)
    (hloc_grp_false : (netSwap (netOf net)).localGroup = false)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (usableMss : ListenSynMssUsable row decoded)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := hRel.witness
  exact (arrive_transport_listen_syn_with_records now proto dg srcA dstA net bytes syns ce
    segIn decoded seg at_ row hRel hnet_of hdec hign hfind hslot hlis hrst hack hsyn hrec_raw
    hseg_hdr hmss_oc hws_oc hts_oc hsp_oc hsegIn_bytes hsegIn_loc hsegIn_opts hsourceMatch
    hsegIn_ret hdisc_false hnotGroup hloc_grp_false hbelow_eq usableMss htake_arr
    (cs := cs) ⟨reads, rows, notBefore, due⟩).arriveObl

end TcpLayerTopHandshakeArriveListenSyn
