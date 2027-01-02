import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Scoreboard

/-! # The SYN-SENT SYN,ACK through the generic producer (`TcpLayerTopHandshakeSynSentEstStep`)

The row parts the SYN,ACK steps change (`synAckChanged`, the bare segment;
`synAckTextChanged` with text, URG or FIN), the fields whose log reads the
received entry under the swapped Agreed keeps (`synAckKept`), and what is
left to the case: `synAckNeeds`, by evaluation (no group of log observers is
named: `synAckKept` lists the kept fields one by one). `synAck_rowMatchesInc`
concludes the match of the ESTABLISHED (or CLOSE-WAIT) row from those.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentEstStep

/-- The parts a bare SYN,ACK changes (`SynAckRowFacts` and the receive side
of the bare case). -/
def synAckChanged : List Part :=
  [.state, .agreed, .sendUna, .sendNext, .sendWindow, .sendTaken, .sendEdge, .sendWl,
    .sendMaxWindow,
    .recvNext, .recvEdge, .recvIrs, .recvUrgent, .recvColdUrgent, .recvColdTs,
    .tsRecent, .lastAckSent, .ackOwed, .rxAckWindow, .congestion, .repair, .karn, .rtt,
    .retransState, .timersRetransmit, .lastHeard, .probesUnanswered, .keepAliveOwed,
    .keepAliveFrom, .probes]

/-- With text, URG or FIN the receive side moves too. -/
def synAckTextChanged : List Part :=
  synAckChanged ++ [.recvBuffer, .recvEarly, .recvFin, .recvColdFin, .recvUnack, .timersAck,
    .recvColdLast]

/-- The fields whose log reads a received SYN,ACK under the swapped Agreed keeps. -/
def synAckKept : List Fld :=
  [.in_names, .not_ended, .not_awaiting_rst, .not_pending_abort, .no_abort_call, .path_room,
    .our_syns_ws, .settings_sync, .settings_reads, .pair_eq, .listening_eq, .state_sync,
    .fin_called_iff, .fin_sent_iff, .urgent_sync, .sent_le_now, .orphan_release, .invalid_ack_sync,
    .passive_binding_sync, .release_orphaned]

/-- What the case proves itself. -/
def synAckNeeds (changed : List Part) (s' : conn.State) : List Fld :=
  Fld.all.filter (Fld.Needs changed [] synAckKept true .SynSent s')

/-- The fields proved by the bare case. -/
theorem synAckNeeds_bare :
    synAckNeeds synAckChanged .Established =
      [.no_owed_rst, .no_pending_obl, .phase_eq, .agreed_scaling_sync, .agreed_sack_sync,
        .repair_sack_sync, .live_sync, .snd_sync, .edge_sync,
        .rcv_sync, .window_offered, .rx_ack_window_sync, .rx_urgent_sync, .agreed_sync, .ts_sync, .cong_sync,
        .cubic_sync, .ecn_sync, .owed_sync, .receive_mss_ok, .device_mss_sync, .smss_le_send_mss, .alive_sync, .ack_allowance_sync,
        .ack_owed_read, .ack_timer_unacked, .retrans_sync, .window_probe_sync,
        .rto_sync, .retrans_timer_ge_lastSend,
        .last_send_rto, .karn_sync, .sent_before, .written_eq, .send_buf_bytes,
        .recv_buf_bytes, .recv_early_bytes, .early_above_next, .kept_fin_backed,
        .rx_urgent_floor, .crossing_offers, .early_fin_below_edge, .syn_ack_ts_stamps,
        .unacked_rx_le, .stream_closed, .early_last_newest, .ka_owed_rxs_due] := by
  decide

/-- Text and FIN require the same fields as the bare case. -/
theorem synAckNeeds_text (s' : conn.State) (hs' : s' = .Established ∨ s' = .CloseWait) :
    synAckNeeds synAckTextChanged s' = synAckNeeds synAckChanged .Established := by
  rcases hs' with rfl | rfl <;> decide

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The match of the row a SYN-SENT SYN,ACK leaves, from the old match, the
parts the steps keep, the record's start and pair, the kept log reads, the
acknowledged SYN, and the fields `synAckNeeds` lists. -/
theorem synAck_rowMatchesInc {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynSent)
    (hst' : row'.state = .Established ∨ row'.state = .CloseWait)
    (hrow : ∀ p, p ∉ synAckTextChanged → p.Same row row')
    (hsame : inc'.start = inc.start ∧ inc'.pair = inc.pair)
    (hkept : ∀ f ∈ synAckKept, FieldKept deviceMtu f nm l l' inc inc')
    (hack : row'.send.iss.val < row'.send.una.val ∧ row'.send.una.val ≤ row'.send.max.val)
    (hrest : ∀ f ∈ synAckNeeds synAckChanged .Established, f.holds deviceMtu lwB lwE l' nm row' inc') :
    RowMatchesInc deviceMtu lwB lwE l' nm row' inc' := by
  refine rowMatchesInc_step hm synAckTextChanged hrow hsame [] (fun _ h => absurd h List.not_mem_nil)
    synAckKept hkept true (fun _ => hack) ?_
  intro f hf
  refine hrest f ?_
  rw [← synAckNeeds_text row'.state hst', synAckNeeds, List.mem_filter]
  exact ⟨Fld.mem_all f, by rw [hst] at hf; exact hf⟩

end

end TcpLayerTopHandshakeSynSentEstStep

#print axioms TcpLayerTopHandshakeSynSentEstStep.synAck_rowMatchesInc
#print axioms TcpLayerTopHandshakeSynSentEstStep.synAckNeeds_bare
