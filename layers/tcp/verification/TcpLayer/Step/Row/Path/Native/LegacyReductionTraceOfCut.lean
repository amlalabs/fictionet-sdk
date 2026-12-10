import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.CongestionLeSmssCap
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.PathMtuSpec
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Path.Native.CapAfterWrite
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowPath TcpLayerTopHandshakeIcmpSpecs

set_option autoImplicit false

namespace TcpLayerTopRowPathNative

/-- SMSS set by the agreement: a send MSS cut by the learned path, less 12
when the row uses Timestamps afterwards and 0 otherwise. -/
theorem agree_cmss {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {c c' : conn.Conn Bf Rn} (mss : Option U16) (ws : Option U8)
    (stamps : Option (U32 × U32)) (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (offered_shift : U8) (hof : offered_shift.val ≤ 14)
    (h : arrive.Conn.agree bR bM eR eM c mss ws stamps sack_perm offered_shift = ok c') :
    ∃ x o : Nat, c'.congestion.mss.val = min x c.send_cold.path_mss.val - o ∧
      rowOptions c' ≤ o ∧ o ≤ 12 := by
  obtain ⟨c'', run, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    cmss, -⟩ := TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM c mss ws stamps sack_perm
      offered_shift hof
  rw [h] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  obtain ⟨send, off, on⟩ := TcpLayerTier1.agree_parts bR bM eR eM c mss ws stamps sack_perm
    offered_shift c' h
  have hv := TcpLayerTier1.send_mss_for_val bR bM eR eM c mss stamps.isSome _ send
  refine ⟨min (TcpLayerTier1.peerSendMss c.incarnation.ends.network mss)
      c.incarnation.agreed.receive_mss.val,
    if TcpLayerUser.connSynTimestampOffer c && stamps.isSome then 12 else 0, ?_, ?_, ?_⟩
  · rw [cmss]; exact hv
  · unfold rowOptions
    cases hoff : TcpLayerUser.connSynTimestampOffer c
    · rw [(off hoff).1]; simp
    · cases hst : stamps with
      | none => rw [(on hoff).1 hst]; simp
      | some p =>
        obtain ⟨tv, te⟩ := p
        rw [((on hoff).2 tv te hst).1]; simp
  · split <;> decide

/-- The path facts across the agreement: SMSS set anew from the learned path
(`agree_cmss`), the learned path and the log's path limit kept. -/
theorem RowPathCong.of_agreed {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowPathCong row inc)
    (st : HasFourTuple row'.state → row'.state ≠ .TimeWait →
      HasFourTuple row.state ∧ row.state ≠ .TimeWait)
    (en : row'.ends.network = row.ends.network)
    (pm : row'.send_cold.path_mss = row.send_cold.path_mss)
    (x o : Nat) (hcm : row'.congestion.mss.val = min x row.send_cold.path_mss.val - o)
    (ho : rowOptions row' ≤ o) (h12 : o ≤ 12)
    (pl : ∀ cfg, pathLimit cfg inc'.proto = pathLimit cfg inc.proto) : RowPathCong row' inc' :=
  h.of_mss st en pm (fun four live _ => by
    have fl := h.path_floor12 (st four live).1 (st four live).2
    rw [pm]
    exact fits_of_cut x _ o _ _ hcm ho h12 fl) pl

/-- A strict native SMSS cut is sufficient to log the selected IPv4 legacy path reduction. -/
theorem legacy_reduction_trace_of_cut {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn Bf Rn}
    {inc : Inc Msg} {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {reopened : Bool}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (matched : RowMatchesInc lwB lwE l nm row inc) (path : RowPathCong row inc)
    (four : HasFourTuple row.state) (liveRow : row.state ≠ .TimeWait)
    (establishedRow : established inc.agreed inc.proto = true)
    (networkRead : network inc.pair = some net)
    (ipv4Row : quotedNetworkIpv6 row.ends.network = false)
    (t : Nat) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (total ihl : U16)
    (run : icmp.Conn.path_mtu bR bM eR eM row 0#u32 total ihl = ok after)
    (cut : after.congestion.mss.val < row.congestion.mss.val)
    (before : EndpointTraceUntimed (tcpLocalConfigOf rb) key net tolPpm cfg inc.agreed (entries inc.log) reopened (cookie := inc.own.any Ev.isRebuilt))
    (pending : NoPendingEndpointObligations cfg inc.agreed (entries inc.log) reopened (cookie := inc.own.any Ev.isRebuilt))
    (time : ∀ entry ∈ entries inc.log, entry.time ≤ t)
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg false = ok (.TooBig 0#u32))
    (ipv4 : (tcpErroredOf e).ipv6 = false)
    (protocol : (tcpErroredOf e).protocol = 6)
    (flight : (tcpErroredOf e).seqInFlight inc.agreed inc.proto = true)
    (header : 4 ≤ (tcpErroredOf e).originalHeader.length)
    (totalRead : total.val = be16At (tcpErroredOf e).originalHeader 2)
    (live : ended inc.proto = false)
    (reset : awaitingRstClose inc.proto = false)
    (abort : pendingAbort inc.agreed inc.proto = false)
    (fin : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false)
    (tw : timeWait inc.agreed inc.proto = true → t < twAnchor inc.agreed inc.proto + 2 * mslMs) :
    ∃ reported : U32,
      icmp.plateau_below (legacyPathMtuInput row total ihl) = ok reported ∧
      PathMtuWrite row after reported.val 20 (rowOptions row) ∧
      let appended := entries inc.log ++ [.icmp t (tcpErroredOf e), .wire (.pathMtuReduced t (reported.val - 20))]
      EndpointTraceUntimed (tcpLocalConfigOf rb) key net tolPpm cfg inc.agreed appended reopened (cookie := inc.own.any Ev.isRebuilt) ∧
      NoPendingEndpointObligations cfg inc.agreed appended reopened (cookie := inc.own.any Ev.isRebuilt) :=
  legacy_reduction_trace_of_path_update rb key matched path four liveRow networkRead ipv4Row t e msg
    total ihl run (Or.inl ⟨establishedRow, cut⟩) before pending time message bounds reading ipv4 protocol
    flight header totalRead live reset abort fin tw

#print axioms agree_cmss
#print axioms RowPathCong.of_agreed
end TcpLayerTopRowPathNative
