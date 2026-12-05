import RfcFormTcpReading
import RfcFormTcpHeldReadings
import TcpProtoSpec.WireRoundTrip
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopInv

/-- The octet our FIN still takes past SND.MAX: 1 until the FIN has gone (`Fin::Sent`), then 0.
`RowsInv.slot_wf` keeps SND.MAX - SND.UNA plus it within 2^30 + 2, so the FIN sent last at
SND.MAX still ends within 2^30 + 2 of SND.UNA. -/
def finRoom : conn.Fin → Nat
  | .Sent _ => 0
  | _ => 1

/-- Where our send sequence space ends: the end of the queued text, plus our FIN's octet until
the FIN is acknowledged (`Fin::None` and `Fin::Queued` count it: a CLOSE may still queue it).
`Conn::send` refuses text once SND.UNA + capacity + 4 reaches `LIMIT` (user.rs), so this end
stays 3 below `LIMIT` (`RowsInv.slot_wf`): no position a segment takes reaches `LIMIT`. -/
def sendEnd {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  textStart row + row.send_buffer.len.val +
    (match row.send.fin with
     | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0
     | _ => 1)

/-- `sendEnd` reads only the send variables and the send queue. -/
theorem sendEnd_congr {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (hs : row'.send = row.send)
    (hb : row'.send_buffer = row.send_buffer) : sendEnd row' = sendEnd row := by
  unfold sendEnd textStart; rw [hs, hb]

/-- CLOSE queuing the FIN keeps `sendEnd`: both `Fin::None` and `Fin::Queued` count the FIN's octet. -/
theorem sendEnd_fin_queued {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (hf : row.send.fin = .None)
    (hf' : row'.send.fin = .Queued) (hu : row'.send.una = row.send.una)
    (hi : row'.send.iss = row.send.iss) (hb : row'.send_buffer = row.send_buffer) :
    sendEnd row' = sendEnd row := by
  unfold sendEnd textStart; rw [hf, hf', hu, hi, hb]

/-- One ISN cycle of headroom while the ISS is still due (`Isn::Due`): seating it (`seat_syn_iss`,
lib.rs) moves SND.UNA, SND.MAX and the queue's start up by less than `CYCLE`, and
`Conn::send_past_limit` (user.rs) keeps `CYCLE` of room on every SEND. -/
def isnRoom {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  match row.incarnation.isn with
  | .Due => seq.CYCLE.val
  | .Seated => 0

theorem isnRoom_congr {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (h : row'.incarnation.isn = row.incarnation.isn) : isnRoom row' = isnRoom row := by
  unfold isnRoom; rw [h]

theorem isnRoom_le {Bf Rn : Type} (row : conn.Conn Bf Rn) : isnRoom row ≤ seq.CYCLE.val := by
  unfold isnRoom; split <;> omega

/-- Seating the ISS (`seat_syn_iss`, lib.rs) keeps the `slot_wf` send-space clause: the queue's start moves
from ISS + 1 to start + 1, less than CYCLE higher, and the CYCLE of headroom kept while the ISS was due
is dropped. -/
theorem sendCeil_seat {Bf Rn : Type} {row seated : conn.Conn Bf Rn} {start : U64}
    (hce : sendEnd row + 3 + isnRoom row ≤ seq.LIMIT.val)
    (hDue : row.incarnation.isn = conn.Isn.Due) (hiss : seq.CYCLE.val ≤ row.send.iss.val)
    (hUnaIss : row.send.una = row.send.iss)
    (hStartCy : start.val < seq.CYCLE.val + seq.CYCLE.val)
    (hS : seated.incarnation.isn = conn.Isn.Seated) (hbuf : seated.send_buffer = row.send_buffer)
    (hfin : seated.send.fin = row.send.fin) (huna : seated.send.una = start)
    (hiss' : seated.send.iss = start) (hNotSent : ∀ at', row.send.fin = conn.Fin.Sent at' → False) :
    sendEnd seated + 3 + isnRoom seated ≤ seq.LIMIT.val := by
  have hR : isnRoom row = seq.CYCLE.val := by unfold isnRoom; rw [hDue]
  have hS0 : isnRoom seated = 0 := by unfold isnRoom; rw [hS]
  rw [hS0]; rw [hR] at hce
  unfold sendEnd textStart at hce ⊢
  rw [hbuf, hfin, huna, hiss']
  rw [hUnaIss] at hce
  cases hf : row.send.fin with
  | Sent at' => exact (hNotSent at' hf).elim
  | None => simp only [hf] at hce ⊢; omega
  | Queued => simp only [hf] at hce ⊢; omega

/-- The `slot_wf` send-space clauses across a step that keeps the send variables and the ISN state and
does not grow the send queue. -/
theorem slotSpan_of_eqs {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (h : row.send.max.val - row.send.una.val + finRoom row.send.fin ≤ 1073741826 ∧
      sendEnd row + 3 + isnRoom row ≤ seq.LIMIT.val)
    (hs : row'.send = row.send) (hb : row'.send_buffer.len.val ≤ row.send_buffer.len.val)
    (hi : row'.incarnation.isn = row.incarnation.isn) :
    row'.send.max.val - row'.send.una.val + finRoom row'.send.fin ≤ 1073741826 ∧
      sendEnd row' + 3 + isnRoom row' ≤ seq.LIMIT.val := by
  refine ⟨by rw [hs]; exact h.1, ?_⟩
  have h2 := h.2
  rw [isnRoom_congr hi]
  unfold sendEnd textStart at h2 ⊢
  rw [hs]
  omega

/-- Convert translated `conn.Ends` to `TcpProtoSpec.Lookup.Pair Address`. -/
def endsToPair (e : conn.Ends) : Lookup.Pair AddressesRoutes.Address :=
  let (la, ra) : AddressesRoutes.Address × AddressesRoutes.Address :=
    match e.network with
    | .V4 l r => (.v4 l.bv, .v4 r.bv)
    | .V6 l r => (.v6 l.bv, .v6 r.bv)
  ⟨⟨la, UInt16.ofNat e.local_port.val⟩, ⟨ra, UInt16.ofNat e.remote_port.val⟩⟩

/-- Row's `Owed` entry matches a queued `HostCalls.QueuedReply` entry. -/
def OwedItemMatches (o : Owed) (entry : QueuedReply) : Prop :=
  let src := match o.ends.network with
    | .V4 l _ => AddressesRoutes.Address.v4 l.bv
    | .V6 l _ => AddressesRoutes.Address.v6 l.bv
  let dst := match o.ends.network with
    | .V4 _ r => AddressesRoutes.Address.v4 r.bv
    | .V6 _ r => AddressesRoutes.Address.v6 r.bv
  let net := match o.ends.network with
    | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
    | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
  match entry with
  | .reply a seg bs =>
      a.destination = src ∧ a.source = dst ∧
      o.tos = 0#u8 ∧ o.hop_limit = none ∧
      seg.header.srcPort = UInt16.ofNat o.ends.local_port.val ∧
      seg.header.dstPort = UInt16.ofNat o.ends.remote_port.val ∧
      seg.header.seq = UInt32.ofNat o.seq.val ∧
      seg.header.ack = UInt32.ofNat o.ack.val ∧
      seg.header.flags = Flags.ofNat o.flags.val ∧
      seg.header.window = 0 ∧
      seg.header.urgent = 0 ∧
      seg.data = [] ∧
      seg.options = (if o.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
      else []) ∧
      bs = TcpProtoSpec.WireRoundTrip.encode net seg ∧
      Encodes net seg bs
  | .conn src' dst' tx more =>
      src' = src ∧ dst' = dst ∧
      o.tos.val / 4 = more.diffserv ∧
      (∀ v, o.hop_limit = some v → v.val = more.ttl) ∧
      tx.seg.header.srcPort = UInt16.ofNat o.ends.local_port.val ∧
      tx.seg.header.dstPort = UInt16.ofNat o.ends.remote_port.val ∧
      tx.seg.header.seq = UInt32.ofNat o.seq.val ∧
      tx.seg.header.ack = UInt32.ofNat o.ack.val ∧
      tx.seg.header.flags = Flags.ofNat o.flags.val ∧
      tx.seg.header.window = 0 ∧
      tx.seg.header.urgent = 0 ∧
      tx.seg.data = [] ∧
      tx.seg.options = (if o.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
      else []) ∧
      tx.bytes = TcpProtoSpec.WireRoundTrip.encode net tx.seg ∧
      tx.dontFragment = true ∧
      tx.ect = ((o.tos.val % 4 == 2) || (o.tos.val % 4 == 1)) ∧
      Encodes net tx.seg tx.bytes

/-- The recorded clock and the selected ISS of a fresh connection. -/
def FreshIssSelected {B E : Type} (key : Std.Array U8 32#usize) (row : conn.Conn B E) : Prop :=
  let ends := row.incarnation.ends
  let net : Network := match ends.network with
    | .V4 s d => .ipv4 s.bv d.bv
    | .V6 s d => .ipv6 s.bv d.bv
  UInt32.ofNat row.incarnation.send.iss.val =
    UInt32.ofNat (250 * row.incarnation.isn_chosen_at.val +
      tcpIsnOffset key net (UInt16.ofNat ends.local_port.val) (UInt16.ofNat ends.remote_port.val))

theorem FreshIssSelected.frame {B E : Type} {key : Std.Array U8 32#usize} {row next : conn.Conn B E}
    (selected : FreshIssSelected key row)
    (ends : next.incarnation.ends = row.incarnation.ends)
    (iss : next.incarnation.send.iss = row.incarnation.send.iss)
    (clock : next.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at) :
    FreshIssSelected key next := by
  unfold FreshIssSelected at *
  rwa [ends, iss, clock]

/-- Full row <-> incarnation refinement map between a live row `row` (at record
ID `nm`) and its current `HostForm.Inc` incarnation `inc` across Phases 1–4. -/
structure RowMatchesInc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat)
    (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  in_names          : nm ∈ names (toHostLog l)
  not_ended         : ended inc.proto = false
  not_awaiting_rst  : awaitingRstClose inc.proto = false
  not_pending_abort : pendingAbort inc.agreed inc.proto = false
  no_abort_call     : (entries inc.log).any TcpProtoSpec.Entry.abortCall = false
  no_owed_rst       : ∀ o, TcpProtoSpec.Reply.rst o ∉ TcpProtoSpec.owedReplies inc.agreed inc.proto
  no_pending_obl    : TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc.agreed
    (entries inc.log) inc.start.isReopened
  sent_le_now       : ∀ t, row.now.val ≤ t → bytesSent inc.proto t = bytesSent inc.proto row.now.val
  pair_eq           : HasFourTuple row.state → endsToPair row.ends = inc.pair
  phase_eq          : phase inc.agreed inc.proto = rowPhase row
  listening_eq      : listening (entries inc.log) =
    (match row.state with | .Listen => true | _ => false)
  listen_sync       : row.state = .Listen →
    listens inc.log = true ∧
    listening (entries inc.log) = true ∧
    inc.proto = [] ∧
    awaitsAt nm (toHostLog l) =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ ∧
    (∀ e ∈ entries inc.log,
      match e with
      | .user _ (.openPassive la) => la = boundToAddr row.bound
      | .user _ .status => True
      | .user _ (.receive []) => True
      | .user _ c => c.isSetting = true
      | .refused _ (.openActive ..) _ => False
      | .refused _ _ _ => True
      | _ => False) ∧
    (∀ x ∈ (subLog nm (toHostLog l)).drop ((subLog nm (toHostLog l)).length - inc.own.length),
      x.pair = none)
  syn_sent_syns     : row.state = .SynSent →
    ∀ s ∈ TcpProtoSpec.ourSyns inc.proto,
      s.wsValues = [row.agreed.receive_shift.val] ∧
      (!s.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row ∧
      s.isEcnSetup = (match row.ecn.enabled with | .On => true | .Off => false) ∧
      s.isNonEcnSetup = (match row.ecn.enabled with | .Off => true | .On => false) ∧
      s.header.window.toNat = min (lwB.view row.recv_buffer.storage).length 65535 ∧
      s.hasSackPermitted = true
  syn_recv_passive  : row.state = .SynReceived →
    (TcpProtoSpec.passiveOpen inc.proto = true ↔
      (row.opened = conn.Opened.Passive ∨ row.reopen.from_tw = true))
  syn_recv_reopened : row.state = .SynReceived → inc.start = .reopened → row.reopen.from_tw = true
  syn_recv_not_resumed : row.state = .SynReceived → inc.start.isResumed = false
  syn_recv_listen_carried : row.state = .SynReceived → row.opened = conn.Opened.Passive →
    row.reopen.from_tw = false →
    let lc := listenCarried inc.agreed inc.log
    inc.start ≠ .reopened ∧
    listens lc = true ∧
    listening (entries lc) = true ∧
    proj (entries lc) = [] ∧
    awaitsAt nm (toHostLog l) =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ ∧
    (∀ e ∈ entries lc,
      match e with
      | .user _ (.openPassive la) => la = boundToAddr row.bound
      | .user _ .status => True
      | .user _ (.receive []) => True
      | .user _ c => c.isSetting = true
      | .refused _ (.openActive ..) _ => False
      | .refused _ _ _ => True
      | _ => False) ∧
    (∀ (Secret : Type) (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
        (a : TcpProtoSpec.Agreed),
      (cfgOf secret).timestampsForNew = tcpEndpointConfig.timestampsForNew →
      TcpProtoSpec.ValidTraceUntimed cfgOf secret net 0 a [] →
      (∀ l, boundToAddr row.bound = some l → net.localAddress = l) →
      EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig a (entries lc) false ∧
      NoPendingEndpointObligations tcpEndpointConfig a (entries lc) false)
  /-- Outside SYN-SENT, Window Scale is on exactly when the peer's initial SYN offered it, or,
  with no initial SYN of the peer in the log, when a SYN of the peer offered it
  (`peerWsOffered`); then the send shift is that offer clamped to 14 (RFC 7323 section 2.2,
  2.3). A Window Scale option only on a crossed `<SYN,ACK>` is not taken (arrive.rs
  `crossing_syn_ack`; rfc/tcp/DEVIATIONS.md). Timestamps are on only when a SYN of the peer
  carried them (RFC 7323 section 3.2). -/
  agreed_scaling_sync : HasFourTuple row.state → row.state ≠ .SynSent →
    (row.agreed.scaling = conn.Scaling.On ↔
      peerWsOffered (TcpProtoSpec.peerSyns inc.proto) = true) ∧
    (row.agreed.scaling = conn.Scaling.On →
      ∃ ps ∈ TcpProtoSpec.peerSyns inc.proto, ∃ sc ∈ ps.wsValues,
        row.agreed.send_shift.val = TcpProtoSpec.effectiveShift sc) ∧
    (row.agreed.stamps = conn.Stamps.On →
      (TcpProtoSpec.peerSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true)
  /-- Outside TIME-WAIT, SACK is on exactly when the peer's SYN permitted it
  (RFC 2018 section 2), and once this end has sent a SYN, one of its SYNs
  permitted it. -/
  agreed_sack_sync  : HasFourTuple row.state → row.state ≠ .SynSent → row.state ≠ .TimeWait →
    (row.agreed.sack = conn.Sack.On ↔
      (TcpProtoSpec.peerSyn inc.proto).any (fun r => r.seg.hasSackPermitted) = true) ∧
    (row.agreed.sack = conn.Sack.On → TcpProtoSpec.ourSyns inc.proto ≠ [] →
      (TcpProtoSpec.ourSyns inc.proto).any (·.hasSackPermitted) = true)
  /-- SACK repair is selected only when the connection negotiated SACK. -/
  repair_sack_sync : HasFourTuple row.state → row.congestion.repair = .Sack →
    row.agreed.sack = .On
  live_sync         : HasFourTuple row.state →
    connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true ∧
    (row.state = .SynSent → listens inc.log = false)
  state_sync        : HasFourTuple row.state →
    timeWait inc.agreed inc.proto = (match row.state with | .TimeWait => true | _ => false) ∧
    closing inc.agreed inc.proto = (match row.state with | .Closing => true | _ => false) ∧
    lastAck inc.agreed inc.proto = (match row.state with | .LastAck => true | _ => false) ∧
    ourFinAcked inc.agreed inc.proto =
      (match row.state with | .FinWait2 | .TimeWait => true | _ => false)
  fin_called_iff    : HasFourTuple row.state →
    (row.send.fin ≠ conn.Fin.None ↔ List.any (entries inc.log) TcpProtoSpec.Entry.closeCall = true)
  fin_in_closing    :
    (row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .Closing ∨
      row.state = .LastAck ∨ row.state = .TimeWait) →
    row.send.fin ≠ conn.Fin.None
  fin_sent_iff      : HasFourTuple row.state →
    (∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      ourFinSeq inc.proto = some (UInt32.ofNat at'.val)) ∧
    ((row.send.fin = conn.Fin.None ∨ row.send.fin = conn.Fin.Queued) →
      ourFinSeq inc.proto = none)
  snd_sync          : HasFourTuple row.state → row.send.iss.val < row.send.max.val →
    let st := sndState inc.agreed inc.proto
    st.iss = some (UInt32.ofNat row.send.iss.val) ∧
    st.una = UInt32.ofNat row.send.una.val ∧
    st.nxt = UInt32.ofNat row.send.max.val ∧
    st.synAcked = decide (row.send.iss.val < row.send.una.val) ∧
    st.maxWnd = row.send.max_window.val ∧
    (row.state ≠ .TimeWait →
      ∀ wl1 wl2 wnd, st.wnd = some (wl1, wl2, wnd) →
        wl1 = UInt32.ofNat row.send.wl1.val ∧
        wl2 = UInt32.ofNat row.send.wl2.val ∧
        st.effWnd = row.send.window.val) ∧
    (row.state ≠ .TimeWait → WndUnsetSync row.send.wl1 row.recv.irs row.send.wl2 row.send.iss
      (peerSyn inc.proto) st.wnd)
  unsent_syn_no_syns : HasFourTuple row.state → row.send.max.val = row.send.iss.val →
    TcpProtoSpec.ourSyns inc.proto = [] ∧
      row.send.max_window.val = (peerSyn inc.proto).elim 0 (fun r => peerWindow r.seg 0) ∧
      WndUnsetSync row.send.wl1 row.recv.irs row.send.wl2 row.send.iss (peerSyn inc.proto) none
  rcv_sync          : HasFourTuple row.state → row.state ≠ .SynSent →
    ∃ rs, receiveState inc.agreed inc.proto = some rs ∧
      rs.next = UInt32.ofNat row.recv.next.val ∧
      rs.finDone = row.recv.fin ∧
      (row.recv.fin = false → rs.fin = keptPeerFin row) ∧
      (peerFinSeq inc.agreed inc.proto).isSome = row.recv.fin ∧
      (∀ w ∈ sentAcks inc.agreed inc.proto, ∀ y,
        le32 (UInt32.ofNat row.recv.next.val) y = true →
        inRange32 w.1 w.2 y = true →
        inRange32 (UInt32.ofNat row.recv.next.val) (row.recv.edge.val - row.recv.next.val) y = true) ∧
      (∀ sa ∈ TcpProtoSpec.sentAcks inc.agreed inc.proto, ∀ w,
        TcpProtoSpec.remainingWindow (UInt32.ofNat row.recv.next.val) sa = some w →
        w.1 = UInt32.ofNat row.recv.next.val ∧ w.2 ≤ row.recv.edge.val - row.recv.next.val) ∧
      (∀ y ∈ rs.queued,
        (∃ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
          ∃ p, r.1 ≤ p ∧ p < r.2 ∧ y = UInt32.ofNat p) ∨ rs.fin = some y)
  rx_ack_window_sync : HasFourTuple row.state →
    (if row.has_rx_ack_window then some (UInt16.ofNat row.last_rx_ack_window.val) else none) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast?.map
        (·.seg.header.window)
  rx_urgent_sync    : HasFourTuple row.state → row.state ≠ .SynSent → row.recv.fin = false →
    let delivered := (receivedStream (entries inc.log)).length
    (rcvUpOffset inc.agreed inc.proto = none →
      row.recv_cold.urgent_signaled = false ∧ row.recv.urgent.val ≤ row.recv.irs.val + 1) ∧
    (∀ v, rcvUpOffset inc.agreed inc.proto = some v →
      row.recv.urgent.val = row.recv.irs.val + 1 + v ∧
      (v ≤ delivered → row.recv_cold.urgent_signaled = false))
  agreed_sync       : HasFourTuple row.state → row.state ≠ .SynSent →
    row.agreed.send_mss.val ≤
      min inc.agreed.sendMss (match row.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
        (match row.agreed.stamps with | .On => 12 | .Off => 0) ∧
    inc.agreed.rcvShift = row.agreed.receive_shift.val ∧
    inc.agreed.sndShift = row.agreed.send_shift.val ∧
    inc.agreed.tsOk = (match row.agreed.stamps with | .On => true | .Off => false) ∧
    inc.agreed.pawsEnabled = true ∧
    (TcpProtoSpec.established inc.agreed inc.proto = true →
      TcpProtoSpec.crossingSyns inc.proto = true →
      TcpProtoSpec.crossingOptionsSettled inc.proto = true)
  our_syns_ws       : TcpProtoSpec.crossingSyns inc.proto = false →
    ∀ s1 ∈ TcpProtoSpec.ourSyns inc.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty
  ts_sync           : HasFourTuple row.state → row.agreed.stamps = conn.Stamps.On →
    (row.state ≠ .SynSent → (tsState inc.agreed inc.proto).isSome = true) ∧
    row.send_cold.ts_bytes.val < 2147483648 ∧
    row.send_cold.ts_bytes_at.val ≤ row.now.val ∧
    (∀ t, bytesSent inc.proto t - (if t = 0 then 0 else bytesSent inc.proto (t - 1)) < 2147483648) ∧
    (bytesSent inc.proto row.send_cold.ts_bytes_at.val -
      (if row.send_cold.ts_bytes_at.val = 0 then 0 else bytesSent inc.proto (row.send_cold.ts_bytes_at.val - 1)) ≤
      row.send_cold.ts_bytes.val) ∧
    (∀ t, row.send_cold.ts_bytes_at.val < t →
      bytesSent inc.proto t = (if t = 0 then 0 else bytesSent inc.proto (t - 1))) ∧
    ∀ tc, tsState inc.agreed inc.proto = some tc →
      tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
      tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
      tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false →
        TcpProtoSpec.tsIdleLimitMs < row.now.val - row.recv_cold.ts_recent_at.val) ∧
      row.last_ack_sent.val ≤ row.recv.next.val ∧
      row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824
  settings_sync     :
    nagleOn tcpEndpointConfig (entries inc.log) =
      (match row.nagle with | .On => true | .Off => false) ∧
    cubicOn (entries inc.log) =
      (match row.settings.algorithm with | .Cubic => true | .Reno => false) ∧
    r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig (entries inc.log)) =
      (if row.settings.r2_ms = seq.FAR then none else some (.timeoutsAndElapsed 4 row.settings.r2_ms.val)) ∧
    userTimeoutNow (entries inc.log) =
      (if row.user_timeout_ms = seq.FAR then none else some row.user_timeout_ms.val) ∧
    (keepAliveNow tcpEndpointConfig (entries inc.log)).1 =
      (row.keep_alive_ms != seq.FAR) ∧
    (row.keep_alive_ms ≠ seq.FAR →
      (keepAliveNow tcpEndpointConfig (entries inc.log)).2 = row.keep_alive_ms.val) ∧
    reportsOn tcpEndpointConfig (entries inc.log) =
      (match row.settings.reports with | .On => true | .Off => false) ∧
    diffservNow tcpEndpointConfig (entries inc.log) = row.tos.val / 4 ∧
    ttlNow tcpEndpointConfig (entries inc.log) =
      (match row.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val) ∧
    openedPassively (entries inc.log) =
      (match row.opened with | .Passive => true | .Active => false)
  cong_sync         : HasFourTuple row.state → established inc.agreed inc.proto = true →
    (∃ c, congestionNow (entries inc.log) = some c ∧
      c.cwnd = row.congestion.cwnd.val ∧
      c.ssthresh = row.congestion.ssthresh.val ∧
      c.smss = row.congestion.mss.val) ∧
    row.agreed.send_mss.val ≤ row.congestion.mss.val ∧
    row.congestion.mss.val ≤
      min inc.agreed.sendMss (match row.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
        (match row.agreed.stamps with | .On => 12 | .Off => 0) ∧
    (row.congestion.duplicate_acks.val ≥ 3 ↔ dupAcks inc.agreed (entries inc.log) ≥ 3) ∧
    (row.congestion.duplicate_acks.val < 3 →
      row.congestion.duplicate_acks.val = dupAcks inc.agreed (entries inc.log)) ∧
    (row.congestion.recovery = .Fast ↔
      (inRecovery inc.agreed (entries inc.log) = true ∨
       (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)) ∧
    (inRecovery inc.agreed (entries inc.log) = true →
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
    (∀ ep, (lossEpisode inc.agreed (entries inc.log)).1 = some ep →
      ep.recover = UInt32.ofNat (row.congestion.recover.val + 1) ∧
      ep.flight = row.send_cold.loss_flight.val ∧
      row.send.una.val ≤ row.congestion.recover.val + 1 ∧
      row.congestion.recover.val + 1 ≤ row.send.max.val ∧
      row.send_cold.ep_seg_budget.val ≤ max (ep.segments / 2) 1 ∧
      (row.send_cold.ep_seg_sent.val > 0 → row.send_cold.ep_last_seq.val < row.send.max.val ∧
        RoundLast inc.agreed (entries inc.log) row.send_cold.ep_last_seq.val) ∧
      RoundSync inc.agreed (entries inc.log) ep row.send.una.val row.send.max.val
        row.send_cold.ep_seg_sent.val row.send_cold.ep_seg_budget.val) ∧
    ((rtoRecoveryPoint inc.agreed (entries inc.log) ≠ none →
        row.send.una.val ≤ row.congestion.recover.val + 1) ∧
      (∀ rp, rtoRecoveryPoint inc.agreed (entries inc.log) = some rp →
        rp = UInt32.ofNat (row.congestion.recover.val + 1) ∧
        row.congestion.recover.val + 1 ≤ row.send.max.val)) ∧
    (row.has_rx_ack_window = true ↔
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).isEmpty = false) ∧
    (∀ r, ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast? = some r →
      row.last_rx_ack_window.val = r.seg.header.window.toNat) ∧
    rowCongestionHistory row inc
  cubic_sync        : rowCubicSync row inc
  ecn_sync          : HasFourTuple row.state →
    (ectEver inc.proto = true → row.agreed.ecn = .On) ∧
    (ecnMayMark inc.proto = true → row.agreed.ecn = .On) ∧
    (ecnRequired inc.proto = true → (peerSyn inc.proto).isSome = true → row.agreed.ecn = .On) ∧
    (eceOn inc.proto = true ↔ row.ecn.ece_owed = true) ∧
    (cwrPending inc.agreed inc.proto = true → row.ecn.cwr_owed = true) ∧
    (row.ecn.cwr_owed = true → ectEver inc.proto = true →
      cwrPending inc.agreed inc.proto = true) ∧
    ((row.send.una.val < row.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row.send).val ≤ row.ecn.reduced_until.val) →
      reducedThisWindow inc.agreed (entries inc.log) = true) ∧
    (row.state ≠ .TimeWait →
      let tr := entries inc.log
      ∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
        x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
        reducedThisWindow inc.agreed (tr.take i) = false →
        ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
          e'.ecnHoldExpiry? = none) →
        row.ecn.timer_hold = true ∧
        min ((x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto inc.agreed tr i)
          (seq.FAR.val : Rat) ≤ (row.timers.retransmit.val : Rat)) ∧
    ((row.send.una.val < row.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row.send).val ≤ row.ecn.reduced_until.val) →
      ∃ off, lastReductionOffset inc.agreed (entries inc.log) = some off ∧
        (row.send.una.val < row.ecn.reduced_until.val →
          sentNew inc.agreed (entries inc.log) ≤ off ∨
          ackedStreamOffset inc.agreed inc.proto +
            (row.ecn.reduced_until.val - row.send.una.val) ≤ off) ∧
        ((TcpLayerTier1.eceDataEnd row.send).val ≤ row.ecn.reduced_until.val →
          sentNew inc.agreed (entries inc.log) ≤ off)) ∧
    row.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling row.send ∧
    MarkerCovers (row.agreed.ecn = .On ∨ row.state = .SynSent) inc.agreed (entries inc.log)
      (TcpLayerTier1.eceDataEnd row.send).val row.send.iss.val row.ecn.reduced_until.val
  owed_sync         : HasFourTuple row.state →
    ∀ r ∈ TcpProtoSpec.owedReplies inc.agreed inc.proto,
      (∃ n, r = .ack n ∧ row.ack_owed = true ∧ le32 n (UInt32.ofNat row.recv.next.val) = true ∧
        (UInt32.ofNat row.recv.next.val - n).toNat + (row.recv.edge.val - row.recv.next.val) <
          2147483648) ∨
      (r = .ackData ∧ row.ack_owed = true ∧ row.send.next = row.send.max ∧
        row.send.una = row.send.max ∧ row.incarnation.resend = conn.Resend.No ∧
        row.send.iss.val < row.send.una.val) ∨
      (r = .synAck ∧ row.send.next = row.send.iss)
  receive_mss_ok    : HasFourTuple row.state → row.agreed.receive_mss.val + 20 ≤ 1480
  path_room         : ∀ e ∈ inc.proto, ∀ t n,
    (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
    TcpProtoSpec.fixedHeaderLen + 12 ≤ n
  syn_unacked_no_text : HasFourTuple row.state → row.send.una = row.send.iss →
    row.state = .FinWait1 → row.send_buffer.len = 0#usize
  -- SYN-RECEIVED only: the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left takes text at
  -- SND.UNA = ISS (RFC 9293 section 3.10.7.4), moving RCV.NXT past IRS + 1.
  syn_ack_peer_sync : HasFourTuple row.state →
    row.state = .SynReceived →
    row.send.una = row.send.iss →
    ∃ ps, TcpProtoSpec.peerSyn inc.proto = some ps ∧
      UInt32.ofNat row.recv.next.val = ps.seg.header.seq + 1
  ecn_setup_syn_ack : HasFourTuple row.state →
    row.agreed.ecn = .On →
    row.send.una = row.send.iss →
    (TcpProtoSpec.peerSyns inc.proto).any TcpProtoSpec.Segment.isEcnSetupSyn = true
  urgent_sync       : HasFourTuple row.state →
    match urgentEndOffset (entries inc.log) with
    | none => row.send_cold.urgent_active = false
    | some off =>
        (row.send_cold.urgent_active = true →
          row.send_cold.urgent.val = row.send.iss.val + 1 + off) ∧
        (row.send_cold.urgent_active = true ↔ ackedStreamOffset inc.agreed inc.proto < off)
  /-- TIME-WAIT retains its dormant send window and probe bookkeeping while
  incoming ACKs still record their advertised window. -/
  alive_sync        : HasFourTuple row.state →
    row.probes_unanswered.val ≤ keepAlivesUnanswered inc.agreed inc.proto ∧
    (row.idle = conn.Idle.On →
      (∀ r ∈ (rxs inc.proto).filter (fun r => r.d.action == .process), r.t ≤ row.last_heard.val) ∧
      (∀ r ∈ (rxs inc.proto).filter (fun r => r.d.action == .process), r.t ≤ row.keep_alive_from.val) ∧
      (∀ t0, lastKeepAliveTime inc.agreed inc.proto = some t0 →
        t0 ≤ row.keep_alive_from.val)) ∧
    (row.state ≠ .TimeWait →
      ((row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes) ↔
        probesAnswered inc.agreed inc.proto = true)) ∧
    (row.state ≠ .TimeWait →
      ∀ t0, lastKeepAliveTime inc.agreed inc.proto = some t0 → row.last_keep_alive.val = t0)
  ack_allowance_sync : HasFourTuple row.state → row.state ≠ .SynSent →
    row.recv.unacknowledged.val ≤ (ackAllowance inc.agreed inc.proto).1 ∧
    ((ackAllowance inc.agreed inc.proto).2 = true → row.recv.unacknowledged = 0#u8) ∧
    (row.ack_owed = true →
      0 < (ackAllowance inc.agreed inc.proto).1 ∨
      (owedReplies inc.agreed inc.proto).any Reply.isAck = true ∨
      OfferOpens lwB row)
  /-- An ACK owed with no ACK credit left and no owed acknowledgment is a window update owed
  to a RECEIVE that returned octets since the last ACK-bearing segment sent (user.rs
  `consume` owes one only when it freed octets; RFC 5681 section 4.2). -/
  ack_owed_read : HasFourTuple row.state → row.state ≠ .SynSent → row.ack_owed = true →
    (ackAllowance inc.agreed inc.proto).1 = 0 →
    (owedReplies inc.agreed inc.proto).any Reply.isAck = false →
    ReadSinceAck (entries inc.log)
  /-- A running delayed-ACK timer means received text is not yet acknowledged: the
  timer is armed only after `recv.unacknowledged` was raised (`text_taken_delayed`),
  and every write of `unacknowledged := 0` also stops it. -/
  ack_timer_unacked : HasFourTuple row.state → row.state ≠ .SynSent →
    row.timers.ack ≠ seq.FAR → 0 < row.recv.unacknowledged.val
  /-- While our SYN is unacknowledged no zero-window probe was answered:
  `probe_answered := Yes` only in `zwp_acked` after a text segment was sent
  (`retrans.probe_seen`), and no text is sent while `send.una = send.iss`. -/
  syn_probe_unanswered : HasFourTuple row.state → row.send.una = row.send.iss →
    row.probe_answered = conn.Answered.No
  /-- In TIME-WAIT everything we sent is acknowledged: every entry to TIME-WAIT has our
  FIN acknowledged or is `restore_time_wait` (`una := max`), and TIME-WAIT sends only
  ACKs, so `send.max` does not grow. -/
  tw_una_max : row.state = .TimeWait → row.send.una = row.send.max
  /-- TIME-WAIT keeps no pending keepalive probe. -/
  tw_probe_clear : row.state = .TimeWait → row.keep_alive_owed = .No
  /-- TIME-WAIT runs no retransmission timer: entering and restoring TIME-WAIT
  clear every timer but the 2 MSL one, and TIME-WAIT sends only ACKs. -/
  tw_retransmit_clear : row.state = .TimeWait → row.timers.retransmit = seq.FAR
  /-- The Timestamps offer for a future handshake and the RFC 5961 challenge
  ACK limit and interval follow the connection's SET calls. -/
  settings_reads :
    row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened ∧
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log)
  retrans_sync      : HasFourTuple row.state → row.send.una.val < row.send.max.val →
    stalledSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      some row.retrans.una_since.val ∧
    (row.idle = conn.Idle.On → row.outstanding_since = row.retrans.una_since) ∧
    (row.send.window = 0#u64 →
      rtoProbeSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
        (if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val)) ∧
    (row.retrans.r1_advised = true →
      reportsOn tcpEndpointConfig (entries inc.log) = true →
      ∃ k t, sameR1Stall inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) k
        (entries inc.log).length ∧
        reached inc.agreed ((entries inc.log).take k) (UInt32.ofNat row.send.una.val) t
          (thresholds tcpEndpointConfig inc.agreed ((entries inc.log).take k)
            (UInt32.ofNat row.send.una.val)).1 = true ∧
        (entries inc.log)[k]? = some (.report t .excessiveRetransmission))
  /-- No persist probe is recorded (`retrans.probe_at = FAR`) in LISTEN, or a recorded one
  (set by `sent_zwp`) lies at or below SND.UNA, and while it names SND.UNA that octet is
  outstanding and the specification's probe latch is set: it was sent as the one-octet probe
  at SND.UNA with nothing else outstanding into a zero effective window, and SND.UNA has not
  moved since. Outside TIME-WAIT, which sends no data. -/
  probe_at_sync     : ProbeAtSync row inc.agreed inc.proto
  rto_sync          : HasFourTuple row.state →
    let rt := rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)
    rt.rto ≤ (row.rtt.rto.val : Rat) ∧
    row.rtt.short_syn_timeout = rt.shortSyn
  retrans_timer_ge_lastSend : HasFourTuple row.state →
    row.timers.retransmit ≠ seq.FAR →
    row.send.una.val < row.send.max.val →
    ∀ t0 r0,
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
        (UInt32.ofNat row.send.una.val) = some (t0, r0) →
      (t0 : Rat) + r0 ≤ (row.timers.retransmit.val : Rat)
  /-- After establishment the RTO an outstanding position's last send recorded is at most
  the RTO now: the send recorded the RTO in force, a timer expiry only raises it (capped), and
  an RTT sample resets both (RFC 6298 sections 2, 5.5); the drop to 3 s at establishment
  (RFC 6298 section 5.7) comes before any position past the SYN is outstanding. -/
  last_send_rto     : HasFourTuple row.state → established inc.agreed inc.proto = true →
    ∀ y t0 r0, outstanding (sndState inc.agreed inc.proto) y = true →
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) y = some (t0, r0) →
      r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto
  karn_sync         : HasFourTuple row.state →
    (row.karn.active = true →
      let tr := entries inc.log
      row.send.una.val < row.karn.seq.val ∧ row.karn.seq.val ≤ row.send.max.val ∧
      ∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧
        s.t = row.karn.sent_at.val ∧
        streamSend inc.agreed (proj (tr.take i)) s.seg = true ∧
        sentOnce inc.agreed tr i s ∧
        occupies s.seg (UInt32.ofNat (row.karn.seq.val - 1)) = true) ∧
    (row.agreed.stamps = .Off → row.karn.active = false →
      let tr := entries inc.log
      ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
        streamSend inc.agreed (proj (tr.take i)) s.seg = true →
        sentOnce inc.agreed tr i s →
        ∀ y : Nat, row.send.una.val ≤ y → y < row.send.max.val →
          occupies s.seg (UInt32.ofNat y) = true →
          (∃ k t r, i < k ∧ k < tr.length ∧ tr[k]? = some (.rtt t r)) ∨
          (∃ k e, i < k ∧ k < tr.length ∧ tr[k]? = some e ∧
            match e with
            | .lossDetected _ _ | .timerExpired _ => True
            | .sent z _ => ∃ y', retransmits inc.agreed (proj (tr.take k)) z.seg y' = true
            | _ => False)) ∧
    (row.karn.active = true → row.agreed.stamps = .Off)
  sent_before       : HasFourTuple row.state →
    ∀ y : Nat, textStart row ≤ y →
      y < min (textStart row + row.send_buffer.len.val) (row.send.una.val + 2147483648) →
      TcpProtoSpec.sentBefore inc.agreed inc.proto (UInt32.ofNat y) =
        decide (y < row.send.max.val)
  written_eq        : HasFourTuple row.state →
    TcpProtoSpec.written (entries inc.log) =
      TcpProtoSpec.sentNew inc.agreed (entries inc.log) +
        (textStart row + row.send_buffer.len.val - max row.send.max.val (textStart row))
  send_buf_bytes    : HasFourTuple row.state →
    let s := sendStream (entries inc.log)
    let finAcked : Nat :=
      match row.send.fin with
      | .Sent at' => if at'.val < row.send.una.val then 1 else 0
      | _ => 0
    let off := textStart row - (row.send.iss.val + 1) - finAcked
    s.length = off + row.send_buffer.len.val ∧
    ∀ k, k < row.send_buffer.len.val →
      s[off + k]? = some (ringByteAt lwB row.send_buffer k)
  recv_buf_bytes    : HasFourTuple row.state → row.state ≠ .SynSent →
    let delivered := (receivedStream (entries inc.log)).length
    rcvdData inc.agreed inc.proto = delivered + row.recv_buffer.len.val ∧
    row.recv.next.val - (if row.recv.fin then 1 else 0) =
      row.recv.irs.val + 1 + rcvdData inc.agreed inc.proto ∧
    (row.recv_cold.urgent_signaled = true → row.recv.fin = false →
      row.recv_cold.consumed.val = row.recv.irs.val + 1 + delivered) ∧
    ∀ k, k < row.recv_buffer.len.val →
      let b := ringByteAt lwB row.recv_buffer k
      (peerOctets inc.agreed inc.proto)[delivered + k]? = some (some b) ∧
      (delivered + k, b) ∈ acceptedBytes inc.agreed inc.proto
  recv_early_bytes  : HasFourTuple row.state → row.state ≠ .SynSent →
    ∀ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
      ∀ p, r.1 ≤ p → p < r.2 →
        let k := row.recv_buffer.len.val + (p - row.recv.next.val)
        let b := ringByteAt lwB row.recv_buffer k
        (recvOctets inc.agreed inc.proto).held.lookup (UInt32.ofNat p) = some b ∧
        (p - (row.recv.irs.val + 1), b) ∈ acceptedBytes inc.agreed inc.proto
  /-- Every out-of-order run starts above RCV.NXT: the in-order advance drops
  the runs it reaches, and new runs are held only above RCV.NXT. -/
  early_above_next  : HasFourTuple row.state →
    ∀ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
      row.recv.next.val < r.1
  /-- A queued FIN is backed by a retained run ending at its position. -/
  kept_fin_backed : HasFourTuple row.state → (keptPeerFin row).isSome = true →
    ∃ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
      r.2 = row.recv_cold.early_fin.val
  /-- RCV.UP never falls below IRS + 1, and while no urgent report is
  outstanding the peer's urgent pointer is within the data already delivered. -/
  rx_urgent_floor   : HasFourTuple row.state → row.state ≠ .SynSent → row.recv.fin = false →
    row.recv.irs.val + 1 ≤ row.recv.urgent.val ∧
    (row.recv_cold.urgent_signaled = false →
      ∀ v, rcvUpOffset inc.agreed inc.proto = some v →
        v ≤ (receivedStream (entries inc.log)).length)
  /-- Before ESTABLISHED, crossing SYNs whose options are not settled yet carry our
  window scale offer (every SYN we send offers it), and with timestamps agreed both
  SYNs offered timestamps (RFC 7323 sections 2.2 and 3.2). -/
  crossing_offers   : HasFourTuple row.state → established inc.agreed inc.proto = false →
    TcpProtoSpec.crossingSyns inc.proto = true → TcpProtoSpec.crossingOptionsSettled inc.proto = false →
    (TcpProtoSpec.ourSyns inc.proto).any (fun s => !s.wsValues.isEmpty) = true ∧
    (row.agreed.stamps = .On →
      (TcpProtoSpec.peerSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true ∧
      (TcpProtoSpec.ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true)
  /-- In the SYN-RECEIVED of a simultaneous open (our initial SYN was sent), until
  the crossed SYN,ACK settles the options, our SYNs carried a Timestamps option
  exactly when the offer pinned for this handshake is on (RFC 7323 section 3.2). -/
  syn_recv_crossing_offer : row.state = .SynReceived → row.send_cold.crossing ≠ .Settled →
    (TcpProtoSpec.ourSyns inc.proto).any (·.isInitialSyn) = true →
    (TcpProtoSpec.ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) =
      TcpLayerUser.connSynTimestampOffer row
  /-- FIN-WAIT-1 or CLOSING before our SYN is acknowledged: the FIN has gone.
  CLOSE in SYN-RECEIVED queues the FIN and stays there until it is sent
  (`after_fin_sent`) or the SYN is acknowledged (RFC 9293 section 3.10.4), and
  CLOSING is entered only from FIN-WAIT-1. -/
  syn_unacked_fin_sent : HasFourTuple row.state → row.send.una = row.send.iss →
    (row.state = .FinWait1 ∨ row.state = .Closing) → row.send.fin ≠ conn.Fin.Queued
  /-- Until the peer's FIN is taken, a FIN kept ahead of RCV.NXT lies below the
  right window edge: `hold_fin` keeps one only inside the window, the edge never
  falls, and a new incarnation starts with none kept (RFC 9293 section 3.10.7.4);
  in SYN-SENT no segment is held. -/
  early_fin_below_edge : HasFourTuple row.state → row.recv.fin = false →
    row.recv_cold.early_fin = seq.FAR ∨
      (row.state ≠ .SynSent ∧ row.recv_cold.early_fin.val < row.recv.edge.val)
  /-- Outside SYN-SENT and before our SYN is acknowledged, without crossing SYNs every SYN
  of ours is a `<SYN,ACK>` (SYN-RECEIVED is entered from SYN-SENT only by a crossing `<SYN>`,
  RFC 9293 section 3.10.7.3), and it carries a Window Scale option exactly when scaling is
  agreed on the row (RFC 7323 section 2.2: the `<SYN,ACK>` answers the peer's offer). -/
  syn_unacked_syn_acks : HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.crossingSyns inc.proto = false →
    ∀ s ∈ TcpProtoSpec.ourSyns inc.proto, s.isSynAck = true ∧
      (s.wsValues.isEmpty = true ↔ row.agreed.scaling = conn.Scaling.Off)
  /-- Our first SYN,ACK went after SYN-SENT and carried a Timestamps option exactly when the
  agreement has them: only `agree` (the accept of a LISTEN SYN, or a SYN in SYN-SENT) sets
  them, before any SYN,ACK of ours, and nothing changes them after (RFC 7323 section 3.2). -/
  syn_ack_ts_stamps : HasFourTuple row.state →
    ∀ s, (TcpProtoSpec.ourSyns inc.proto).find? (·.isSynAck) = some s →
      row.state ≠ .SynSent ∧
      (!s.tsValues.isEmpty) = (match row.agreed.stamps with | .On => true | .Off => false)
  /-- In SYN-SENT RCV.NXT and the right edge are where OPEN put them (`seq.CYCLE`): our SYN
  carries no ACK, so sending it offers no window that moves the edge (output.rs `sent`). -/
  syn_sent_edge : row.state = .SynSent → row.recv.next = seq.CYCLE ∧ row.recv.edge = row.recv.next
  /-- Before any SYN of ours on a passive open, the Timestamps agreement is the offer in
  effect when the first peer SYN was accepted together with that SYN's option (RFC 7323
  section 3.2): `agree` at the listener's accept sets it, and nothing changes it before
  our `<SYN,ACK>`. -/
  syn_ack_ts_offer : HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.ourSyns inc.proto = [] →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc.proto = some syn →
      ∃ pre e, (prefixes (entries inc.log)).find? synTakenPe = some (pre, e) ∧
        (match row.agreed.stamps with | .On => true | .Off => false) =
          (tsOfferSetting inc.agreed pre inc.start.isReopened && !syn.tsValues.isEmpty)
  /-- The arrivals still waiting for our acknowledgment left RCV.NXT where it has not moved
  back from and less than half a cycle before the right edge (`UnackedRxLe`). -/
  unacked_rx_le : UnackedRxLe row.state row.recv.next.val row.recv.edge.val inc.agreed inc.proto
  /-- Every congestion or CWR response trigger in the log is followed by its record
  (`StreamClosed`). -/
  stream_closed : StreamClosed (network inc.pair) inc.agreed (entries inc.log)
  /-- The run at `early_last` holds every octet of the newest segment at or past RCV.NXT that
  did not advance the Acknowledgment Number: `hold_early` names the run it adds or merges the
  segment into (RFC 2018 section 4, the first SACK block; call 21 of the 2026-12-03 rulings). -/
  early_last_newest : EarlyLastNewest lwE row inc

/-- `syn_ack_ts_offer` for a row with the old row's state, SND.UNA, ISS and Timestamps
agreement after a step that appends entries and keeps our SYNs and the first accepted peer SYN. -/
theorem syn_ack_ts_offer_of_append' {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft0 : HasFourTuple row.state → HasFourTuple c.state)
    (hns0 : row.state ≠ .SynSent → c.state ≠ .SynSent)
    (hag : row.agreed.stamps = c.agreed.stamps) (hu : row.send.una = c.send.una)
    (hi : row.send.iss = c.send.iss)
    (hos : TcpProtoSpec.ourSyns inc'.proto = TcpProtoSpec.ourSyns inc.proto)
    (hpi : TcpProtoSpec.peerInitialSyn inc'.proto = TcpProtoSpec.peerInitialSyn inc.proto)
    (hent : ∃ X, entries inc'.log = entries inc.log ++ X) :
    HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.ourSyns inc'.proto = [] →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc'.proto = some syn →
      ∃ pre e, (prefixes (entries inc'.log)).find? synTakenPe = some (pre, e) ∧
        (match row.agreed.stamps with | .On => true | .Off => false) =
          (tsOfferSetting inc'.agreed pre inc'.start.isReopened && !syn.tsValues.isEmpty) := by
  intro hft hun hns hnil syn hp
  replace hft := hft0 hft
  replace hns := hns0 hns
  rw [hu, hi] at hun
  rw [hos] at hnil
  rw [hpi] at hp
  obtain ⟨pre, e, hf, hv⟩ := hm.syn_ack_ts_offer hft hun hns hnil syn hp
  obtain ⟨X, hX⟩ := hent
  refine ⟨pre, e, by rw [hX]; exact synTaken_find_append hf, ?_⟩
  rw [hag]
  simpa only [tsOfferSetting] using hv

theorem syn_ack_ts_offer_of_append {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : row.state = c.state)
    (hag : row.agreed.stamps = c.agreed.stamps) (hu : row.send.una = c.send.una)
    (hi : row.send.iss = c.send.iss)
    (hos : TcpProtoSpec.ourSyns inc'.proto = TcpProtoSpec.ourSyns inc.proto)
    (hpi : TcpProtoSpec.peerInitialSyn inc'.proto = TcpProtoSpec.peerInitialSyn inc.proto)
    (hent : ∃ X, entries inc'.log = entries inc.log ++ X) :
    HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.ourSyns inc'.proto = [] →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc'.proto = some syn →
      ∃ pre e, (prefixes (entries inc'.log)).find? synTakenPe = some (pre, e) ∧
        (match row.agreed.stamps with | .On => true | .Off => false) =
          (tsOfferSetting inc'.agreed pre inc'.start.isReopened && !syn.tsValues.isEmpty) :=
  syn_ack_ts_offer_of_append' hm (fun h => hst ▸ h) (fun h => hst ▸ h) hag hu hi hos hpi hent

/-- `syn_ack_ts_offer` holds while we have sent a SYN. -/
theorem syn_ack_ts_offer_of_ourSyns_ne {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hne : TcpProtoSpec.ourSyns inc'.proto ≠ []) :
    HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.ourSyns inc'.proto = [] →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc'.proto = some syn →
      ∃ pre e, (prefixes (entries inc'.log)).find? synTakenPe = some (pre, e) ∧
        (match row.agreed.stamps with | .On => true | .Off => false) =
          (tsOfferSetting inc'.agreed pre inc'.start.isReopened && !syn.tsValues.isEmpty) :=
  fun _ _ _ hnil => absurd hnil hne

/-- `syn_ack_ts_offer` holds before any peer SYN is accepted. -/
theorem syn_ack_ts_offer_of_peer_none {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hnone : TcpProtoSpec.peerInitialSyn inc'.proto = none) :
    HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.ourSyns inc'.proto = [] →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc'.proto = some syn →
      ∃ pre e, (prefixes (entries inc'.log)).find? synTakenPe = some (pre, e) ∧
        (match row.agreed.stamps with | .On => true | .Off => false) =
          (tsOfferSetting inc'.agreed pre inc'.start.isReopened && !syn.tsValues.isEmpty) :=
  fun _ _ _ _ syn hp => by rw [hnone] at hp; cases hp

/-- `syn_ack_ts_stamps` for a row with the old row's state and Timestamps agreement after a
step that sends no SYN. -/
theorem syn_ack_ts_stamps_of_same {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : row.state = c.state)
    (hag : row.agreed.stamps = c.agreed.stamps)
    (hsyns : TcpProtoSpec.ourSyns inc'.proto = TcpProtoSpec.ourSyns inc.proto) :
    HasFourTuple row.state →
      ∀ s, (TcpProtoSpec.ourSyns inc'.proto).find? (·.isSynAck) = some s →
        row.state ≠ .SynSent ∧
        (!s.tsValues.isEmpty) = (match row.agreed.stamps with | .On => true | .Off => false) := by
  intro hft s hf
  rw [hsyns] at hf
  rw [hst] at hft ⊢
  rw [hag]
  exact hm.syn_ack_ts_stamps hft s hf

/-- `syn_ack_ts_stamps` for a row past SYN-SENT with the old row's Timestamps agreement after a
step that sends no SYN. -/
theorem syn_ack_ts_stamps_of_live {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hns : row.state ≠ .SynSent) (hag : row.agreed.stamps = c.agreed.stamps)
    (hsyns : TcpProtoSpec.ourSyns inc'.proto = TcpProtoSpec.ourSyns inc.proto) :
    HasFourTuple row.state →
      ∀ s, (TcpProtoSpec.ourSyns inc'.proto).find? (·.isSynAck) = some s →
        row.state ≠ .SynSent ∧
        (!s.tsValues.isEmpty) = (match row.agreed.stamps with | .On => true | .Off => false) := by
  intro _ s hf
  rw [hsyns] at hf
  rw [hag]
  exact ⟨hns, (hm.syn_ack_ts_stamps hft s hf).2⟩

/-- `syn_ack_ts_stamps` holds while we have sent no SYN. -/
theorem syn_ack_ts_stamps_of_nil {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hsyns : TcpProtoSpec.ourSyns inc'.proto = []) :
    HasFourTuple row.state →
      ∀ s, (TcpProtoSpec.ourSyns inc'.proto).find? (·.isSynAck) = some s →
        row.state ≠ .SynSent ∧
        (!s.tsValues.isEmpty) = (match row.agreed.stamps with | .On => true | .Off => false) := by
  intro _ s hf
  rw [hsyns] at hf
  cases hf

/-- A SYN-SENT row has sent no SYN,ACK, so `syn_ack_ts_stamps` holds for any row after a step
that sends no SYN. -/
theorem syn_ack_ts_stamps_of_synSent {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {row : conn.Conn Bf Rn}
    {inc inc' : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hsyns : TcpProtoSpec.ourSyns inc'.proto = TcpProtoSpec.ourSyns inc.proto) :
    HasFourTuple row.state →
      ∀ s, (TcpProtoSpec.ourSyns inc'.proto).find? (·.isSynAck) = some s →
        row.state ≠ .SynSent ∧
        (!s.tsValues.isEmpty) = (match row.agreed.stamps with | .On => true | .Off => false) := by
  intro _ s hf
  rw [hsyns] at hf
  exact ((hm.syn_ack_ts_stamps (by rw [hst]; trivial) s hf).1 hst).elim

variable {M Bf Rn Rw Ow : Type}

/-- Whether slot `i` currently owns the live (last) incarnation `inc` of record
`slotRecordId i row`. -/
def ActiveRowInc (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (i : Usize) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  SlotSome mem s i row ∧
  row.state ≠ .Closed ∧
  (cs (slotRecordId i row)).getLast? = some inc ∧
  RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc

/-- Whether some active non-Closed slot in `s` owns incarnation `inc` of record `nm`. -/
def ActiveRowOwns (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (l : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg) : Prop :=
  ∃ i row, SlotSome mem s i row ∧ row.state ≠ .Closed ∧
    slotRecordId i row = nm ∧ RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc

/-- Hot-line `COLD_TX` condition matching `Conn::refresh_cold_mask`
(`layers/tcp/src/conn.rs:1112-1121`). -/
def coldTx {Bf Rn : Type} (row : conn.Conn Bf Rn) : Bool :=
  (row.tos != 0#u8) ||
  row.hop_limit.isSome ||
  (match row.ecn.enabled with | .On => true | .Off => false) ||
  (match row.agreed.ecn with | .On => true | .Off => false) ||
  (match row.agreed.stamps with | .On => true | .Off => false) ||
  row.ecn.timer_hold ||
  row.ecn.ece_owed ||
  row.ecn.cwr_owed ||
  row.send_cold.urgent_active ||
  (row.send_cold.prev_loss_end != 0#u64) ||
  (match row.congestion.recovery with | .Fast | .Timeout => true | .None => false) ||
  ((match row.state with | .Closed | .Listen | .SynSent => false | _ => true) &&
    (row.send.window == 0#u64)) ||
  (0 < row.early.len.val) ||
  (match row.settings.algorithm with | .Reno => false | .Cubic => true)

/-- Hot-line `COLD_RX` condition matching `Conn::refresh_cold_mask`
(`layers/tcp/src/conn.rs`). -/
def coldRx {Bf Rn : Type} (row : conn.Conn Bf Rn) : Bool :=
  row.send_cold.urgent_active ||
  (row.send_cold.prev_loss_end != 0#u64) ||
  (match row.congestion.recovery with | .Fast => true | _ => false) ||
  (0 < row.sacked.len.val) ||
  row.reopen.from_tw ||
  row.retrans.r1_advised ||
  row.ecn.timer_hold ||
  (match row.agreed.ecn with | .On => true | .Off => false) ||
  (match row.settings.algorithm with | .Reno => false | .Cubic => true) ||
  row.recv_cold.urgent_signaled

/-- Sound over-approximation of `cold_mask` summary bits (`COLD_TX`, `COLD_RX`):
whenever any cold TX/RX flag is active, the corresponding hot-line bit is set
(one-way implication, since `arrive.rs:765` and `output.rs:936` may clear
`ece_owed`/`r1_advised` lazily without recomputing `cold_mask`). -/
def ColdMaskSound {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  (coldTx row = true → (row.cold_mask.val &&& conn.COLD_TX.val) ≠ 0) ∧
  (coldRx row = true → (row.cold_mask.val &&& conn.COLD_RX.val) ≠ 0)

end TcpLayerTopInv

namespace TcpLayerTopTimersTickSlot

open TcpLayerTopInv

/-- Facts of the saved TIME-WAIT incarnation against its prior trace. The
current row supplies the settings, receive storage length and clock. -/
def ReopenBody (config : memory.Config) (key : Std.Array U8 32#usize)
    (inc prev : Inc Msg) (sv : conn.Incarnation) (settings : conn.Settings)
    (prevMax : U64) (ends : conn.Ends) (storLen nowv : Nat) : Prop :=
  let pProto := prev.proto.dropLast
  let pTr := entries prev.log.dropLast
  prev.pair = inc.pair ∧
  TcpProtoSpec.timeWait prev.agreed pProto = true ∧
  TcpProtoSpec.ended pProto = false ∧
  TcpProtoSpec.awaitingRstClose pProto = false ∧
  TcpProtoSpec.pendingAbort prev.agreed pProto = false ∧
  pTr.any TcpProtoSpec.Entry.abortCall = false ∧
  TcpProtoSpec.owedReplies prev.agreed pProto = [] ∧
  TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig prev.agreed
    pTr prev.start.isReopened ∧
  TcpProtoSpec.connectionLive prev.agreed pTr prev.start.isReopened = true ∧
  (∃ net, network prev.pair = some net ∧
    EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      prev.agreed pTr prev.start.isReopened) ∧
  TcpProtoSpec.closing prev.agreed pProto = false ∧
  TcpProtoSpec.lastAck prev.agreed pProto = false ∧
  TcpProtoSpec.ourFinAcked prev.agreed pProto = true ∧
  pTr.any TcpProtoSpec.Entry.closeCall = true ∧
  (∃ at' : U64, sv.send.fin = conn.Fin.Sent at' ∧
    ourFinSeq pProto = some (UInt32.ofNat at'.val) ∧
    at'.val < sv.send.max.val) ∧
  prevMax = sv.send.max ∧
  seq.CYCLE.val ≤ sv.send.iss.val ∧
  sv.send.iss.val < sv.send.max.val ∧
  sv.send.max.val + 3 + seq.CYCLE.val ≤ seq.LIMIT.val ∧
  sv.send.max_window.val ≤ 1073725440 ∧
  sv.send.window.val ≤ 1073741824 ∧
  (TcpProtoSpec.sndState prev.agreed pProto).iss = some (UInt32.ofNat sv.send.iss.val) ∧
  (TcpProtoSpec.sndState prev.agreed pProto).una = UInt32.ofNat sv.send.max.val ∧
  (TcpProtoSpec.sndState prev.agreed pProto).nxt = UInt32.ofNat sv.send.max.val ∧
  (TcpProtoSpec.sndState prev.agreed pProto).maxWnd = sv.send.max_window.val ∧
  seq.CYCLE.val ≤ sv.recv.irs.val ∧
  sv.recv.irs.val < sv.recv.next.val ∧
  sv.recv.next.val ≤ sv.recv.edge.val ∧
  sv.recv.edge.val - sv.recv.next.val ≤ 1073741824 ∧
  sv.recv.edge.val - sv.recv.next.val ≤ 65535 * 2 ^ sv.agreed.receive_shift.val ∧
  sv.recv.edge.val - sv.recv.next.val ≤ storLen ∧
  sv.recv.edge.val < seq.LIMIT.val - 1 ∧
  sv.recv.next.val - 1 = sv.recv.irs.val + 1 + rcvdData prev.agreed pProto ∧
  (receivedStream pTr).length = rcvdData prev.agreed pProto ∧
  (sendStream pTr).length = sv.send.max.val - (sv.send.iss.val + 1) - 1 ∧
  TcpProtoSpec.written pTr = TcpProtoSpec.sentNew prev.agreed pTr ∧
  (∃ rs, TcpProtoSpec.receiveState prev.agreed pProto = some rs ∧
    rs.next = UInt32.ofNat sv.recv.next.val ∧
    rs.finDone = true ∧
    rs.queued = [] ∧
    (peerFinSeq prev.agreed pProto).isSome = true ∧
    (∀ w ∈ sentAcks prev.agreed pProto, ∀ y,
      le32 (UInt32.ofNat sv.recv.next.val) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat sv.recv.next.val) (sv.recv.edge.val - sv.recv.next.val) y = true) ∧
    (∀ sa ∈ TcpProtoSpec.sentAcks prev.agreed pProto, ∀ w,
      TcpProtoSpec.remainingWindow (UInt32.ofNat sv.recv.next.val) sa = some w →
      w.1 = UInt32.ofNat sv.recv.next.val ∧ w.2 ≤ sv.recv.edge.val - sv.recv.next.val)) ∧
  (if sv.has_rx_ack_window then some (UInt16.ofNat sv.last_rx_ack_window.val) else none) =
    ((rxs pProto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast?.map
      (·.seg.header.window) ∧
  sv.timers.time_wait.val =
    min (TcpProtoSpec.twAnchor prev.agreed pProto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
  sv.tw_at_far =
    decide (TcpProtoSpec.twAnchor prev.agreed pProto + 2 * TcpProtoSpec.mslMs = seq.FAR.val) ∧
  (sv.agreed.stamps = conn.Stamps.On →
    (TcpProtoSpec.tsState prev.agreed pProto).isSome = true ∧
    sv.send_cold.ts_bytes.val < 2147483648 ∧
    sv.send_cold.ts_bytes_at.val ≤ nowv ∧
    (∀ t, bytesSent pProto t - (if t = 0 then 0 else bytesSent pProto (t - 1)) < 2147483648) ∧
    (bytesSent pProto sv.send_cold.ts_bytes_at.val -
      (if sv.send_cold.ts_bytes_at.val = 0 then 0
        else bytesSent pProto (sv.send_cold.ts_bytes_at.val - 1)) ≤
      sv.send_cold.ts_bytes.val) ∧
    (∀ t, sv.send_cold.ts_bytes_at.val < t →
      bytesSent pProto t = (if t = 0 then 0 else bytesSent pProto (t - 1))) ∧
    (∀ tc, TcpProtoSpec.tsState prev.agreed pProto = some tc →
      tc.st.tsRecent = UInt32.ofNat sv.ts_recent.val ∧
      tc.st.lastAckSent = UInt32.ofNat sv.last_ack_sent.val ∧
      tc.lastRecordMs = sv.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false →
        TcpProtoSpec.tsIdleLimitMs < nowv - sv.recv_cold.ts_recent_at.val) ∧
      sv.last_ack_sent.val ≤ sv.recv.next.val ∧
      sv.recv.edge.val - sv.last_ack_sent.val ≤ 1073741824)) ∧
  sv.agreed.send_mss.val ≤
    min prev.agreed.sendMss (match ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
      (match sv.agreed.stamps with | .On => 12 | .Off => 0) ∧
  prev.agreed.rcvShift = sv.agreed.receive_shift.val ∧
  prev.agreed.sndShift = sv.agreed.send_shift.val ∧
  prev.agreed.tsOk = (match sv.agreed.stamps with | .On => true | .Off => false) ∧
  prev.agreed.pawsEnabled = true ∧
  ((sv.agreed.scaling = conn.Scaling.On ↔
    TcpLayerTopInv.peerWsOffered (TcpProtoSpec.peerSyns pProto) = true) ∧
    (sv.agreed.scaling = conn.Scaling.On →
      ∃ ps ∈ TcpProtoSpec.peerSyns pProto, ∃ sc ∈ ps.wsValues,
        sv.agreed.send_shift.val = TcpProtoSpec.effectiveShift sc) ∧
    (sv.agreed.stamps = conn.Stamps.On →
      (TcpProtoSpec.peerSyns pProto).any (fun s => !s.tsValues.isEmpty) = true)) ∧
  (TcpProtoSpec.established prev.agreed pProto = true →
    TcpProtoSpec.crossingSyns pProto = true →
    TcpProtoSpec.crossingOptionsSettled pProto = true) ∧
  (∃ c, congestionNow pTr = some c ∧
    c.cwnd = sv.congestion.cwnd.val ∧
    c.ssthresh = sv.congestion.ssthresh.val ∧
    c.smss = sv.congestion.mss.val) ∧
  CongestionWf sv.congestion (congestion.Cubic.INITIAL) ∧
  sv.agreed.send_mss.val ≤ sv.congestion.mss.val ∧
  sv.congestion.mss.val ≤
    min prev.agreed.sendMss (match ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
      (match sv.agreed.stamps with | .On => 12 | .Off => 0) ∧
  (sv.congestion.duplicate_acks.val ≥ 3 ↔ dupAcks prev.agreed pTr ≥ 3) ∧
  (sv.congestion.duplicate_acks.val < 3 → sv.congestion.duplicate_acks.val = dupAcks prev.agreed pTr) ∧
  (sv.congestion.recovery = .Fast ↔
    (inRecovery prev.agreed pTr = true ∨ (lossEpisode prev.agreed pTr).1.isSome = true)) ∧
  (inRecovery prev.agreed pTr = true → (lossEpisode prev.agreed pTr).1.isSome = true) ∧
  (∀ ep, (lossEpisode prev.agreed pTr).1 = some ep →
    ep.recover = UInt32.ofNat (sv.congestion.recover.val + 1) ∧
    ep.flight = sv.send_cold.loss_flight.val ∧
    sv.send.max.val ≤ sv.congestion.recover.val + 1 ∧
    sv.congestion.recover.val + 1 ≤ sv.send.max.val ∧
    sv.send_cold.ep_seg_budget.val ≤ max (ep.segments / 2) 1 ∧
    (sv.send_cold.ep_seg_sent.val > 0 → sv.send_cold.ep_last_seq.val < sv.send.max.val ∧
      RoundLast prev.agreed pTr sv.send_cold.ep_last_seq.val) ∧
    RoundSync prev.agreed pTr ep sv.send.max.val sv.send.max.val
      sv.send_cold.ep_seg_sent.val sv.send_cold.ep_seg_budget.val) ∧
  ((rtoRecoveryPoint prev.agreed pTr ≠ none →
      sv.send.max.val ≤ sv.congestion.recover.val + 1) ∧
    (∀ rp, rtoRecoveryPoint prev.agreed pTr = some rp →
      rp = UInt32.ofNat (sv.congestion.recover.val + 1) ∧
      sv.congestion.recover.val + 1 ≤ sv.send.max.val)) ∧
  (sv.send_cold.prev_loss_end = 0#u64 ∧ (lossEpisode prev.agreed pTr).2 = none ∨
    ∃ w, (lossEpisode prev.agreed pTr).2 = some w ∧ sv.send_cold.prev_loss_end ≠ 0#u64 ∧
      UInt32.ofNat sv.send_cold.prev_loss_start.val = w.start ∧
      UInt32.ofNat sv.send_cold.prev_loss_end.val = w.windowEnd ∧
      sv.send_cold.prev_loss_start.val < sv.send_cold.prev_loss_end.val ∧
      ((lossEpisode prev.agreed pTr).1 = none →
        sv.send.max.val < sv.send_cold.prev_loss_end.val) ∧
      sv.send_cold.prev_loss_end.val - sv.send_cold.prev_loss_start.val < 2147483648 ∧
      sv.send_cold.prev_loss_start.val - sv.send.max.val < 2147483648 ∧
      sv.send_cold.prev_loss_end.val - sv.send.max.val < 2147483648) ∧
  (ectEver pProto = true → sv.agreed.ecn = .On) ∧
  (ecnMayMark pProto = true → sv.agreed.ecn = .On) ∧
  (ecnRequired pProto = true → (peerSyn pProto).isSome = true → sv.agreed.ecn = .On) ∧
  (eceOn pProto = true ↔ sv.ecn.ece_owed = true) ∧
  (cwrPending prev.agreed pProto = true → sv.ecn.cwr_owed = true) ∧
  (sv.ecn.cwr_owed = true → ectEver pProto = true → cwrPending prev.agreed pProto = true) ∧
  (((TcpLayerTier1.eceDataEnd sv.send).val ≤ sv.ecn.reduced_until.val →
      reducedThisWindow prev.agreed pTr = true ∧
    ∃ off, lastReductionOffset prev.agreed pTr = some off ∧ sentNew prev.agreed pTr ≤ off) ∧
    sv.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling sv.send ∧
    MarkerCovers (sv.agreed.ecn = .On) prev.agreed pTr (TcpLayerTier1.eceDataEnd sv.send).val
      sv.send.iss.val sv.ecn.reduced_until.val) ∧
  (match urgentEndOffset pTr with
   | none => sv.send_cold.urgent_active = false
   | some off =>
       (sv.send_cold.urgent_active = true →
         sv.send_cold.urgent.val = sv.send.iss.val + 1 + off) ∧
       (sv.send_cold.urgent_active = true ↔ ackedStreamOffset prev.agreed pProto < off)) ∧
  (RttProofs.tcp sv.rtt).Bounded ∧
  1000 ≤ sv.rtt.rto.val ∧ sv.rtt.rto.val ≤ 60000 ∧
  (rtoAfter tcpEndpointConfig.rto prev.agreed pTr).rto ≤ (sv.rtt.rto.val : Rat) ∧
  sv.rtt.short_syn_timeout = (rtoAfter tcpEndpointConfig.rto prev.agreed pTr).shortSyn ∧
  TcpProtoSpec.nagleOn tcpEndpointConfig (entries inc.log) =
    (match settings.nagle with | .On => true | .Off => false) ∧
  TcpProtoSpec.cubicOn (entries inc.log) =
    (match settings.algorithm with | .Cubic => true | .Reno => false) ∧
  TcpProtoSpec.r2AboveR1 tcpEndpointConfig.r1 (TcpProtoSpec.r2Now tcpEndpointConfig (entries inc.log)) =
    (if settings.r2_ms = seq.FAR then none else some (.timeoutsAndElapsed 4 settings.r2_ms.val)) ∧
  TcpProtoSpec.userTimeoutNow (entries inc.log) =
    (if settings.user_timeout_ms = seq.FAR then none else some settings.user_timeout_ms.val) ∧
  (TcpProtoSpec.keepAliveNow tcpEndpointConfig (entries inc.log)).1 =
    (settings.keep_alive_ms != seq.FAR) ∧
  (settings.keep_alive_ms ≠ seq.FAR →
    (TcpProtoSpec.keepAliveNow tcpEndpointConfig (entries inc.log)).2 = settings.keep_alive_ms.val) ∧
  TcpProtoSpec.reportsOn tcpEndpointConfig (entries inc.log) =
    (match settings.reports with | .On => true | .Off => false) ∧
  TcpProtoSpec.diffservNow tcpEndpointConfig (entries inc.log) = settings.tos.val / 4 ∧
  TcpProtoSpec.ttlNow tcpEndpointConfig (entries inc.log) =
    (match settings.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val) ∧
  TcpProtoSpec.openedPassively pTr =
    (match sv.opened with | .Passive => true | .Active => false) ∧
  (let net := match ends.network with
    | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
    | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
   sv.send_cold.ts_offset.val =
    (tcpTsOffset key net (UInt16.ofNat ends.local_port.val)
      (UInt16.ofNat ends.remote_port.val)) % 4294967296) ∧
  sv.agreed.receive_shift.val =
    (match sv.agreed.scaling with
     | .On => tcpShiftFor config.receive_bytes.val
     | .Off => 0) ∧
  TcpProtoSpec.phase prev.agreed pProto = .synchronized ∧
  (TcpProtoSpec.sndState prev.agreed pProto).synAcked = true ∧
  (∀ idx rx, pProto[idx]? = some (.received rx) →
    TcpProtoSpec.needsAck prev.agreed (pProto.take idx) rx = true →
    ∃ k tx, idx < k ∧ pProto[k]? = some (.sent tx) ∧
      TcpProtoSpec.acksRx prev.agreed (pProto.take idx) rx tx = true) ∧
  (∀ t, nowv ≤ t → bytesSent pProto t = bytesSent pProto nowv) ∧
  sv.agreed.receive_mss.val + 20 ≤ 1480 ∧
  sv.agreed.send_shift.val ≤ 14 ∧
  sv.agreed.receive_shift.val ≤ 14 ∧
  (settings.keep_alive_ms = seq.FAR ∨
    (1 ≤ settings.keep_alive_ms.val ∧ settings.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
  (settings.user_timeout_ms = seq.FAR ∨
    (1 ≤ settings.user_timeout_ms.val ∧ settings.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
  (TcpProtoSpec.crossingSyns pProto = false →
    (∀ s1 ∈ TcpProtoSpec.ourSyns pProto, ∀ s2 ∈ TcpProtoSpec.ourSyns pProto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
    (∀ s1 ∈ TcpProtoSpec.peerSyns pProto, ∀ s2 ∈ TcpProtoSpec.peerSyns pProto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty)) ∧
  (∀ e ∈ pProto, ∀ t n,
    (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
      TcpProtoSpec.fixedHeaderLen + 12 ≤ n) ∧
  sv.state = .TimeWait ∧
  sv.send.una = sv.send.max ∧
  sv.send.next = sv.send.max ∧
  sv.recv.fin = true ∧
  sv.ack_owed = false ∧
  sv.recv.unacknowledged.val ≤ (ackAllowance prev.agreed pProto).1 ∧
  ((ackAllowance prev.agreed pProto).2 = true → sv.recv.unacknowledged = 0#u8) ∧
  sv.probes_unanswered.val ≤ keepAlivesUnanswered prev.agreed pProto ∧
  sv.karn.active = false ∧
  sv.ends = ends ∧
  SavedRestoreWf sv nowv ∧
  (∀ s, (TcpProtoSpec.ourSyns pProto).find? (·.isSynAck) = some s →
    (!s.tsValues.isEmpty) = prev.agreed.tsOk) ∧
  -- the TIME-WAIT log's congestion and CWR closures (`RowMatchesInc.stream_closed` of the
  -- TIME-WAIT row at the reopen)
  TcpLayerTopInv.StreamClosed (network prev.pair) prev.agreed pTr

end TcpLayerTopTimersTickSlot

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type}

/-- The facts every slot with a four-tuple carries, with `matched` the clause
that ties the row to its incarnation (`ConnectedRowWf` states it as "the slot's
last record is some `inc` the row matches"; `ProcRowOk` names `inc'`). -/
structure ConnectedRowWfWith
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (matched : Prop) (row : conn.Conn Bf Rn) : Prop where
  iss_min : seq.CYCLE.val ≤ row.send.iss.val
  iss_le_una : row.send.iss.val ≤ row.send.una.val
  una_le_next : row.send.una.val ≤ row.send.next.val
  next_le_max : row.send.next.val ≤ row.send.max.val
  max_lt_limit : row.send.max.val < seq.LIMIT.val
  /-- Room for the outstanding octets, FIN and ISN within the sequence space. -/
  send_room : row.send.max.val - row.send.una.val + finRoom row.send.fin ≤ 1073741826 ∧
    sendEnd row + 3 + isnRoom row ≤ seq.LIMIT.val
  send_window_limit : row.send.window.val ≤ 1073741824
  max_window_limit : row.send.max_window.val ≤ 1073725440
  send_shift_le : row.agreed.send_shift.val ≤ 14
  receive_shift_le : row.agreed.receive_shift.val ≤ 14
  irs_min : seq.CYCLE.val ≤ row.recv.irs.val
  irs_le_next : row.recv.irs.val ≤ row.recv.next.val
  next_le_edge : row.recv.next.val ≤ row.recv.edge.val
  window_limit : row.recv.edge.val - row.recv.next.val ≤ 1073741824
  window_fits_shift : row.recv.edge.val - row.recv.next.val ≤ 65535 * 2 ^ row.agreed.receive_shift.val
  edge_lt_limit : row.recv.edge.val < seq.LIMIT.val - 1
  config_valid : (RttProofs.config row.rtt_config).Valid
  estimate_bounded : (RttProofs.tcp row.rtt).Bounded
  rto_min : 1000 ≤ row.rtt.rto.val
  rto_max : row.rtt.rto.val ≤ 60000
  keep_alive_from : row.keep_alive_from.val ≤ row.now.val
  una_since : row.retrans.una_since.val ≤ row.now.val
  outstanding_since : row.outstanding_since.val ≤ row.now.val
  last_heard : row.last_heard.val ≤ row.now.val
  tx_checksum_mtu : TxChecksumAndMtuOk row
  congestion_wf : CongestionWf row.congestion row.cc.cubic
  /-- A sent FIN sits right after the send buffer's text, or the buffer is empty once it is acknowledged. -/
  fin_sent : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
    (row.send.una.val ≤ at'.val → at'.val = textStart row + row.send_buffer.len.val) ∧
    (at'.val < row.send.una.val → row.send_buffer.len.val = 0)
  window_storage : row.recv.edge.val - row.recv.next.val ≤
    ((bufLaw laws).view row.recv_buffer.storage).length - row.recv_buffer.len.val
  probe_since : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ row.now.val
  matched : matched

/-- The well-formedness of one slot's row, with `matched` as in `ConnectedRowWfWith`. -/
structure RowSlotWfWith
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem) (config : memory.Config)
    (matched : Prop) (row : conn.Conn Bf Rn) : Prop where
  recv_ring : RingWf (bufLaw laws) row.recv_buffer
  send_ring : RingWf (bufLaw laws) row.send_buffer
  recv_storage : config.receive_bytes.val ≤ ((bufLaw laws).view row.recv_buffer.storage).length
  send_storage : config.send_bytes.val ≤ ((bufLaw laws).view row.send_buffer.storage).length
  early_rows : config.runs.val ≤ ((runsLaw laws).view row.early.rows).length
  sacked_rows : config.runs.val ≤ ((runsLaw laws).view row.sacked.rows).length
  sack_board : TcpLayerSackInv.SackBoardInv (runsLaw laws) row
  early_runs : TcpLayerSackInv.RunsInv (runsLaw laws) row.early row.recv.next.val
    (min row.recv.edge.val
      (row.recv.next.val +
        (((bufLaw laws).view row.recv_buffer.storage).length - row.recv_buffer.len.val)))
  ack_delay_le : row.ack_delay_ms.val ≤ 200
  challenge_le : row.challenge.count.val ≤ row.settings.challenge_limit.val
  keep_alive_ms_ok : row.keep_alive_ms = seq.FAR ∨
    (1 ≤ row.keep_alive_ms.val ∧ row.keep_alive_ms.val ≤ seq.FAR.val / 4)
  user_timeout_ms_ok : row.user_timeout_ms = seq.FAR ∨
    (1 ≤ row.user_timeout_ms.val ∧ row.user_timeout_ms.val ≤ seq.FAR.val / 4)
  idle_off_iff : row.idle = conn.Idle.Off ↔
    (row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR)
  closed : row.state = .Closed →
    row.owes = (match row.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
    row.timers.wake = seq.FAR ∧
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  listener : row.state = .Listen → row.timers.wake = seq.FAR ∧ matched
  connected : HasFourTuple row.state → ConnectedRowWfWith laws matched row

variable {M Bf Rn Rw Ow : Type}

/-- Frame lemma: a step that keeps the buffers, run tables, send and receive
records and the settings a slot's invariant reads keeps `RowSlotWfWith`; the
step states only the closed, listener and connected clauses of the new row. -/
theorem RowSlotWfWith.frame
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
    {matched matched' : Prop} {row row' : conn.Conn Bf Rn} (h : RowSlotWfWith laws config matched row)
    (recv_buffer : row'.recv_buffer = row.recv_buffer)
    (send_buffer : row'.send_buffer = row.send_buffer)
    (early : row'.early = row.early) (sacked : row'.sacked = row.sacked)
    (recv : row'.recv = row.recv) (send : row'.send = row.send)
    (ack_delay_ms : row'.ack_delay_ms = row.ack_delay_ms)
    (settings : row'.settings = row.settings) (challenge : row'.challenge = row.challenge)
    (keep_alive_ms : row'.keep_alive_ms = row.keep_alive_ms)
    (user_timeout_ms : row'.user_timeout_ms = row.user_timeout_ms) (idle : row'.idle = row.idle)
    (closed : row'.state = .Closed →
      row'.owes = (match row'.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
      row'.timers.wake = seq.FAR ∧ (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (listener : row'.state = .Listen → row'.timers.wake = seq.FAR ∧ matched')
    (connected : HasFourTuple row'.state → ConnectedRowWfWith laws matched' row') :
    RowSlotWfWith laws config matched' row' where
  recv_ring := by rw [recv_buffer]; exact h.recv_ring
  send_ring := by rw [send_buffer]; exact h.send_ring
  recv_storage := by rw [recv_buffer]; exact h.recv_storage
  send_storage := by rw [send_buffer]; exact h.send_storage
  early_rows := by rw [early]; exact h.early_rows
  sacked_rows := by rw [sacked]; exact h.sacked_rows
  sack_board := by simpa only [TcpLayerSackInv.SackBoardInv, send, sacked] using h.sack_board
  early_runs := by rw [recv, recv_buffer, early]; exact h.early_runs
  ack_delay_le := by rw [ack_delay_ms]; exact h.ack_delay_le
  challenge_le := by rw [settings, challenge]; exact h.challenge_le
  keep_alive_ms_ok := by rw [keep_alive_ms]; exact h.keep_alive_ms_ok
  user_timeout_ms_ok := by rw [user_timeout_ms]; exact h.user_timeout_ms_ok
  idle_off_iff := by rw [idle, keep_alive_ms, user_timeout_ms]; exact h.idle_off_iff
  closed := closed
  listener := listener
  connected := connected

/-- `matched` for a slot whose last record is `last`: it is some `inc` the row
matches, and the row's generation is positive. -/
abbrev LastIncMatched
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (last : Option (Inc Msg)) (l : List (CallsEv Msg)) (nm : Nat)
    (row : conn.Conn Bf Rn) : Prop :=
  ∃ inc, last = some inc ∧
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc ∧
    row.generation.val > 0

abbrev RowSlotWf
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem) (config : memory.Config)
    (last : Option (Inc Msg)) (l : List (CallsEv Msg)) (nm : Nat)
    (row : conn.Conn Bf Rn) : Prop :=
  RowSlotWfWith laws config (LastIncMatched laws last l nm row) row

/-- The rows' clauses of group 1: per-slot buffer/ring/run-table well-formedness, SACK
scoreboard `RunsInv` (`Apart` + `[una, max]`), sequence liftoff bounds
(`CYCLE..LIMIT`), cached `tx_base_sum`/`tx_max_len`, `TcpLayerSegmentFin` FIN
offset, RTT / idle / shift / window bounds, 1-to-1 link to `HostReads` (`cs`), and
4-tuple / listener uniqueness (`MUST-41`/`MUST-42`). -/
structure RowsBody (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) : Prop where
  count_ok : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n ∧
    config.connections.val ≤ n.val
  cold_mask_sound : ∀ i row, SlotSome mem s i row → ColdMaskSound row
  live_no_reset : ∀ i row, SlotSome mem s i row → row.state ≠ .Closed → row.reset = conn.Reset.None
  live_no_close_report : ∀ i row, SlotSome mem s i row → row.state ≠ .Closed →
    row.reports.close = conn.CloseReport.None
  est_fin_none : ∀ i row, SlotSome mem s i row →
    row.state = .Established → row.send.fin = .None
  /-- An ESTABLISHED row has not taken the peer's FIN: `arrive_fin` (arrive.rs) is the
  only `recv.fin := true` and moves ESTABLISHED to CLOSE-WAIT in the same call. -/
  est_recv_fin : ∀ i row, SlotSome mem s i row →
    row.state = .Established → row.recv.fin = false
  rx_shift_eq : ∀ i row, SlotSome mem s i row →
    tcpShiftFor ((bufLaw laws).view row.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val
  retrans_limits_wf : ∀ i row, SlotSome mem s i row →
    row.retrans.r2_syn_ms = 180000#u64
  syn_una_iss_sync : ∀ i row, SlotSome mem s i row → HasFourTuple row.state →
    ((row.state = .SynSent ∨ row.state = .SynReceived) → row.send.una = row.send.iss) ∧
    (row.send.una = row.send.iss →
      row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨ row.state = .Closing)
  ts_offset_sync : ∀ i row, SlotSome mem s i row → HasFourTuple row.state →
    let net := match row.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
    row.send_cold.ts_offset.val =
      (tcpTsOffset key net (UInt16.ofNat row.ends.local_port.val)
        (UInt16.ofNat row.ends.remote_port.val)) % 4294967296
  receive_shift_sync : ∀ i row, SlotSome mem s i row → HasFourTuple row.state →
    row.agreed.receive_shift.val =
      (match row.state, row.agreed.scaling with
       | .SynSent, _ => tcpShiftFor config.receive_bytes.val
       | _, .On => tcpShiftFor config.receive_bytes.val
       | _, .Off => 0)
  pre_sync_clean : ∀ i row, SlotSome mem s i row →
    (row.state = .Closed →
      row.recv.edge.val - row.recv.next.val ≤ 1073741824) ∧
    (row.state = .Listen →
      row.send.fin = conn.Fin.None ∧ row.recv.fin = false ∧
      row.recv_buffer.len = 0#usize ∧
      row.recv.edge.val - row.recv.next.val ≤ 1073741824) ∧
    (row.state = .SynSent →
      row.recv.fin = false ∧ row.recv_buffer.len = 0#usize ∧
      row.send.max.val ≤ row.send.iss.val + 1 ∧
      row.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
      row.early.len = 0#usize)
  send_max_le_buf : ∀ i row, SlotSome mem s i row → HasFourTuple row.state →
    row.send.max.val ≤ textStart row + row.send_buffer.len.val +
      (match row.send.fin with | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0)
  /-- A reopened SYN stays clean when preceded by carried settings. -/
  reopen_no_syn_data : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
    ∀ y m, (inc.start = .reopened ∧
      inc.carried.getLast? = some (.entry (.received y m))) →
      y.d.queued = [] ∧ y.seg.header.flags.fin = false
  listen_start_clean : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
    TcpProtoSpec.nextStart inc.toConn = .listen →
      TcpProtoSpec.proj (TcpProtoSpec.entries (TcpProtoSpec.startPrefix inc.agreed inc.log)) = []
  all_syns_ws : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
    TcpProtoSpec.crossingSyns inc.proto = false →
    (∀ s1 ∈ TcpProtoSpec.ourSyns inc.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
    (∀ s1 ∈ TcpProtoSpec.peerSyns inc.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns inc.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty)
  slot_wf : ∀ i row, SlotSome mem s i row →
    RowSlotWf laws config (cs (slotRecordId i row)).getLast? l (slotRecordId i row) row
  closed_inc_ended : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
    ¬ ActiveRowOwns mem laws s l nm inc →
      ended inc.proto = true ∧
      (∃ net, network inc.pair = some net ∧
        EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
          inc.agreed (entries inc.log) inc.start.isReopened ∧
        owedReplies inc.agreed inc.proto = [] ∧
        pendingAbort inc.agreed inc.proto = false ∧
        (((lastAck inc.agreed inc.proto && ourFinAcked inc.agreed inc.proto) ||
          timeWait inc.agreed inc.proto) = true → ended inc.proto = true) ∧
        NoPendingEndpointObligations tcpEndpointConfig inc.agreed
          (entries inc.log) inc.start.isReopened ∧
        ((entries inc.log).any Entry.closeCall = true →
          (ourFinSeq inc.proto).isSome = true ∨ ended inc.proto = true) ∧
        ((entries inc.log).any Entry.abortCall = true → ended inc.proto = true) ∧
        RetransmittedOnExpiry inc.agreed (entries inc.log) ∧
        ActiveOpenSentOk net inc.agreed (entries inc.log)) ∧
      ((tcpHostForm config.receive_bytes key).Recoverable l
          ((tcpHostForm config.receive_bytes key).latest l) →
        AckDeadlinesOkCalls l nm inc.agreed inc.proto ∧
        FinishedAckOkCalls l nm inc.agreed inc.proto)
  unique_tcb : ∀ i j r1 r2, i ≠ j →
    SlotSome mem s i r1 → SlotSome mem s j r2 →
    HasFourTuple r1.state → HasFourTuple r2.state → r1.ends ≠ r2.ends
  unique_listen : ∀ i j r1 r2, i ≠ j →
    SlotSome mem s i r1 → SlotSome mem s j r2 →
    r1.state = .Listen → r2.state = .Listen →
    r1.ends.local_port = r2.ends.local_port →
    bounds_overlap r1.bound r2.bound = ok false
  /-- The saved incarnation retains the state needed to return to TIME-WAIT.
  Configuration is read from the current row and its latest call history. -/
  reopen_saved_sync : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
    row.reopen.from_tw = true →
    row.state = .SynReceived ∧
    inc.start = .reopened ∧
    ∃ sv pre prev, row.reopen.saved = some sv ∧
      cs (slotRecordId i row) = pre ++ [prev, inc] ∧
      TcpLayerTopTimersTickSlot.ReopenBody config key inc prev sv row.settings row.reopen.prev_max row.ends
        ((bufLaw laws).view row.recv_buffer.storage).length row.now.val ∧
      ReopenSeatIss row

/-- Group 1 (`rows`): the rows' clauses (`RowsBody`) and the host's: names
below the host's generation. -/
structure RowsInv (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) : Prop extends RowsBody mem laws config key s cs l where
  /-- Every name the host gave has a generation at most the host's, the
  generation of the last name an OPEN gave: the next OPEN's name is new,
  whatever row is seated in its place. -/
  gen_mono : ∀ i g, tcpNameId { row := i, generation := g } ∈ names (toHostLog l) →
    g.val ≤ s.generation.val

end TcpLayerTopInv
