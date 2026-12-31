import TcpLayer.Lemmas.Handshake.Conn.Ops.StartSendingEdge
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Run
import TcpLayer.Lemmas.Handshake.DeviceMss
import TcpLayer.Lemmas.Frame.Outer.UserConnAcceptSynWithMtu
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynZeroOfHeader

/-!
# The row the rebuilt <SYN> is accepted on, by name

The accept step of a seated cookie confirmation (`Run.accept`) is the
ordinary LISTEN <SYN> receipt (`accept_syn`) on the rebuilt <SYN>
(`rebuiltSynSeg`: SEG.SEQ-1, SYN only, the confirmation's window, no other
field) with the cookie's MSS, no window scale and no SACK. `Accepted` names
the facts of the accepted row the seated row's premises read; `Run.acceptedFacts`
reads them off the accept step's specs (`accept_syn_spec`,
`accept_syn_with_estimator_spec`, `accept_syn_send_sync`, ...) and the
host's row invariant (`AcceptedSynRowFacts`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostCalls (TcpHostConfig RowPlaces)
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}

/-- The facts of the row `a` that the rebuilt <SYN> `sg` (a confirmation's,
`rebuiltSynSeg`) is accepted on, from the row `row` in LISTEN at `eff`, for
`ends`, with the cookie's MSS `peerMss`. -/
structure Accepted {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (config : RowPlaces) (row a : conn.Conn Bf Rn) (eff : U64) (sg : arrive.Seg)
    (ends : conn.Ends) (peerMss : U16) (peerIsn : U32) (deviceMtu : Aeneas.Std.U32) : Prop where
  facts : TcpLayerTopHandshakeArriveListenSyn.AcceptedSynRowFacts laws config row a ends eff
  bound : a.bound = row.bound
  listenerPort : a.listener_port = row.listener_port
  /-- No end is recorded on it, and it is released as the LISTEN row is. -/
  unended : row.incarnation.ended = none →
    a.incarnation.ended = none ∧ a.orphaned = row.orphaned
  ackOwed : a.ack_owed = false
  iss : a.send.iss = seq.CYCLE
  next : a.send.next = seq.CYCLE
  edge : a.send.edge.val ≤ 4294967296
  taken : a.send.taken.val ≤ 65535
  window : a.send.window.val = sg.window.val
  fin : a.send.fin = .None
  sendStorage : a.send_buffer.storage = row.send_buffer.storage
  sendLen : a.send_buffer.len = 0#usize
  irs : a.recv.irs.val = seq.CYCLE.val + peerIsn.val
  rnext : a.recv.next.val = a.recv.irs.val + 1
  recvStorage : a.recv_buffer.storage = row.recv_buffer.storage
  recvLen : a.recv_buffer.len = 0#usize
  earlyLen : a.early.len = 0#usize
  rfin : a.recv.fin = false
  sackedLen : a.sacked.len = 0#usize
  probes : a.probes_unanswered = 0#u8
  reopen : a.reopen = row.reopen
  nagle : a.nagle = row.nagle
  ackDelay : a.ack_delay_ms = row.ack_delay_ms
  keepAliveMs : a.keep_alive_ms = row.keep_alive_ms
  userTimeoutMs : a.user_timeout_ms = row.user_timeout_ms
  r2Ms : a.settings.r2_ms = row.settings.r2_ms
  tos : a.tos = row.tos
  hop : a.hop_limit = row.hop_limit
  challenge : a.challenge = conn.ChallengeLimit.DEFAULT
  algorithm : a.settings.algorithm = row.settings.algorithm
  eceOwed : a.ecn.ece_owed = false
  cwrOwed : a.ecn.cwr_owed = false
  reducedUntil : a.ecn.reduced_until = 0#u64
  karn : a.karn.active = false
  urgentSignaled : a.recv_cold.urgent_signaled = false
  lastAckSent : a.last_ack_sent = a.recv.next
  sendMss : a.agreed.send_mss.val ≤
    min (max peerMss.val 48) (TcpEffect.deviceMss ends.network deviceMtu).val -
      (match a.agreed.stamps with | .On => 12 | .Off => 0)
  probeAnswered : a.probe_answered = conn.Answered.No
  hasRxAckWindow : a.has_rx_ack_window = false
  unacknowledged : a.recv.unacknowledged = 0#u8
  rto : a.rtt.rto.val = 1000
  shortSyn : a.rtt.short_syn_timeout = false
  tsBytes : a.send_cold.ts_bytes = 0#u32
  tsBytesAt : a.send_cold.ts_bytes_at = 0#u64
  urgentActive : a.send_cold.urgent_active = false
  urgent : a.recv.urgent = a.recv.next
  scaling : a.agreed.scaling = .Off
  retransmissions : a.retrans.retransmissions = 0#u8
  ecn : a.agreed.ecn = .On →
    arrive.has (TcpEffect.rebuiltSynSeg sg peerIsn).flags arrive.ECE = ok true ∧
      arrive.has (TcpEffect.rebuiltSynSeg sg peerIsn).flags arrive.CWR = ok true
  receiveShift : a.agreed.receive_shift.val = 0
  sack : a.agreed.sack = .Off
  estimate : a.rtt.estimate = none
  settings : a.settings = row.settings
  earlyFin : a.recv_cold.early_fin = seq.FAR
  sendShift : a.agreed.send_shift.val = 0
  congestionMss : a.congestion.mss = a.agreed.send_mss
  recovery : a.congestion.recovery = .None
  cwnd : a.congestion.cwnd.val = TcpProtoSpec.initialWindow a.congestion.mss.val
  ssthresh : a.congestion.ssthresh.val = 65535 * 2 ^ 14
  epoch : a.cc.cubic.epoch_active = false
  maxWindow : a.send.max_window.val = sg.window.val
  wl1 : a.send.wl1 = a.recv.irs
  wl2 : a.send.wl2 = a.send.iss
  probeSeen : a.retrans.probe_seen = false
  probeMs : a.retrans.probe_ms = 0#u64
  probeOwed : a.retrans.probe_owed = .No
  firstHandoff : a.retrans.first_handoff = .None
  repair : a.congestion.repair = .Sack → a.agreed.sack = .On
  invalidAck : a.recv_cold.invalid_ack_at = seq.FAR
  receiveMss : a.agreed.receive_mss = TcpEffect.deviceMss ends.network deviceMtu
  flight : a.flight = TcpEffect.flightCleared row.flight
  nextRtt : a.next_rtt_config = row.next_rtt_config
  stamps : a.agreed.stamps = .Off
  keepAliveFrom : a.keep_alive_from = eff
  unaSince : a.retrans.una_since = eff
  retrySince : a.retrans.retry_since = eff
  lastHeard : a.last_heard = eff
  probeSince : a.retrans.probe_since = seq.FAR

section
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {ackOwed : Bool} {seatedRow : conn.Conn Bf Rn}
  {sent : U64}

/-- The accepted row's facts, by name. -/
theorem Run.acceptedFacts
    (run : Run mem laws config key cookieKey deviceMtu s cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) :
    Accepted laws (config.places (slotRecordId at_ row)) row accepted eff sg ends peerMss peerIsn deviceMtu := by
  have acc := run.accept
  obtain ⟨a1, hacc1, -, -, -, h1_bound, -, -, -, -, h1_ack_ow, -, -, -, h1_iss, -, h1_nxt, -,
      h1_win, h1_fin, h1_sbs, -, h1_sbl, h1_irs, h1_rnxt, -, h1_rbs, -, h1_rbl, -, h1_el, h1_rfin,
      -, h1_sl, -, -, -, -, -, -, -, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_spec _ _ _ _ (bufLaw laws) { row with now := eff }
      (some peerMss) none fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends eff
      deviceMtu
  obtain rfl := Library.ok_inj (hacc1.symm.trans acc)
  have readback := TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_estimator_spec _ _ _ _
    (bufLaw laws) { row with now := eff } a1 (some peerMss) none
    fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends eff deviceMtu run.listening acc
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, h2_kaf, h2_unas, h2_outs, h2_lh, -, -, -, -, h2_prb, -, h2_reopen, h2_nag, -,
      h2_ad, h2_ka, h2_ut, h2_r2, h2_tos, h2_hop, h2_ch, h2_alg, h2_ece, h2_cwr, -, h2_red,
      h2_karn, h2_urg, h2_las, h2_smss, -, -, -, -, h2_ps, -, h2_pa, h2_hraw, h2_unack, -, h2_rto,
      h2_sst, h2_tsb, h2_tsba, h2_urga, h2_rurg, h2_scaling, h2_retx, -, h2_ecn, -, h2_rshift,
      h2_sack⟩, h3_est, h3_set, -, h3_marker, h3_shift, ⟨h3_cmss, h3_rec, h3_cwnd, h3_ssth⟩,
      h3_epoch⟩ := readback
  have scOff : a1.agreed.scaling = .Off := by
    cases h : a1.agreed.scaling
    · rfl
    · have := h2_scaling.mp h; cases this
  have nextRtt := TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_next_rtt_config _ _ _ _ acc
  have rowFacts := run.rowFacts
  obtain ⟨maxw, wl1, wl2⟩ := TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_send_sync _ _ _ _ (bufLaw laws)
    _ _ _ _ _ _ _ _ _ acc
  obtain ⟨probeSeen, probeMs, handoff, repair, probeOwed⟩ :=
    TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_retrans_and_repair _ _ _ _ (bufLaw laws)
      _ _ _ _ _ _ _ _ _ run.listening acc
  have binding : TcpLayerOuter.Has row.bound row.listener_port none row.send_cold.iw_sent a1 :=
    (TcpLayerOuter.user_Conn_accept_syn_with_mtu_out _ _ _ _ { row with now := eff } (some peerMss)
      none .No (TcpEffect.rebuiltSynSeg sg peerIsn) ends eff deviceMtu (m := none) ⟨rfl, rfl, fun _ h => (nomatch h), Or.inl rfl⟩).run a1 run.accept
  have stampsRead := TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_stamps _ _ _ _ (bufLaw laws)
    { row with now := eff } a1 (some peerMss) none .No (TcpEffect.rebuiltSynSeg sg peerIsn) ends eff deviceMtu
    run.listening acc
  have stOff : a1.agreed.stamps = .Off := by
    cases hst : a1.agreed.stamps
    · rfl
    · have := stampsRead
      simp only [TcpEffect.rebuiltSynSeg, Option.isSome_none, Bool.and_false] at this
      change (match a1.agreed.stamps with | .On => true | .Off => false) = false at this
      rw [hst] at this; cases this
  have hirs : a1.recv.irs.val = seq.CYCLE.val + peerIsn.val := h1_irs
  exact {
    facts := rowFacts
    bound := binding.1
    listenerPort := binding.2.1
    unended := fun quiet =>
      TcpLayerOuter.accept_syn_with_mtu_no_end (c := { row with now := eff }) quiet run.accept
    ackOwed := h1_ack_ow
    iss := h1_iss
    next := h1_nxt
    edge := (TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_edge acc).le
    taken := TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_taken acc
    window := h1_win
    fin := h1_fin
    sendStorage := h1_sbs
    sendLen := h1_sbl
    irs := hirs
    rnext := by rw [h1_rnxt, h1_irs]
    recvStorage := h1_rbs
    recvLen := h1_rbl
    earlyLen := h1_el
    rfin := h1_rfin
    sackedLen := h1_sl
    probes := h2_prb
    reopen := h2_reopen
    nagle := h2_nag
    ackDelay := h2_ad
    keepAliveMs := h2_ka
    userTimeoutMs := h2_ut
    r2Ms := h2_r2
    tos := h2_tos
    hop := h2_hop
    challenge := h2_ch
    algorithm := h2_alg
    eceOwed := h2_ece
    cwrOwed := h2_cwr
    reducedUntil := h2_red
    karn := h2_karn
    urgentSignaled := h2_urg
    lastAckSent := h2_las
    sendMss := h2_smss
    probeAnswered := h2_pa
    hasRxAckWindow := h2_hraw
    unacknowledged := h2_unack
    rto := h2_rto (run.rows.next_rtt_default at_ row run.slot)
    shortSyn := h2_sst
    tsBytes := h2_tsb
    tsBytesAt := h2_tsba
    urgentActive := h2_urga
    urgent := h2_rurg
    scaling := scOff
    retransmissions := h2_retx
    ecn := h2_ecn
    receiveShift := by rw [h2_rshift, scOff]
    sack := h2_sack
    estimate := h3_est
    settings := h3_set
    earlyFin := h3_marker
    sendShift := h3_shift scOff
    congestionMss := h3_cmss
    recovery := h3_rec
    cwnd := h3_cwnd
    ssthresh := h3_ssth
    epoch := h3_epoch
    maxWindow := maxw
    wl1 := wl1
    wl2 := wl2
    probeSeen := probeSeen
    probeMs := probeMs
    probeOwed := probeOwed
    firstHandoff := handoff
    repair := repair
    invalidAck := TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_invalid_ack_at _ _ _ _ _ _ _ _ _ _ _ _ _
      acc
    receiveMss := (TcpLayerDeviceMss.accept_syn_with_mtu_mss _ _ _ _ _ _ _ _ _ _ _ _ deviceMtu
      run.accept).2.1
    flight := (TcpLayerListenMtu.accept_syn_with_mtu_flight acc).1
    nextRtt := nextRtt
    stamps := stOff
    keepAliveFrom := h2_kaf
    unaSince := h2_unas
    retrySince := h2_outs
    lastHeard := h2_lh
    probeSince := h2_ps }

end

end TcpLayerCookieSeatedPremises
