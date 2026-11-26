import TcpLayerTopHandshakeSynRecvClassifyAck
import TcpLayerTopHandshakeSynRecvClassifyRfc
import TcpLayerTopDataGeneralClassify

/-! # The SYN-RECEIVED classifier's facts and outcomes (`TcpLayerTopHandshakeSynRecvClassifyEnv`)

* `SynRecvEnv`: the facts of a `SYN-RECEIVED` row `c` and of the log `p`
  (agreement `a`) it stands for that the classifier reads, each with the
  invariant field that gives it.
* `Outcome`: how a run of `arrive_open_general_with` on such a row ends, each
  case with the receiver's decision `openRx` (`TcpLayerTopDataGeneralRx`).
* `recvOk_unprocessed_sr`: a decision that is not `.process` meets `RecvOk`
  once it meets `ActionOk`.
* `openRowWf_synAcked`: the row the handshake-completing ACK makes
  (`synAckedRow`) is a well-formed open row.
* `syn_pos_iff`: an acceptable SYN lies at or past RCV.NXT (the Rust's test)
  exactly when its sequence number is in the window (`rfc/tcp`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopHandshakeSynRecvClassifyAck TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopDataTake (OpenRowWf)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvClassifyEnv

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The facts of a `SYN-RECEIVED` row `c` and of the log `p` (agreement `a`,
receive state `rs`) that the classifier reads. -/
structure SynRecvEnv (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (a : Agreed) (p : List Event) (rs : ReceiveState) : Prop where
  /-- The row is in SYN-RECEIVED. -/
  state : c.state = .SynReceived
  /-- `OpenRowWf` of the row but for its state: the ring, run-table, sequence,
  RTT, congestion and checksum facts of `RowsInv.slot_wf`, `SackColdSync` from
  `RowsInv.cold_mask_sound`, and the run-table length bounds `OpenRowWf` takes. -/
  open_wf : OpenRowWf lwB lwE { c with state := .Established }
  /-- `RowsInv.cold_mask_sound`. -/
  cold : ColdMaskSound c
  /-- `RowsInv.slot_wf`. -/
  challenge_le : c.challenge.count.val ≤ c.challenge.limit.val
  /-- SND.UNA is ISS in SYN-RECEIVED (`RowsInv.syn_una_iss_sync`). -/
  una_iss : c.send.una = c.send.iss
  /-- No FIN was sent: a sent FIN would make the log synchronized
  (`RowMatchesInc.fin_sent_iff` with `RowMatchesInc.phase_eq`). -/
  fin : c.send.fin = .None ∨ c.send.fin = .Queued
  /-- A row reopened from TIME-WAIT keeps the saved incarnation
  (`RowsInv.reopen_saved_sync`). -/
  reopen_saved : c.reopen.from_tw = true → c.reopen.saved.active = true
  /-- `RowMatchesInc.phase_eq`. -/
  phase : phase a p = .synReceived
  /-- `RowMatchesInc.state_sync`. -/
  time_wait : timeWait a p = false
  /-- `RowMatchesInc.syn_recv_passive`. -/
  passive : passiveOpen p = true ↔ (c.opened = .Passive ∨ c.reopen.from_tw = true)
  /-- `RowMatchesInc.agreed_sync`. -/
  paws : a.pawsEnabled = true
  /-- Timestamps settled at the handshake (the log's endpoint trace). -/
  ts_now : tsOkNow a p = rxTsOn c
  /-- `RowMatchesInc.ts_sync`. -/
  ts_some : rxTsOn c = true → (tsState a p).isSome = true
  /-- `RowMatchesInc.ts_sync`. -/
  ts_sync : rxTsOn c = true → ∀ tc, tsState a p = some tc → TsSync c tc
  /-- The log's endpoint trace. -/
  lr_le : ∀ tc, tsState a p = some tc → tc.lastRecordMs ≤ tc.lastSegmentMs
  /-- `RowMatchesInc.rcv_sync`. -/
  rcv : receiveState a p = some rs
  /-- `RowMatchesInc.rcv_sync`. -/
  rcv_next : rs.next = rxRcvNxt c
  /-- The announced windows (`RowMatchesInc.rcv_sync` and the endpoint trace). -/
  in_window : ∀ s, InWindowOk { rcvNxt := rxRcvNxt c, rcvWnd := rxRcvWnd c, sentAcks := sentAcks a p }
    s (rxInWin c s)
  /-- Every announced window, from RCV.NXT on, is inside the current one
  (`RowMatchesInc.rcv_sync`). -/
  windows : ∀ sa ∈ sentAcks a p, ∀ w, remainingWindow (rxRcvNxt c) sa = some w →
    w.1 = rxRcvNxt c ∧ w.2 ≤ rxRcvWnd c
  /-- The endpoint trace. -/
  eff_wnd : ∀ x : Rx, x.d.rcvNxt = rxRcvNxt c → x.d.rcvWnd = rxRcvWnd c →
    effectiveRcvWnd a p x = rxRcvWnd c
  /-- The window field can announce RCV.WND (`RowsInv.slot_wf`, the shift in force). -/
  wnd_bound : rxRcvWnd c < 65536 * 2 ^ rcvShiftNow a p
  /-- `RowMatchesInc.snd_sync` (its SND.ISS < SND.MAX: the SYN,ACK sent). -/
  snd_una : (sndState a p).una = UInt32.ofNat c.send.una.val
  /-- `RowMatchesInc.snd_sync`. -/
  snd_nxt : (sndState a p).nxt = UInt32.ofNat c.send.max.val
  /-- `RowMatchesInc.snd_sync`. -/
  snd_max_wnd : (sndState a p).maxWnd = c.send.max_window.val

/-- The row `reset` makes of an actively opened `SYN-RECEIVED` row
(`reset_syn_recv_spec`): CLOSED, buffers flushed, an aborted report. -/
def abortedRow (c : conn.Conn B E) (m : U8) (rs : conn.ReopenState) : conn.Conn B E :=
  { c with
    state := .Closed,
    owes := match c.reset with | .None => false | .Owed _ _ _ _ _ _ _ => true,
    ack_owed := false,
    changed := true,
    keep_alive_owed := conn.KeepAlive.No,
    cold_mask := m,
    timers := conn.Timers.NONE,
    send := { c.send with
      buffer := { c.send.buffer with start := 0#usize, len := 0#usize },
      fin := .None },
    recv := { c.recv with
      buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
      early := { c.recv.early with len := 0#usize } },
    keep_alive_at := seq.FAR,
    user_timeout_at := seq.FAR,
    reports := { c.reports with close := .Aborted, pending := true },
    reopen := rs,
    sacked := { c.sacked with len := 0#usize } }

/-- How a run of `arrive_open_general_with` on a `SYN-RECEIVED` row ended, with
its reply. -/
inductive Outcome (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (c c' : conn.Conn B E) (a : Agreed) (p : List Event) (rs : ReceiveState)
    (t : Nat) (bts : Bytes) (arv : Arrival) (sg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (reply : arrive.Reply) : Prop where
  /-- Dropped, with no reply or with an ACK owed; the row changes only in what
  it owes. -/
  | nonProc (act : RxAction) (ceHon : Bool)
      (hnone : reply = .None)
      (hact : act = .dropSilent ∨ act = .replyAck)
      (hrecv : RecvOk net (tcpLocalConfigOf rb key) a p (openRx c t bts arv act ceHon rs.queued none))
      (hrow : NonProcRow c c')
      (hece : c'.ecn.ece_owed = (c.ecn.ece_owed || ceHon))
      (hreply : act = .replyAck → c'.owes = true ∧ c'.ack_owed = true)
  /-- An <RST> at RCV.NXT on an actively opened row: the connection is reset. -/
  | reset
      (hnone : reply = .None)
      (hrecv : RecvOk net (tcpLocalConfigOf rb key) a p (openRx c t bts arv .reset false rs.queued none))
      (hseq : arv.segment.header.seq = rxRcvNxt c)
      (hrst : arv.segment.header.flags.rst = true)
      (hactive : c.opened = .Active) (hnotw : c.reopen.from_tw = false)
      (hrow : arrive.Conn.reset iR iM eR eM c = ok c' ∧ ColdMaskSound c' ∧
        ∃ (m : U8) (rs' : conn.ReopenState), c' = abortedRow c m rs' ∧
          (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧
          rs'.from_tw = false ∧ rs'.tw_at_far = false ∧ rs'.saved.active = false)
  /-- An <RST> at RCV.NXT or a SYN at or past it on a passively opened row:
  back to LISTEN (`listenRow`; through `reset` the cold mask is refreshed). -/
  | toListenPassive
      (hnone : reply = .None)
      (hrecv : RecvOk net (tcpLocalConfigOf rb key) a p (openRx c t bts arv .toListen false rs.queued none))
      (hpassive : c.opened = .Passive) (hnotw : c.reopen.from_tw = false)
      (hrow : ∃ rs' : conn.ReopenState,
        rs'.from_tw = false ∧ rs'.tw_at_far = false ∧ rs'.saved.active = false ∧
        (arv.segment.header.flags.rst = false → c' = listenRow c rs') ∧
        (arv.segment.header.flags.rst = true →
          ∃ m : U8, c' = { listenRow c rs' with cold_mask := m, changed := true } ∧
            (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ ColdMaskSound c'))
  /-- An <RST> at RCV.NXT or a SYN at or past it on a row reopened from
  TIME-WAIT: back to the saved TIME-WAIT (`restore_time_wait`). -/
  | toListenRestore
      (hnone : reply = .None)
      (hrecv : RecvOk net (tcpLocalConfigOf rb key) a p (openRx c t bts arv .toListen false rs.queued none))
      (hreopen : c.reopen.from_tw = true)
      (hrow : arrive.Conn.restore_time_wait iR iM eR eM c = ok c')
  /-- An acceptable <ACK> at or below SND.UNA: dropped, the reset
  <SEQ=SEG.ACK><CTL=RST> answered. -/
  | replyRst
      (hreply : reply = .Reset sg.ack)
      (hrecv : RecvOk net (tcpLocalConfigOf rb key) a p (openRx c t bts arv .replyRst false rs.queued none))
      (hstep : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len =
        ok (.Reset (.Reset sg.ack), c))
      (hrow : c' = { c with owes := c.ack_owed || c.owes })
      (hack : arv.segment.header.flags.ack = true)
      (hrst0 : arv.segment.header.flags.rst = false)
      (hrange : ∃ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack ∧
        c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.una.val)
  /-- An acceptable <ACK> past SND.UNA: the row goes to ESTABLISHED (or
  FIN-WAIT-1, `synAckedRow`) and `arrive_ack_with` runs on that row;
  `.process` meets `ActionOk` whatever the processing decides. A `Step` other
  than `Go` ends the run there, `Go` goes on to the text and FIN. -/
  | process
      (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
      (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.ack = true)
      (hact : ∀ ceHon q samp,
        ActionOk (tcpLocalConfigOf rb key) a p (openRx c t bts arv .process ceHon q samp))
      (hstep : ∃ (ack w mw wl1 : U64) (cm : U8) (step : arrive.Step) (c2 : conn.Conn B E),
        seq.lift_seq c.send.una sg.ack = ok ack ∧
        c.send.una.val < ack.val ∧ ack.val ≤ c.send.max.val ∧
        c.send.una.val - c.send.max_window.val ≤ ack.val ∧
        w.val = sg.window.val * 2 ^ c.agreed.send_shift.val ∧
        mw.val = max c.send.max_window.val w.val ∧
        seq.lift_seq c.recv.next sg.seq = ok wl1 ∧
        (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound (synAckedRow c w mw wl1 ack cm) ∧
        arrive.Conn.arrive_ack_with iR iM eR eM (synAckedRow c w mw wl1 ack cm) sg sack sack_len =
          ok (step, c2) ∧
        (step ≠ .Go → reply = TcpLayerTopDataGeneralOpenBranch.stepReply step ∧
          c' = { c2 with owes := c2.ack_owed || c2.owes }) ∧
        (step = .Go → reply = .None))

/-! ## The decision of a segment that is not processed meets `RecvOk` -/

theorem recvOk_unprocessed_sr (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv lwB lwE c a p rs) (t : Nat) (bts : Bytes) (arv : Arrival)
    (hrecv : Received net bts (.accept arv.segment)) (ht : t = c.now.val)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck p x = false)
    (act : RxAction) (ceHon : Bool) (hne : act ≠ .process)
    (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false)
    (hact : ActionOk (tcpLocalConfigOf rb key) a p (openRx c t bts arv act ceHon rs.queued none)) :
    RecvOk net (tcpLocalConfigOf rb key) a p (openRx c t bts arv act ceHon rs.queued none) := by
  have hsy : synced a p = true := synced_of_sr a p env.phase
  refine recvOk_sr net rb key a p c t bts arv act ceHon rs.queued none rs hrecv hsy
    (peerSyn_of_sr a p env.phase) env.paws env.ts_now env.ts_some env.ts_sync env.lr_le ht env.rcv
    env.rcv_next (env.in_window _) env.wnd_bound ?_ hdisc ?_ hact
    (receiveQueueOk_unprocessed a p _ rs env.rcv hne rfl) (rttmOk_none net _ a p _ rfl) hce1
    (fun _ _ h => absurd h hne)
  · have hb : (act == .process) = false := by simpa using hne
    unfold isHandshakeSyn
    rw [hnc _ rfl]
    show ((act == .process || false) && _ && _) = false
    rw [hb]; rfl
  · intro hm
    unfold missingTs
    show (synced a p && tsOkNow a p && !arv.segment.header.flags.rst &&
      arv.segment.tsValues.isEmpty) = true
    rw [hsy, env.ts_now]
    simpa [rxMissing, Bool.and_assoc] using hm

/-! ## The row the handshake-completing ACK makes -/

theorem openRowWf_synAcked {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} (hwf : OpenRowWf lwB lwE { c with state := .Established })
    (w mw wl1 wl2 : U64) (cm : U8) (hw : w.val ≤ 1073725440) (hmw : mw.val ≤ 1073725440)
    (hcms : ColdMaskSound (synAckedRow c w mw wl1 wl2 cm)) :
    OpenRowWf lwB lwE (synAckedRow c w mw wl1 wl2 cm) :=
  { open_state := by
      rcases synAckedRow_state c w mw wl1 wl2 cm with h | h <;> rw [h] <;> exact True.intro
    wf_tx := hwf.wf_tx
    wf_rx := hwf.wf_rx
    sack_inv := hwf.sack_inv
    sack_sync := TcpLayerTopDataTake.sackColdSync_of_coldMaskSound hcms
    sack_cap := hwf.sack_cap
    early_cap := hwf.early_cap
    early_inv := hwf.early_inv
    send_cycle := hwf.send_cycle
    send_iss_una := hwf.send_iss_una
    send_una_nxt := hwf.send_una_nxt
    send_nxt_max := hwf.send_nxt_max
    send_max_lim := hwf.send_max_lim
    send_span := hwf.send_span
    send_win := by show w.val ≤ 1073741824; omega
    send_max_win := hmw
    send_shift := hwf.send_shift
    recv_shift := hwf.recv_shift
    recv_cycle := hwf.recv_cycle
    recv_irs_nxt := hwf.recv_irs_nxt
    recv_nxt_edge := hwf.recv_nxt_edge
    recv_win := hwf.recv_win
    recv_nxt_lim := hwf.recv_nxt_lim
    rtt_cfg := hwf.rtt_cfg
    rtt_b := hwf.rtt_b
    cong_wf := hwf.cong_wf
    tx_cache := hwf.tx_cache }

/-! ## The SYN's position -/

/-- An acceptable SYN lies at or past RCV.NXT (`pos`, SEG.SEQ lifted near
RCV.NXT) exactly when SEG.SEQ is in the window. -/
theorem syn_pos_iff (c : conn.Conn B E) {sg : arrive.Seg} {s : Segment} (h : SegRel sg s)
    (hB : 4294967296 ≤ c.recv.next.val) (hB2 : c.recv.next.val < 2 ^ 62)
    (hW : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hsyn : s.header.flags.syn = true) (hacc : rxInWin c s = true)
    (pos : U64) (hpos : seq.lift_seq c.recv.next sg.seq = ok pos) :
    c.recv.next.val ≤ pos.val ↔ inRange32 (rxRcvNxt c) (rxRcvWnd c) s.header.seq = true := by
  obtain ⟨pos', hpos', hposv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
  rw [hpos] at hpos'
  obtain rfl := TcpLayerArrive.ok_inj hpos'
  have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hL1 : 1 ≤ s.segLen := by unfold Segment.segLen; rw [hsyn]; simp only [↓reduceIte]; omega
  have hLlt : s.segLen < 1073741824 := by
    have h1 := h.text; have h2 := h.text_le
    unfold Segment.segLen; split <;> split <;> omega
  have hlay := TcpLayerAcceptable.layerOk_eq c.recv.next.val (rxRcvWnd c) sg.seq.val s.segLen hB hsq
    hW hLlt s h.seq_toNat rfl
  have hacc' : TcpLayerAcceptable.layerOk c.recv.next.val (rxRcvWnd c) sg.seq.val s.segLen = true := by
    rw [hlay]; exact hacc
  rw [hposv, syn_at_or_past_iff _ _ _ _ hB hsq hW hL1 hacc', TcpLayerAcceptable.inRange32_eq]
  simp only [rxRcvNxt, rxRcvWnd, h.seq_toNat, TcpLayerArrive.ofNat32, decide_eq_true_eq,
    TcpLayerAcceptable.dist]

end TcpLayerTopHandshakeSynRecvClassifyEnv
