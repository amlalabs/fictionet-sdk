import TcpLayer.Effect.Arrive.RetryPassiveSyn
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.General.Rx.Recv
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Heard
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.ReturnsToListen

/-! # The SYN-RECEIVED classifier's facts and outcomes (`TcpLayerTopHandshakeSynRecvClassifyEnv`)

* `SynRecvEnv`: the facts of a `SYN-RECEIVED` row `c` and of the log `p`
  (agreement `a`) it stands for that the classifier reads, each with the
  invariant field that gives it.
* `Outcome`: how a run of `arrive_open_general_with` on such a row ends, each
  case with the receiver's decision `openRx` (`TcpLayerTopDataGeneralRx`).
* `recvOk_unprocessed_sr`: a decision that is not `.process` meets `RecvOk`
  once it meets `ActionOk` and is no crossing SYN,ACK.
* `crossingSynAck_false_of_shape`: a decision on a segment without SYN, with
  RST, PAWS-rejected or missing its TSopt, or answered other than by
  processing or an ACK, is no crossing SYN,ACK (`crossingSynAckTests`).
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
open TcpLayerTopHandshakeSynRecvHeard
open TcpLayerEcnRefused (refusesEcn)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvClassifyEnv

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The facts of a `SYN-RECEIVED` row `c` and of the log `p` (agreement `a`,
receive state `rs`) that the classifier reads. -/
structure SynRecvEnv (deviceMtu : Aeneas.Std.U32) (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (a : Agreed) (p : List Event) (rs : ReceiveState) : Prop where
  /-- The row is in SYN-RECEIVED. -/
  state : c.state = .SynReceived
  send_cycle : seq.CYCLE.val ≤ c.send.iss.val
  send_iss_una : c.send.iss.val ≤ c.send.una.val
  send_una_nxt : c.send.una.val ≤ c.send.next.val
  send_nxt_max : c.send.next.val ≤ c.send.max.val
  send_max_lim : c.send.max.val < seq.LIMIT.val
  send_span : c.send.max.val - c.send.una.val ≤ 1073741826
  send_max_win : c.send.max_window.val ≤ 1073725440
  send_shift : c.agreed.send_shift.val ≤ 14
  recv_cycle : seq.CYCLE.val ≤ c.recv.irs.val
  recv_irs_nxt : c.recv.irs.val ≤ c.recv.next.val
  irs_near : c.recv.next.val - c.recv.irs.val ≤ 2147483648
  recv_nxt_lim : c.recv.next.val < seq.LIMIT.val
  recv_win : c.recv.edge.val - c.recv.next.val ≤ 1073741824
  /-- `RowsInv.cold_mask_sound`. -/
  cold : ColdMaskSound c
  /-- `RowsInv.slot_wf`. -/
  challenge_le : c.challenge.count.val ≤ c.settings.challenge_limit.val
  /-- SND.UNA is ISS in SYN-RECEIVED (`RowsInv.syn_una_iss_sync`). -/
  una_iss : c.send.una = c.send.iss
  /-- No FIN was sent: a sent FIN would make the log synchronized
  (`RowMatchesInc.fin_sent_iff` with `RowMatchesInc.phase_eq`). -/
  fin : c.send.fin = .None ∨ c.send.fin = .Queued
  /-- `RowMatchesInc.phase_eq`. -/
  phase : phase a p = .synReceived
  /-- `RowMatchesInc.state_sync`. -/
  time_wait : timeWait a p = false
  /-- `RowMatchesInc.syn_recv_passive`. -/
  passive : passiveOpen p = true ↔ c.opened = .Passive
  /-- The native passive return predicate reads the same history as `relistens`. -/
  relistens_row : TcpProtoSpec.relistens a p = TcpLayerReturnsToListen.returnsToListen c
  peer_irs : ∃ peer, peerSyn p = some peer ∧ peer.seg.header.seq = UInt32.ofNat c.recv.irs.val
  retry_listener : TcpLayerReturnsToListen.returnsToListen c = true ↔
    relistens a p = true ∧ reopenedLog p = false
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
  in_window : ∀ s, InWindowOkFlags true true { rcvNxt := rxRcvNxt c, rcvWnd := rxRcvWnd c, sentAcks := sentAcks a p }
    s (rxInWin c s)
  /-- Every announced window, from RCV.NXT on, is inside the current one
  (`RowMatchesInc.rcv_sync`). -/
  windows : ∀ sa ∈ sentAcks a p, ∀ w, remainingWindow (rxRcvNxt c) sa = some w →
    w.1 = rxRcvNxt c ∧ w.2 ≤ rxRcvWnd c
  /-- The endpoint trace. -/
  eff_wnd : ∀ x : Rx, x.d.rcvNxt = rxRcvNxt c → x.d.rcvWnd = rxRcvWnd c →
    effectiveRcvWnd a p x = rxRcvWnd c
  /-- RCV.WND is within a window we offered (`RowMatchesInc.window_offered`). -/
  offered : RcvWndOffered 0 a p (rxRcvNxt c) (rxRcvWnd c)
  /-- `RowMatchesInc.snd_sync` (its SND.ISS < SND.MAX: the SYN,ACK sent). -/
  snd_una : (sndState a p).una = UInt32.ofNat c.send.una.val
  /-- `RowMatchesInc.snd_sync`. -/
  snd_nxt : (sndState a p).nxt = UInt32.ofNat c.send.max.val
  /-- `RowMatchesInc.snd_sync`. -/
  snd_max_wnd : (sndState a p).maxWnd = c.send.max_window.val
  /-- `RowMatchesInc.snd_sync` with SND.UNA = ISS: our SYN is not acknowledged. -/
  syn_unacked : (sndState a p).synAcked = false
  /-- Our SYN has been sent. -/
  our_syns : (ourSyns p).isEmpty = false
  listener_sent_syn_ack : TcpLayerReturnsToListen.returnsToListen c = true →
    (ourSyns p).any (·.isSynAck) = true
  /-- A connection from a passive OPEN has sent no initial SYN. -/
  listener_initial : TcpLayerReturnsToListen.returnsToListen c = true →
    (ourSyns p).any (·.isInitialSyn) = false
  /-- `RowMatchesInc.invalid_ack_sync`. -/
  invalid_ack_sync : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
    match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) a p with
    | none => c.incarnation.recv_cold.invalid_ack_at = seq.FAR
    | some t => c.incarnation.recv_cold.invalid_ack_at.val = t

/-- How a run of `arrive_open_general_with` on a `SYN-RECEIVED` row ended, with
its reply. -/
inductive Outcome (deviceMtu : Aeneas.Std.U32) (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (c c' : conn.Conn B E) (a : Agreed) (p : List Event) (rs : ReceiveState)
    (t : Nat) (bts : Bytes) (arv : Arrival) (sg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (reply : arrive.Reply) : Prop where
  /-- Dropped, with no reply or with an ACK owed; the row changes only in what
  it owes, and has ECN off when the segment is the opening SYN again without it (`off`). -/
  | nonProc (act : RxAction) (throttled off : Bool)
      (hnone : reply = .None)
      (hact : act = .dropSilent ∨ act = .replyAck)
      (ordinary : act = .replyAck → passiveSynRetry a p
        (openRxWithThrottle c t bts arv act false rs.queued none throttled) = false)
      (refusal : off = refusesEcn p (openRxWithThrottle c t bts arv act false rs.queued none throttled))
      (hrecv : RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p (openRxWithThrottle c t bts arv act false rs.queued none throttled))
      (hrow : NonProcRow (TcpEffect.ecnOffIf off c) c')
      (hece : c'.ecn.ece_owed = (TcpEffect.ecnOffIf off c).ecn.ece_owed)
      (hreply : act = .replyAck → c'.owes = true ∧ c'.ack_owed = true)
      (silent : act = .dropSilent → c'.ack_owed = true → c.ack_owed = true)
      (hthrottle : throttled = true → act = .dropSilent ∧
        ∃ challenged, conn.Conn.owe_challenge_ack iR iM eR eM c = ok challenged ∧
          challenged.incarnation.ack_owed = false)
      (hcross : crossingSynAck p (openRxWithThrottle c t bts arv act false rs.queued none throttled) = false)
      (hinv_at : ∀ (rb' : Usize) (key' : Std.Array U8 32#usize),
        c'.incarnation.recv_cold.invalid_ack_at =
          if invalidAckPaceEligible (tcpLocalConfigOf rb' deviceMtu key') a p
              (openRxWithThrottle c t bts arv act false rs.queued none throttled) &&
              !TcpEffect.invalidAckWithinPace c then
            c.now
          else c.incarnation.recv_cold.invalid_ack_at)
  /-- An unpaced repeated passive SYN schedules the original SYN,ACK again; past R1 its reply
  raises the host's negative advice (`TcpEffect.passiveSynRetryReply`). -/
  | retrySynAck (off : Bool) (mask : U8)
      (hnone : reply = TcpEffect.passiveSynRetryReply c)
      (hrecv : RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p (openRx c t bts arv .replyAck false rs.queued none))
      (retry : passiveSynRetry a p (openRx c t bts arv .replyAck false rs.queued none) = true)
      (refusal : off = refusesEcn p (openRx c t bts arv .replyAck false rs.queued none))
      (kept : HeardMask off mask c)
      (prior : (ourSyns p).any (·.isSynAck) = true)
      (unpaced : TcpEffect.invalidAckWithinPace c = false)
      (hcross : crossingSynAck p (openRx c t bts arv .replyAck false rs.queued none) = false)
      (hrow : c' = TcpEffect.passiveSynRetryRow (heardRow off mask c))
  /-- An <RST> at RCV.NXT on a row that does not go back to LISTEN (opened
  actively, or the user has called CLOSE): the connection is reset. -/
  | reset
      (hnone : reply = .None)
      (hrecv : RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p (openRx c t bts arv .reset false rs.queued none))
      (hseq : arv.segment.header.seq = rxRcvNxt c)
      (hrst : arv.segment.header.flags.rst = true)
      (hstays : TcpLayerReturnsToListen.returnsToListen c = false)
      (hrow : arrive.Conn.reset iR iM eR eM c = ok c' ∧ ColdMaskSound c' ∧
        ∃ (m : U8) (rs' : conn.ReopenState), c' = refusedRow c m rs' ∧
          (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧
          rs'.from_tw = false ∧ rs'.prev_max = seq.CYCLE)
      (hcross : crossingSynAck p (openRx c t bts arv .reset false rs.queued none) = false)
  /-- An <RST> at RCV.NXT or a SYN at or past it on a passively opened row
  the user has not closed (`returns_to_listen`): back to LISTEN. The reset also refreshes the cold mask and reports queued
  SEND bytes as abandoned. -/
  | toListenPassive
      (hnone : reply = .None)
      (hrecv : RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p (openRx c t bts arv .toListen false rs.queued none))
      (hpassive : c.opened = .Passive)
      (hrow : ∃ rs' : conn.ReopenState,
        rs'.from_tw = false ∧ rs'.prev_max = seq.CYCLE ∧
        (arv.segment.header.flags.rst = false → c' = passiveListenRow c rs') ∧
        (arv.segment.header.flags.rst = true →
          ∃ m : U8, c' = passiveResetRow c m rs' ∧
            (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ ColdMaskSound c'))
      (hcross : crossingSynAck p (openRx c t bts arv .toListen false rs.queued none) = false)
  /-- An acceptable <ACK> at or below SND.UNA: dropped, the reset
  <SEQ=SEG.ACK><CTL=RST> answered. -/
  | replyRst
      (hreply : reply = .Reset sg.ack)
      (hrecv : RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p (openRx c t bts arv .replyRst false rs.queued none))
      (hstep : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len =
        ok (.Reset (.Reset sg.ack), c))
      (hrow : c' = { c with owes := c.ack_owed || c.owes })
      (hack : arv.segment.header.flags.ack = true)
      (hrst0 : arv.segment.header.flags.rst = false)
      (hrange : ∃ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack ∧
        c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.una.val)
      (hcross : crossingSynAck p (openRx c t bts arv .replyRst false rs.queued none) = false)
  /-- An acceptable <ACK> past SND.UNA: the row goes to ESTABLISHED (or
  FIN-WAIT-1, `synAckedRow`) and `accept_ack` runs on that row;
  `.process` meets `ActionOk` whatever the processing decides. A `Step` other
  than `Go` ends the run there, `Go` goes on to the text and FIN. -/
  | process
      (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
      (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.ack = true)
      (hact : ∀ ceHon q samp,
        ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p (openRx c t bts arv .process ceHon q samp))
      (hstep : ∃ (ack w mw wl1 : U64) (cm : U8) (step : arrive.Step) (c2 : conn.Conn B E),
        seq.lift_seq c.send.una sg.ack = ok ack ∧
        c.send.una.val < ack.val ∧ ack.val ≤ c.send.max.val ∧
        c.send.una.val - c.send.max_window.val ≤ ack.val ∧
        w.val = (if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn then sg.window.val
          else sg.window.val * 2 ^ c.agreed.send_shift.val) ∧
        mw.val = max c.send.max_window.val w.val ∧
        seq.lift_seq c.recv.next sg.seq = ok wl1 ∧
        (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound (synAckedRow c w mw wl1 ack cm) ∧
        arrive.Conn.accept_ack iR iM eR eM (synAckedRow c w mw wl1 ack cm) sg sack sack_len ack =
          ok (step, c2) ∧
        (step ≠ .Go → reply = TcpLayerTopDataGeneralOpenBranch.stepReply step ∧
          c' = { c2 with owes := c2.ack_owed || c2.owes }) ∧
        (step = .Go → reply = .None))
      (passed : ∀ r, TcpEffect.OpenChecks iR iM eR eM c sg r →
        r.rejected c.incarnation.recv.next = false ∧ r.synEnds c = false)
      (hcross : ∀ x : Rx, x.arrival = arv → crossingSynAck p x = false)

/-! ## Decisions that are no crossing SYN,ACK -/

/-- `crossingSynAckTests` fails on a decision whose segment has no SYN or has
RST, whose verdict is a PAWS rejection or a missing TSopt, or whose action is
neither `.process` nor `.replyAck`. -/
theorem crossingSynAck_false_of_shape (p : List Event) (x : Rx)
    (h : x.seg.header.flags.syn = false ∨ x.seg.header.flags.rst = true ∨
      x.d.verdict = .rejectSendAck ∨ x.d.verdict = .dropMissingTs ∨
      (x.d.action ≠ .process ∧ x.d.action ≠ .replyAck)) :
    crossingSynAck p x = false := by
  apply crossingSynAck_false_of_tests
  unfold crossingSynAckTests
  split
  · rcases h with h | h | h | h | ⟨h1, h2⟩
    · simp [Segment.isSynAck, h]
    · simp [h]
    · simp [h]
    · simp [h]
    · have e1 : (x.d.action == .process) = false := by simpa using h1
      have e2 : (x.d.action == .replyAck) = false := by simpa using h2
      simp [e1, e2]
  · rfl

/-- A crossing SYN,ACK carries SYN and ACK. -/
theorem synAck_of_crossingSynAck {p : List Event} {x : Rx} (h : crossingSynAck p x = true) :
    x.seg.header.flags.syn = true ∧ x.seg.header.flags.ack = true := by
  have ht := crossingSynAckTests_of h
  unfold crossingSynAckTests at ht
  split at ht
  · have hsa : x.seg.isSynAck = true := by
      revert ht
      cases x.seg.isSynAck <;> simp
    unfold Segment.isSynAck at hsa
    exact (Bool.and_eq_true _ _).mp hsa
  · cases ht

/-! ## The decision of a segment that is not processed meets `RecvOk` -/

theorem recvOk_unprocessed_sr (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv deviceMtu lwB lwE c a p rs) (t : Nat) (bts : Bytes) (arv : Arrival)
    (hrecv : Received net bts (.accept arv.segment)) (ht : t = c.now.val)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (act : RxAction) (ceHon throttled : Bool) (hne : act ≠ .process)
    (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false)
    (hnc : crossingSynAck p (openRxWithThrottle c t bts arv act ceHon rs.queued none throttled) = false)
    (hact : ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p (openRxWithThrottle c t bts arv act ceHon rs.queued none throttled)) :
    RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p (openRxWithThrottle c t bts arv act ceHon rs.queued none throttled) := by
  have hsy : synced a p = true := synced_of_sr a p env.phase
  refine recvOk_sr net rb key a p c t bts arv act ceHon rs.queued none throttled rs hrecv hsy
    (peerSyn_of_sr a p env.phase) env.paws env.ts_now env.ts_some env.ts_sync env.lr_le ht env.rcv
    env.rcv_next (env.in_window _) (env.offered.wider (Nat.zero_le _)) ?_ hdisc hact
    (receiveQueueOk_unprocessed a p _ rs env.rcv hne rfl) (rttmOk_none net _ a p _ rfl) hce1
    (fun _ _ h => absurd h hne)
  · have hb : (act == .process) = false := by simpa using hne
    unfold isHandshakeSyn
    rw [hnc]
    show ((act == .process || false) && _ && _) = false
    rw [hb]; rfl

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
  have hlay := TcpLayerAcceptable.nativeOk_eq c.recv.next.val (rxRcvWnd c) sg.seq.val s.segLen hB hsq
    hW hLlt s h.seq_toNat rfl
  have hacc' : TcpLayerAcceptable.nativeOk c.recv.next.val (rxRcvWnd c) sg.seq.val s.segLen = true := by
    rw [hlay]; exact hacc
  rw [hposv, syn_at_or_past_iff _ _ _ _ hB hsq hW hL1 hacc', TcpLayerAcceptable.inRange32_eq]
  simp only [rxRcvNxt, rxRcvWnd, h.seq_toNat, TcpLayerArrive.ofNat32, decide_eq_true_eq,
    TcpLayerAcceptable.dist]

/-- An acceptable SYN before RCV.NXT has text or a FIN: its text or FIN reaches the window. -/
theorem old_syn_has_text (c : conn.Conn B E) {sg : arrive.Seg} {s : Segment} (h : SegRel sg s)
    (hB : 4294967296 ≤ c.recv.next.val) (hB2 : c.recv.next.val < 2 ^ 62)
    (hW : c.recv.edge.val - c.recv.next.val ≤ 1073741824) (hacc : rxInWin c s = true)
    (pos : U64) (hpos : seq.lift_seq c.recv.next sg.seq = ok pos)
    (old : pos.val < c.recv.next.val) :
    (s.data.isEmpty && !s.header.flags.fin) = false := by
  obtain ⟨pos', hpos', hposv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
  rw [hpos] at hpos'
  obtain rfl := TcpLayerArrive.ok_inj hpos'
  have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hLlt : s.segLen < 1073741824 := by
    have h1 := h.text; have h2 := h.text_le
    unfold Segment.segLen; split <;> split <;> omega
  have acc : TcpLayerAcceptable.nativeOk c.recv.next.val (rxRcvWnd c) sg.seq.val s.segLen = true := by
    rw [TcpLayerAcceptable.nativeOk_eq c.recv.next.val (rxRcvWnd c) sg.seq.val s.segLen hB hsq
      hW hLlt s h.seq_toNat rfl]
    exact hacc
  apply Bool.eq_false_iff.mpr
  intro empty
  obtain ⟨noText, noFin⟩ := (Bool.and_eq_true _ _).mp empty
  have short : s.segLen ≤ 1 := by
    unfold Segment.segLen
    rw [List.isEmpty_iff.mp noText, (Bool.not_eq_true' _).mp noFin]
    split <;> simp
  rw [hposv] at old
  unfold TcpLayerAcceptable.nativeOk at acc
  split at acc <;> simp only [decide_eq_true_eq] at acc <;> omega

end TcpLayerTopHandshakeSynRecvClassifyEnv
