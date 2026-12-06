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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AckReach
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Recv
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # The open-row classifier (`TcpLayerTopDataGeneralClassify`)

`classify_general_with`: a run of `arrive_open_general_with` on a row `c` in
ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT, CLOSING or LAST-ACK ends in
one of three ways, each with the receiver's decision `openRx`:

* `.nonProc`: the segment is dropped, with no reply or with an ACK owed
  (PAWS R1, not acceptable, a <RST> or SYN in the window answered with a
  challenge ACK, an <RST> out of the window, a segment missing its TSopt, no
  <ACK>, an ACK of unsent data). The decision meets `RecvOk` and the row
  changes only in what is owed (`NonProcRow`);
* `.reset`: an <RST> at RCV.NXT; the decision `.reset` meets `RecvOk` and the
  row is `arrive_reset`'s;
* `.ackStage`: an acceptable <ACK> past the first checks (RFC 9293 section
  3.10.7.4's fifth check passes); `arrive_ack_with` ran, and the decision
  `.process` meets `ActionOk` whatever the processing decides. Advancing partial
  ACKs retain the actual finite or saturated retransmission deadline when the
  ACK stage stays outside CLOSED and TIME-WAIT.

The facts of the row and of the log it stands for are `OpenEnv`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralOpenBranch

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralClassify

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The facts of an open row `c` and of the log `p` (agreement `a`) it stands
for that the classifier reads. -/
structure OpenEnv (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (a : Agreed) (p : List Event) (rs : ReceiveState) : Prop where
  state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
    c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck
  next_lo : 4294967296 ≤ c.recv.next.val
  next_lim : c.recv.next.val < seq.LIMIT.val
  wnd_le : c.recv.edge.val - c.recv.next.val ≤ 1073741824
  -- the ACK check's preconditions
  cold : ColdMaskSound c
  send_buf : RingWf lwB c.send_buffer
  sacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val
  iss_lo : seq.CYCLE.val ≤ c.send.iss.val
  iss_le_una : c.send.iss.val ≤ c.send.una.val
  una_le_max : c.send.una.val ≤ c.send.max.val
  max_lim : c.send.max.val < seq.LIMIT.val
  flight_le : c.send.max.val - c.send.una.val ≤ 1073741826
  max_window_le : c.send.max_window.val ≤ 1073725440
  send_shift : c.agreed.send_shift.val ≤ 14
  cong : CongestionWf c.congestion c.cc.cubic
  rtt_valid : (RttProofs.config c.rtt_config).Valid
  rtt_bounded : (RttProofs.tcp c.rtt).Bounded
  challenge_le : c.challenge.count.val ≤ c.settings.challenge_limit.val
  -- the log
  phase : phase a p = .synchronized
  time_wait : timeWait a p = false
  peer_syn : (peerSyn p).isSome = true
  paws : a.pawsEnabled = true
  ts_now : tsOkNow a p = rxTsOn c
  ts_some : rxTsOn c = true → (tsState a p).isSome = true
  ts_sync : rxTsOn c = true → ∀ tc, tsState a p = some tc → TsSync c tc
  lr_le : ∀ tc, tsState a p = some tc → tc.lastRecordMs ≤ tc.lastSegmentMs
  rcv : receiveState a p = some rs
  rcv_next : rs.next = rxRcvNxt c
  in_window : ∀ s, InWindowOk { rcvNxt := rxRcvNxt c, rcvWnd := rxRcvWnd c, sentAcks := sentAcks a p }
    s (rxInWin c s)
  eff_wnd : ∀ x : Rx, x.d.rcvNxt = rxRcvNxt c → x.d.rcvWnd = rxRcvWnd c →
    effectiveRcvWnd a p x = rxRcvWnd c
  wnd_bound : rxRcvWnd c < 65536 * 2 ^ rcvShiftNow a p
  snd_una : (sndState a p).una = UInt32.ofNat c.send.una.val
  snd_nxt : (sndState a p).nxt = UInt32.ofNat c.send.max.val
  snd_max_wnd : (sndState a p).maxWnd = c.send.max_window.val
  syn_acked : (sndState a p).synAcked = decide (c.send.iss.val < c.send.una.val)
  /-- Once our SYN is acknowledged, the log counts SND.UNA - ISS - 1 octets acknowledged after it. -/
  acked : c.send.iss.val < c.send.una.val →
    ackedStreamOffset a p = c.send.una.val - (c.send.iss.val + 1)

/-- While our SYN is not acknowledged the fifth check reaches back MAX.SND.WND. -/
theorem ackReach_of_unacked (rb : Usize) (key : Std.Array U8 32#usize) (a : Agreed) (p : List Event)
    (h : (sndState a p).synAcked = false) :
    ackReach (tcpLocalConfigOf rb key) a p = (sndState a p).maxWnd := by
  unfold ackReach
  simp [tcpLocalConfigOf, h]

/-- The fifth check's reach on an open row is SND.UNA less the row's low edge. -/
theorem OpenEnv.ackReach_eq {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) (rb : Usize) (key : Std.Array U8 32#usize) :
    ackReach (tcpLocalConfigOf rb key) a p = c.send.una.val - TcpEffect.ackLow c :=
  TcpLayerAckReach.ackReach_eq rb key a p c env.snd_max_wnd env.syn_acked env.acked
    (by
      have h := env.iss_lo; have h2 := env.iss_le_una; have h3 := env.max_window_le
      rw [seq.CYCLE_val] at h
      exact (show c.send.max_window.val ≤ c.send.una.val by omega))

/-- Row `c` with what it owes set. -/
def owing (c : conn.Conn B E) (ak ow : Bool) (ch : conn.ChallengeLimit) (ece : Bool) (cm : U8) :
    conn.Conn B E :=
  { c with
    incarnation.ack_owed := ak
    owes := ow
    incarnation.challenge := ch
    incarnation.ecn := { c.ecn with ece_owed := ece }
    incarnation.cold_mask := cm }

/-- A dropped segment changed the row only in what it owes: `ack_owed`,
`owes`, the challenge-ACK counter, and (a CE mark taken) `ece_owed` with the
cold mask. -/
structure NonProcRow (c c' : conn.Conn B E) : Prop where
  eq : c' = owing c c'.ack_owed c'.owes c'.challenge c'.ecn.ece_owed c'.cold_mask
  owes_mono : c.owes = true → c'.owes = true
  ack_mono : c.ack_owed = true → c'.ack_owed = true
  challenge_le : c'.challenge.count.val ≤ c'.settings.challenge_limit.val
  challenge_cfg : c'.settings.challenge_limit = c.settings.challenge_limit ∧
    c'.settings.challenge_interval_ms = c.settings.challenge_interval_ms
  deferred : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (c.cold_mask.val &&& conn.COLD_DEFERRED.val)
  cold : ColdMaskSound c'
  limited : (c'.cold_mask.val &&& conn.COLD_LIMITED.val) = (c.cold_mask.val &&& conn.COLD_LIMITED.val)
  iw : (c'.cold_mask.val &&& conn.COLD_IW.val) = (c.cold_mask.val &&& conn.COLD_IW.val)

theorem NonProcRow.owing {c : conn.Conn B E} (hcl : ColdMaskSound c)
    (hch : c.challenge.count.val ≤ c.settings.challenge_limit.val) (ak ow : Bool)
    (hak : c.ack_owed = true → ak = true) (how : c.owes = true → ow = true) :
    NonProcRow c { c with incarnation.ack_owed := ak, owes := ow } :=
  ⟨rfl, how, hak, hch, ⟨rfl, rfl⟩, rfl, hcl, rfl, rfl⟩

/-- RFC 5961 section 5.2's ACK test against `ackAction`, with the window the
row's sequence bounds allow (SND.NXT up to 2^30 + 2 past SND.UNA). -/
theorem ackAction_open (U N M w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741826) (hM : M ≤ 1073725440) (hw : w < 4294967296) :
    TcpProtoSpec.ackAction true false (UInt32.ofNat U) (UInt32.ofNat N) M (UInt32.ofNat w) =
      if U - M ≤ TcpLayerAcceptable.lifted U w ∧ TcpLayerAcceptable.lifted U w ≤ N
      then .process else .replyAck := by
  have hmit : (U - M ≤ TcpLayerAcceptable.lifted U w ∧ TcpLayerAcceptable.lifted U w ≤ N) ↔
      (TcpProtoSpec.le32 (UInt32.ofNat U - UInt32.ofNat M) (UInt32.ofNat w) = true ∧
        TcpProtoSpec.le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := by
    rw [TcpLayerArrive.le32_nat, TcpLayerArrive.le32_nat, UInt32.toNat_sub]
    simp only [TcpLayerArrive.ofNat32, decide_eq_true_eq, Nat.reducePow]
    have hMv : M % 4294967296 = M := Nat.mod_eq_of_lt (by omega)
    have hwv : w % 4294967296 = w := Nat.mod_eq_of_lt hw
    rw [hMv, hwv]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  unfold TcpProtoSpec.ackAction
  by_cases hr : U - M ≤ TcpLayerAcceptable.lifted U w ∧ TcpLayerAcceptable.lifted U w ≤ N
  · have hr' := hmit.mp hr
    simp only [hr, hr', and_self, not_true_eq_false, and_false, ↓reduceIte, Bool.false_eq_true,
      Bool.not_true]
  · have hr' : ¬ (TcpProtoSpec.le32 (UInt32.ofNat U - UInt32.ofNat M) (UInt32.ofNat w) = true ∧
        TcpProtoSpec.le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := fun x => hr (hmit.mpr x)
    simp only [hr, hr', not_false_eq_true, and_self, ↓reduceIte]

/-- `ackAction_open` with the reach written as SND.UNA less a low edge `L`: the ACK is
processed when it lies in `[L, SND.MAX]`. -/
theorem ackAction_open_low (U N L w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741826) (hL : L ≤ U) (hM : U - L ≤ 1073725440) (hw : w < 4294967296) :
    TcpProtoSpec.ackAction true false (UInt32.ofNat U) (UInt32.ofNat N) (U - L) (UInt32.ofNat w) =
      if L ≤ TcpLayerAcceptable.lifted U w ∧ TcpLayerAcceptable.lifted U w ≤ N
      then .process else .replyAck := by
  rw [ackAction_open U N (U - L) w hU hN hN2 hM hw, Nat.sub_sub_self hL]

/-- How a run of `arrive_open_general_with` on an open row ended, with its reply. -/
inductive Outcome (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (c c' : conn.Conn B E) (a : Agreed) (p : List Event) (rs : ReceiveState)
    (t : Nat) (bts : Bytes) (arv : Arrival) (sg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (reply : arrive.Reply) : Prop where
  | nonProc (act : RxAction) (ceHon throttled : Bool)
      (hnone : reply = .None)
      (hact : act = .dropSilent ∨ act = .replyAck)
      (hrecv : RecvOk net (tcpLocalConfigOf rb key) a p (openRxWithThrottle c t bts arv act ceHon rs.queued none throttled))
      (hrow : NonProcRow c c')
      (hece : c'.ecn.ece_owed = (c.ecn.ece_owed || ceHon))
      (hreply : act = .replyAck → c'.owes = true ∧ c'.ack_owed = true)
      (hthrottle : throttled = true → act = .dropSilent ∧ ceHon = false ∧
        ∃ challenged, conn.Conn.owe_challenge_ack iR iM eR eM c = ok challenged ∧
          challenged.incarnation.ack_owed = false)
  | reset
      (hnone : reply = .None)
      (hrecv : RecvOk net (tcpLocalConfigOf rb key) a p (openRx c t bts arv .reset false rs.queued none))
      (hseq : arv.segment.header.seq = rxRcvNxt c)
      (hrst : arv.segment.header.flags.rst = true)
  | ackStage
      (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
      (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
        arv.segment.header.flags.ack = true)
      (hact : ∀ ceHon q samp,
        ActionOk (tcpLocalConfigOf rb key) a p (openRx c t bts arv .process ceHon q samp))
      (hstep : ∃ ack step c2,
        arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (step, c2) ∧
        seq.lift_seq c.send.una sg.ack = ok ack ∧
        TcpEffect.ackLow c ≤ ack.val ∧ ack.val ≤ c.send.max.val ∧
        (step ≠ .Go → reply = stepReply step ∧ c' = { c2 with owes := c2.ack_owed || c2.owes }) ∧
        (step = .Go → reply = .None))
      (hretransmit : ∀ ack step c2,
        arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (step, c2) →
        seq.lift_seq c.send.una sg.ack = ok ack →
        c.send.una.val < ack.val → ack.val < c.send.max.val →
        c2.state ≠ .Closed → c2.state ≠ .TimeWait →
        TcpLayerTopCloseArriveAckSpec.AckRtoArmed c c2)
      (hchecks : missingStamp c sg = false ∧ ChecksPass iR iM eR eM c sg)

/-! ## The decision of a dropped segment meets `RecvOk` -/

theorem recvOk_unprocessed (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) (t : Nat) (bts : Bytes) (arv : Arrival)
    (hrecv : Received net bts (.accept arv.segment)) (ht : t = c.now.val)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (act : RxAction) (ceHon throttled : Bool) (hne : act ≠ .process)
    (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false)
    (hact : ActionOk (tcpLocalConfigOf rb key) a p (openRxWithThrottle c t bts arv act ceHon rs.queued none throttled)) :
    RecvOk net (tcpLocalConfigOf rb key) a p (openRxWithThrottle c t bts arv act ceHon rs.queued none throttled) := by
  have hsy : synced a p = true := by unfold synced; rw [env.phase]
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck p x = false :=
    fun x _ => crossingSynAck_false_of_synchronized a p x env.phase
  refine recvOk_open_with_throttle net rb key a p c t bts arv act ceHon rs.queued none throttled rs hrecv env.phase
    env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync env.lr_le ht env.rcv env.rcv_next
    (env.in_window _) env.wnd_bound ?_ hdisc ?_ hact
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

/-! ## The classifier -/

private theorem ok_pair_inj {α β : Type} {a a' : α} {b b' : β}
    (h : (ok (a, b) : Result (α × β)) = ok (a', b')) : a = a' ∧ b = b' :=
  Prod.mk.inj (TcpLayerArrive.ok_inj h)

theorem challengeOk_of (rb : Usize) (key : Std.Array U8 32#usize) (b : Bool) :
    ChallengeOk (tcpLocalConfigOf rb key) (!b) (if b then .replyAck else .dropSilent) := by
  cases b
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact Or.inl rfl

/-- The row after a challenge ACK (RFC 5961 sections 4.2 and 7): `owe_challenge_ack`'s
row, `owes` raised with `ack_owed`. -/
theorem challenge_row {c : conn.Conn B E} (hcl : ColdMaskSound c)
    (hch : c.challenge.count.val ≤ c.settings.challenge_limit.val) (sent : Bool) (ch : conn.ChallengeLimit)
    (hle : c.challenge.count.val ≤ c.settings.challenge_limit.val → ch.count.val ≤ c.settings.challenge_limit.val) :
    let c1 : conn.Conn B E := { c with incarnation.ack_owed := if sent then true else c.ack_owed, incarnation.challenge := ch }
    let c' := if c1.incarnation.ack_owed then { c1 with owes := true } else c1
    NonProcRow c c' ∧ c'.ecn.ece_owed = (c.ecn.ece_owed || false) ∧
      ((if c1.incarnation.ack_owed then RxAction.replyAck else RxAction.dropSilent) = .replyAck →
        c'.owes = true ∧ c'.ack_owed = true) := by
  intro c1 c'
  cases hb : c1.incarnation.ack_owed with
  | true =>
    have hc' : c' = { c1 with owes := true } := by simp only [c', hb, ↓reduceIte]
    refine ⟨⟨by rw [hc']; rfl, fun _ => by rw [hc'], fun h => by rw [hc']; exact hb,
      by rw [hc']; exact hle hch, by rw [hc']; exact ⟨rfl, rfl⟩, by rw [hc'], ?_, by rw [hc'],
      by rw [hc']⟩,
      by rw [hc', Bool.or_false], fun _ => by rw [hc']; exact ⟨rfl, hb⟩⟩
    rw [hc']; exact hcl
  | false =>
    have hc' : c' = c1 := by simp only [c', hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨by rw [hc']; rfl, fun h => by rw [hc']; exact h, fun h => ?_,
      by rw [hc']; exact hle hch, by rw [hc']; exact ⟨rfl, rfl⟩, by rw [hc'], ?_, by rw [hc'],
      by rw [hc']⟩,
      by rw [hc', Bool.or_false], fun h => by simp at h⟩
    · rw [hc']; simp only [c1] at hb ⊢; cases sent <;> simp_all
    · rw [hc']; exact hcl

end TcpLayerTopDataGeneralClassify
