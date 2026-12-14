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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralClassify (NonProcRow NonProcRow.owing challenge_row challengeOk_of)
open TcpLayerTopHandshakeSynRecvClassifyAck TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopHandshakeSynRecvClassifyEnv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvClassify

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # Classifying a run of `arrive_open_general_with` on a SYN-RECEIVED row (`TcpLayerTopHandshakeSynRecvClassify`)

`classify_synReceived`: a run of `arrive_open_general_with` on a
SYN-RECEIVED row (`SynRecvEnv`) ends in one of the `Outcome`s of
`TcpLayerTopHandshakeSynRecvClassifyEnv`, each with the receiver's decision
`openRx` and its `RecvOk` (or, for a processed segment, its `ActionOk`):

* `nonProc`: dropped, no reply or an ACK owed (no TSopt, PAWS R1, not
  acceptable, an <RST> off RCV.NXT, a SYN on an actively opened row, no <ACK>,
  an ACK outside the window);
* `reset`: an <RST> at RCV.NXT on an actively opened row;
* `toListenPassive`: an <RST> at RCV.NXT or a SYN at or past it on a
  passively opened row: back to LISTEN;
* `toListenRestore`: the same on a row reopened from TIME-WAIT: back to the
  saved TIME-WAIT;
* `replyRst`: an acceptable <ACK> at or below SND.UNA;
* `process`: an acceptable <ACK> past SND.UNA.

RFC 9293 section 3.10.7.4 (SYN-RECEIVED), RFC 5961 sections 3, 4 and 5,
RFC 7323 sections 3.2 and 5. The run is read branch by branch through
`TcpLayerTopDataGeneralOpenBranch`, the callees through their own specs
(`arrive_reset_syn_recv_spec`, `reset_syn_recv_spec`,
`arrive_open_syn_syn_recv_spec`, `arrive_ack_with_syn_recv_spec`,
`owe_challenge_ack_spec`, `refresh_cold_mask_spec`, `time_wait_again_eq`),
and each branch's decision against `rfc/tcp` through
`TcpLayerTopHandshakeSynRecvClassifyRfc`.
-/

theorem ok_pair_inj {α β : Type} {a a' : α} {b b' : β}
    (h : (ok (a, b) : Result (α × β)) = ok (a', b')) : a = a' ∧ b = b' :=
  Prod.mk.inj (TcpLayerArrive.ok_inj h)

theorem ite_ne_process (b : Bool) :
    (if b = true then RxAction.replyAck else RxAction.dropSilent) ≠ .process := by
  cases b <;> decide

/-- The send-side bounds of a SYN-RECEIVED row (`OpenRowWf`). -/
theorem send_bounds {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv deviceMtu lwB lwE c a p rs) :
    4294967296 ≤ c.send.una.val ∧ c.send.una.val ≤ c.send.max.val ∧
      c.send.max.val ≤ c.send.una.val + 1073741826 ∧ c.send.una.val < 2 ^ 62 ∧
      c.send.max_window.val ≤ 1073725440 ∧ c.agreed.send_shift.val ≤ 14 := by
  have h1 : seq.CYCLE.val ≤ c.send.iss.val := env.send_cycle
  have h2 : c.send.iss.val ≤ c.send.una.val := env.send_iss_una
  have h3 : c.send.una.val ≤ c.send.next.val := env.send_una_nxt
  have h4 : c.send.next.val ≤ c.send.max.val := env.send_nxt_max
  have h5 : c.send.max.val < seq.LIMIT.val := env.send_max_lim
  have h6 : c.send.max.val - c.send.una.val ≤ 1073741826 := env.send_span
  have h7 : c.send.max_window.val ≤ 1073725440 := env.send_max_win
  have h8 : c.agreed.send_shift.val ≤ 14 := env.send_shift
  rw [seq.CYCLE_val] at h1
  rw [seq.LIMIT_val] at h5
  exact ⟨by omega, by omega, by omega, by omega, h7, h8⟩

/-- A SYN-RECEIVED row's `synInWindow` is the current window's test on
SEG.SEQ (`SynRecvEnv.windows`). -/
private theorem synInWindow_open {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv deviceMtu lwB lwE c a p rs) (t : Nat) (bts : Bytes) (arv : Arrival)
    (act : RxAction) (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) :
    synInWindow a p (openRx c t bts arv act ceHon q samp) =
      inRange32 (rxRcvNxt c) (rxRcvWnd c) arv.segment.header.seq :=
  synInWindow_eq a p _ env.windows

/-! ## Decisions that are no crossing SYN,ACK -/

/-- A decision on a segment without SYN, or with RST. -/
theorem cross_of_seg (p : List Event) (arv : Arrival)
    (h : arv.segment.header.flags.syn = false ∨ arv.segment.header.flags.rst = true) :
    ∀ x : Rx, x.arrival = arv → crossingSynAck p x = false := by
  intro x hx
  subst hx
  rcases h with h | h
  · exact crossingSynAck_false_of_shape p x (Or.inl h)
  · exact crossingSynAck_false_of_shape p x (Or.inr (Or.inl h))

/-- A decision answered neither by processing nor by an ACK. -/
theorem cross_of_act (p : List Event) (c : conn.Conn B E) (t : Nat) (bts : Bytes)
    (arv : Arrival) (act : RxAction) (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (thr : Bool) (h1 : act ≠ .process) (h2 : act ≠ .replyAck) :
    crossingSynAck p (openRxWithThrottle c t bts arv act ceHon q samp thr) = false :=
  crossingSynAck_false_of_shape p _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))

/-- A decision whose verdict is a PAWS rejection. -/
theorem cross_of_reject (p : List Event) (c : conn.Conn B E) (t : Nat) (bts : Bytes)
    (arv : Arrival) (act : RxAction) (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (thr : Bool) (h : rxVerd c arv.segment = .rejectSendAck) :
    crossingSynAck p (openRxWithThrottle c t bts arv act ceHon q samp thr) = false :=
  crossingSynAck_false_of_shape p _ (Or.inr (Or.inr (Or.inl h)))

/-! ## The classifier -/

/-- The row with its crossing marked `Arrived` (`crossing_syn_ack_arrived`). -/
def crossingMarked (c : conn.Conn B E) : conn.Conn B E :=
  { c with incarnation.send_cold := { c.send_cold with crossing := .Arrived } }

/-- The run marked the first SYN,ACK crossing this end's SYN: on a
SYN-RECEIVED row awaiting it, a SYN,ACK with SEG.SEQ the peer's ISN and SEG.ACK
covering our SYN, answered with an ACK, outside the window, or inside it by the
challenge ACK the SYN check owes or by an ACK already owed (RFC 9293 section
3.10.7.4, RFC 5961 sections 4.2 and 7). The row is the marked row with only what it owes changed;
`arrive_open_with` then takes the SYN,ACK's options (`crossing_syn_ack`). -/
structure CrossingTimestampOutcome (c c' : conn.Conn B E) (sg : arrive.Seg)
    (arv : Arrival) (reply : arrive.Reply) : Prop where
  reply_none : reply = .None
  flags : sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK)
  syn_received : c.state = .SynReceived
  awaited : c.send_cold.crossing = .Awaited
  peer : seq.wire c.recv.irs = ok sg.seq
  covers : ∃ ack, seq.lift_seq c.send.iss sg.ack = ok ack ∧ c.send.iss < ack ∧ ack ≤ c.send.max
  answered : rxVerd c arv.segment = .outsideWindow ∨
    (rxInWin c arv.segment = true ∧
      (TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true ∨ c.ack_owed = true))
  row : NonProcRow (crossingMarked c) c'
  owed : c'.owes = true ∧ c'.ack_owed = true
  /-- No <RST>: an <RST> is read by the first check and never marked. -/
  rst : arv.segment.header.flags.rst = false
  /-- Past the Timestamps checks (RFC 7323 sections 3.2 and 5.3). -/
  checks : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs
  /-- The invalid-ACK pacing timestamp update: refreshed only on the in-window challenge path. -/
  inv_at : c'.incarnation.recv_cold.invalid_ack_at =
    if rxInWin c arv.segment && !TcpEffect.invalidAckWithinPace c then c.now
    else c.incarnation.recv_cold.invalid_ack_at

theorem crossing_mask_of_flags (fl : U8) (hs : (Flags.ofNat fl.val).syn = true)
    (ha : (Flags.ofNat fl.val).ack = true) :
    fl &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) := by
  have bits : (arrive.SYN ||| arrive.ACK).val = 18 := by
    simp [UScalar.val_or, arrive.SYN_eq, arrive.ACK_eq]
  have h1 : fl.val.testBit 1 = true := hs
  have h4 : fl.val.testBit 4 = true := ha
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, bits]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  match k with
  | 0 => have e : (18 : Nat).testBit 0 = false := by decide
         simp [e]
  | 1 => have e : (18 : Nat).testBit 1 = true := by decide
         simp [e, h1]
  | 2 => have e : (18 : Nat).testBit 2 = false := by decide
         simp [e]
  | 3 => have e : (18 : Nat).testBit 3 = false := by decide
         simp [e]
  | 4 => have e : (18 : Nat).testBit 4 = true := by decide
         simp [e, h4]
  | k + 5 =>
    have big : 18 < 2 ^ (k + 5) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 5 ≤ k + 5 by omega)
      have h32 : (2 : Nat) ^ 5 = 32 := by decide
      omega
    have e : (18 : Nat).testBit (k + 5) = false := Nat.testBit_eq_false_of_lt big
    simp [e]

end TcpLayerTopHandshakeSynRecvClassify
