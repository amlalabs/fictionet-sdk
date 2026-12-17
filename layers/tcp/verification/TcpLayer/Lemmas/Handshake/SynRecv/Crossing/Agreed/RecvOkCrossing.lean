import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.AgreedSame.Ok
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Recv
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.SynRecv.Awaited.Agree
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Arm
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopAgreedSameBase (Same)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopHandshakeSynRecvCrossingArm (crossingDecision)
open TcpLayerTopHandshakeSynRecvClassify (CrossingTimestampOutcome crossingMarked)
open TcpLayerTopHandshakeSynRecvClassifyEnv (SynRecvEnv)
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvCrossingAgreed

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # The `Agreed` a crossing SYN,ACK completes (`TcpLayerTopHandshakeSynRecvCrossingAgreed`)

RFC 9293 section 3.10.7.4 with RFC 7323 sections 2.2 and 3.2: in a
simultaneous open, the first SYN,ACK crossing this end's SYN reaches the
SYN-RECEIVED row after the peer's bare SYN was processed. It is answered with
an ACK, and `crossing_syn_ack` takes the options the crossed SYNs left open:
Timestamps when our SYN offered them, window scaling when the peer's SYN
carried none. From then on the record's log is read under the `Agreed` the
final row holds (`crossingAgreed`).

* `AwaitedLog`: the log facts of a row awaiting the crossing SYN,ACK (a named
  input: the SYNs crossed, the only processed arrivals are the peer's initial
  SYNs, our first SYN is an initial SYN, no SYN,ACK of the peer counted yet,
  the two initial SYNs carry IRS and ISS, and our SYNs' Timestamps offer is
  the pinned offer `crossing_syn_ack` reads).
* `crossingSynAck_of_awaited`: the marked SYN,ACK is the log's crossing
  SYN,ACK (the converse of `native_tests_of_crossingSynAck`).
* `crossing_syn_ack_agreed`: what `crossing_syn_ack` does to the agreement.
* `same_crossing`, `agreedOk_prefixes_crossing`, `agreedOk_snoc_crossing`:
  `Same inc.agreed a' inc.proto`, `AgreedOk` of `a'` at every prefix and after
  the arrival.
* `recvOk_crossing`: `RecvOk` of `crossingDecision`.
* `crossing_agreed_parts`: all of these for the SYN-RECEIVED step, with
  `a' := crossingAgreed inc.agreed c'`.
* `crossing_log_syns`, `crossing_log_acks`: the `syns` and `acks` fields of
  `SynRecvCrossingLog`.
-/

/-! ## The peer's SYNs after the crossing SYN,ACK -/

/-- The entry `peerSyns` reads as the peer's handshake SYN,ACK. -/
private def synAckOf (pe : List Event × Event) : Option Segment :=
  match pe.2 with
  | .received r =>
    if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
  | _ => none

private theorem peerSyns_eq (p : List Event) :
    peerSyns p = [((rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)).map (·.seg),
      (withPrefix p).findSome? synAckOf].filterMap id := rfl

private theorem synAckOf_isSynAck {pe : List Event × Event} {s : Segment} (h : synAckOf pe = some s) :
    s.isSynAck = true := by
  rcases pe with ⟨q, e⟩
  cases e <;> simp only [synAckOf, reduceCtorEq] at h
  split at h
  · rename_i hcond
    simp only [Option.some.injEq] at h
    subst h
    exact ((Bool.and_eq_true _ _).mp hcond).1
  · cases h

/-- A crossing SYN,ACK is a SYN,ACK. -/
theorem isSynAck_of_crossingSynAck {p : List Event} {x : Rx} (h : crossingSynAck p x = true) :
    x.seg.isSynAck = true := by
  obtain ⟨h1, h2⟩ := TcpLayerTopHandshakeSynRecvClassifyEnv.synAck_of_crossingSynAck h
  unfold Segment.isSynAck; rw [h1, h2]; rfl

/-- No SYN,ACK of the peer counted before the crossing one. -/
theorem noSynAck_of_crossingSynAck {p : List Event} {x : Rx} (h : crossingSynAck p x = true) :
    (peerSyns p).any (·.isSynAck) = false := by
  rw [Progress.crossingSynAck_eq_peerSyns] at h
  cases hh : (peerSyns p).any (·.isSynAck) with
  | false => rfl
  | true => rw [hh] at h; simp at h

/-- The crossing SYN,ACK counts as the peer's SYN,ACK (RFC 7323 section 3.2). -/
theorem peerSyns_snoc_crossing {p : List Event} {x : Rx} (hc : crossingSynAck p x = true)
    (hne : x.d.action ≠ .process) :
    peerSyns (p ++ [.received x]) = peerSyns p ++ [x.seg] := by
  have hsa := isSynAck_of_crossingSynAck hc
  have hnone := noSynAck_of_crossingSynAck hc
  have hS : (withPrefix p).findSome? synAckOf = none := by
    cases hf : (withPrefix p).findSome? synAckOf with
    | none => rfl
    | some s =>
      exfalso
      obtain ⟨pe, -, hpe⟩ := List.exists_of_findSome?_eq_some hf
      have hs := synAckOf_isSynAck hpe
      rw [peerSyns_eq, hf] at hnone
      generalize ((rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)).map (·.seg) = A
        at hnone
      cases A <;> simp [hs] at hnone
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  have hx : synAckOf (p, .received x) = some x.seg := by
    simp only [synAckOf, hsa, hc, Bool.or_true, Bool.and_self, ↓reduceIte]
  rw [peerSyns_eq, peerSyns_eq, TcpLayerTopDataRfcRx.rxs_snoc_received, TcpLayerTopDataRfcRx.withPrefix_snoc,
    List.find?_append, List.findSome?_append, hS]
  simp only [List.findSome?_cons, hx, List.find?_cons, List.find?_nil, h1,
    Bool.and_false, Option.or_none, Option.none_or]
  generalize ((rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)).map (·.seg) = A
  cases A <;> rfl

#print axioms peerSyns_snoc_crossing

/-- A crossing SYN,ACK, not processed and with no RST, is a handshake SYN. -/
theorem isHandshakeSyn_of_crossing {p : List Event} {x : Rx} (hcs : crossingSynAck p x = true)
    (hrst : x.seg.header.flags.rst = false) : isHandshakeSyn p x = true := by
  have hsa := isSynAck_of_crossingSynAck hcs
  have hnone := noSynAck_of_crossingSynAck hcs
  unfold isHandshakeSyn
  simp [hcs, hrst, hnone, hsa]

#print axioms isHandshakeSyn_of_crossing

/-! ## The log of a row awaiting the crossing SYN,ACK -/

/-- Named: the log facts of a SYN-RECEIVED row awaiting the crossing SYN,ACK
(`Crossing::Awaited`): the SYNs crossed (RFC 7323 section 3.2); the only
processed arrivals are the peer's initial SYNs; our first SYN is an initial
SYN; no SYN,ACK of the peer has counted; the peer's first processed initial
SYN carries IRS and our first initial SYN carries ISS, the SYNs with that
sequence number spanning SND.MAX - ISS; and our SYNs offered Timestamps
exactly when the offer `crossing_syn_ack` reads is on (the offer pinned when
our SYN went out, `syn_offer_unsettled`). -/
structure AwaitedLog {Bf Rn : Type} (row : conn.Conn Bf Rn) (p : List Event) : Prop where
  crossed : crossingSyns p = true
  active : passiveOpen p = false
  proc_initial : ∀ r ∈ rxs p, r.d.action = .process → r.seg.isInitialSyn = true
  ours_first : ∀ s, (ourSyns p).head? = some s → s.isInitialSyn = true
  no_synack : (peerSyns p).any (·.isSynAck) = false
  peer : TcpLayerTopHandshakeSynRecvAwaitedAgree.PeerSynIrs row p
  ours : ∀ o : Tx, (txs p).find? (·.seg.isInitialSyn) = some o →
    o.seg.header.seq = UInt32.ofNat row.send.iss.val ∧
    ((txs p).filter (fun t => t.seg.isSyn && t.seg.header.seq == o.seg.header.seq)).foldl
      (fun n t => max n t.seg.segLen) 0 = row.send.max.val - row.send.iss.val
  offer : (ourSyns p).any (fun s => !s.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row

/-- `AwaitedLog` does not read the row's clock. -/
theorem AwaitedLog.now {Bf Rn : Type} {row : conn.Conn Bf Rn} {p : List Event} (h : AwaitedLog row p)
    (t : U64) : AwaitedLog { row with now := t } p :=
  ⟨h.crossed, h.active, h.proc_initial, h.ours_first, h.no_synack, h.peer, h.ours, h.offer⟩

/-- No processed ACK in a log whose processed arrivals are initial SYNs. -/
theorem crossingAckSeen_false {p : List Event}
    (hproc : ∀ r ∈ rxs p, r.d.action = .process → r.seg.isInitialSyn = true) :
    crossingAckSeen p = false :=
  TcpProtoSpec.Progress.crossingAckSeen_false_of p (fun r hr hp => by
    have hi := hproc r hr hp
    simp only [Segment.isInitialSyn, Bool.and_eq_true, Bool.not_eq_true'] at hi
    exact hi.2)

/-- Both sides sent a SYN once the SYNs crossed. -/
theorem handshakeSeen_of_crossingSyns {p : List Event} (h : crossingSyns p = true) :
    handshakeSeen p = true := by
  unfold handshakeSeen
  rw [TcpLayerTopInv.peerSyn_isSome_of_crossingSyns h, Bool.true_and]
  unfold crossingSyns at h
  rw [Bool.and_eq_true] at h
  obtain ⟨s, hs, -⟩ := List.any_eq_true.mp h.1
  cases hos : ourSyns p with
  | nil => rw [hos] at hs; cases hs
  | cons _ _ => rfl

/-- The crossed SYNs left the options open: no processed ACK and no SYN,ACK
of the peer yet. -/
theorem unsettled_of_awaited {Bf Rn : Type} {row : conn.Conn Bf Rn} {p : List Event}
    (aw : AwaitedLog row p) : crossingOptionsSettled p = false := by
  unfold crossingOptionsSettled
  rw [crossingAckSeen_false aw.proc_initial, aw.no_synack, Bool.and_false, Bool.or_false]

/-- Every prefix that saw both sides' SYNs crossed them and left the options
open. -/
theorem crossed_prefix {p : List Event}
    (hproc : ∀ r ∈ rxs p, r.d.action = .process → r.seg.isInitialSyn = true)
    (hfirst : ∀ s, (ourSyns p).head? = some s → s.isInitialSyn = true)
    (hnosa : (peerSyns p).any (·.isSynAck) = false)
    {q rest : List Event} (hpq : p = q ++ rest) (hs : handshakeSeen q = true) :
    crossingSyns q = true ∧ crossingOptionsSettled q = false := by
  have hrx : ∀ r ∈ rxs q, r ∈ rxs p := fun r hr => by
    rw [hpq, TcpLayerTopDataRfcRx.rxs_append]; exact List.mem_append_left _ hr
  have hprocq : ∀ r ∈ rxs q, r.d.action = .process → r.seg.isInitialSyn = true :=
    fun r hr hp => hproc r (hrx r hr) hp
  have hos : ourSyns p = ourSyns q ++ ourSyns rest := by
    rw [hpq]; simp [ourSyns, TcpLayerTopDataRfcRx.txs_append, List.filter_append]
  unfold handshakeSeen at hs
  rw [Bool.and_eq_true] at hs
  obtain ⟨hps, hne⟩ := hs
  refine ⟨?_, ?_⟩
  · unfold crossingSyns
    rw [Bool.and_eq_true]
    constructor
    · cases hq : ourSyns q with
      | nil => rw [hq] at hne; cases hne
      | cons s rest' =>
        have hhead : (ourSyns p).head? = some s := by rw [hos, hq]; rfl
        exact List.any_eq_true.mpr ⟨s, List.mem_cons_self .., hfirst s hhead⟩
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hps
      have hmem := List.mem_of_find?_eq_some hr
      have hpr := List.find?_some hr
      simp only [Bool.and_eq_true, beq_iff_eq] at hpr
      refine List.any_eq_true.mpr ⟨r, hmem, ?_⟩
      rw [hprocq r hmem hpr.2, hpr.2]; rfl
  · unfold crossingOptionsSettled
    have hsa : (peerSyns q).any (·.isSynAck) = false :=
      TcpLayerTopAgreedSameBase.any_false_of_append (q := rest) (by rw [← hpq]; exact hnosa)
    rw [crossingAckSeen_false hprocq, hsa, Bool.and_false, Bool.or_false]

#print axioms crossed_prefix

/-! ## The crossing SYN,ACK of the log -/

/-- A U8 holding SYN and ACK under the SYN|ACK mask carries both flags. -/
theorem synAck_of_mask (fl : U8) (h : fl &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK)) :
    (Flags.ofNat fl.val).syn = true ∧ (Flags.ofNat fl.val).ack = true := by
  have bits : (arrive.SYN ||| arrive.ACK).val = 18 := by
    simp [UScalar.val_or, arrive.SYN_eq, arrive.ACK_eq]
  have hv := congrArg UScalar.val h
  rw [UScalar.val_and, bits] at hv
  have t1 := congrArg (fun n => n.testBit 1) hv
  have t4 := congrArg (fun n => n.testBit 4) hv
  have e1 : (18 : Nat).testBit 1 = true := by decide
  have e4 : (18 : Nat).testBit 4 = true := by decide
  simp only [Nat.testBit_and, e1, e4, Bool.and_true] at t1 t4
  exact ⟨t1, t4⟩

/-- The SYN,ACK the native run marks is the log's crossing SYN,ACK: the
converse of `TcpLayerTopHandshakeSynRecvAwaitedAgree.native_tests_of_crossingSynAck`. -/
theorem crossingSynAck_of_awaited {Bf Rn : Type} (row : conn.Conn Bf Rn) (p : List Event)
    (sg : arrive.Seg) (x : Rx) (aw : AwaitedLog row p) (hseg : SegRel sg x.seg)
    (hsa : x.seg.isSynAck = true) (hrst : x.seg.header.flags.rst = false)
    (peer : seq.wire row.recv.irs = ok sg.seq)
    (cover : ∃ ack, seq.lift_seq row.send.iss sg.ack = ok ack ∧ row.send.iss < ack ∧ ack ≤ row.send.max)
    (le : row.send.iss.val ≤ row.send.max.val) (lim : row.send.max.val < seq.LIMIT.val)
    (span : row.send.max.val - row.send.iss.val < 2147483648)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hact : x.d.action = .replyAck) (hfin : ourFinSeq p = none) (hacked : ourSynAcked p = false) :
    crossingSynAck p x = true := by
  have hc := aw.crossed
  unfold crossingSyns at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨o, ho⟩ : ∃ o, (txs p).find? (·.seg.isInitialSyn) = some o := by
    obtain ⟨s, hs, hsi⟩ := List.any_eq_true.mp hc.1
    unfold ourSyns at hs
    rw [List.mem_filter, List.mem_map] at hs
    obtain ⟨⟨t, ht, rfl⟩, -⟩ := hs
    cases hf : (txs p).find? (·.seg.isInitialSyn) with
    | some o => exact ⟨o, rfl⟩
    | none => exact absurd (List.find?_eq_none.mp hf t ht) (by simp [hsi])
  obtain ⟨th, hth⟩ : ∃ th, (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = some th := by
    obtain ⟨r, hr, hri⟩ := List.any_eq_true.mp hc.2
    cases hf : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
    | some th => exact ⟨th, rfl⟩
    | none => exact absurd (List.find?_eq_none.mp hf r hr) (by simp [hri])
  obtain ⟨hiss, hlen⟩ := aw.ours o ho
  have hirs := aw.peer th hth
  have hcas := crossingAckSeen_false aw.proc_initial
  -- SEG.SEQ is the peer's ISN.
  have hseqeq : (x.seg.header.seq == th.seg.header.seq) = true := by
    rw [beq_iff_eq, hseg.seq, hirs]
    obtain ⟨w, hw, hwv⟩ := TcpLayerArrive.wire_val row.recv.irs
    rw [hw] at peer
    have e := ok_inj peer
    subst e
    rw [TcpLayerArrive.ofNat32_eq, hwv, Nat.mod_mod]
  -- SEG.ACK covers our SYN.
  obtain ⟨ack, hlift, hlo, hhi⟩ := cover
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have h62 : (2 : Nat) ^ 62 = 4611686018427387904 := by rfl
  obtain ⟨ack', hlift', hackv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec row.send.iss sg.ack (by rw [h62]; omega))
  rw [hlift] at hlift'
  have eack : ack = ack' := ok_inj hlift'
  subst eack
  have hA : sg.ack.val < 4294967296 := by scalar_tac
  rw [TcpLayerArrive.uscalar_lt_iff] at hlo
  rw [TcpLayerArrive.uscalar_le_iff] at hhi
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at hackv
  have hlt : lt32 o.seg.header.seq x.seg.header.ack = true := by
    rw [hiss, hseg.ack, TcpLayerArrive.lt32_nat]
    simp only [TcpLayerArrive.ofNat32, decide_eq_true_eq]
    split at hackv <;> omega
  have hle : le32 x.seg.header.ack (o.seg.header.seq +
      UInt32.ofNat (((txs p).filter (fun t => t.seg.isSyn && t.seg.header.seq == o.seg.header.seq)).foldl
        (fun n t => max n t.seg.segLen) 0)) = true := by
    rw [hlen, hiss, hseg.ack, TcpLayerArrive.le32_nat, UInt32.toNat_add]
    simp only [TcpLayerArrive.ofNat32, decide_eq_true_eq, Nat.reducePow]
    split at hackv <;> omega
  have hb1 : (x.d.verdict != .rejectSendAck) = true := bne_iff_ne.mpr hv1
  have hb2 : (x.d.verdict != .dropMissingTs) = true := bne_iff_ne.mpr hv2
  have hb3 : (x.d.action == .process || x.d.action == .replyAck) = true := by rw [hact]; rfl
  have hb4 : (ourFinSeq p).isNone = true := by rw [hfin]; rfl
  rw [Progress.crossingSynAck_eq_peerSyns, aw.no_synack, Bool.not_false, Bool.and_true]
  unfold crossingSynAckTests
  rw [ho, hth]
  simp only [hsa, hrst, hseqeq, hlt, hle, hcas, hb1, hb2, hb3, hb4, hacked, Bool.not_false,
    Bool.and_self]

#print axioms crossingSynAck_of_awaited

section spec

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## `Same` and `AgreedOk` on the log -/

/-- On crossed SYNs, a Timestamps offer in the peer's initial SYN and in ours
fixes Snd.TS.OK (RFC 7323 section 3.2). -/
theorem agreedOk_crossing_ts {v : IpVersion} {r : Nat} {p : List Event} {a : Agreed}
    (hag : AgreedOk v r p a) (hc : crossingSyns p = true)
    (theirs : (peerSyns p).any (fun s => !s.tsValues.isEmpty) = true)
    (ours : (ourSyns p).any (fun s => !s.tsValues.isEmpty) = true)
    (initial : (peerSyns p).any (fun s => s.isInitialSyn && !s.tsValues.isEmpty) = true) :
    a.tsOk = true := by
  obtain ⟨-, h2⟩ := hag
  obtain ⟨-, ht⟩ := h2 (handshakeSeen_of_crossingSyns hc)
  simp only [hc, theirs, ours, Bool.and_self, ↓reduceIte] at ht
  exact ht initial

/-- On crossed SYNs, bilateral window scaling with the peer's initial SYN carrying Window
Scale fixes the shifts. -/
theorem agreedOk_crossing_ws {v : IpVersion} {r : Nat} {p : List Event} {a : Agreed}
    (hag : AgreedOk v r p a) (hc : crossingSyns p = true) (hws : windowScaleSeen p = true)
    (hinit : (peerSyns p).any (fun o => o.isInitialSyn && !o.wsValues.isEmpty) = true) :
    a.rcvShift = r ∧ ∃ ps ∈ peerSyns p, ∃ sc ∈ ps.wsValues, a.sndShift = effectiveShift sc := by
  obtain ⟨-, h2⟩ := hag
  obtain ⟨hw, -⟩ := h2 (handshakeSeen_of_crossingSyns hc)
  simp only [hc, hws, hinit, ↓reduceIte] at hw
  exact hw

/-- A peer SYN segment is its initial SYN or a SYN,ACK. -/
theorem mem_peerSyns_initial_or_synAck {p : List Event} {s : Segment} (h : s ∈ peerSyns p) :
    s.isInitialSyn = true ∨ s.isSynAck = true := by
  unfold peerSyns at h
  obtain ⟨o, ho, hos⟩ := List.mem_filterMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false, id] at ho hos
  rcases ho with rfl | rfl
  · left
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hos
    have hp := List.find?_some hr
    exact ((Bool.and_eq_true _ _).mp hp).1
  · right
    obtain ⟨pe, -, hpe⟩ := List.exists_of_findSome?_eq_some hos
    split at hpe
    · split at hpe
      · rename_i hc
        cases hpe
        exact ((Bool.and_eq_true _ _).mp hc).1
      · cases hpe
    · cases hpe

theorem agreedOk_of_prefixes {v : IpVersion} {r : Nat} {p : List Event} {a : Agreed}
    (hne : p ≠ []) (hag : ∀ pe ∈ withPrefix p, AgreedOk v r (pe.1 ++ [pe.2]) a) : AgreedOk v r p a := by
  rcases List.eq_nil_or_concat p with h0 | ⟨q, e, h0⟩
  · exact absurd h0 hne
  rw [List.concat_eq_append] at h0
  subst h0
  have hmem : (q, e) ∈ withPrefix (q ++ [e]) := by
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc]; exact List.mem_append_right _ (List.mem_singleton_self _)
  exact hag _ hmem

/-- `a` and `a'` read the log before the crossing SYN,ACK the same: the
crossed SYN,ACK leaves Snd.TS.OK as the peer's SYN decided it (RFC 7323
section 3.2); the shifts change only when no SYN of the peer carried a Window
Scale option. -/
theorem same_crossing {p : List Event} {a a' : Agreed}
    (hmss : a'.sendMss = a.sendMss) (hpaws : a'.pawsEnabled = a.pawsEnabled)
    (hts : a'.tsOk = a.tsOk)
    (hwsOn : (peerSyns p).any (fun s => !s.wsValues.isEmpty) = true →
      a'.rcvShift = a.rcvShift ∧ a'.sndShift = a.sndShift) :
    Same a a' p := by
  refine ⟨hmss.symm, hpaws.symm, Or.inl hts.symm, ?_⟩
  cases hW : (peerSyns p).any (fun s => !s.wsValues.isEmpty) with
  | false => exact Or.inr rfl
  | true =>
    left
    obtain ⟨e1, e2⟩ := hwsOn hW
    exact ⟨e1.symm, e2.symm⟩

#print axioms same_crossing

/-- `AgreedOk` of `a'` at every prefix of the log before the crossing
SYN,ACK: from `a`'s, since both read it the same and every prefix that saw
both SYNs crossed them and left the options open. -/
theorem agreedOk_prefixes_crossing {v : IpVersion} {r : Nat} {p : List Event} {a a' : Agreed}
    (hproc : ∀ r ∈ rxs p, r.d.action = .process → r.seg.isInitialSyn = true)
    (hfirst : ∀ s, (ourSyns p).head? = some s → s.isInitialSyn = true)
    (hnosa : (peerSyns p).any (·.isSynAck) = false)
    (hsame : Same a a' p) (hag : ∀ pe ∈ withPrefix p, AgreedOk v r (pe.1 ++ [pe.2]) a) :
    ∀ pe ∈ withPrefix p, AgreedOk v r (pe.1 ++ [pe.2]) a' := by
  intro pe hpe
  obtain ⟨rest, hr⟩ := TcpLayerTopHandshakeSynSentAgreedEventCommon.mem_withPrefix_split hpe
  exact TcpLayerTopAgreedSameOk.agreedOk_swap (hag pe hpe)
    (TcpLayerTopAgreedSameBase.same_of_mem_withPrefix_base hsame hpe)
    (fun hs => crossed_prefix hproc hfirst hnosa (q := pe.1 ++ [pe.2]) (rest := rest)
      (by rw [hr]; simp) hs)

#print axioms agreedOk_prefixes_crossing

/-- `AgreedOk` of `a'` after the crossing SYN,ACK (RFC 7323 sections 2.2,
2.3, 3.2): it counts as the peer's SYN,ACK; Timestamps are on exactly when
both sides now offered them (or were on before), the shifts are the
SYN,ACK's when scaling was off and it carries a Window Scale option, and zero
when neither of the peer's SYNs carried one. -/
theorem agreedOk_snoc_crossing {v : IpVersion} {r : Nat} {p : List Event} {x : Rx} {a a' : Agreed}
    (hag : AgreedOk v r p a) (hcs : crossingSynAck p x = true) (hne : x.d.action ≠ .process)
    (hc : crossingSyns p = true) (hmss : a'.sendMss = a.sendMss)
    (hoursWs : (ourSyns p).any (fun s => !s.wsValues.isEmpty) = true)
    (hsa : x.seg.isSynAck = true) (hts : a'.tsOk = a.tsOk)
    (hon : a.tsOk = true → (peerSyns p).any (fun s => !s.tsValues.isEmpty) = true ∧
      (ourSyns p).any (fun s => !s.tsValues.isEmpty) = true)
    (hwsOn : (peerSyns p).any (fun s => !s.wsValues.isEmpty) = true →
      a'.rcvShift = a.rcvShift ∧ a'.sndShift = a.sndShift)
    (hnosa : (peerSyns p).any (·.isSynAck) = false)
    (hwsOff : (peerSyns p).any (fun s => !s.wsValues.isEmpty) = false →
      a'.rcvShift = 0 ∧ a'.sndShift = 0) :
    AgreedOk v r (p ++ [.received x]) a' := by
  have hsaX : x.seg.isInitialSyn = false := by
    unfold Segment.isSynAck at hsa
    unfold Segment.isInitialSyn
    rw [Bool.and_eq_true] at hsa
    rw [hsa.1, hsa.2]; rfl
  have hps := TcpLayerTopDataArriveRfcCore.peerSyn_snoc_nonProcess p x hne
  have hos := TcpLayerTopDataRfcRx.ourSyns_snoc_received p x
  have hpss := peerSyns_snoc_crossing hcs hne
  have hcs' := TcpLayerTopDataArriveRfcCore.crossingSyns_snoc_nonProcess p x hne
  have hwss : windowScaleSeen (p ++ [.received x]) =
      ((peerSyns p).any (fun s => !s.wsValues.isEmpty) || !x.seg.wsValues.isEmpty) := by
    unfold windowScaleSeen
    rw [hos, hpss, hoursWs, List.any_append]
    simp
  refine ⟨fun ps hps' => ?_, fun _ => ?_⟩
  · rw [hps] at hps'; rw [hmss]; exact hag.1 ps hps'
  · simp only [hcs', hc, ↓reduceIte, hwss, hpss, hos, List.any_append, List.any_cons, List.any_nil,
      Bool.or_false]
    constructor
    · cases hW : (peerSyns p).any (fun s => !s.wsValues.isEmpty) with
      | true =>
        obtain ⟨e1, e2⟩ := hwsOn hW
        have hwsp : windowScaleSeen p = true := by unfold windowScaleSeen; rw [hoursWs, hW]; rfl
        have hpi : (peerSyns p).any (fun o => o.isInitialSyn && !o.wsValues.isEmpty) = true := by
          obtain ⟨s0, hs0, hsw⟩ := List.any_eq_true.mp hW
          refine List.any_eq_true.mpr ⟨s0, hs0, ?_⟩
          rcases mem_peerSyns_initial_or_synAck hs0 with hi | hi
          · simpa [hi] using hsw
          · exact absurd hi (by simpa using List.any_eq_false.mp hnosa s0 hs0)
        obtain ⟨h1, ps, hps1, sc, hsc, h2⟩ := agreedOk_crossing_ws hag hc hwsp hpi
        split
        · split
          · exact ⟨e1.trans h1, ps, List.mem_append_left _ hps1, sc, hsc, e2.trans h2⟩
          · rename_i hc'
            exfalso; simp [hpi] at hc'
        · rename_i hc'
          exfalso; simp at hc'
      | false =>
        obtain ⟨e1, e2⟩ := hwsOff hW
        have hpi : (peerSyns p).any (fun o => o.isInitialSyn && !o.wsValues.isEmpty) = false := by
          rw [List.any_eq_false]
          intro s0 hs0 hsw
          exact List.any_eq_false.mp hW s0 hs0 ((Bool.and_eq_true _ _).mp hsw).2
        split
        · split
          · rename_i hc'
            exfalso; simp [hpi, hsaX] at hc'
          · exact ⟨e1, e2⟩
        · split
          · exact ⟨e1, e2⟩
          · trivial
    · split
      · rename_i hb
        intro hinit
        rw [hts]
        have hinit0 : (peerSyns p).any (fun s => s.isInitialSyn && !s.tsValues.isEmpty) = true := by
          simpa [hsaX] using hinit
        have hT0 : (peerSyns p).any (fun s => !s.tsValues.isEmpty) = true := by
          rw [List.any_eq_true] at hinit0 ⊢
          obtain ⟨s0, hs0, hst0⟩ := hinit0
          exact ⟨s0, hs0, ((Bool.and_eq_true _ _).mp hst0).2⟩
        rw [Bool.and_eq_true] at hb
        exact agreedOk_crossing_ts hag hc hT0 hb.2 hinit0
      · rename_i hb
        split
        · cases h' : a'.tsOk
          · rfl
          · exfalso
            apply hb
            rw [hts] at h'
            obtain ⟨t1, o1⟩ := hon h'
            rw [t1, o1]; rfl
        · trivial

#print axioms agreedOk_snoc_crossing

end spec

section recv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## The crossing decision meets `RecvOk` -/

/-- With Timestamps on, the crossing decision is the open row's decision. -/
theorem crossingDecision_of_on (c : conn.Conn B E) (t : Nat) (bts : Bytes) (arv : Arrival)
    (q : List UInt32) (h : rxTsOn c = true) :
    crossingDecision c t bts arv q = openRx c t bts arv .replyAck false q none := by
  simp only [crossingDecision, openRx, rxTsVal, h, ↓reduceIte]

/-- The verdict does not read the TSval while Timestamps are not in force. -/
theorem rxEffect_fst_tsVal (a : Agreed) (st : Option TsConn) (p : List Event) (x : Rx)
    (v : Option UInt32) (h : tsOkNow a p = false) :
    (rxEffect a st p { x with d.tsVal := v }).1 = (rxEffect a st p x).1 := by
  unfold rxEffect
  cases st <;> simp [h, Rx.seg, apply_ite Prod.fst]

/-- `ActionOk` of the crossing decision (RFC 9293 section 3.10.7.4, RFC 5961
sections 4.2 and 7): outside the window, an ACK; in the window, the SYN
check's challenge ACK on an actively opened row. -/
theorem actionOk_crossing {net : TcpProtoSpec.Network} (rb : Usize) (key : Std.Array U8 32#usize)
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv deviceMtu lwB lwE c a p rs) (t : Nat) (bts : Bytes) (arv : Arrival)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = true)
    (hpo : passiveOpen p = false)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hanswered : rxVerd c arv.segment = .outsideWindow ∨ rxInWin c arv.segment = true) :
    ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p (crossingDecision c t bts arv rs.queued) := by
  rcases hanswered with hv | hin
  · have hin : rxInWin c arv.segment = false := by
      cases h : rxInWin c arv.segment
      · rfl
      · exfalso
        revert hv
        unfold rxVerd
        rw [h]
        split <;> simp
    refine TcpLayerTopHandshakeSynRecvClassifyRfc.actionOk_sr_outside rb key a p _ env.phase env.time_wait
      (by show rxVerd c arv.segment ≠ _; rw [hv]; decide)
      (by show rxVerd c arv.segment ≠ _; rw [hv]; decide) hrst hin ?_
      (by
        simp [crossingDecision, TcpLayerTopDataGeneralRxAction.oowReplyActionOf,
          TcpLayerTopDataGeneralRxAction.oowPaceableOf, TcpLayerTopDataGeneralRx.openRx, Rx.seg,
          env.phase, hsyn, passiveSynRetry, relistens, hpo])
    rintro ⟨-, hs, -⟩
    exact absurd (hsyn.symm.trans hs) (by decide)
  · have hch : ChallengeOk (tcpLocalConfigOf rb deviceMtu key) false .replyAck := by
      simpa using TcpLayerTopDataGeneralClassify.challengeOk_of rb key true
    exact TcpLayerTopHandshakeSynRecvClassifyRfc.actionOk_sr_synced_unprocessed rb key a p _ env.phase env.time_wait
      hv1 hv2 (Or.inr (Or.inl hin))
      (by simp [crossingDecision, TcpLayerTopDataGeneralRx.openRx])
      (TcpLayerTopHandshakeSynRecvClassifyRfc.sr_syn_challenge rb key a p _ .replyAck
        (by unfold relistens; rw [hpo, Bool.and_false, Bool.false_and]) hrst hsyn
        hch)

#print axioms actionOk_crossing

/-- `RecvOk` of the crossing decision under the record's `Agreed`: the
SYN,ACK is the peer's handshake SYN,ACK, so its TSval is read (RFC 7323
sections 3.2 and 4.3); the rest is the open row's decision. -/
theorem recvOk_crossing (net : Network) (rb : Usize) (key : Std.Array U8 32#usize)
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv deviceMtu lwB lwE c a p rs) (t : Nat) (bts : Bytes) (arv : Arrival)
    (hrecv : Received net bts (.accept arv.segment)) (ht : t = c.now.val)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hhs : isHandshakeSyn p (crossingDecision c t bts arv rs.queued) = true)
    (hrst : arv.segment.header.flags.rst = false)
    (_hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p (crossingDecision c t bts arv rs.queued)) :
    RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p (crossingDecision c t bts arv rs.queued) := by
  have hsy : synced a p = true := TcpLayerTopHandshakeSynRecvClassifyRfc.synced_of_sr a p env.phase
  have hps := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr a p env.phase
  have h0 : (rxEffect a (tsState a p) p (openRx c t bts arv .replyAck false rs.queued none)).1 =
      rxVerd c arv.segment :=
    rxEffect_open_verdict a p c (openRx c t bts arv .replyAck false rs.queued none) hps env.paws
      env.ts_now env.ts_some env.ts_sync rfl rfl rfl
  have hverd : (rxEffect a (tsState a p) p (crossingDecision c t bts arv rs.queued)).1 =
      rxVerd c arv.segment := by
    cases hon : rxTsOn c
    · rw [← h0]
      exact rxEffect_fst_tsVal a _ p _ _ (by rw [env.ts_now, hon])
    · rw [crossingDecision_of_on c t bts arv rs.queued hon]; exact h0
  have hinv : InvalidateOk a p (crossingDecision c t bts arv rs.queued) := by
    cases hon : rxTsOn c
    · have hts : tsOkNow a p = false := by rw [env.ts_now, hon]
      have hi : (crossingDecision c t bts arv rs.queued).d.invalidate = false := by
        show rxInv c arv.segment = false
        simp [rxInv, hon]
      unfold InvalidateOk
      cases tsState a p with
      | none => exact hi
      | some _ =>
        simp only [hts, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hi
    · rw [crossingDecision_of_on c t bts arv rs.queued hon]
      exact TcpLayerTopDataGeneralRxRecv.invalidateOk_open a p c _ env.ts_now env.ts_some env.ts_sync
        env.lr_le env.paws ht rfl rfl
  set x := crossingDecision c t bts arv rs.queued with hx
  unfold RecvOk
  simp only [hsy, hhs, ↓reduceIte, true_implies]
  rw [show (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false from hdisc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨hrecv, ?_, ?_, Or.inl hverd.symm, hinv,
    TcpLayerTopDataGeneralRxRecv.receiveQueueOk_unprocessed a p x rs env.rcv
      (by show RxAction.replyAck ≠ .process; decide) rfl,
    TcpLayerTopDataGeneralRxRecv.rttmOk_none net _ a p x rfl, hact, ?_, fun h => absurd h (by decide),
    env.in_window _, TcpLayerTopDataGeneralRxRecv.rcvNxtOk_open a p c rs env.rcv env.rcv_next,
    env.wnd_bound, ?_⟩
  · simp [hx, crossingDecision, openRx, rxRstEcho, Rx.seg, hrst]
  · show OptionChoice (arv.segment.tsValues.map (·.1)) (arv.segment.tsValues.map (·.1)).head?
    exact TcpLayerTopDataGeneralRxRecv.optionChoice_head _
  · intro h
    simp [hx, crossingDecision, openRx] at h
  · intro _ _ h3 _ _
    simp [hx, crossingDecision, openRx] at h3

#print axioms recvOk_crossing

end recv

/-! ## The ACK deadlines and the SYN agreement after the arrival -/

theorem needsAck_same (a a' : Agreed) {q : List Event} (h : Same a a' q) (r : Rx) :
    needsAck a q r = needsAck a' q r := by
  unfold needsAck
  simp only [TcpLayerTopAgreedSameBase.receiveArrival_agreed_same a a' h,
    TcpLayerTopAgreedSameBase.receiveState_agreed_same a a' q h]

theorem acksRx_same (a a' : Agreed) {q : List Event} (h : Same a a' q) (r : Rx) (t : Tx) :
    acksRx a q r t = acksRx a' q r t := by
  unfold acksRx
  simp only [TcpLayerTopAgreedSameBase.receiveArrival_agreed_same a a' h,
    TcpLayerTopAgreedSameBase.receiveState_agreed_same a a' q h]

/-- Every prefix the ACK rules read, of the log with one arrival appended, is a
prefix of the log before it. -/
theorem take_same {a a' : Agreed} {p : List Event} (x : Rx) (h : Same a a' p) :
    ∀ i, i < (p ++ [Event.received x]).length → Same a a' ((p ++ [Event.received x]).take i) := by
  intro i hi
  have hle : i ≤ p.length := by simp at hi; omega
  rw [List.take_append_of_le_length hle]
  exact TcpLayerTopAgreedSameBase.same_take_base h i

theorem ackDeadlines_same {Mg : Type} {log : List (CallsEv Mg)} {nm : Nat} {a a' : Agreed}
    {tr : List Event} (hS : ∀ i, i < tr.length → Same a a' (tr.take i))
    (h : AckDeadlinesOkCalls log nm a tr) : AckDeadlinesOkCalls log nm a' tr := by
  intro i j r hij hri hna hdue
  have hi : i < tr.length := (List.getElem?_eq_some_iff.mp hri).1
  rw [← needsAck_same a a' (hS i hi)] at hna
  rcases h i j r hij hri hna hdue with ⟨k, t, hik, hkj, hk, ht, hacks⟩ | hdef
  · exact Or.inl ⟨k, t, hik, hkj, hk, ht, by rw [← acksRx_same a a' (hS i hi)]; exact hacks⟩
  · exact Or.inr hdef

theorem fresh_same {Mg : Type} {log : List (CallsEv Mg)} {nm : Nat} {a a' : Agreed}
    {tr : List Event} {T : Nat} (hS : ∀ i, i < tr.length → Same a a' (tr.take i))
    (h : ∀ idx r, tr[idx]? = some (.received r) → needsAck a (tr.take idx) r = true →
      r.t + ackDelayMs ≤ T →
      (∃ k tx, idx < k ∧ k < tr.length ∧ tr[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a (tr.take idx) r tx = true) ∨
      AckDeferredBelow log nm r) :
    ∀ idx r, tr[idx]? = some (.received r) → needsAck a' (tr.take idx) r = true →
      r.t + ackDelayMs ≤ T →
      (∃ k tx, idx < k ∧ k < tr.length ∧ tr[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a' (tr.take idx) r tx = true) ∨
      AckDeferredBelow log nm r := by
  intro idx r hri hna hle
  have hi : idx < tr.length := (List.getElem?_eq_some_iff.mp hri).1
  rw [← needsAck_same a a' (hS idx hi)] at hna
  rcases h idx r hri hna hle with ⟨k, t, hik, hkl, hk, ht, hacks⟩ | hdef
  · exact Or.inl ⟨k, t, hik, hkl, hk, ht, by rw [← acksRx_same a a' (hS idx hi)]; exact hacks⟩
  · exact Or.inr hdef

/-! ## The SYN-RECEIVED step -/

/-- The host reads `AgreedOk` of the record's `Agreed` at every prefix of its
last log (the log's endpoint trace). -/
theorem agreedOk_prefixes_of_hostReads {rb : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {inc : Inc Msg} {net : Network}
    (hR : HostReads (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hnm : nm ∈ names (toHostLog l)) (hinc : inc ∈ cs nm) (hnet : network inc.pair = some net) :
    ∀ pe ∈ withPrefix inc.proto,
      AgreedOk net.version (tcpLocalConfigOf rb deviceMtu key).rcvShiftWanted (pe.1 ++ [pe.2]) inc.agreed := by
  obtain ⟨net0, hnet0, -, htr0⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hinc
  rw [hnet] at hnet0
  obtain rfl := Option.some.inj hnet0
  intro pe hpe
  exact (htr0.events_ok pe hpe).1

/-- A SYN-RECEIVED log has sent no FIN and had our SYN acknowledged by no
processed segment. -/
theorem synReceived_facts {a : Agreed} {p : List Event} (hph : phase a p = .synReceived) :
    ourFinSeq p = none ∧ ourSynAcked p = false := by
  have hps := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr a p hph
  unfold phase at hph
  constructor
  · cases hf : ourFinSeq p with
    | none => rfl
    | some _ => simp [hf, hps] at hph
  · rw [ourSynAcked_eq a]
    cases hs : (sndState a p).synAcked with
    | false => rfl
    | true =>
      have he : established a p = true := by unfold established; rw [hps, hs]; rfl
      simp [he] at hph

/-! ## The record's log after the crossing SYN,ACK -/

/-- The crossing decision is never throttled: its challenge rule is vacuous
(RFC 5961 section 7: the challenge ACK it owes is sent). -/
theorem challengeArrivalOk_crossing {B E Mg : Type} (lcfg : LocalConfig) (ecfg : EndpointConfig)
    (a : Agreed) (tr : List (Entry Mg)) (c : conn.Conn B E) (t : Nat) (bts : Bytes) (arv : Arrival)
    (q : List UInt32) : ChallengeArrivalOk lcfg ecfg a tr (crossingDecision c t bts arv q) := by
  simp [ChallengeArrivalOk, crossingDecision, openRx, TcpLayerTopDataGeneralRx.rxReplyPaced]

end TcpLayerTopHandshakeSynRecvCrossingAgreed
