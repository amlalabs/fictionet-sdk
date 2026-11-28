import TcpLayerTopHandshakeSynRecvCrossingArm
import TcpLayerTopHandshakeSynRecvCrossingLog
import TcpLayerTopHandshakeSynRecvAwaitedAgree
import TcpLayerTopAgreedSameOk
import TcpLayerTopAgreedSameEventTrace
import TcpLayerTopDataGeneralGoAckInputs
import TcpLayerTopDataGeneralGo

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

namespace TcpLayerTopHandshakeSynRecvCrossingAgreed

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
  ⟨h.crossed, h.proc_initial, h.ours_first, h.no_synack, h.peer, h.ours, h.offer⟩

/-- No processed ACK in a log whose processed arrivals are initial SYNs. -/
theorem crossingAckSeen_false {p : List Event}
    (hproc : ∀ r ∈ rxs p, r.d.action = .process → r.seg.isInitialSyn = true) :
    crossingAckSeen p = false := by
  unfold crossingAckSeen
  cases (txs p).find? (·.seg.isInitialSyn) with
  | none => rfl
  | some ours =>
    simp only
    rw [List.any_eq_false]
    intro r hr hpr
    simp only [Bool.and_eq_true, beq_iff_eq] at hpr
    obtain ⟨⟨⟨hp, hack⟩, -⟩, -⟩ := hpr
    have hi := hproc r hr hp
    simp only [Segment.isInitialSyn, Bool.and_eq_true, Bool.not_eq_true'] at hi
    rw [hi.2] at hack
    cases hack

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
    simp [UScalar.val_or, arrive.SYN, arrive.ACK]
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
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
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

/-! ## What `crossing_syn_ack` does to the agreement -/

section native
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `crossing_syn_ack` on a row marked `Arrived`: Timestamps go on when the
row's offer is on and the SYN,ACK carries a TSopt (they stay on when on);
window scaling with the SYN,ACK's shift (capped at 14) and our receive shift
when scaling was off and the SYN,ACK carries a Window Scale option; otherwise
the shifts stay. -/
theorem crossing_syn_ack_agreed (lw : PoolProofs.Lawful iR iM) (c c' : conn.Conn B E)
    (sg : arrive.Seg) (ws : Option U8)
    (arrived : c.incarnation.send_cold.crossing = .Arrived)
    (h : arrive.Conn.crossing_syn_ack iR iM eR eM c sg ws = ok c') :
    (c'.agreed.stamps = .On ↔
      (c.agreed.stamps = .On ∨ (TcpLayerUser.connSynTimestampOffer c = true ∧ sg.stamps.isSome = true))) ∧
    ((c.agreed.scaling = .On ∨ ws = none) →
      c'.agreed.send_shift = c.agreed.send_shift ∧ c'.agreed.receive_shift = c.agreed.receive_shift) ∧
    (c.agreed.scaling = .Off → ∀ sh, ws = some sh →
      c'.agreed.send_shift = (if sh > 14#u8 then 14#u8 else sh) ∧
      c'.agreed.receive_shift.val = tcpShiftFor (lw.view c.recv_buffer.storage).length) := by
  unfold arrive.Conn.crossing_syn_ack at h
  generalize sg.stamps = stamps at h ⊢
  rw [arrived] at h
  simp only [bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨a, es⟩, hae, h⟩ := bind_ok_inv h
  obtain ⟨ha, -, -, -⟩ := TcpLayerTopHandshakeSynRecvCrossingArm.crossing_ecn_choice hae
  have hast : a.stamps = c.incarnation.agreed.stamps := (congrArg (·.stamps) ha).trans rfl
  have hasc : a.scaling = c.incarnation.agreed.scaling := (congrArg (·.scaling) ha).trans rfl
  have hass : a.send_shift = c.incarnation.agreed.send_shift := (congrArg (·.send_shift) ha).trans rfl
  have hars : a.receive_shift = c.incarnation.agreed.receive_shift :=
    (congrArg (·.receive_shift) ha).trans rfl
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  rw [TcpLayerUser.syn_timestamp_offer_readback] at hb1
  have eb1 : b1 = TcpLayerUser.connSynTimestampOffer c := (ok_inj hb1).symm
  subst eb1
  obtain ⟨⟨st, b2⟩, hst, h⟩ := bind_ok_inv h
  rw [hast] at hst
  obtain ⟨⟨i, i1, s1, c1, kr, rc⟩, h6, h⟩ := bind_ok_inv h
  obtain ⟨⟨sc, b3⟩, hsc, h⟩ := bind_ok_inv h
  rw [hasc] at hsc
  obtain ⟨⟨i2, i3, s3⟩, h3, h⟩ := bind_ok_inv h
  rw [hass, hars] at h3
  obtain ⟨e, -, -⟩ := TcpLayerTopHandshakeSynRecvCrossingArm.refresh_frame iR iM eR eM _ _ h
  have hS : c'.incarnation.agreed.stamps = s1 :=
    (congrArg (fun r : conn.Conn B E => r.incarnation.agreed.stamps) e).trans rfl
  have hSS : c'.incarnation.agreed.send_shift = i2 :=
    (congrArg (fun r : conn.Conn B E => r.incarnation.agreed.send_shift) e).trans rfl
  have hRS : c'.incarnation.agreed.receive_shift = i3 :=
    (congrArg (fun r : conn.Conn B E => r.incarnation.agreed.receive_shift) e).trans rfl
  refine ⟨?_, ?_, ?_⟩
  · show c'.incarnation.agreed.stamps = .On ↔ _
    rw [hS]
    cases hcs : c.incarnation.agreed.stamps with
    | On =>
      rw [hcs] at hst
      simp only [ok.injEq, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h6
      obtain ⟨-, -, rfl, -⟩ := h6
      simp
    | Off =>
      rw [hcs] at hst
      simp only [ok.injEq, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      cases hb : TcpLayerUser.connSynTimestampOffer c with
      | false =>
        rw [hb] at h6
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h6
        obtain ⟨-, -, rfl, -⟩ := h6
        simp
      | true =>
        rw [hb] at h6
        cases stamps with
        | none =>
          simp only [Bool.and_self, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h6
          obtain ⟨-, -, rfl, -⟩ := h6
          simp
        | some pr =>
          obtain ⟨value, echo⟩ := pr
          simp only [Bool.and_self, ↓reduceIte] at h6
          obtain ⟨j2, -, h6⟩ := bind_ok_inv h6
          obtain ⟨j3, -, h6⟩ := bind_ok_inv h6
          simp only [ok.injEq, Prod.mk.injEq] at h6
          obtain ⟨-, -, rfl, -⟩ := h6
          simp
  · intro hcond
    show c'.incarnation.agreed.send_shift = c.incarnation.agreed.send_shift ∧
      c'.incarnation.agreed.receive_shift = c.incarnation.agreed.receive_shift
    rw [hSS, hRS]
    cases hsca : c.incarnation.agreed.scaling with
    | On =>
      rw [hsca] at hsc
      simp only [ok.injEq, Prod.mk.injEq] at hsc
      obtain ⟨rfl, rfl⟩ := hsc
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, -⟩ := h3
      exact ⟨rfl, rfl⟩
    | Off =>
      have hws : ws = none := by
        rcases hcond with h0 | h0
        · have h0' : c.incarnation.agreed.scaling = .On := h0
          rw [hsca] at h0'; cases h0'
        · exact h0
      subst hws
      rw [hsca] at hsc
      simp only [ok.injEq, Prod.mk.injEq] at hsc
      obtain ⟨rfl, rfl⟩ := hsc
      simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, -⟩ := h3
      exact ⟨rfl, rfl⟩
  · intro hoff sh hws
    subst hws
    show c'.incarnation.agreed.send_shift = _ ∧ c'.incarnation.agreed.receive_shift.val = _
    rw [hSS, hRS]
    have hoff' : c.incarnation.agreed.scaling = .Off := hoff
    rw [hoff'] at hsc
    simp only [ok.injEq, Prod.mk.injEq] at hsc
    obtain ⟨rfl, rfl⟩ := hsc
    simp only [↓reduceIte] at h3
    obtain ⟨shift1, hsh1, h3⟩ := bind_ok_inv h3
    obtain ⟨cap, hcap, h3⟩ := bind_ok_inv h3
    obtain ⟨i5, hi5, h3⟩ := bind_ok_inv h3
    simp only [ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl, -⟩ := h3
    unfold ring.Ring.capacity at hcap
    rw [lw.as_ref, bind_ok] at hcap
    have ecap : cap = Slice.len (lw.view c.recv_buffer.storage) := (ok_inj hcap).symm
    subst ecap
    refine ⟨?_, ?_⟩
    · split at hsh1
      · rename_i hgt
        simp only [hgt, ↓reduceIte]; exact (ok_inj hsh1).symm
      · rename_i hgt
        simp only [hgt, ↓reduceIte]; exact (ok_inj hsh1).symm
    · rw [TcpLayerTopStart.output_shift_for_spec _ i5 hi5, Slice.len_val]

#print axioms crossing_syn_ack_agreed

end native

/-! ## The `Agreed` of the final row -/

/-- The `Agreed` the final row holds: SendMSS and the PAWS policy of the
record, the window shifts and Snd.TS.OK of the row `crossing_syn_ack`
leaves. -/
def crossingAgreed {B E : Type} (a : Agreed) (c' : conn.Conn B E) : Agreed :=
  { a with
    rcvShift := c'.agreed.receive_shift.val
    sndShift := c'.agreed.send_shift.val
    tsOk := match c'.agreed.stamps with | .On => true | .Off => false }

/-! ## `Same` and `AgreedOk` on the log -/

section spec

/-- On crossed SYNs, a bilateral Timestamps offer fixes Snd.TS.OK. -/
theorem agreedOk_crossing_ts {v : IpVersion} {r : Nat} {p : List Event} {a : Agreed}
    (hag : AgreedOk v r p a) (hc : crossingSyns p = true)
    (theirs : (peerSyns p).any (fun s => !s.tsValues.isEmpty) = true)
    (ours : (ourSyns p).any (fun s => !s.tsValues.isEmpty) = true) : a.tsOk = true := by
  obtain ⟨-, h2⟩ := hag
  obtain ⟨-, ht⟩ := h2 (handshakeSeen_of_crossingSyns hc)
  simp only [hc, theirs, ours, Bool.and_self, ↓reduceIte] at ht
  exact ht

/-- On crossed SYNs, bilateral window scaling fixes the shifts. -/
theorem agreedOk_crossing_ws {v : IpVersion} {r : Nat} {p : List Event} {a : Agreed}
    (hag : AgreedOk v r p a) (hc : crossingSyns p = true) (hws : windowScaleSeen p = true) :
    a.rcvShift = r ∧ ∃ ps ∈ peerSyns p, ∃ sc ∈ ps.wsValues, a.sndShift = effectiveShift sc := by
  obtain ⟨-, h2⟩ := hag
  obtain ⟨hw, -⟩ := h2 (handshakeSeen_of_crossingSyns hc)
  simp only [hc, hws, ↓reduceIte] at hw
  exact hw

theorem agreedOk_of_prefixes {v : IpVersion} {r : Nat} {p : List Event} {a : Agreed}
    (hne : p ≠ []) (hag : ∀ pe ∈ withPrefix p, AgreedOk v r (pe.1 ++ [pe.2]) a) : AgreedOk v r p a := by
  rcases List.eq_nil_or_concat p with h0 | ⟨q, e, h0⟩
  · exact absurd h0 hne
  rw [List.concat_eq_append] at h0
  subst h0
  have hmem : (q, e) ∈ withPrefix (q ++ [e]) := by
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc]; exact List.mem_append_right _ (List.mem_singleton_self _)
  exact hag _ hmem

/-- `a` and `a'` read the log before the crossing SYN,ACK the same: Snd.TS.OK
changes only when our SYNs offered Timestamps, and then the peer's SYN carried
none (else `AgreedOk` would have fixed it); the shifts change only when no SYN
of the peer carried a Window Scale option. -/
theorem same_crossing {v : IpVersion} {r : Nat} {p : List Event} {a a' : Agreed} {xts : Bool}
    (hag : AgreedOk v r p a) (hc : crossingSyns p = true)
    (hmss : a'.sendMss = a.sendMss) (hpaws : a'.pawsEnabled = a.pawsEnabled)
    (hts : a'.tsOk = true ↔
      (a.tsOk = true ∨ ((ourSyns p).any (fun s => !s.tsValues.isEmpty) = true ∧ xts = true)))
    (hwsOn : (peerSyns p).any (fun s => !s.wsValues.isEmpty) = true →
      a'.rcvShift = a.rcvShift ∧ a'.sndShift = a.sndShift) :
    Same a a' p := by
  refine ⟨hmss.symm, hpaws.symm, ?_, ?_⟩
  · cases hT : (peerSyns p).any (fun s => !s.tsValues.isEmpty) with
    | false => exact Or.inr rfl
    | true =>
      left
      cases ha : a.tsOk <;> cases ha' : a'.tsOk
      · rfl
      · exfalso
        rcases hts.mp ha' with h | ⟨ho, -⟩
        · rw [ha] at h; cases h
        · have := agreedOk_crossing_ts hag hc hT ho
          rw [ha] at this; cases this
      · exfalso
        have := hts.mpr (Or.inl ha)
        rw [ha'] at this; cases this
      · rfl
  · cases hW : (peerSyns p).any (fun s => !s.wsValues.isEmpty) with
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
    (hts : a'.tsOk = true ↔ (a.tsOk = true ∨
      ((ourSyns p).any (fun s => !s.tsValues.isEmpty) = true ∧ (!x.seg.tsValues.isEmpty) = true)))
    (hon : a.tsOk = true → (peerSyns p).any (fun s => !s.tsValues.isEmpty) = true ∧
      (ourSyns p).any (fun s => !s.tsValues.isEmpty) = true)
    (hwsOn : (peerSyns p).any (fun s => !s.wsValues.isEmpty) = true →
      a'.rcvShift = a.rcvShift ∧ a'.sndShift = a.sndShift)
    (hwsSome : (peerSyns p).any (fun s => !s.wsValues.isEmpty) = false → ∀ sc,
      x.seg.wsValues.head? = some sc → a'.rcvShift = r ∧ a'.sndShift = effectiveShift sc)
    (hwsNone : (peerSyns p).any (fun s => !s.wsValues.isEmpty) = false → x.seg.wsValues = [] →
      a'.rcvShift = 0 ∧ a'.sndShift = 0) :
    AgreedOk v r (p ++ [.received x]) a' := by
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
        obtain ⟨h1, ps, hps1, sc, hsc, h2⟩ := agreedOk_crossing_ws hag hc hwsp
        simp only [Bool.true_or, ↓reduceIte]
        exact ⟨e1.trans h1, ps, List.mem_append_left _ hps1, sc, hsc, e2.trans h2⟩
      | false =>
        cases hx : x.seg.wsValues with
        | nil =>
          simp only [List.isEmpty_nil, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          split
          · exact hwsNone hW hx
          · trivial
        | cons sc rest =>
          obtain ⟨e1, e2⟩ := hwsSome hW sc (by rw [hx]; rfl)
          simp only [List.isEmpty_cons, Bool.not_false, Bool.false_or, ↓reduceIte]
          exact ⟨e1, x.seg, List.mem_append_right _ (List.mem_singleton_self _), sc,
            by rw [hx]; exact List.mem_cons_self .., e2⟩
    · split
      · rename_i hb
        apply hts.mpr
        cases hat : a.tsOk
        · right
          rw [Bool.and_eq_true] at hb
          refine ⟨hb.2, ?_⟩
          cases hT : (peerSyns p).any (fun s => !s.tsValues.isEmpty)
          · rw [hT, Bool.false_or] at hb; exact hb.1
          · have := agreedOk_crossing_ts hag hc hT hb.2
            rw [hat] at this; cases this
        · left; rfl
      · rename_i hb
        split
        · cases h' : a'.tsOk
          · rfl
          · exfalso
            apply hb
            rcases hts.mp h' with ha | ⟨ho, hxts⟩
            · obtain ⟨t1, o1⟩ := hon ha
              rw [t1, o1]; rfl
            · rw [ho, hxts, Bool.or_true]; rfl
        · trivial

#print axioms agreedOk_snoc_crossing

end spec

/-! ## The crossing decision meets `RecvOk` -/

section recv
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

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
theorem actionOk_crossing (rb : Usize) (key : Std.Array U8 32#usize)
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv lwB lwE c a p rs) (t : Nat) (bts : Bytes) (arv : Arrival)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = true)
    (hpo : passiveOpen p = false)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hanswered : rxVerd c arv.segment = .outsideWindow ∨ rxInWin c arv.segment = true) :
    ActionOk (tcpLocalConfigOf rb key) a p (crossingDecision c t bts arv rs.queued) := by
  rcases hanswered with hv | hin
  · have hin : rxInWin c arv.segment = false := by
      cases h : rxInWin c arv.segment
      · rfl
      · exfalso
        revert hv
        unfold rxVerd
        rw [h]
        split <;> (try split) <;> simp
    refine TcpLayerTopHandshakeSynRecvClassifyRfc.actionOk_sr_outside rb key a p _ env.phase env.time_wait
      (by show rxVerd c arv.segment ≠ _; rw [hv]; decide)
      (by show rxVerd c arv.segment ≠ _; rw [hv]; decide) hrst hin ?_ rfl
    rintro ⟨-, hs, -⟩
    exact absurd (hsyn.symm.trans hs) (by decide)
  · have hch : ChallengeOk (tcpLocalConfigOf rb key) false .replyAck := by
      simpa using TcpLayerTopDataGeneralClassify.challengeOk_of rb key true
    exact TcpLayerTopHandshakeSynRecvClassifyRfc.actionOk_sr_synced rb key a p _ env.phase env.time_wait
      hv1 hv2 (Or.inr (Or.inl hin))
      (TcpLayerTopHandshakeSynRecvClassifyRfc.sr_syn_challenge rb key a p _ .replyAck env.phase hpo hrst hsyn
        hch)

#print axioms actionOk_crossing

/-- `RecvOk` of the crossing decision under the record's `Agreed`: the
SYN,ACK is the peer's handshake SYN,ACK, so its TSval is read (RFC 7323
sections 3.2 and 4.3); the rest is the open row's decision. -/
theorem recvOk_crossing (net : Network) (rb : Usize) (key : Std.Array U8 32#usize)
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv lwB lwE c a p rs) (t : Nat) (bts : Bytes) (arv : Arrival)
    (hrecv : Received net bts (.accept arv.segment)) (ht : t = c.now.val)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hhs : isHandshakeSyn p (crossingDecision c t bts arv rs.queued) = true)
    (hrst : arv.segment.header.flags.rst = false)
    (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ActionOk (tcpLocalConfigOf rb key) a p (crossingDecision c t bts arv rs.queued)) :
    RecvOk net (tcpLocalConfigOf rb key) a p (crossingDecision c t bts arv rs.queued) := by
  have hsy : synced a p = true := TcpLayerTopHandshakeSynRecvClassifyRfc.synced_of_sr a p env.phase
  have hps := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr a p env.phase
  have hmiss : rxMissing c arv.segment = false := by
    cases hm : rxMissing c arv.segment
    · rfl
    · exact (hv2 (by simp [rxVerd, hm])).elim
  have h0 : (rxEffect a (tsState a p) p (openRx c t bts arv .replyAck false rs.queued none)).1 =
      rxVerd c arv.segment :=
    rxEffect_open_verdict a p c (openRx c t bts arv .replyAck false rs.queued none) hps env.paws
      env.ts_now env.ts_some env.ts_sync rfl rfl rfl hmiss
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

/-- `SynRecvCrossingLog` from the host's reading of the new log: the SYN
option agreement of the non-crossing case is vacuous (the SYNs crossed), and
the record's ACK deadlines (RFC 9293 section 3.8.6.3, MUST-40) carry over from
`Recoverable` before the step to the log read under `a'`, which reads every
prefix the ACK rules look at as the record's `Agreed` does. -/
theorem crossing_log {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {cs : Nat → List (Inc Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {a' : Agreed}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ row) (hcl : row.state ≠ .Closed)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hne : x.d.action ≠ .process) (hc : crossingSyns inc.proto = true)
    (hsame : Same inc.agreed a' inc.proto)
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m]))
      (Function.update cs (slotRecordId at_ row)
        (init ++ [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m]))) :
    TcpLayerTopHandshakeSynRecvCrossingArm.SynRecvCrossingLog mem config key l now cs
      (slotRecordId at_ row) init inc x m (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m) := by
  refine ⟨hreads, ?_, ?_⟩
  · intro h0
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto,
      TcpLayerTopDataArriveRfcCore.crossingSyns_snoc_nonProcess _ _ hne, hc] at h0
    cases h0
  · intro hrec
    have ht : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    obtain ⟨hdl, -, -⟩ := TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
      hrel.clock_inv hR hRows ht hrec
    have hmem : inc ∈ cs (slotRecordId at_ row) := by
      rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
    have hfresh := TcpLayerTopDataGeneralGoAckInputs.old_ack_deadlines hrel hR hRows hslot hcl hcs_nm hm hrec
    obtain ⟨h1, h2⟩ := TcpLayerTopDataGeneralGo.ackDeadlines_snoc_rx_at_t
      (es := [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m])
      (hdl _ hm.in_names inc hmem) hfresh hxt
    have hS := take_same x hsame
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    exact ⟨ackDeadlines_same hS h1, fresh_same hS h2⟩

#print axioms crossing_log

/-! ## The SYN-RECEIVED step -/

/-- The host reads `AgreedOk` of the record's `Agreed` at every prefix of its
last log (the log's endpoint trace). -/
theorem agreedOk_prefixes_of_hostReads {rb : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {inc : Inc Msg} {net : Network}
    (hR : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hnm : nm ∈ names (toHostLog l)) (hinc : inc ∈ cs nm) (hnet : network inc.pair = some net) :
    ∀ pe ∈ withPrefix inc.proto,
      AgreedOk net.version (tcpLocalConfigOf rb key).rcvShiftWanted (pe.1 ++ [pe.2]) inc.agreed := by
  obtain ⟨net0, hnet0, -, htr0⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hinc
  rw [hnet] at hnet0
  obtain rfl := Option.some.inj hnet0
  intro pe hpe
  exact (htr0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 pe hpe).1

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

private theorem ite14_val (sh : U8) : (if sh > 14#u8 then 14#u8 else sh).val = min sh.val 14 := by
  split <;> rename_i hc <;> scalar_tac

/-- The crossing SYN,ACK step's reading of the record's log, under
`a' := crossingAgreed inc.agreed c'` (the `Agreed` of the final row): the
marked SYN,ACK is the log's crossing SYN,ACK; `a'` reads the log before it as
the record's `Agreed` does; `AgreedOk` of `a'` holds at every prefix of that
log and after the arrival; and the decision meets `RecvOk` under `a'`. Named
inputs: `AwaitedLog row inc.proto` and that a row without window scaling has
send shift 0. -/
theorem crossing_agreed_parts {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {row c1 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {eff : U64} {rs : ReceiveState} {sg : arrive.Seg} {arv : Arrival} {reply : arrive.Reply}
    {ws : Option U8} {net : Network} {bts : Bytes}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ row) (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hnet : network inc.pair = some net)
    (env : SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hseg : SegRel sg arv.segment)
    (crossing : CrossingTimestampOutcome { row with now := eff } c1 sg arv reply)
    (hfin : arrive.Conn.crossing_syn_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 sg ws = ok c')
    (hws : ws.map (·.val) = arv.segment.wsValues.head?)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (aw : AwaitedLog row inc.proto)
    (hsshift : row.agreed.scaling = .Off → row.agreed.send_shift.val = 0) :
    crossingSynAck inc.proto (crossingDecision { row with now := eff } eff.val bts arv rs.queued) = true ∧
    Same inc.agreed (crossingAgreed inc.agreed c') inc.proto ∧
    (∀ pe ∈ withPrefix inc.proto,
      AgreedOk net.version (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted (pe.1 ++ [pe.2])
        (crossingAgreed inc.agreed c')) ∧
    AgreedOk net.version (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted
      (inc.proto ++ [.received (crossingDecision { row with now := eff } eff.val bts arv rs.queued)])
      (crossingAgreed inc.agreed c') ∧
    RecvOk net (tcpLocalConfigOf config.receive_bytes key) (crossingAgreed inc.agreed c') inc.proto
      (crossingDecision { row with now := eff } eff.val bts arv rs.queued) := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hns : row.state ≠ .SynSent := by rw [hsr]; intro h0; cases h0
  obtain ⟨-, hrcv, hsnd, hts0, -, hest⟩ := hm.agreed_sync hft hns
  have hscal := hm.agreed_scaling_sync hft hns
  have hrshift := hRows.receive_shift_sync at_ row hslot hft
  have hcap := hRows.rx_shift_eq at_ row hslot
  have hunset := unsettled_of_awaited aw
  have hestF : established inc.agreed inc.proto = false := by
    cases he : established inc.agreed inc.proto
    · rfl
    · have := hest he aw.crossed; rw [hunset] at this; cases this
  obtain ⟨hoursWs, hstampsOn⟩ := hm.crossing_offers hft hestF aw.crossed hunset
  have hag0 := agreedOk_prefixes_of_hostReads hR hm.in_names (by rw [hcs_nm]; simp) hnet
  have hne : inc.proto ≠ [] := by
    intro h0
    have hc := aw.crossed
    rw [h0] at hc
    simp [crossingSyns, rxs] at hc
  have hagP := agreedOk_of_prefixes hne hag0
  -- The final row.
  have e1 := crossing.row.eq
  have hArr : c1.incarnation.send_cold.crossing = .Arrived :=
    (congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send_cold.crossing) e1).trans rfl
  have hagr1 : c1.agreed = row.agreed := (congrArg (fun r : conn.Conn Bf Rn => r.agreed) e1).trans rfl
  have hbuf1 : c1.recv_buffer = row.recv_buffer :=
    (congrArg (fun r : conn.Conn Bf Rn => r.recv_buffer) e1).trans rfl
  have hoff1 : TcpLayerUser.connSynTimestampOffer c1 = TcpLayerUser.connSynTimestampOffer row :=
    (congrArg TcpLayerUser.connSynTimestampOffer e1).trans rfl
  obtain ⟨hSt, hKeep, hSet⟩ := crossing_syn_ack_agreed _ _ _ _ (bufLaw laws) c1 c' sg ws hArr hfin
  rw [hagr1, hoff1] at hSt
  rw [hagr1] at hKeep hSet
  rw [hbuf1, hcap] at hSet
  -- The SYN,ACK's options.
  obtain ⟨mSyn, mAck⟩ := synAck_of_mask sg.flags crossing.flags
  have hsa : arv.segment.isSynAck = true := by
    unfold Segment.isSynAck; rw [hseg.flags, mSyn, mAck]; rfl
  have hsyn : arv.segment.header.flags.syn = true := by rw [hseg.flags]; exact mSyn
  have hiso : sg.stamps.isSome = !arv.segment.tsValues.isEmpty := by
    have h := hseg.stamps
    cases hs : sg.stamps with
    | none =>
      rw [hs] at h
      rw [List.head?_eq_none_iff.mp h.symm]
      rfl
    | some pr =>
      rw [hs] at h
      cases ht : arv.segment.tsValues with
      | nil => rw [ht] at h; cases h
      | cons _ _ => rfl
  have hTS : (crossingAgreed inc.agreed c').tsOk = true ↔ (inc.agreed.tsOk = true ∨
      ((ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true ∧
        (!arv.segment.tsValues.isEmpty) = true)) := by
    have e0 : (crossingAgreed inc.agreed c').tsOk =
        (match c'.agreed.stamps with | .On => true | .Off => false) := rfl
    rw [e0, hts0, aw.offer, ← hiso]
    revert hSt
    cases c'.agreed.stamps <;> cases row.agreed.stamps <;> simp
  have hon : inc.agreed.tsOk = true → (peerSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true ∧
      (ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true := by
    rw [hts0]
    cases hr : row.agreed.stamps with
    | Off => intro h0; cases h0
    | On => intro _; exact hstampsOn hr
  have hwsOn : (peerSyns inc.proto).any (fun s => !s.wsValues.isEmpty) = true →
      (crossingAgreed inc.agreed c').rcvShift = inc.agreed.rcvShift ∧
        (crossingAgreed inc.agreed c').sndShift = inc.agreed.sndShift := by
    intro hW
    obtain ⟨e2, e3⟩ := hKeep (Or.inl (hscal.mpr hW))
    exact ⟨(congrArg UScalar.val e3).trans hrcv.symm, (congrArg UScalar.val e2).trans hsnd.symm⟩
  have hoff : (peerSyns inc.proto).any (fun s => !s.wsValues.isEmpty) = false →
      row.agreed.scaling = .Off := by
    intro hW
    cases hsc : row.agreed.scaling with
    | Off => rfl
    | On => rw [hscal.mp hsc] at hW; cases hW
  have hwsSome : (peerSyns inc.proto).any (fun s => !s.wsValues.isEmpty) = false → ∀ sc,
      arv.segment.wsValues.head? = some sc →
      (crossingAgreed inc.agreed c').rcvShift = (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted ∧
        (crossingAgreed inc.agreed c').sndShift = effectiveShift sc := by
    intro hW sc hsc
    rw [← hws] at hsc
    cases hw : ws with
    | none => rw [hw] at hsc; cases hsc
    | some sh =>
      rw [hw] at hsc
      have hshv : sh.val = sc := Option.some.inj hsc
      obtain ⟨e2, e3⟩ := hSet (hoff hW) sh hw
      refine ⟨e3, ?_⟩
      show c'.agreed.send_shift.val = min sc maxShift
      rw [e2, ite14_val, hshv]
      rfl
  have hwsNone : (peerSyns inc.proto).any (fun s => !s.wsValues.isEmpty) = false →
      arv.segment.wsValues = [] →
      (crossingAgreed inc.agreed c').rcvShift = 0 ∧ (crossingAgreed inc.agreed c').sndShift = 0 := by
    intro hW hx
    have hw : ws = none := by
      rw [hx] at hws
      cases hw : ws with
      | none => rfl
      | some _ => rw [hw] at hws; cases hws
    have hOff := hoff hW
    obtain ⟨e2, e3⟩ := hKeep (Or.inr hw)
    refine ⟨?_, ?_⟩
    · show c'.agreed.receive_shift.val = 0
      rw [e3, hrshift, hsr, hOff]
    · show c'.agreed.send_shift.val = 0
      rw [e2]; exact hsshift hOff
  have hsame : Same inc.agreed (crossingAgreed inc.agreed c') inc.proto :=
    same_crossing hagP aw.crossed rfl rfl hTS hwsOn
  -- The marked SYN,ACK is the log's crossing SYN,ACK.
  have hiu := env.send_iss_una
  have hun := env.send_una_nxt
  have hnm := env.send_nxt_max
  have hsp := env.send_span
  have hui := congrArg UScalar.val env.una_iss
  obtain ⟨hfinSeq, hacked⟩ := synReceived_facts env.phase
  have hcsa : crossingSynAck inc.proto
      (crossingDecision { row with now := eff } eff.val bts arv rs.queued) = true :=
    crossingSynAck_of_awaited { row with now := eff } inc.proto sg _ (aw.now eff) hseg hsa crossing.rst
      crossing.peer crossing.covers (by omega) env.send_max_lim (by omega) crossing.checks.1
      crossing.checks.2 rfl hfinSeq hacked
  have hpo : passiveOpen inc.proto = false := by
    have hc := aw.crossed
    unfold crossingSyns at hc
    rw [Bool.and_eq_true] at hc
    unfold passiveOpen
    rw [hc.1]; rfl
  have hans : rxVerd { row with now := eff } arv.segment = .outsideWindow ∨
      rxInWin { row with now := eff } arv.segment = true := by
    rcases crossing.answered with h0 | h0
    · exact Or.inl h0
    · exact Or.inr h0.1
  have hact := actionOk_crossing config.receive_bytes key env eff.val bts arv crossing.rst hsyn hpo
    crossing.checks.1 crossing.checks.2 hans
  have hrecvA := recvOk_crossing net config.receive_bytes key env eff.val bts arv hrecv rfl hdisc
    (isHandshakeSyn_of_crossing hcsa crossing.rst) crossing.rst crossing.checks.2 hact
  refine ⟨hcsa, hsame,
    agreedOk_prefixes_crossing aw.proc_initial aw.ours_first aw.no_synack hsame hag0,
    agreedOk_snoc_crossing hagP hcsa (by show RxAction.replyAck ≠ .process; decide) aw.crossed rfl hoursWs
      hTS hon hwsOn hwsSome hwsNone,
    TcpLayerTopAgreedSameEventTrace.recvOk_agreed_of_noSample net _ inc.agreed _ hsame rfl hrecvA⟩

#print axioms crossing_agreed_parts

/-! ## The record's log after the crossing SYN,ACK -/

/-- The crossing decision is never throttled: its challenge rule is vacuous
(RFC 5961 section 7: the challenge ACK it owes is sent). -/
theorem challengeArrivalOk_crossing {B E Mg : Type} (lcfg : LocalConfig) (ecfg : EndpointConfig)
    (a : Agreed) (tr : List (Entry Mg)) (c : conn.Conn B E) (t : Nat) (bts : Bytes) (arv : Arrival)
    (q : List UInt32) : ChallengeArrivalOk lcfg ecfg a tr (crossingDecision c t bts arv q) := by
  simp [ChallengeArrivalOk, crossingDecision, openRx]

/-- `SynRecvCrossingLog` of the marked arm, from the arm's premises, under
`a' := crossingAgreed inc.agreed c'`, with the marked SYN,ACK the log's
crossing SYN,ACK and `Same inc.agreed a' inc.proto`. Named inputs: the
awaited row's log (`AwaitedLog`), a row without window scaling has send shift
0, an awaited row was not reopened from TIME-WAIT, and the Window Scale option
the native run reads is the segment's first one (`hws`, the decoder's option
reading). -/
theorem crossing_step_log {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c1 c' : conn.Conn Bf Rn}
    (F : TcpLayerTopHandshakeSynRecvFront.SynRecvFront mem laws config key s l now srcA dstA net bytes
      syns ce segIn decoded seg at_ row eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hunicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)))
    (env : SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hseg : SegRel sg seg)
    (crossing : CrossingTimestampOutcome { row with now := eff } c1 sg
      (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival reply)
    (hfin : arrive.Conn.crossing_syn_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 sg decoded.options.window_scale = ok c')
    (hws : decoded.options.window_scale.map (·.val) = seg.wsValues.head?)
    (aw : AwaitedLog row inc.proto)
    (hsshift : row.agreed.scaling = .Off → row.agreed.send_shift.val = 0) :
    crossingSynAck inc.proto
        (crossingDecision { row with now := eff } eff.val segIn.bytes
          (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued) = true ∧
      Same inc.agreed (crossingAgreed inc.agreed c') inc.proto ∧
      TcpLayerTopHandshakeSynRecvCrossingArm.SynRecvCrossingLog mem config key l now cs
        (slotRecordId at_ row) init inc
        (crossingDecision { row with now := eff } eff.val segIn.bytes
          (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued) segIn.ip
        (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc (crossingAgreed inc.agreed c')
          (crossingDecision { row with now := eff } eff.val segIn.bytes
            (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued) segIn.ip) := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hcl : row.state ≠ .Closed := by rw [hsr]; intro h0; cases h0
  have hclk := hRel.clock_inv
  have hnow_le_t : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
    rw [hclk.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  -- The decision's host-side facts.
  obtain ⟨hxt0, -, hfits, hretR, hdisp, hnet⟩ :=
    TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F hR hRows
      hft hm hloc_eq hret hbelow_eq hnet_pair .replyAck false rs.queued none
  have hxt : (crossingDecision { row with now := eff } eff.val segIn.bytes
      (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued).t =
      (tcpHostForm config.receive_bytes key).clock l now := hxt0
  have hfits' : (crossingDecision { row with now := eff } eff.val segIn.bytes
        (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued).seg.header.dstPort =
        inc.pair.localSocket.port ∧
      (crossingDecision { row with now := eff } eff.val segIn.bytes
        (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued).seg.header.srcPort =
        inc.pair.remoteSocket.port ∧
      segIn.ip.localAddress = inc.pair.localSocket.address := hfits
  have hpair : (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).pair = inc.pair :=
    F.pair_eq.trans (hm.pair_eq hft)
  have hrecv : Received (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)) segIn.bytes
      (.accept (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival.segment) := by
    obtain ⟨n, hn, hrc⟩ := F.accepted
    rw [hpair, hnet] at hn
    obtain rfl := Option.some.inj hn
    exact hrc
  have hdisc : (discardsSyn (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival ||
      ((TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival.segment.header.flags.syn &&
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup)) = false := by
    rw [F.disc, Bool.false_or]
    have localUnicast := (Bool.or_eq_false_iff.mp hunicast).2
    rw [localUnicast, Bool.and_false]
  obtain ⟨hcsa, hsame, hag, hagNew, hrecvA⟩ := crossing_agreed_parts hR hRows hslot hsr hcs_nm hm hnet env
    hseg crossing hfin hws hrecv hdisc aw hsshift
  -- The log facts of the row match.
  have hinc_mem : inc ∈ cs (slotRecordId at_ row) := by rw [hcs_nm]; simp
  obtain ⟨net0, hnet0, -, htr0⟩ := (hR.1 _ hm.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  rw [hnet] at hnet0
  obtain rfl := Option.some.inj hnet0
  have hss := hm.state_sync hft
  have htw : timeWait inc.agreed inc.proto = false := by rw [hss.1, hsr]
  have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    rw [hss.2.2.1, hss.2.2.2, hsr]; simp
  have hph : phase inc.agreed inc.proto ≠ .start := by rw [env.phase]; intro h0; cases h0
  have hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro hiss
    have hwf0 := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    have hiss_le : row.send.iss.val ≤ row.send.una.val := hwf0.2.1
    have huna_le : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf0.2.2.1 hwf0.2.2.2.1
    have hmax_le : row.send.max.val - row.send.una.val ≤ 1073741826 := hwf0.2.2.2.2.2.1
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hm.snd_sync hft hlt
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]
      simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
      omega
    · have heq_im : row.send.max.val = row.send.iss.val := by omega
      have hnil := hm.unsent_syn_no_syns hft heq_im
      have hc := aw.crossed
      unfold crossingSyns at hc
      rw [hnil] at hc
      cases hc
  -- Not reopened from TIME-WAIT: our initial SYN is on the crossed log, so it
  -- is no passive open (`SynRecvEnv.passive`).
  have hfromTw : row.reopen.from_tw = false := by
    cases hf : row.reopen.from_tw
    · rfl
    · have hp := env.passive.mpr (Or.inr hf)
      have hc := aw.crossed
      unfold crossingSyns at hc
      unfold passiveOpen at hp
      rw [Bool.and_eq_true] at hc
      rw [hc.1] at hp
      cases hp
  have hreo : inc.start ≠ .reopened := by
    intro h0
    have := hm.syn_recv_reopened hsr h0
    rw [hfromTw] at this; cases this
  -- The times of the log before the arrival.
  have htime_host : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te →
      te ≤ (crossingDecision { row with now := eff } eff.val segIn.bytes
        (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued).t :=
    fun ev0 hev0 te hte => Nat.le_trans (hclk.host_time_le ev0 hev0 te hte) (by rw [hxt]; exact hnow_le_t)
  have htime_tr : ∀ y ∈ entries inc.log, y.time ≤
      (crossingDecision { row with now := eff } eff.val segIn.bytes
        (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued).t := by
    intro y hy
    have h1' := TcpLayerTopDataRelOnTime.inc_entries_time_le_of_host_le hR hclk.host_time_le hm.in_names
      inc hinc_mem y hy
    rw [hxt]; exact Nat.le_trans h1' hnow_le_t
  have htime_p : ∀ last, inc.proto.getLast? = some last → last.time ≤
      (crossingDecision { row with now := eff } eff.val segIn.bytes
        (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued).t := by
    intro last hl
    have h1' := TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hR hclk.host_time_le hm.in_names
      inc hinc_mem last (List.mem_of_getLast? hl)
    rw [hxt]; exact Nat.le_trans h1' hnow_le_t
  -- The ports of the log with the arrival.
  have hports : ConnectionPortsOk (inc.proto ++ [.received (crossingDecision { row with now := eff } eff.val
      segIn.bytes (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued)]) := by
    have hp_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hR hm.in_names inc hinc_mem
    unfold ConnectionPortsOk; dsimp only
    have hall : ∀ q ∈ (inc.proto ++ [Event.received (crossingDecision { row with now := eff } eff.val
        segIn.bytes (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued)]).filterMap
        (fun (e : Event) => match e with
          | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
          | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
          | _ => none), q = (inc.pair.localSocket.port, inc.pair.remoteSocket.port) := by
      intro q hq
      obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
      rcases List.mem_append.mp he with he | he
      · obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
        cases en with
        | sent s n =>
          simp [Entry.event?] at hev; subst hev
          simp only [Option.some.injEq] at hfe
          have h1 := hp_mem.1 s n hen; rw [← hfe, h1.1, h1.2.1]
        | received r m0 =>
          simp [Entry.event?] at hev; subst hev
          simp only [Option.some.injEq] at hfe
          have h1 := hp_mem.2 r m0 hen; rw [← hfe, h1.1, h1.2.1]
        | wire w =>
          simp [Entry.event?] at hev; subst hev
          have hsh := htr0.1 (.wire w) hen
          cases w <;> simp at hsh hfe
        | user _ uc =>
          cases uc <;> simp [Entry.event?] at hev
          subst hev; simp at hfe
        | _ => simp [Entry.event?] at hev
      · simp only [List.mem_singleton] at he; subst he
        simp only [Option.some.injEq] at hfe
        rw [← hfe, hfits'.1, hfits'.2.1]
    intro a ha b hb; rw [hall a ha, hall b hb]
  have hlocal : segIn.ip.localAddress =
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localAddress := by
    rw [hfits.2.2]
    unfold network at hnet
    cases hla0 : inc.pair.localSocket.address <;> cases hra0 : inc.pair.remoteSocket.address <;>
      simp [hla0, hra0] at hnet
    · rw [← hnet]; rfl
    · rw [← hnet]; rfl
  have hreads := TcpLayerTopHandshakeSynRecvCrossingLog.synRecvCrossing_hostReads (m := segIn.ip)
    (crossingAgreed inc.agreed c') hR hm.in_names hcs_nm hnet hreo (hm.syn_recv_not_resumed hsr) hsame hag
    hagNew hm.not_ended hm.not_awaiting_rst hm.not_pending_abort hla htw hph hm.no_abort_call
    hm.no_pending_obl hflt hrecvA (challengeArrivalOk_crossing _ _ _ _ _ _ _ _ _) htime_host htime_tr
    htime_p hports hlocal hretR (by show RxAction.replyAck ≠ .process; decide)
    ⟨by show RxAction.replyAck ≠ .toListen; decide, by show RxAction.replyAck ≠ .reopen; decide⟩ hfits' hdisp
  have hc := aw.crossed
  exact ⟨hcsa, hsame, crossing_log hRel hR hRows hslot hcl hcs_nm hm hxt
    (by show RxAction.replyAck ≠ .process; decide) hc hsame hreads⟩

#print axioms crossing_step_log

end TcpLayerTopHandshakeSynRecvCrossingAgreed
