import TcpLayer.Lemmas.Data.EcnRefused
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Cong.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Ok
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Timers
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.ArmIdleResult
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc)
open TcpLayerTopHandshakeSynSentEstFacts (SynAckRowFacts stampedBy)
open TcpLayerTopHandshakeSynSentEstFields (SynSentSnd)
open TcpLayerTopRowRecovery (Quiet)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstRecords

/-! # SYN-SENT `<SYN,ACK>` to ESTABLISHED: the new row's records

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a bare `<SYN,ACK>` that
acknowledges our SYN moves the row to ESTABLISHED with SND.UNA = SND.MAX =
ISS + 1. `rowRecords_synAck` gives the row records
(`TcpLayerTopRowsInvPlus.RowRecords`) of the ESTABLISHED row the native run
leaves (`SynAckRowFacts`) against the record's new last log
(`synAckInc inc a' x m rtt cg none`: the old log, the processed `<SYN,ACK>`
and its reactions, read under the `Agreed` it fixes), from the SYN-SENT row's
records against the old log.

The SYN-SENT log has no processed arrival (`NoProc`), so the loss-recovery
functions read it the same under any `Agreed` (`newRenoRecoveryEnd_eqA` and
the `TcpLayerTopHandshakeSynSentAgreedCongFns` lemmas). With nothing
outstanding after the ACK, the retransmission origin, Karn's marker range and
the post-RTO RecoveryPoint (cleared by the ACK, RFC 6675 section 5.1) are
empty. NewReno's recovery end (RFC 6582 section 3.2) is ISS + 1 before and
after the ACK, and the native `recover` is ISS before (`SynSentFresh.recover_iss`)
and after (`congestion.opened`). The deferred first-segment origin is cleared by
the ACK, and the native hand-off marker is off (`SynSentFresh.handoff_sent`). The ACK
resets the Limited Transmit count (RFC 5681 section 3.2). The RTT estimator
contains the spec's estimate after the arrival (`rtoEst`, from
`TcpLayerTopHandshakeSynSentEstFields.synAck_rto_sync`).

The row reads: keep-alive probes, ECE, the challenge window (no challenge ACK
before the handshake, RFC 5961 section 7), the probe marks (no effective
probe before the peer's window is known) and the delayed ACK carry over; ECN
agreed on the `<SYN,ACK>` means both ECN-setup SYNs are in the log and none
that is not (RFC 3168 section 6.1.1). The path facts carry over, with the new
SMSS the effective send MSS (RFC 9293 section 3.7.1) plus the Timestamps
option within the path MSS. The SACK scoreboard is the old one.
-/

/-! ## The SYN-SENT log under another `Agreed` -/

/-- NewReno's recovery end of a log with no processed arrival does not read the
agreed values. -/
theorem newRenoRecoveryEnd_eqA (a a' : Agreed) {tr : List (Entry Msg)} (h : NoProc (proj tr)) :
    newRenoRecoveryEnd a tr = newRenoRecoveryEnd a' tr := by
  unfold newRenoRecoveryEnd
  apply TcpLayerTopHandshakeSynSentAgreedEventCommon.foldl_congr_mem
  intro acc pe hpe
  have hq := TcpLayerTopHandshakeSynSentAgreedCongFns.np_prefixes h hpe
  simp only [TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc a a' _ hq,
    TcpLayerTopHandshakeSynSentAgreedCongFns.earliestOutstanding_eqA a a' hq,
    TcpLayerTopHandshakeSynSentAgreedCongFns.acksNew_eqA a a' hq,
    TcpLayerTopHandshakeSynSentAgreedCongFns.isDuplicateAck_eqA a a' hq,
    TcpLayerTopHandshakeSynSentAgreedCongFns.lossEpisode_eqA a a' hq,
    TcpLayerTopHandshakeSynSentAgreedCongFns.dupAcks_eqA a a' hq,
    TcpLayerTopHandshakeSynSentAgreedCongFns.sndState_snoc_eqA a a' hq,
    TcpLayerTopHandshakeSynSentAgreedUserTimers.deferredRtoOrigin_noProc a a' hq]

/-- No challenge ACK is answered before the handshake (RFC 5961 section 7: the
challenge ACK is sent in SYN-RECEIVED and the synchronized states). -/
theorem challengeAnswered_noProc (lcfg : LocalConfig) (a : Agreed) {p : List Event}
    (h : NoProc p) : ∀ y, challengeAnswered lcfg a p y = false := by
  intro y
  unfold challengeAnswered
  rw [TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_noProc a h]
  split <;> simp

theorem challengeCountSince_noProc (lcfg : LocalConfig) (a : Agreed) {tr : List (Entry Msg)}
    (h : NoProc (proj tr)) (start : Nat) :
    TcpLayerTopDataRfcRx.challengeCountSince lcfg a tr start = 0 := by
  unfold TcpLayerTopDataRfcRx.challengeCountSince
  rw [List.filter_eq_nil_iff.mpr ?none]
  · rfl
  case none =>
    intro j _
    have hq := TcpLayerTopHandshakeSynSentAgreedCongFns.np_take h j
    cases hj : tr[j]? with
    | none => simp
    | some e =>
      cases e <;> simp [challengeAnswered_noProc lcfg a hq]

/-- No effective zero-window probe is sent before the peer's window is known. -/
theorem effProbeAny_noProc (a : Agreed) {p : List Event} (h : NoProc p) :
    TcpLayerTopRowReads.effProbeAny a p = false := by
  unfold TcpLayerTopRowReads.effProbeAny
  apply Bool.eq_false_iff.mpr
  intro hb
  obtain ⟨⟨q, e⟩, hpe, hx⟩ := List.any_eq_true.mp hb
  have hq : NoProc q :=
    TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_fst_of_mem_withPrefix h hpe
  cases e with
  | sent s =>
    simp [isEffProbe, adoptedZero, effectiveWindow,
      (TcpLayerTopHandshakeSynSentEstFields.wnd_synAcked_noProc a q hq).1] at hx
  | _ => simp at hx

theorem effProbeAny_snoc_rx (a : Agreed) {p : List Event} (h : NoProc p) (x : Rx) :
    TcpLayerTopRowReads.effProbeAny a (p ++ [.received x]) = false := by
  have h0 := effProbeAny_noProc a h
  unfold TcpLayerTopRowReads.effProbeAny at h0 ⊢
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.any_append, h0]
  simp

/-! ## The new log -/

theorem estTail_quiet (t : Nat) (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    ∀ e ∈ TcpLayerTopHandshakeEstRxTrace.estTail Msg t rtt cg urg, Quiet e := by
  intro e he
  have hq : ∀ e' : Entry Msg, (e' = Entry.congestion t cg ∨ (∃ r, e' = Entry.rtt t r) ∨
      ∃ n, e' = Entry.report t (.urgent n)) → Quiet e' := by
    rintro e' (rfl | ⟨r, rfl⟩ | ⟨n, rfl⟩) <;>
      exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  apply hq
  cases rtt <;> cases urg <;>
    simp only [TcpLayerTopHandshakeEstRxTrace.estTail, List.nil_append, List.cons_append,
      List.append_nil, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
  · exact Or.inl he
  · rcases he with he | he
    · exact Or.inl he
    · exact Or.inr (Or.inr ⟨_, he⟩)
  · rcases he with he | he
    · exact Or.inr (Or.inl ⟨_, he⟩)
    · exact Or.inl he
  · rcases he with he | he | he
    · exact Or.inr (Or.inl ⟨_, he⟩)
    · exact Or.inl he
    · exact Or.inr (Or.inr ⟨_, he⟩)

theorem synAck_entries (inc : Inc Msg) (a' : Agreed) (x : Rx) (m : RecvMore) (rtt : Option Nat)
    (cg : CongestionVars) (urg : Option Nat) :
    entries (synAckInc inc a' x m rtt cg urg).log =
      (entries inc.log ++ [.received x m]) ++
        TcpLayerTopHandshakeEstRxTrace.estTail Msg x.t rtt cg urg := by
  rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries,
    TcpLayerTopHandshakeEstRxTrace.estBurst_eq_cons]
  simp

theorem ne_succ (n : Nat) : UInt32.ofNat n ≠ UInt32.ofNat n + 1 := by
  intro heq
  have h0 := congrArg UInt32.toNat heq
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_one] at h0
  omega

/-! ## The initial window's count at the `<SYN,ACK>` -/

/-- No send of new text is counted on a log with no processed arrival: no prefix of it is
established. -/
theorem iwSends_noProc (a : Agreed) {tr : List (Entry Msg)} (h : NoProc (proj tr)) :
    TcpLayerTopRowIwCount.iwSends a tr = 0 := by
  unfold TcpLayerTopRowIwCount.iwSends
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro pe hpe
  have hnp := TcpLayerTopHandshakeSynSentAgreedCongFns.np_prefixes h hpe
  rcases pe with ⟨q, e⟩
  cases e <;> simp [TcpLayerTopHandshakeSynSentAgreedEventCommon.established_false a hnp]

/-- After a processed `<SYN,ACK>` on a log with no processed arrival and no `<SYN,ACK>` of
ours, a lost SYN (`synLost`, RFC 5681 section 3.1) means our initial SYN was sent more than
once. -/
theorem synLost_synAck_noSynAck {p : List Event} {x : Rx} (hnp : NoProc p)
    (hsa : (ourSyns p).filter (·.isSynAck) = [])
    (hl : synLost (p ++ [.received x]) = true) :
    1 < ((ourSyns p).filter (·.isInitialSyn)).length := by
  have hn1 : (rxs p).filter (fun r => r.d.action == .process && r.seg.isInitialSyn) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hnp r hr h.1
  have hn2 : (rxs p).filter (fun r => r.d.action == .process && r.seg.isSynAck) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hnp r hr h.1
  have hone : ∀ f : Rx → Bool, ([x].filter f).length ≤ 1 := by
    intro f
    simp only [List.filter_cons, List.filter_nil]
    split <;> simp
  unfold synLost at hl
  rw [TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx, TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx,
    List.filter_append, List.filter_append, hsa, hn1, hn2] at hl
  simp only [List.nil_append, List.length_nil, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl with ((h | h) | h) | h
  · exact h
  · omega
  · have := hone (fun r => r.d.action == .process && r.seg.isInitialSyn); omega
  · have := hone (fun r => r.d.action == .process && r.seg.isSynAck); omega

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-! ## The ECN agreement -/

/-- ECN agreed on the `<SYN,ACK>` (RFC 3168 section 6.1.1): every SYN of ours
was an ECN-setup SYN (`syn_sent_syns`, the native ECN offer on), and the
`<SYN,ACK>` is an ECN-setup SYN-ACK, so the log allows ECT marking. -/
theorem synAck_ecnMayMark {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {x : Rx}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hecnOff : c.agreed.ecn = .Off)
    (h : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cg' rtt' kact row)
    (hon : row.agreed.ecn = .On) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true)
    (hflags : x.seg.isEcnSetupSynAck =
      (((seg.flags &&& arrive.ECE) != 0#u8) && !((seg.flags &&& arrive.CWR) != 0#u8)))
    (oursNe : ourSyns inc.proto ≠ []) :
    ecnMayMark (inc.proto ++ [.received x]) = true := by
  have hsyns := rowMatchesInc_field hm .syn_sent_syns
  simp only [Fld.holds] at hsyns
  have hcond : c.ecn.enabled = .On ∧
      (((seg.flags &&& arrive.ECE) != 0#u8) && !((seg.flags &&& arrive.CWR) != 0#u8)) = true := by
    have h1 : row.incarnation.agreed.ecn = .On := hon
    have h0 : c.incarnation.agreed.ecn = .Off := hecnOff
    rw [h.agreed] at h1
    unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed at h1
    cases he : c.incarnation.ecn.enabled <;>
      cases hf : (((seg.flags &&& arrive.ECE) != 0#u8) && !((seg.flags &&& arrive.CWR) != 0#u8)) <;>
      simp [he, hf, h0] at h1 ⊢
  have hxa : x.seg.isEcnSetupSynAck = true := by rw [hflags]; exact hcond.2
  have hxe : x.seg.isEcnSetup = true := by simp [Segment.isEcnSetup, hxa]
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ oursNe
  have hs' := hs
  unfold ourSyns at hs'
  obtain ⟨hsm, -⟩ := List.mem_filter.mp hs'
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hsm
  have h1 : (txs inc.proto).any (·.seg.isEcnSetup) = true := by
    apply List.any_eq_true.mpr
    refine ⟨t, ht, ?_⟩
    have he := (hsyns hst t.seg hs).2.2.1
    rw [hcond.1] at he
    exact he
  have h2 : ∀ tx ∈ txs inc.proto, tx.seg.isSyn = true → tx.seg.isEcnSetup = true := by
    intro tx member syn
    have inSyns : tx.seg ∈ ourSyns inc.proto := by
      unfold ourSyns
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨tx, member, rfl⟩, syn⟩
    have offered := (hsyns hst tx.seg inSyns).2.2.1
    rw [hcond.1] at offered
    exact offered
  unfold ecnMayMark
  rw [TcpLayerEcnRefused.ecnRefused_snoc_first
      (TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp),
    TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx,
    TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn]
  simpa [h1, hxe, Segment.isNonEcnSetup] using h2

/-- Karn's clause does not read the agreement before any processed arrival (`NoProc`):
the SYN-SENT log's once-sent stream sends and settling entries are the same under the
agreement the `<SYN,ACK>` brings. -/
theorem karnUnsampled_agreed_noProc {B E : Type} {row : conn.Conn B E} {inc : Inc Msg}
    (a : Agreed) (old : TcpLayerTopRowRecovery.KarnUnsampled row inc) (noProc : NoProc inc.proto) :
    TcpLayerTopRowRecovery.KarnUnsampled row { inc with agreed := a } := by
  intro four off i s n hi hck stream onceI len unsettled
  change sentOnce a (entries inc.log) i s at onceI
  change streamSend a (proj ((entries inc.log).take i)) s.seg = true at stream
  change ¬ TcpLayerTopRowRecovery.KarnEv a (entries inc.log) i at unsettled
  rw [← TcpLayerTopHandshakeSynSentAgreedUserTimers.sentOnce_noProc inc.agreed a noProc] at onceI
  rw [← TcpLayerTopHandshakeSynSentAgreedUserCommon.streamSend_noProc inc.agreed a
    (TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take noProc i)] at stream
  refine old four off i s n hi hck stream onceI len fun settled => unsettled ?_
  rcases settled with sampled | ⟨k, e, later, length, entry, reason⟩
  · exact Or.inl sampled
  · refine Or.inr ⟨k, e, later, length, entry, ?_⟩
    cases e with
    | sent z more' =>
      obtain ⟨y', retransmitsAt⟩ := reason
      refine ⟨y', ?_⟩
      rw [TcpLayerTopHandshakeSynSentAgreedUserCommon.retransmits_noProc inc.agreed a
        (TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take noProc k)] at retransmitsAt
      exact retransmitsAt
    | _ => exact reason

/-! ## The row records -/

/-- The row after a SYN,ACK leaves no loss recovery (`congestion_opened`). -/
theorem synAck_recovery_none
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {after : conn.Conn Bf Rn}
    (h : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cg' rtt' kact after)
    (hsmss : smss.val ≤ 65535) : after.congestion.recovery = .None := by
  obtain ⟨c0, hc0, -, -, -, -, hc0rec, -, -, -⟩ :=
    TcpLayerTopHandshakeConnOps.congestion_opened_spec smss
      c.incarnation.send.iss (TcpLayerTopHandshakeSynSentEstFacts.repairOf sack) hsmss
  obtain rfl := TcpLayerArrive.ok_inj (h.opened.symm.trans hc0)
  show after.incarnation.congestion.recovery = .None
  rw [h.congestion]
  split <;> exact hc0rec

end

end TcpLayerTopHandshakeSynSentEstRecords

#print axioms TcpLayerTopHandshakeSynSentEstRecords.newRenoRecoveryEnd_eqA
#print axioms TcpLayerTopHandshakeSynSentEstRecords.challengeCountSince_noProc
#print axioms TcpLayerTopHandshakeSynSentEstRecords.effProbeAny_noProc
#print axioms TcpLayerTopHandshakeSynSentEstRecords.synAck_ecnMayMark
