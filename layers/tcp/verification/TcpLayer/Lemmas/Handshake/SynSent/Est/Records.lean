import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Cong.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Timers
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx
import TcpLayer.Lemmas.Row.Reads.Frame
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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc)
open TcpLayerTopHandshakeSynSentEstFacts (SynAckRowFacts stampedBy)
open TcpLayerTopHandshakeSynSentEstFields (SynSentSnd)
open TcpLayerTopRowRecovery (RowRecovery Quiet)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstRecords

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

/-! ## The ECN agreement -/

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- ECN agreed on the `<SYN,ACK>` (RFC 3168 section 6.1.1): every SYN of ours
was an ECN-setup SYN (`syn_sent_syns`, the native ECN offer on), and the
`<SYN,ACK>` is an ECN-setup SYN-ACK, so the log allows ECT marking. -/
theorem synAck_ecnMayMark {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {x : Rx}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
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
  rw [TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx,
    TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn]
  simpa [h1, hxe, Segment.isNonEcnSetup] using h2

/-- Karn's clause does not read the agreement before any processed arrival (`NoProc`):
the SYN-SENT log's once-sent stream sends and settling entries are the same under the
agreement the `<SYN,ACK>` brings. -/
theorem karnUnsampled_agreed_noProc {B E : Type} {row : conn.Conn B E} {inc : Inc Msg}
    (a : Agreed) (old : TcpLayerTopRowRecovery.KarnUnsampled row inc) (noProc : NoProc inc.proto) :
    TcpLayerTopRowRecovery.KarnUnsampled row { inc with agreed := a } := by
  intro four off i s n hi stream onceI len unsettled
  change sentOnce a (entries inc.log) i s at onceI
  change streamSend a (proj ((entries inc.log).take i)) s.seg = true at stream
  change ¬ TcpLayerTopRowRecovery.KarnEv a (entries inc.log) i at unsettled
  rw [← TcpLayerTopHandshakeSynSentAgreedUserTimers.sentOnce_noProc inc.agreed a noProc] at onceI
  rw [← TcpLayerTopHandshakeSynSentAgreedUserCommon.streamSend_noProc inc.agreed a
    (TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take noProc i)] at stream
  refine old four off i s n hi stream onceI len fun settled => unsettled ?_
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
    (hsmss : smss.val ≤ 1460) : after.congestion.recovery = .None := by
  have hsm : smss.val ≤ 65535 := by omega
  obtain ⟨c0, hc0, -, -, -, -, hc0rec, -, -, -⟩ :=
    TcpLayerTopHandshakeConnOps.congestion_opened_spec smss
      c.incarnation.send.iss (TcpLayerTopHandshakeSynSentEstFacts.repairOf sack) hsm
  obtain rfl := TcpLayerArrive.ok_inj (h.opened.symm.trans hc0)
  show after.incarnation.congestion.recovery = .None
  rw [h.congestion]
  split <;> exact hc0rec

/-- **The records of the ESTABLISHED row a bare `<SYN,ACK>` leaves.** From the
SYN-SENT row's records against the old log (`old`), its match, the native run
(`SynAckRowFacts`), the decision (a processed SYN with an acceptable ACK,
`acksNew`) and the RTT estimator's containment after the arrival (`rtoEst`).
The SYN-SENT row's `SynSentFresh` gives the native `recover` at the ISS
(`recover_iss`, RFC 6582 section 3.2) and no first segment held below once our
SYN is out (`handoff_sent`). -/
theorem rowRecords_synAck {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {after : conn.Conn Bf Rn}
    (old : TcpLayerTopRowsInvPlus.RowRecords lwE c inc)
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hs : SynSentSnd c inc) (hmax : c.send.max.val = c.send.iss.val + 1)
    (huna : c.send.una = c.send.iss) (hnp : NoProc inc.proto)
    (h : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cg' rtt' kact after)
    (hack : ack.val = c.send.iss.val + 1) (hsmss : smss.val ≤ 1460) (hroomS : smss ≠ 0#u64)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hsyn : x.seg.isSyn = true) (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hacks : acksNew a' inc.proto x = true)
    (hflags : x.seg.isEcnSetupSynAck =
      (((seg.flags &&& arrive.ECE) != 0#u8) && !((seg.flags &&& arrive.CWR) != 0#u8)))
    (oursNe : ourSyns inc.proto ≠ [])
    (karnIdle : rtt = none → stampedBy c seg = false → c.incarnation.karn.active = false)
    (hfinR : after.recv.fin = false)
    (rtoEst : RttSpec.Precision.ContainsEstimate (RttProofs.tcp after.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto a' (entries (synAckInc inc a' x m rtt cg urg).log)).estimate) :
    TcpLayerTopRowsInvPlus.RowRecords lwE after (synAckInc inc a' x m rtt cg urg) := by
  obtain ⟨oldRec, oldReads, oldPath, oldSack⟩ := old
  have fourC : HasFourTuple c.state := by rw [hst]; trivial
  have ntwC : c.state ≠ .TimeWait := by rw [hst]; intro e; cases e
  have sentC : c.send.iss.val < c.send.max.val := by omega
  have fresh := oldReads.syn_sent hst
  have recoverIss : c.congestion.recover = c.send.iss := fresh.recover_iss
  have handoffNone : c.retrans.first_handoff = .None := fresh.handoff_sent sentC
  have hstA : after.state = .Established := h.state
  have hnpE : NoProc (proj (entries inc.log)) := hnp
  -- the send variables of the new row
  have hsendA : after.send = { c.send with
      una := ack,
      next := (if c.send.next < ack then ack else c.send.next),
      window := core.convert.num.FromU64U16.from seg.window,
      wl1 := irs, wl2 := ack,
      max_window := core.convert.num.FromU64U16.from seg.window } := h.send
  have hunaA : after.send.una = ack := by rw [hsendA]
  have hmaxA : after.send.max = c.send.max := by rw [hsendA]
  have hissA : after.send.iss = c.send.iss := by rw [hsendA]
  have heqA : after.send.una.val = after.send.max.val := by rw [hunaA, hmaxA]; omega
  have hfullA : after.send.max.val ≤ after.send.next.val := by
    have h1 := heqA
    rw [hunaA, hmaxA] at h1
    rw [hsendA]
    dsimp only
    split_ifs with hlt
    · omega
    · rw [UScalar.lt_equiv] at hlt; omega
  -- the congestion state `opened` gives (RFC 5681 section 3.1, RFC 6582 section 3.2)
  have hsm : smss.val ≤ 65535 := by omega
  obtain ⟨c0, hc0, hc0m, -, hc0s, hc0r, hc0rec, hc0rep, -, hc0cw⟩ :=
    TcpLayerTopHandshakeConnOps.congestion_opened_spec smss
      c.incarnation.send.iss (TcpLayerTopHandshakeSynSentEstFacts.repairOf sack) hsm
  obtain rfl := TcpLayerArrive.ok_inj (h.opened.symm.trans hc0)
  have hcgA : after.congestion.mss = smss ∧ after.congestion.recover = c.send.iss := by
    show after.incarnation.congestion.mss = smss ∧
      after.incarnation.congestion.recover = c.incarnation.send.iss
    rw [h.congestion]
    split <;> exact ⟨hc0m, hc0r⟩
  have hrecA : after.congestion.recovery = .None := by
    show after.incarnation.congestion.recovery = .None
    rw [h.congestion]
    split <;> exact hc0rec
  -- the log after the arrival
  have hE' := synAck_entries inc a' x m rtt cg urg
  have tailQ := estTail_quiet x.t rtt cg urg
  have hsnd := TcpLayerTopHandshakeSynSentEstFields.sndState_synAckInc (a' := a') (m := m)
    (rtt := rtt) (cg := cg) (urg := urg) hs hnp hact hackf hack hackw
  rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_proto] at hsnd
  have hunaS : (sndState a' (proj (entries inc.log) ++ [.received x])).una =
      UInt32.ofNat (c.send.iss.val + 1) := by
    show (sndState a' (inc.proto ++ [.received x])).una = _
    rw [hsnd, hack]
  have hnxtS : (sndState a' (proj (entries inc.log) ++ [.received x])).nxt =
      UInt32.ofNat (c.send.iss.val + 1) := by
    show (sndState a' (inc.proto ++ [.received x])).nxt = _
    rw [hsnd]
    show (sndState inc.agreed inc.proto).nxt = _
    rw [hs.nxt, TcpLayerTopHandshakeSynSentEstFields.ofNat_succ]
  have hacksE : acksNew a' (proj (entries inc.log)) x = true := hacks
  -- RowRecovery
  have recovery : RowRecovery after (synAckInc inc a' x m rtt cg urg) := by
    -- NewReno's recovery end is ISS + 1 before and after the ACK
    have hendOld : newRenoRecoveryEnd inc.agreed (entries inc.log) =
        some (UInt32.ofNat (c.send.iss.val + 1)) := by
      obtain ⟨hsome, hnone⟩ := oldRec.newreno_sync fourC sentC
      have hrv : c.congestion.recover.val = c.send.iss.val := by rw [recoverIss]
      cases he : newRenoRecoveryEnd inc.agreed (entries inc.log) with
      | none =>
        have := hnone he
        rw [huna] at this
        omega
      | some e =>
        obtain ⟨he', -, -⟩ := hsome e he
        rw [he', hrv]
    have hendA : newRenoRecoveryEnd a' (entries inc.log) =
        some (UInt32.ofNat (c.send.iss.val + 1)) := by
      rw [← newRenoRecoveryEnd_eqA inc.agreed a' hnpE]
      exact hendOld
    have hendNew : newRenoRecoveryEnd a' (entries (synAckInc inc a' x m rtt cg urg).log) =
        some (UInt32.ofNat (c.send.iss.val + 1)) := by
      rw [hE', TcpLayerTopRowRecovery.append_quiet_of_snoc _
          (TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_quiet a') _ _ tailQ,
        TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_received,
        ite_eq_left_of_eq_true _ _ (eq_true hacksE), hendA]
      dsimp only
      rw [hunaS, TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
      simp
    have origin : TcpLayerTopRowRecovery.DeferredOriginRowInv after
        (synAckInc inc a' x m rtt cg urg) := by
      have hfh : after.retrans.first_handoff = .None := by
        show after.incarnation.retrans.first_handoff = _
        rw [h.retrans]
        exact handoffNone
      refine
        { unheld_deferred := fun _ _ _ _ hr _ => absurd h.retransmit hr
          flight_no_handoff := fun _ => hfh
          non_live_no_handoff := fun _ => hfh
          fin_acked_no_handoff := fun _ => hfh
          syn_prefix_sync := ?_
          idle_probe_sync := fun _ _ hd => by rw [hfh] at hd; cases hd
          idle_probe_far := TcpLayerTopRowRecovery.IdleProbeFar.of_far (by
            show after.incarnation.retrans.probe_since = _
            rw [h.retrans]) }
      rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed, hE']
      refine TcpLayerTopRowRecovery.syn_prefix_sync_append_quiet a' _ _ tailQ ?_
      refine TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_received a' _ x m ?_
      intro pre hpre o ho
      have hnp' : NoProc (proj pre) :=
        TcpLayerTopHandshakeSynSentAgreedCongFns.np_prefix hnpE
          (by obtain ⟨r, hr⟩ := hpre; exact ⟨r, hr⟩)
      rw [← TcpLayerTopHandshakeSynSentAgreedUserTimers.deferredRtoOrigin_noProc inc.agreed a' hnp']
        at ho
      rw [← TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc inc.agreed a' _ hnp']
      exact (oldRec.deferred_origin fourC).syn_prefix_sync pre hpre o ho
    have resent : TcpLayerTopRowRecovery.ResentSync after (synAckInc inc a' x m rtt cg urg) :=
      TcpLayerTopRowRecovery.ResentSync.of_idle (Nat.le_of_eq heqA.symm)
        (by
          show after.incarnation.send_cold.timer_resent_end.val ≤ after.incarnation.send.max.val
          rw [h.send_cold, h.send]
          exact (oldRec.resent_sync fourC).2.1)
        (fun hm => absurd (congrArg UScalar.val hm) (by rw [hmaxA, hissA]; omega))
        (by
          rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed, hE',
            TcpLayerTopRowRecovery.timerResentPosition_append_quiet _ _ _ tailQ,
            TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_received]
          simp [hacksE])
        (by rw [hrecA]; exact fun h0 => nomatch h0)
    -- the initial window's count (RFC 5681 section 3.1): COLD_IW set, SND.UNA = ISS + 1,
    -- no new text sent before ESTABLISHED, and a lost SYN only after a SYN-SENT timeout
    have iwC : TcpLayerTopRowIwCount.IwCount after (synAckInc inc a' x m rtt cg urg) := by
      intro _ _ _ _ _ _
      refine ⟨?_, ?_, ?_, fun hl => ?_⟩
      · show (after.incarnation.cold_mask.val &&& conn.COLD_IW.val) ≠ 0
        rw [h.cold_iw]; unfold conn.COLD_IW; decide
      · rw [hunaA, hissA]; exact hack
      · rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed, hE',
          TcpLayerTopRowIwCount.iwSends_append_not_sent _ _ _
            (fun e he => (tailQ e he).silent.not_sent),
          TcpLayerTopRowIwCount.iwSends_snoc_not_sent _ _ _ (fun _ _ h => by cases h),
          iwSends_noProc a' hnpE]
        exact Nat.zero_le _
      · rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_proto] at hl
        have hsa : (ourSyns inc.proto).filter (·.isSynAck) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro s hs hsa
          cases hf : (ourSyns inc.proto).find? (·.isSynAck) with
          | none => exact absurd hsa (by simpa using List.find?_eq_none.mp hf s hs)
          | some s0 => exact (hm.syn_ack_ts_stamps fourC s0 hf).1 hst
        have hto := oldRec.syn_resent_timeout hst (synLost_synAck_noSynAck hnp hsa hl)
        show after.incarnation.congestion.cwnd.val ≤ after.incarnation.congestion.mss.val ∧
          after.incarnation.congestion.recovery ≠ .Timeout
        rw [h.congestion]
        change c.incarnation.congestion.recovery = .Timeout at hto
        rw [hto]
        exact ⟨by dsimp only; rw [hc0m], by dsimp only; rw [hc0rec]; exact fun h0 => nomatch h0⟩
    have hafter : earliestOutstanding a' (proj (entries inc.log) ++ [.received x]) = none := by
      unfold earliestOutstanding
      dsimp only
      rw [hunaS, hnxtS]
      simp
    have originNew : deferredRtoOrigin (synAckInc inc a' x m rtt cg urg).agreed
        (entries (synAckInc inc a' x m rtt cg urg).log) = none := by
      rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed, hE',
        TcpLayerTopRowRecovery.append_quiet_of_snoc _
          (TcpLayerTopRowRecovery.deferredRtoOrigin_snoc_quiet a') _ _ tailQ]
      have hbefore : earliestOutstanding a' (proj (entries inc.log)) =
          some (UInt32.ofNat c.send.iss.val) := by
        have hsI : (sndState inc.agreed (proj (entries inc.log))).iss =
            some (UInt32.ofNat c.send.iss.val) := hs.iss
        have hsU : (sndState inc.agreed (proj (entries inc.log))).una =
            UInt32.ofNat c.send.iss.val := hs.una
        have hsN : (sndState inc.agreed (proj (entries inc.log))).nxt =
            UInt32.ofNat c.send.iss.val + 1 := hs.nxt
        unfold earliestOutstanding
        dsimp only
        rw [← TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc inc.agreed a' _ hnpE,
          hsI, hsU, hsN]
        simp [ne_succ]
      unfold deferredRtoOrigin
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [TcpLayerTopRowRecovery.proj_snoc_received, hbefore, hafter]
      simp
    have flightNew : earliestOutstanding (synAckInc inc a' x m rtt cg urg).agreed
        (proj (entries (synAckInc inc a' x m rtt cg urg).log)) = none := by
      rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed, hE',
        TcpLayerTopRowRecovery.append_quiet_of_snoc (fun tr => earliestOutstanding a' (proj tr))
          (TcpLayerTopRowRecovery.earliestOutstanding_snoc_quiet a') _ _ tailQ,
        TcpLayerTopRowRecovery.proj_snoc_received]
      exact hafter
    refine TcpLayerTopRowRecovery.RowRecovery.of_idle (Nat.le_of_eq heqA.symm)
      { r1 := fun _ => TcpLayerTopRowRecovery.R1Row.of_idle (Nat.le_of_eq heqA.symm)
          (by show after.incarnation.retrans.first_handoff = _; rw [h.retrans]; exact handoffNone)
          flightNew originNew
        iw_count := iwC, lt_credit := TcpLayerTopRowIwCount.LtCredit.of_zero
          ((congrArg conn.SendCold.limited_credit h.send_cold).trans
            fresh.limited_credit_zero),
        newreno_sync := ?_, limited_sync := ?_, rto_sync := ?_,
        handoff_sync := ?_, syn_resent_timeout := ?_, karn_unsampled := ?_, rto_est_sync := ?_,
        last_send_sync := ?_, deferred_origin := fun _ => origin,
        una_since_far := TcpLayerTopRowRecovery.UnaSinceFar.of_disarmed h.retransmit,
        fast_gate := TcpLayerTopRowRecovery.FastGate.of_not_fast
          (fun _ _ => by rw [hcgA.2, hmaxA]; omega)
          (fun _ _ ho => by
            have hsk : after.agreed.sack = TcpLayerTopHandshakeSynSentEstFacts.sackOf sack := by
              show after.incarnation.agreed.sack = _
              rw [h.agreed]
              unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
              split_ifs <;> rfl
            have hrp : after.congestion.repair = TcpLayerTopHandshakeSynSentEstFacts.repairOf sack := by
              show after.incarnation.congestion.repair = _
              rw [h.congestion]
              split <;> exact hc0rep
            rw [hrp]
            rw [hsk] at ho
            cases sack <;> simp_all [TcpLayerTopHandshakeSynSentEstFacts.sackOf,
              TcpLayerTopHandshakeSynSentEstFacts.repairOf])
          (fun _ => (oldRec.fast_gate.limitedOk fourC).of_bit
            (congrArg conn.SendCold.limited_credit h.send_cold) h.cold_limited)
          (by rw [hrecA]; exact fun h0 => nomatch h0),
        spec_round := (by
          intro _ _ _ fast
          rw [hrecA] at fast
          cases fast),
        dup_idle := TcpLayerTopRowRecovery.dupIdle_of_zero (by
          rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed, hE',
            TcpLayerTopRowRecovery.append_quiet_of_snoc _ (TcpLayerTopRowRecovery.dupAcks_snoc_quiet a')
              _ _ tailQ, TcpProtoSpec.dupAcks_snoc_received]
          simp [hacksE]), resent_sync := resent }
    · intro _ _
      refine ⟨fun e he => ?_, fun he => ?_⟩
      · rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed, hendNew] at he
        cases he
        rw [hcgA.2, hunaA, hmaxA]
        exact ⟨rfl, by omega, by omega⟩
      · rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed, hendNew] at he
        cases he
    · intro _ _ _ _
      show limitedSent a' (entries (synAckInc inc a' x m rtt cg urg).log) ≤ _
      rw [hE', TcpLayerTopRowRecovery.append_quiet_of_snoc _
          (TcpLayerTopRowRecovery.limitedSent_snoc_quiet a') _ _ tailQ]
      unfold limitedSent
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [hacksE]
    · intro _ _ rp hrp
      rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed,
        TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries,
        TcpLayerTopHandshakeSynSentEstFields.rtoRecoveryPoint_synAck hs hnp hact hackf hack hackw
          hacks (TcpLayerTopHandshakeSynSentEstPreLog.synSent_rtoRecoveryPoint oldRec hst sentC
            (by omega) huna)] at hrp
      cases hrp
    · intro _ _
      have hfh : after.retrans.first_handoff = c.retrans.first_handoff := by
        show after.incarnation.retrans.first_handoff = _
        rw [h.retrans]
      refine ⟨fun hd => ?_, fun _ => ?_⟩
      · rw [hfh, handoffNone] at hd
        cases hd
      · exact originNew
    · intro st
      rw [hstA] at st
      cases st
    · -- Karn (RFC 6298 section 3): a sample settles every send; without one the SYN-SENT
      -- marker was idle, so every send was already settled; Timestamps on leaves no clause.
      have hstampsA : after.incarnation.agreed.stamps =
          (if stampedBy c seg then .On else .Off) := by
        rw [h.agreed, TcpLayerTopHandshakeSynSentEstFacts.synAckAgreed_stamps]
      have hesNS : ∀ e ∈ [Entry.received x m] ++
          TcpLayerTopHandshakeEstRxTrace.estTail Msg x.t rtt cg urg, ∀ z n, e ≠ .sent z n := by
        intro e he z n
        rcases List.mem_append.mp he with he | he
        · rw [List.mem_singleton] at he
          rw [he]
          intro hh
          cases hh
        · exact TcpLayerTopRowRecovery.Quiet.not_sent (tailQ e he) z n
      have hlog : entries (synAckInc inc a' x m rtt cg urg).log = entries inc.log ++
          ([Entry.received x m] ++ TcpLayerTopHandshakeEstRxTrace.estTail Msg x.t rtt cg urg) := by
        rw [hE', List.append_assoc]
      cases hsb : stampedBy c seg
      · rcases Option.eq_none_or_eq_some rtt with hr | ⟨r, hr⟩
        · exact TcpLayerTopRowRecovery.karnUnsampled_of_old_idle (inc := { inc with agreed := a' })
            (karnUnsampled_agreed_noProc a' oldRec.karn_unsampled hnp) (fun _ => fourC)
            (by
              show after.incarnation.agreed.stamps = c.incarnation.agreed.stamps
              rw [hstampsA, hsb]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact fresh.stamps_off.symm)
            (fun _ _ => karnIdle hr hsb) rfl hlog hesNS
        · refine TcpLayerTopRowRecovery.karnUnsampled_of_settle hlog hesNS
            ⟨.rtt x.t r, ?_, Or.inl ⟨x.t, r, rfl⟩⟩
          rw [hr]
          simp [TcpLayerTopHandshakeEstRxTrace.estTail]
      · exact TcpLayerTopRowRecovery.karnUnsampled_of_stamps (by
          show after.incarnation.agreed.stamps ≠ .Off
          rw [hstampsA, hsb]
          simp)
    · intro _
      exact rtoEst
    · refine TcpLayerTopRowRecovery.lastSendLe_of oldRec.last_send_sync (fun _ => fourC)
        (by rw [show after.incarnation.last_send = c.incarnation.last_send from h.last_send])
        (fun t0 ht => Or.inl ?_)
      rw [hE', TcpLayerTopRowRecovery.lastTextSendAt_append_quiet _ _ tailQ] at ht
      unfold TcpLayerTopRowRecovery.lastTextSendAt at ht ⊢
      rw [TcpLayerTopRowRecovery.proj_snoc_received, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
        at ht
      exact ht
  -- RowReads
  have reads : TcpLayerTopRowReads.RowReads after (synAckInc inc a' x m rtt cg urg) := by
    refine TcpLayerTopRowReads.RowReads.of_states [.Established] (TcpLayerTopRowReads.state_mem_single hstA) ?_
    states_rest
    case fin_past_iss =>
      exact TcpLayerTopRowReads.finPastIss_of_same oldReads.fin_past_iss (fun _ => fourC) (by rw [hsendA]) hissA hmaxA
    case fast_recover_lt_ru =>
      exact TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast (by rw [hrecA]; intro e; cases e)
    case timer_resend_cursor =>
      exact TcpLayerTopRowReads.timeoutResendCursor_of_not_timeout (by rw [hrecA]; intro e; cases e)
    case fast_una_le =>
      exact TcpLayerTopRowReads.fastUnaLe_of_not_fast (by rw [hrecA]; intro e; cases e)
    case mss_pos =>
      -- the send MSS of the SYN,ACK leaves room (`hroomS`; zero resets, arrive.rs:300)
      intro _
      rw [hcgA.1]
      exact Nat.pos_of_ne_zero (fun z => hroomS (UScalar.eq_of_val_eq z))
    case cwnd_le_largest =>
      intro _
      have hiw := TcpLayerTopRowReads.initialWindow_le_four smss.val
      have hss : cg'.ssthresh.val ≤ 1073725440 := by rw [hc0s]; decide
      show after.incarnation.congestion.cwnd.val ≤ 1073725440 ∧
        after.incarnation.congestion.ssthresh.val ≤ 1073725440
      rw [h.congestion]
      split
      · exact ⟨by show smss.val ≤ _; omega, hss⟩
      · exact ⟨by rw [hc0cw]; omega, hss⟩
    case cwnd_floor =>
      -- the SYN,ACK opens ssthresh at the largest window and cwnd at the initial window, or
      -- one SMSS after a lost SYN; SND.UNA moves to ISS + 1 and the probe position is kept
      intro _
      obtain ⟨-, -, ord0⟩ := oldReads.cwnd_floor fourC
      have hpa : after.retrans.probe_at = c.retrans.probe_at := by show after.incarnation.retrans.probe_at = _; rw [h.retrans]
      have hiw := TcpLayerTopRowReads.le_initialWindow smss.val
      refine ⟨?_, fun _ => ?_, ?_⟩
      · show after.incarnation.congestion.mss.val ≤ after.incarnation.congestion.ssthresh.val
        rw [h.congestion]
        split
        · show cg'.mss.val ≤ cg'.ssthresh.val; rw [hc0m, hc0s]; omega
        · show cg'.mss.val ≤ cg'.ssthresh.val; rw [hc0m, hc0s]; omega
      · show after.incarnation.congestion.mss.val ≤ after.incarnation.congestion.cwnd.val
        rw [h.congestion]
        split
        · show cg'.mss.val ≤ smss.val; rw [hc0m]
        · show cg'.mss.val ≤ cg'.cwnd.val; rw [hc0m, hc0cw]; exact hiw
      · rw [hpa]
        rcases ord0 with o | o
        · exact Or.inl o
        · exfalso; rw [huna] at o; exact Nat.lt_irrefl _ o.1
    case ka_off_probes =>
      intro _ hka
      have hka' : c.keep_alive_ms = seq.FAR := by
        have hset : after.settings = c.settings := h.settings
        show c.settings.keep_alive_ms = _
        rw [← hset]
        exact hka
      have h0 := oldReads.ka_off_probes fourC hka'
      cases hi : c.incarnation.idle with
      | Off =>
        show after.incarnation.probes_unanswered = 0#u8
        rw [(h.idle_off hi).2.1]
        exact h0
      | On => exact (h.idle_on hi).2.1
    case ecn_off_quiet =>
      intro _ _
      show after.incarnation.ecn.ece_owed = false
      rw [h.ecn]
      exact fresh.ece_clear
    case ecn_may_mark =>
      intro _ _ _ hon
      show ecnMayMark (synAckInc inc a' x m rtt cg urg).proto = true
      rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_proto]
      exact synAck_ecnMayMark hm hst fresh.ecn_off h hon hnp hact hsyn hflags oursNe
    case challenge_sync =>
      intro _
      have hch : after.challenge = c.challenge := h.challenge
      obtain ⟨hw, hcount⟩ := oldReads.challenge_sync fourC
      refine ⟨?_, fun rb key => ?_⟩
      · rw [hch, show after.now = c.now from h.now]
        exact hw
      · have hc0 := hcount rb key
        rw [challengeCountSince_noProc _ _ hnpE] at hc0
        rw [hch]
        omega
    case probe_sync =>
      intro _
      have hps : after.retrans.probe_seen = c.retrans.probe_seen := by
        show after.incarnation.retrans.probe_seen = _
        rw [h.retrans]
      have hpa : after.probe_answered = c.probe_answered := h.probe_answered
      obtain ⟨hiff, hans⟩ := oldReads.probe_sync fourC
      have hold0 := effProbeAny_noProc inc.agreed hnp
      have hnew0 := effProbeAny_snoc_rx a' hnp x
      unfold TcpLayerTopRowReads.effProbeAny at hold0 hnew0
      rw [hold0] at hiff
      refine ⟨?_, fun hy => ?_⟩
      · rw [hps, TcpLayerTopHandshakeSynSentEstKept.synAckInc_proto,
          TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed]
        exact hiff.trans (Iff.of_eq (congrArg (· = true) hnew0.symm))
      · rw [hps]
        exact hans (hpa ▸ hy)
    case fin_ack_owed =>
      exact TcpLayerTopRowReads.finAckOwed_of_not_fin hfinR
    case syn_unseen =>
      exact fun _ => TcpLayerTopRowSynUnacked.unseen_of_iss_lt_una (by
        rw [hissA, hunaA, hack]
        omega)
    case synack_head =>
      exact fun _ _ => by
        apply TcpLayerTopRowSynUnacked.head_of_notMem
        rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed,
          TcpLayerTopHandshakeSynSentEstKept.synAckInc_proto,
          TcpLayerTopHandshakeSynSentEstFields.owedReplies_synAck hnp hact, fresh.no_owed]
        have phaseAfter : phase a' inc.proto = .synSent :=
          (TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a' hnp).symm.trans
            (by rw [hm.phase_eq]; simp [rowPhase, hst, sentC])
        by_cases bare : (x.seg.data.isEmpty && !x.seg.header.flags.fin) = true <;>
          simp [demandedReply, hact, phaseAfter, hackf, bare]
    case shift_off =>
      exact fun _ _ off => by
        change after.incarnation.agreed.scaling = .Off at off
        change after.incarnation.agreed.send_shift.val = 0
        rw [h.agreed,
          (TcpLayerTopHandshakeSynSentEstFields.synAckAgreed_fields _ _ _).2.2.2.1] at off
        rw [h.agreed, (TcpLayerTopHandshakeSynSentEstFields.synAckAgreed_fields _ _ _).2.1]
        cases ws with
        | none => rfl
        | some sh => cases off
    case rto_armed =>
      exact TcpLayerTopRowReads.rtoArmed_of_idle (Nat.le_of_eq heqA.symm)
  -- RowPathCong
  have hsc : after.send_cold = c.send_cold := h.send_cold
  have path : TcpLayerTopRowPath.RowPathCong after (synAckInc inc a' x m rtt cg urg) := by
    refine ⟨fun _ _ rb key => ?_, fun _ _ _ => ?_, fun _ _ => ?_⟩
    · have hv : TcpLayerTopRowPath.rowIpVersion after = TcpLayerTopRowPath.rowIpVersion c := by
        unfold TcpLayerTopRowPath.rowIpVersion
        rw [show after.ends = c.ends from h.ends]
      have hp : ∀ v, TcpLayerTopRowPath.cfgPath rb key v (synAckInc inc a' x m rtt cg urg).proto =
          TcpLayerTopRowPath.cfgPath rb key v inc.proto := by
        intro v
        unfold TcpLayerTopRowPath.cfgPath
        rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_proto]
        refine TcpLayerTopRowPath.pathLimit_append_quiet _ _ _ (fun e he t n => ?_)
        rw [List.mem_singleton] at he
        subst he
        exact ⟨nofun, nofun⟩
      rw [hsc, hv, hp]
      exact oldPath.path_sync fourC ntwC rb key
    · have hfloor : 12 < c.incarnation.send_cold.path_mss.val := oldPath.path_floor12 fourC ntwC
      have hval := TcpLayerTier1.send_mss_for_val bR bM eR eM c mss seg.stamps.isSome smss h.send_mss
      have hstamps : after.incarnation.agreed.stamps = (if stampedBy c seg then .On else .Off) := by
        rw [h.agreed, TcpLayerTopHandshakeSynSentEstFacts.synAckAgreed_stamps]
      have hcm : after.incarnation.congestion.mss = smss := hcgA.1
      have hsc' : after.incarnation.send_cold = c.incarnation.send_cold := h.send_cold
      show after.incarnation.congestion.mss.val +
          (match after.incarnation.agreed.stamps with | .On => 12 | .Off => 0) ≤
        after.incarnation.send_cold.path_mss.val
      rw [hstamps, hcm, hsc']
      have hle := Nat.min_le_right
        (min (TcpLayerTier1.peerSendMss c.incarnation.ends.network mss)
          (TcpLayerTier1.ownMss c.incarnation.ends.network)) c.incarnation.send_cold.path_mss.val
      unfold stampedBy
      cases hsb : (TcpLayerUser.connSynTimestampOffer c && seg.stamps.isSome) <;>
        simp only [hsb, Bool.false_eq_true, ↓reduceIte] at hval ⊢ <;> omega
    · rw [hsc]
      exact oldPath.path_floor fourC ntwC
  -- RowSackCong
  -- the SYN-SENT history is empty (`NoProc`), so the old board holds no octet; the
  -- SYN-ACK adds no block (SACK is not agreed before the peer's SYN), and the
  -- reactions after it are no arrival
  have hps : peerSyn (proj (entries inc.log)) = none :=
    List.find?_eq_none.mpr (fun r hr hp => by
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact hnpE r hr hp.2)
  have hsa : sackAgreed (proj (entries inc.log)) = false := by
    unfold sackAgreed
    rw [hps]
    simp
  have hsplit : entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg =
      (entries inc.log ++ [Entry.received x m]) ++
        TcpLayerTopHandshakeEstRxTrace.estTail Msg x.t rtt cg urg := by
    simp [TcpLayerTopHandshakeEstRxTrace.estBurst, TcpLayerTopHandshakeEstRxTrace.estTail,
      List.append_assoc]
  have hnil' : sackedBlocksSinceRto a'
      (entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg) = [] := by
    rw [hsplit, TcpLayerTopRowSack.sackedBlocks_append a' _ _
      (fun e he t heq => by
        subst heq
        cases rtt <;> cases urg <;> simp [TcpLayerTopHandshakeEstRxTrace.estTail] at he)
      (fun e he x' m' heq => by
        subst heq
        cases rtt <;> cases urg <;> simp [TcpLayerTopHandshakeEstRxTrace.estTail] at he),
      sackedBlocksSinceRto_snoc,
      TcpLayerTopHandshakeSynSentAgreedCongFns.sackedBlocksSinceRto_nil a' hnpE]
    unfold sackHistStep
    dsimp only
    rw [hsa]
    split
    · simp
    · rfl
  have sackA : TcpLayerTopRowSack.RowSackCong lwE after (synAckInc inc a' x m rtt cg urg) :=
    oldSack.of_hist_nil (fun _ => fourC) (by rw [show after.sacked = c.sacked from h.sacked])
      (fun _ => TcpLayerTopHandshakeSynSentAgreedCongFns.sackedBlocksSinceRto_nil inc.agreed hnpE)
      (fun _ => by
        rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed,
          TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries]
        exact hnil')
      (TcpLayerTopRowSack.FirstOwed.of_none_out (Nat.le_of_eq heqA.symm))
  exact ⟨recovery, reads, path, sackA⟩

end

end TcpLayerTopHandshakeSynSentEstRecords

#print axioms TcpLayerTopHandshakeSynSentEstRecords.newRenoRecoveryEnd_eqA
#print axioms TcpLayerTopHandshakeSynSentEstRecords.challengeCountSince_noProc
#print axioms TcpLayerTopHandshakeSynSentEstRecords.effProbeAny_noProc
#print axioms TcpLayerTopHandshakeSynSentEstRecords.synAck_ecnMayMark
#print axioms TcpLayerTopHandshakeSynSentEstRecords.rowRecords_synAck
