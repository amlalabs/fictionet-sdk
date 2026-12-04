import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Fields
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Timers
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Rtt.Rules
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Cong.Fns
/-! # SYN-SENT crossing `<SYN>`: the timestamp, ECN, keep-alive, Karn and retransmission fields

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN>` without ACK
moves the connection to SYN-RECEIVED, sets IRS = SEG.SEQ and RCV.NXT =
SEG.SEQ + 1 (simultaneous open, section 3.5 figure 7).

The five fields of `crossingNeeds` that `crossing_hrest`
(`TcpLayerTopHandshakeSynSentCrossingFields`) takes as named inputs, for the
row `row'` the crossing branch leaves and the record `crossingInc inc a' x m`:

* `crossing_ts_sync`: with Timestamps on, the timestamp state starts at the
  `<SYN>`'s TSval, TS.Recent recorded now (RFC 7323 sections 3.2, 4.3);
* `crossing_ecn_sync`: ECN on once our ECN-setup SYN met an ECN-setup SYN
  (RFC 3168 section 6.1.1), nothing owed, no reduction recorded;
* `crossing_alive_sync`: the `<SYN>` answers every keep-alive and starts the
  heard clocks (RFC 9293 section 3.8.4);
* `crossing_karn_sync`: Karn's marker kept, or stopped by Timestamps (RFC 6298
  section 3);
* `crossing_retrans_sync`: SND.UNA = ISS is still outstanding and the `<SYN>`
  acknowledges nothing, so the stall goes on (RFC 9293 section 3.8.3).

`crossing_hclose`: the `<SYN>` carries no FIN, so no peer FIN is in the log
(`crossing_fieldKept`'s `hclose`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc noProc_snoc_received)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc crossingInc_entries crossingInc_proto)
open TcpLayerTopHandshakeSynSentEstFields (SynSentSnd ofNat_succ)
open TcpLayerTopHandshakeSynSentCrossingFields (crossingInc_agreed sndState_crossingInc)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingSync

/-! ## The log after a received segment without ACK -/

/-- A predicate kept by every step of a fold holds of the fold. -/
theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) :
    ∀ (xs : List α) (b : β), P b → (∀ y ∈ xs, ∀ acc, P acc → P (f acc y)) → P (xs.foldl f b)
  | [], _, hb, _ => hb
  | y :: ys, b, hb, h => by
    rw [List.foldl_cons]
    exact foldl_inv P f ys (f b y) (h y List.mem_cons_self b hb)
      (fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- No processed segment: no received segment is a peer SYN. -/
theorem peerSyns_noProc {p : List Event} (hp : NoProc p) : peerSyns p = [] := by
  have h1 : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = none := by
    rw [List.find?_eq_none]
    intro r hr h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hp r hr h.2
  have hnone : ∀ (f : List Event × Event → Option Segment),
      (∀ pe ∈ withPrefix p, f pe = none) → (withPrefix p).findSome? f = none :=
    fun f hf => List.findSome?_eq_none_iff.mpr hf
  unfold peerSyns
  dsimp only
  rw [hnone _ ?side, h1]
  try rfl
  case side =>
    intro pe hpe
    have hnp := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hp hpe
    have hnp1 := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_fst_of_mem_withPrefix hp hpe
    cases he : pe.2 with
    | received r =>
      have hr : r.d.action ≠ .process := by
        rw [he] at hnp; exact noProc_snoc_received hnp
      have hc := TcpLayerTopHandshakeSynSentDropSpec.crossingSynAck_false_of_peerSyn_none
        (TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp1) r
      simp [hr, hc]
    | _ => rfl

/-- No processed segment: ECT may not be set yet (no ECN-setup SYN received,
RFC 3168 section 6.1.1). -/
theorem ecnMayMark_noProc {p : List Event} (hp : NoProc p) : ecnMayMark p = false := by
  unfold ecnMayMark
  rw [peerSyns_noProc hp]
  simp

private theorem probeTransmissions_snd_none_of_no_regime (a : Agreed) {tr : List (Entry Msg)}
    (noRegime : ∀ pe ∈ prefixes tr, zeroWindowRegime a (proj pe.1) = false) (y : UInt32) : (probeTransmissions a tr y).2 = none := by
  unfold probeTransmissions
  apply foldl_inv (fun acc : Nat × Option Nat => acc.2 = none) _ _ _ rfl
  intro pe hpe acc hacc
  obtain ⟨q, e⟩ := pe
  have hz := noRegime (q, e) hpe
  cases e with
  | sent s n =>
    simp only [hz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hacc
  | received r n =>
    dsimp only
    split
    · rfl
    · exact hacc
  | _ =>
    dsimp only
    split
    · exact hacc
    · rfl

private theorem deferredProbe_none_of_no_regime (a : Agreed) {tr : List (Entry Msg)}
    (noRegime : ∀ pe ∈ prefixes tr, zeroWindowRegime a (proj pe.1) = false) : (deferredRtoOrigin a tr).bind (·.probe) = none := by
  unfold deferredRtoOrigin
  apply foldl_inv (fun acc : Option DeferredSend => acc.bind (·.probe) = none) _ _ _ rfl
  intro pe hpe acc hacc
  obtain ⟨q, e⟩ := pe
  have hz := noRegime (q, e) hpe
  cases e with
  | lowerDeferred t s syn =>
    dsimp only
    split
    · simp [hz]
    · exact hacc
  | wire w =>
    cases w <;> first | rfl | exact hacc
  | received r n =>
    dsimp only
    split
    · rfl
    · split
      · split
        · rfl
        · cases acc with
          | none => rfl
          | some o => rfl
      · exact hacc
  | _ => exact hacc

private theorem rtoProbeSince_none_of_no_regime (a : Agreed) {tr : List (Entry Msg)}
    (noRegime : ∀ pe ∈ prefixes tr, zeroWindowRegime a (proj pe.1) = false)
    (y : UInt32) : rtoProbeSince a tr y = none := by
  have hd := deferredProbe_none_of_no_regime a noRegime
  unfold rtoProbeSince
  rw [probeTransmissions_snd_none_of_no_regime a noRegime y]
  cases ho : deferredRtoOrigin a tr with
  | none => rfl
  | some o =>
    have hp : o.probe = none := by simpa [ho] using hd
    simp only [Option.filter]
    split <;> simp [hp]

/-- An unacknowledged SYN rules out a zero-window probe clock, even when
the connection has processed a crossing SYN or an ACK that moves nothing. -/
theorem rtoProbeSince_none_syn_unacked (a : Agreed) {tr : List (Entry Msg)}
    (unacked : (sndState a (proj tr)).synAcked = false) (y : UInt32) :
    rtoProbeSince a tr y = none := by
  apply rtoProbeSince_none_of_no_regime a _ y
  intro pe member
  obtain ⟨suffix, equal⟩ := SendStream.prefixes_split member
  have before : (sndState a (proj pe.1)).synAcked = false := by
    cases acked : (sndState a (proj pe.1)).synAcked
    · rfl
    · have mono := SendStream.sndState_synAcked_append a (proj pe.1)
        (proj (pe.2 :: suffix)) acked
      have history : proj tr = proj pe.1 ++ proj (pe.2 :: suffix) := by
        rw [equal, TcpLayerTopDataRfc.proj_append]
      rw [history, mono] at unacked
      cases unacked
  unfold zeroWindowRegime
  rw [before, Bool.false_and]

/-- The probe clock is off while no segment is processed. -/
theorem rtoProbeSince_none_noProc (a : Agreed) {tr : List (Entry Msg)}
    (h : NoProc (proj tr)) (y : UInt32) : rtoProbeSince a tr y = none :=
  rtoProbeSince_none_syn_unacked a
    (TcpLayerTopHandshakeSynSentEstFields.wnd_synAcked_noProc a _ h).2 y

/-- A received segment without ACK that leaves SND.UNA and the outstanding
position `y` keeps the stall origin of `y` (RFC 9293 section 3.8.3). -/
theorem stalledSince_snoc_crossing {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (y : UInt32) (hackf : x.seg.header.flags.ack = false)
    (huna : (sndState a (proj tr ++ [.received x])).una = (sndState a (proj tr)).una)
    (hout : outstanding (sndState a (proj tr ++ [.received x])) y = true) :
    stalledSince a (tr ++ [.received x m]) y = stalledSince a tr y := by
  rw [TcpLayerTopCloseArriveOpenFinRfc.stalledSince_snoc_received]
  simp only [hout, huna, hackf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
    Bool.false_and, Bool.or_false]

/-- The same segment keeps the probe count of `y`. -/
theorem probeTransmissions_snoc_crossing {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (y : UInt32) (hackf : x.seg.header.flags.ack = false)
    (hout : outstanding (sndState a (proj tr ++ [.received x])) y = true) :
    probeTransmissions a (tr ++ [.received x m]) y = probeTransmissions a tr y := by
  unfold probeTransmissions
  simp only [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil, TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx, hout, hackf, Bool.not_true,
    Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

/-- A stall of `y` running to the end of the log runs on over a received
segment without ACK that leaves SND.UNA and `y` outstanding. -/
theorem sameStall_snoc_crossing {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (y : UInt32) (k : Nat) (hackf : x.seg.header.flags.ack = false)
    (huna : (sndState a (proj tr ++ [.received x])).una = (sndState a (proj tr)).una)
    (hout : outstanding (sndState a (proj tr ++ [.received x])) y = true)
    (hss : sameStall a tr y k tr.length) :
    sameStall a (tr ++ [Entry.received x m]) y k (tr ++ [Entry.received x m]).length := by
  obtain ⟨hk, h2, h3⟩ := hss
  have hlen : (tr ++ [Entry.received x m]).length = tr.length + 1 := by simp
  have hfull : proj ((tr ++ [Entry.received x m]).take (tr.length + 1)) =
      proj tr ++ [.received x] := by
    rw [List.take_of_length_le (by simp), TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]
  have htr : tr.take tr.length = tr := List.take_length
  refine ⟨by rw [hlen]; omega, ?_, ?_⟩
  · intro l hkl hl
    rw [hlen] at hl ⊢
    rw [hfull, huna]
    by_cases hle : l ≤ tr.length
    · rw [TcpLayerTopHandshakeUserTrace.take_snoc_le _ _ hle]
      have h := h2 l hkl hle
      rw [htr] at h
      exact h
    · have hl' : l = tr.length + 1 := by omega
      subst hl'
      rw [hfull, huna]
      exact ⟨hout, rfl⟩
  · intro l r m' hkl hl hget hack hproc
    rw [hlen] at hl
    by_cases hlt : l < tr.length
    · rw [TcpLayerTopHandshakeUserTrace.getElem?_snoc_lt hlt] at hget
      rw [TcpLayerTopHandshakeUserTrace.take_snoc_le _ _ (Nat.le_of_lt hlt),
        TcpLayerTopHandshakeUserTrace.take_snoc_le _ _ (show l + 1 ≤ tr.length by omega)]
      exact h3 l r m' hkl hlt hget hack hproc
    · have hl' : l = tr.length := by omega
      subst hl'
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, Entry.received.injEq] at hget
      obtain ⟨rfl, -⟩ := hget
      rw [hackf] at hack
      cases hack

/-- The crossing `<SYN>` leaves no FIN taken: no peer FIN is in the log
(`crossing_fieldKept`'s `hclose`, first disjunct). -/
theorem crossing_hclose {a' : Agreed} {p : List Event} {x : Rx}
    (hrcv : receiveState a' (p ++ [.received x]) =
      some { next := x.seg.header.seq + 1, queued := x.d.queued, fin := none, finDone := false }) :
    peerFinSeq a' (p ++ [.received x]) = none := by
  unfold peerFinSeq
  rw [hrcv]
  rfl

/-! ## Fields -/

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore}

/-- `ts_sync`: with Timestamps on, the timestamp state starts at the `<SYN>`'s
TSval (RFC 7323 section 3.2), TS.Recent recorded now, Last.ACK.sent = RCV.NXT,
and no data octet was sent in SYN-SENT. -/
theorem crossing_ts_sync (hnp : NoProc inc.proto) (hact : x.d.action = .process)
    (hsyn : x.seg.isSyn = true)
    (hbytes : ∀ t, bytesSent inc.proto t = 0)
    (htsb : row'.send_cold.ts_bytes.val < 2147483648)
    (htsat : row'.send_cold.ts_bytes_at.val ≤ row'.now.val)
    (hts : row'.agreed.stamps = conn.Stamps.On → ∃ v : U32,
      x.d.tsVal = some (UInt32.ofNat v.val) ∧ row'.ts_recent = v ∧
      row'.recv_cold.ts_recent_at.val = x.t)
    (hlas : row'.last_ack_sent = row'.recv.next)
    (hnext : UInt32.ofNat row'.recv.next.val = x.seg.header.seq + 1)
    (hedge : row'.recv.edge = row'.recv.next) :
    Fld.ts_sync.holds lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro _ hon
  obtain ⟨v, htv, hrec, hat⟩ := hts hon
  have hst : tsState a' (inc.proto ++ [.received x]) = some
      { st := { tsRecent := UInt32.ofNat v.val, tsRecentValid := true,
                lastAckSent := x.seg.header.seq + 1 },
        lastSegmentMs := x.t, lastRecordMs := x.t } := by
    rw [TcpLayerTopHandshakeSynSentEstFields.tsState_synAck hnp hact hsyn]
    unfold tsInitFrom
    rw [htv]
    rfl
  have hb' : ∀ t, bytesSent (inc.proto ++ [.received x]) t = 0 := fun t => by
    rw [TcpLayerTopHandshakePreEstRxTrace.bytesSent_snoc_rx, hbytes]
  refine ⟨fun _ => (by simp [hst]), htsb, htsat, fun t => (by simp [hb']), by simp [hb'],
    fun t _ => (by simp [hb']), ?_⟩
  intro tc htc
  rw [hst] at htc
  obtain rfl := Option.some.inj htc
  refine ⟨?_, ?_, ?_, fun hv => (by cases hv), ?_, ?_⟩
  · show UInt32.ofNat v.val = UInt32.ofNat row'.ts_recent.val
    rw [hrec]
  · show x.seg.header.seq + 1 = UInt32.ofNat row'.last_ack_sent.val
    rw [hlas, hnext]
  · show x.t = row'.recv_cold.ts_recent_at.val
    rw [hat]
  · have e1 := congrArg (fun v : U64 => v.val) hlas
    omega
  · have e1 := congrArg (fun v : U64 => v.val) hlas
    have e2 := congrArg (fun v : U64 => v.val) hedge
    omega

/-- `ecn_sync` after the crossing `<SYN>` (RFC 3168 sections 6.1.1, 6.1.2): ECN
is on once our ECN-setup SYN met an ECN-setup SYN; no ECE is owed (the `<SYN>`
carries no honored CE, and none was owed in SYN-SENT); CWR and the "reduced
this window" test are the SYN-SENT log's; no ECE hold runs. -/
theorem crossing_ecn_sync (hm : RowMatchesInc lwB lwE l nm row inc) (hst : row.state = .SynSent)
    (hs : SynSentSnd row inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = false)
    (hsyn : x.seg.isSyn = true) (hinit : x.seg.isInitialSyn = true)
    (hce : x.d.ceHonored = false)
    (hece : row.ecn.ece_owed = false) (_hhold : row.ecn.timer_hold = false)
    (hece' : row'.ecn.ece_owed = row.ecn.ece_owed) (hcwr' : row'.ecn.cwr_owed = row.ecn.cwr_owed)
    (hru : row'.ecn.reduced_until = row.ecn.reduced_until)
    (_hth : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hecnA : row.agreed.ecn = .On → row'.agreed.ecn = .On)
    (hecnS : row.ecn.enabled = .On → x.seg.isEcnSetupSyn = true → row'.agreed.ecn = .On)
    (huna : row'.send.una = row.send.una) (hmx : row'.send.max = row.send.max)
    (hfin : row'.send.fin = row.send.fin) (hiss : row'.send.iss = row.send.iss) :
    Fld.ecn_sync.holds lwB lwE l' nm row' (crossingInc inc a' x m) := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hnp' : NoProc (proj (entries inc.log)) := hnp
  have hp : proj (entries inc.log) = inc.proto := rfl
  have hold := rowMatchesInc_field hm .ecn_sync
  have hsyns := rowMatchesInc_field hm .syn_sent_syns
  simp only [Fld.holds] at hold hsyns
  obtain ⟨o1, -, -, o4, o5, o6, o7, -, o10⟩ := hold hft
  have hon : ∀ t ∈ txs inc.proto, t.seg.isEcnSetup = true → x.seg.isEcnSetup = true →
      row'.agreed.ecn = .On := by
    intro t ht hte hxe
    have hsynT : t.seg.isSyn = true :=
      TcpLayerTopHandshakeSynSentEstFields.isSyn_of_isEcnSetup hte
    have hmemS : t.seg ∈ ourSyns inc.proto := by
      unfold ourSyns
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, hsynT⟩
    have hen := (hsyns hst t.seg hmemS).2.2.1
    rw [hte] at hen
    have hen' : row.ecn.enabled = .On := by
      revert hen
      cases row.ecn.enabled <;> simp
    refine hecnS hen' ?_
    have hsa : x.seg.isEcnSetupSynAck = false := by
      simp [Segment.isEcnSetupSynAck, Segment.isSynAck, hackf]
    unfold Segment.isEcnSetup at hxe
    rw [hsa, Bool.or_false] at hxe
    exact hxe
  have hect : ectEver (inc.proto ++ [.received x]) = ectEver inc.proto := by
    unfold ectEver; rw [TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
  have hcwr : cwrPending a' (inc.proto ++ [.received x]) = cwrPending inc.agreed inc.proto := by
    have h1 : cwrPending a' (inc.proto ++ [.received x]) = cwrPending a' inc.proto := by
      unfold cwrPending
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
      rfl
    rw [h1, TcpLayerTopHandshakeSynSentAgreedEventCommon.cwrPending_agreed inc.agreed a' hnp]
  have he0 : eceOn inc.proto = false := by
    cases hh : eceOn inc.proto
    · rfl
    · have := o4.mp hh
      rw [hece] at this
      cases this
  have he1 : eceOn (inc.proto ++ [.received x]) = false := by
    unfold eceOn at he0 ⊢
    rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, List.foldl_append, he0]
    simp [hce]
  have hred : reducedThisWindow a' (entries inc.log ++ [.received x m]) =
      reducedThisWindow inc.agreed (entries inc.log) := by
    unfold reducedThisWindow
    rw [TcpLayerTopHandshakeSynSentEstFields.lastReductionOffset_snoc_keep a' _ _
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h),
      ← TcpLayerTopHandshakeSynSentAgreedCongFns.lastReductionOffset_eqA inc.agreed a' hnp',
      TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx, hp,
      TcpLayerTopHandshakeSynSentCrossingFields.crossing_hoff hs hnp hact hackf hinit,
      TcpLayerTopHandshakePreEstRxTrace.sentNew_snoc_rx,
      ← TcpLayerTopHandshakeSynSentAgreedCongFns.sentNew_eqA inc.agreed a' hnp']
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto, crossingInc_entries]
  intro _
  refine ⟨fun he => ?_, fun he => ?_, fun he _ => ?_, ?_, fun hp' => ?_, fun hco he => ?_,
    fun hr => ?_, fun _ => ?_, ?_⟩
  · rw [hect] at he
    exact hecnA (o1 he)
  · simp only [ecnMayMark, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx,
      TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_eq_true] at he
    obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp he.1.1.1
    exact hon t ht hte he.1.1.2
  · simp only [ecnRequired, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx,
      TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_eq_true] at he
    obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp he.1
    have hxe : x.seg.isEcnSetup = true := by
      have h2 := he.2
      unfold Segment.isNonEcnSetup at h2
      rw [hsyn] at h2
      simpa using h2
    exact hon t ht hte hxe
  · simp only [he1, hece', hece]
  · rw [hcwr] at hp'
    rw [hcwr']
    exact o5 hp'
  · rw [hect] at he
    rw [hcwr]
    rw [hcwr'] at hco
    exact o6 hco he
  · rw [huna, TcpLayerTier1.eceDataEnd_congr hfin hmx, hru] at hr
    rw [hred]
    exact o7 hr
  · intro i x0 m0 hi hp0 _ hmay _ _ _ _ _
    exfalso
    by_cases hlt : i < (entries inc.log).length
    · rw [List.getElem?_append_left hlt] at hi
      exact TcpLayerTopHandshakeSynSentAgreedCongFns.notProc_of_getElem hnp' hi hp0
    · have hle : (entries inc.log).length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hle] at hi
      have hi0 : i - (entries inc.log).length = 0 := by
        cases hd : i - (entries inc.log).length with
        | zero => rfl
        | succ k => rw [hd] at hi; simp at hi
      have hieq : i = (entries inc.log).length := by omega
      subst hieq
      rw [List.take_left' rfl, ecnMayMark_noProc hnp'] at hmay
      cases hmay
  · -- the reduction window's offsets, `reduced_until ≤ SND.MAX` and the marker's cover: the
    -- `<SYN>` records no reduction, sends nothing and acknowledges nothing; the old row was
    -- SYN-SENT, so the old guard holds
    refine TcpLayerTopInv.reductionWindow_keep o10 ?_ ?_
      (TcpLayerTopHandshakeSynSentCrossingFields.crossing_hoff hs hnp hact hackf hinit)
      (by rw [huna]) (TcpLayerTier1.ecnReductionCeiling_congr hiss hmx) (by rw [hru]) (TcpLayerTier1.eceDataEnd_val_congr hfin hmx)
      (fun _ => Or.inr hst) (by rw [hiss])
    · rw [TcpLayerTopHandshakeSynSentEstFields.lastReductionOffset_snoc_keep a' _ _
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
          (fun _ _ h => by cases h),
        ← TcpLayerTopHandshakeSynSentAgreedCongFns.lastReductionOffset_eqA inc.agreed a' hnp']
    · rw [TcpLayerTopHandshakePreEstRxTrace.sentNew_snoc_rx,
        ← TcpLayerTopHandshakeSynSentAgreedCongFns.sentNew_eqA inc.agreed a' hnp']

/-- `alive_sync`: the `<SYN>` answers every keep-alive (none was sent in
SYN-SENT), `heard` set the heard and keep-alive clocks to now when idle is
on, and no zero-window probe was sent or answered (RFC 9293 sections 3.8.4,
3.8.6.1). -/
theorem crossing_alive_sync (hm : RowMatchesInc lwB lwE l nm row inc)
    (hst : row.state = .SynSent) (hnp : NoProc inc.proto) (hact : x.d.action = .process)
    (huna0 : row.send.una = row.send.iss)
    (hidle : row'.idle = row.idle)
    (hoff : row.idle = conn.Idle.Off → row'.probes_unanswered = row.probes_unanswered)
    (hon : row.idle = conn.Idle.On → row'.probes_unanswered = 0#u8 ∧
      row'.last_heard.val = x.t ∧ row'.keep_alive_from.val = x.t)
    (hpa : row'.probe_answered = row.probe_answered) :
    Fld.alive_sync.holds lwB lwE l' nm row' (crossingInc inc a' x m) := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hold := rowMatchesInc_field hm .alive_sync
  have hpu := rowMatchesInc_field hm .syn_probe_unanswered
  simp only [Fld.holds] at hold hpu
  have hp0 : row.probe_answered = conn.Answered.No := hpu hft huna0
  have hk0 := TcpLayerTopHandshakeSynSentEstFields.keepAlivesUnanswered_noProc_zero inc.agreed hnp
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro _
  refine ⟨?_, fun hi => ?_, fun _ => ?_, fun _ t0 h0 => by
    rw [TcpLayerTopHandshakeSynSentEstFields.lastKeepAliveTime_snoc_proc _ _ _ hact] at h0; cases h0⟩
  · rw [TcpLayerTopHandshakeSynSentEstFields.keepAlivesUnanswered_snoc_proc _ _ _ hact]
    cases hi : row.idle with
    | Off =>
      rw [hoff hi]
      have h1 := (hold hft).1
      rw [hk0] at h1
      exact h1
    | On =>
      rw [(hon hi).1]
      simp
  · rw [hidle] at hi
    obtain ⟨-, hlh, hkf⟩ := hon hi
    rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx,
      TcpLayerTopHandshakeSynSentEstFields.lastKeepAliveTime_snoc_proc _ _ _ hact]
    have hmem : ∀ r ∈ (rxs inc.proto ++ [x]).filter (fun r => r.d.action == .process), r = x := by
      intro r hr
      rw [List.filter_append, List.mem_append] at hr
      rcases hr with hr | hr
      · have hpr := (List.mem_filter.mp hr).2
        simp only [beq_iff_eq] at hpr
        exact absurd hpr (hnp r (List.mem_filter.mp hr).1)
      · exact List.mem_singleton.mp (List.mem_of_mem_filter hr)
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun _ h0 => (by cases h0)⟩
    · rw [hmem r hr]
      omega
    · rw [hmem r hr]
      omega
  · rw [TcpLayerTopHandshakeSynSentEstFields.probesAnswered_synAck _ hnp, hpa, hp0]
    constructor
    · rintro ⟨-, hy⟩
      cases hy
    · intro hf
      cases hf

/-- `karn_sync`: the crossing `<SYN>` keeps Karn's marker, or `agree` stops it
when Timestamps go on (RFC 7323 section 4.1, RFC 6298 section 3); the
SYN-SENT row's clauses carry over the received segment. -/
theorem crossing_karn_sync (hm : RowMatchesInc lwB lwE l nm row inc)
    (hst : row.state = .SynSent) (hnp : NoProc inc.proto)
    (huna : row'.send.una = row.send.una) (hmx : row'.send.max = row.send.max)
    (hkarn : row'.karn = { row.karn with active := row'.karn.active })
    (hkact : row'.karn.active = true → row.karn.active = true)
    (hkoff : row'.agreed.stamps = .Off → row'.karn.active = row.karn.active)
    (hstoff : row.agreed.stamps = .Off)
    (hkon : row'.karn.active = true → row'.agreed.stamps = .Off) :
    Fld.karn_sync.holds lwB lwE l' nm row' (crossingInc inc a' x m) := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hnp' : NoProc (proj (entries inc.log)) := hnp
  have hold := rowMatchesInc_field hm .karn_sync
  simp only [Fld.holds] at hold
  obtain ⟨k1, k2, -⟩ := hold hft
  have hseq : row'.karn.seq = row.karn.seq := by rw [hkarn]
  have hsat : row'.karn.sent_at = row.karn.sent_at := by rw [hkarn]
  have hlen : ∀ i, i < (entries inc.log).length →
      i < (entries inc.log ++ [Entry.received x m]).length := by
    intro i hi
    simp only [List.length_append, List.length_singleton]
    omega
  simp only [Fld.holds, crossingInc_agreed, crossingInc_entries]
  intro _
  refine ⟨fun ha => ?_, fun hoffS hna => ?_, hkon⟩
  · obtain ⟨h1, h2, i, s, n, hi, hget, hst', hss, hso, hocc⟩ := k1 (hkact ha)
    refine ⟨by rw [huna, hseq]; exact h1, by rw [hseq, hmx]; exact h2, i, s, n, hlen i hi,
      by rw [List.getElem?_append_left hi]; exact hget, by rw [hsat]; exact hst', ?_, ?_,
      by rw [hseq]; exact hocc⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hi),
        ← TcpLayerTopHandshakeSynSentAgreedUserCommon.streamSend_noProc inc.agreed a'
          (TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take hnp' i)]
      exact hss
    · rw [TcpLayerTopHandshakePreEstRxTrace.sentOnce_snoc_rx a' _ x m hi s,
        ← TcpLayerTopHandshakeSynSentAgreedUserTimers.sentOnce_noProc inc.agreed a' hnp' i s]
      exact hso
  · have hna' : row.karn.active = false := by rw [← hkoff hoffS]; exact hna
    intro i s n hi hget hss hso y hy hlt hocc
    have hil : i < (entries inc.log).length := by
      by_contra hge
      have hle : (entries inc.log).length ≤ i := Nat.le_of_not_lt hge
      rw [List.getElem?_append_right hle] at hget
      cases hd : i - (entries inc.log).length with
      | zero => rw [hd] at hget; simp at hget
      | succ k => rw [hd] at hget; simp at hget
    rw [List.getElem?_append_left hil] at hget
    rw [List.take_append_of_le_length (Nat.le_of_lt hil),
      ← TcpLayerTopHandshakeSynSentAgreedUserCommon.streamSend_noProc inc.agreed a'
        (TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take hnp' i)] at hss
    rw [TcpLayerTopHandshakePreEstRxTrace.sentOnce_snoc_rx a' _ x m hil s,
      ← TcpLayerTopHandshakeSynSentAgreedUserTimers.sentOnce_noProc inc.agreed a' hnp' i s] at hso
    rcases k2 hstoff hna' i s n hil hget hss hso y (by rw [← huna]; exact hy)
        (by rw [← hmx]; exact hlt) hocc with
      ⟨k, t, r, hik, hk, hgk⟩ | ⟨k, e, hik, hk, hgk, he⟩
    · exact Or.inl ⟨k, t, r, hik, hlen k hk, by rw [List.getElem?_append_left hk]; exact hgk⟩
    · refine Or.inr ⟨k, e, hik, hlen k hk, by rw [List.getElem?_append_left hk]; exact hgk, ?_⟩
      cases e with
      | sent z nz =>
        obtain ⟨y', hy'⟩ := he
        refine ⟨y', ?_⟩
        rw [List.take_append_of_le_length (Nat.le_of_lt hk),
          ← TcpLayerTopHandshakeSynSentAgreedUserCommon.retransmits_noProc inc.agreed a'
            (TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take hnp' k)]
        exact hy'
      | _ => exact he

/-- `retrans_sync`: SND.UNA = ISS stays outstanding and the crossing `<SYN>`
acknowledges nothing, so the stall of SND.UNA, its probe count (none: no
window was adopted in SYN-SENT) and its R1 report carry over (RFC 9293
sections 3.8.3, 3.8.6.1). -/
theorem crossing_retrans_sync (hm : RowMatchesInc lwB lwE l nm row inc)
    (hst : row.state = .SynSent) (hs : SynSentSnd row inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = false)
    (hinit : x.seg.isInitialSyn = true)
    (huna0 : row.send.una = row.send.iss) (hmax : row.send.max.val = row.send.iss.val + 1)
    (huna : row'.send.una = row.send.una)
    (hus : row'.retrans.una_since = row.retrans.una_since)
    (hps : row'.retrans.probe_since = row.retrans.probe_since)
    (hr1 : row'.retrans.r1_advised = row.retrans.r1_advised) (hidle : row'.idle = row.idle)
    (houts : row'.outstanding_since = row.outstanding_since)
    (hprobe : row.retrans.probe_since = seq.FAR) :
    Fld.retrans_sync.holds lwB lwE l' nm row' (crossingInc inc a' x m) := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hnp' : NoProc (proj (entries inc.log)) := hnp
  have hsent : row.send.una.val < row.send.max.val := by rw [huna0]; omega
  have hold := rowMatchesInc_field hm .retrans_sync
  simp only [Fld.holds] at hold
  obtain ⟨r1, r2, -, r4⟩ := hold hft hsent
  have hsw := TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc inc.agreed a' _ hnp
  have hsnd := sndState_crossingInc (a' := a') hs hnp hact hackf hinit
  have hout0 : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) =
      true := by
    rw [huna0]
    exact outstanding_una_of _ row.send.iss.val (row.send.iss.val + 1) (by simp [hs.iss])
      hs.una (by rw [hs.nxt, ofNat_succ]) (by omega) (by omega)
  have hp : proj (entries inc.log) = inc.proto := rfl
  have hsI : (sndState a' (inc.proto ++ [.received x])).iss =
      (sndState inc.agreed inc.proto).iss := by
    rw [hsnd]
  have hsU : (sndState a' (inc.proto ++ [.received x])).una =
      (sndState inc.agreed inc.proto).una := by
    rw [hsnd]
  have hsN : (sndState a' (inc.proto ++ [.received x])).nxt =
      (sndState inc.agreed inc.proto).nxt := by
    rw [hsnd]
  have hunaA : (sndState a' (proj (entries inc.log) ++ [.received x])).una =
      (sndState a' (proj (entries inc.log))).una := by
    rw [hp]
    rw [hsU, hsw]
  have houtA : outstanding (sndState a' (proj (entries inc.log) ++ [.received x]))
      (UInt32.ofNat row.send.una.val) = true := by
    rw [hp]
    unfold outstanding at hout0 ⊢
    rw [hsI, hsU, hsN]
    exact hout0
  simp only [Fld.holds, crossingInc_agreed, crossingInc_entries]
  intro _ _
  rw [huna, hus, hps, hr1, hidle, houts]
  refine ⟨?_, r2, fun _ => ?_, fun ha hrep => ?_⟩
  · rw [stalledSince_snoc_crossing a' _ x m _ hackf hunaA houtA,
      ← TcpLayerTopHandshakeSynSentAgreedUserTimers.stalledSince_noProc inc.agreed a' hnp']
    exact r1
  · have horigin : deferredRtoOrigin a' (entries inc.log ++ [.received x m]) =
        deferredRtoOrigin a' (entries inc.log) := by
      refine TcpLayerTopInv.deferredRtoOrigin_snoc_received_keep a' _ x m ?_ ?_
      · unfold earliestOutstanding
        rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx, hp]
        simp only [hsI, hsU, hsN, hsw]
      · simp [hackf]
    rw [TcpLayerTopInv.rtoProbeSince_congr horigin
        (probeTransmissions_snoc_crossing a' _ x m _ hackf houtA),
      rtoProbeSince_none_noProc a' hnp', hprobe]
    try simp
  · have hrep' : reportsOn tcpEndpointConfig (entries inc.log) = true := by
      rw [← (TcpLayerTopHandshakeSynSentDropSpec.settings_snoc_rx tcpEndpointConfig _ x
        m).2.2.2.2.2.1]
      exact hrep
    obtain ⟨k, t, hss, hreach, hk⟩ := r4 ha hrep'
    have hklt : k < (entries inc.log).length := hss.elim (·.1) (·.1)
    have horigin : deferredRtoOrigin a' (entries inc.log ++ [.received x m]) =
        deferredRtoOrigin a' (entries inc.log) := by
      refine TcpLayerTopInv.deferredRtoOrigin_snoc_received_keep a' _ x m ?_ ?_
      · unfold earliestOutstanding
        rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx, hp]
        simp only [hsI, hsU, hsN, hsw]
      · simp [hackf]
    have heo : earliestOutstanding a' (proj (entries inc.log ++ [.received x m])) =
        earliestOutstanding a' (proj (entries inc.log)) := by
      unfold earliestOutstanding
      rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx, hp]
      simp only [hsI, hsU, hsN, hsw]
    refine ⟨k, t, ?_, ?_, ?_⟩
    · exact TcpLayerTopFrame.sameR1Stall_snoc_of_stall
        (sameStall_snoc_crossing a' _ x m _ k hackf hunaA houtA)
        (fun r mm e hp => by
          obtain ⟨rfl, -⟩ := Entry.received.inj e
          rw [hackf] at hp
          exact Bool.false_ne_true hp.1)
        heo horigin (fun _ => stalledSince_snoc_crossing a' _ x m _ hackf hunaA houtA)
        ((TcpLayerTopHandshakeSynSentAgreedRttRules.sameR1Stall_noProc inc.agreed a' hnp' _ k
          _).mp hss)
    · rw [TcpLayerTopHandshakeUserTrace.take_snoc_le _ _ (Nat.le_of_lt hklt),
        ← TcpLayerTopHandshakeSynSentAgreedUserTimers.reached_noProc inc.agreed a'
          (TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take hnp' k),
        ← TcpLayerTopHandshakeSynSentAgreedUserTimers.thresholds_noProc tcpEndpointConfig
          inc.agreed a' (TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take hnp' k)]
      exact hreach
    · rw [TcpLayerTopHandshakeUserTrace.getElem?_snoc_lt hklt]
      exact hk

end

/-! ## The native crossing run -/

open TcpLayerTopHandshakeSynSentEstFacts (agreeTs)

theorem agreeTs_karn_eta {B E : Type} (o : Bool) (x : conn.Conn B E) (st : Option (U32 × U32))
    {k : conn.KarnRtt} (h : x.incarnation.karn = k) :
    (agreeTs o x st).2.2.1 = { k with active := (agreeTs o x st).2.2.1.active } := by
  subst h
  unfold agreeTs
  cases o <;> rcases st with _ | ⟨_, _⟩ <;> rfl

theorem agreeTs_karn_imp {B E : Type} (o : Bool) (x : conn.Conn B E) (st : Option (U32 × U32))
    (h : (agreeTs o x st).2.2.1.active = true) : x.incarnation.karn.active = true := by
  rw [TcpLayerTopHandshakeSynSentEstFacts.agreeTs_karn_active] at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem agreeTs_karn_off {B E : Type} (o : Bool) (x : conn.Conn B E) (st : Option (U32 × U32))
    (h : (agreeTs o x st).2.1 = .Off) :
    (agreeTs o x st).2.2.1.active = x.incarnation.karn.active := by
  unfold agreeTs at h ⊢
  cases o <;> rcases st with _ | ⟨_, _⟩ <;> first | rfl | simp at h

theorem agreeTs_stamps_of_active {B E : Type} (o : Bool) (x : conn.Conn B E)
    (st : Option (U32 × U32)) (h : (agreeTs o x st).2.2.1.active = true) :
    (agreeTs o x st).2.1 = .Off := by
  unfold agreeTs at h ⊢
  cases o <;> rcases st with _ | ⟨_, _⟩ <;> simp_all

theorem stamps_ite_of (p : Prop) [Decidable p] (t e : conn.Agreed) {s : conn.Stamps}
    (ht : t.stamps = e.stamps) (h : e.stamps = s) : (if p then t else e).stamps = s := by
  split
  · exact ht.trans h
  · exact h

theorem agreeTs_ts_on {B E : Type} (o : Bool) (x : conn.Conn B E) (st : Option (U32 × U32))
    (h : (agreeTs o x st).2.1 = .On) :
    ∃ p, st = some p ∧ (agreeTs o x st).1 = p.1 ∧ (agreeTs o x st).2.2.2.ts_recent_at = x.now := by
  unfold agreeTs at h ⊢
  cases o <;> rcases st with _ | ⟨a, b⟩ <;> first | exact ⟨(a, b), rfl, rfl, rfl⟩ | simp at h

theorem stamps_of_ite (p : Prop) [Decidable p] (t e : conn.Agreed) {s : conn.Stamps}
    (h : (if p then t else e).stamps = s) (ht : t.stamps = e.stamps) : e.stamps = s := by
  split at h
  · exact ht.symm.trans h
  · exact h

theorem ite_ecn_on (p : Prop) [Decidable p] (t e : conn.Agreed) (ht : t.ecn = .On)
    (he : e.ecn = .On) : (if p then t else e).ecn = .On := by
  split
  · exact ht
  · exact he

theorem ite_ecn_pos (p : Prop) [Decidable p] (t e : conn.Agreed) (h : p) (ht : t.ecn = .On) :
    (if p then t else e).ecn = .On := by
  split
  · exact ht
  · contradiction

/-- The parts of the row a crossing `<SYN>` leaves that the five fields read
against the SYN-SENT row (RFC 9293 section 3.10.7.3; `heard` restarts the
keep-alive clocks, RFC 9293 section 3.8.4; `agree` takes TS.Recent from the
SYN and stops Karn's measurement when Timestamps go on, RFC 7323 sections 3.2
and 4.1; ECN goes on for an ECN-setup SYN, RFC 3168 section 6.1.1). -/
theorem crossing_sync_native {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14)
    (hst : row.incarnation.state = .SynSent) (after : conn.Conn B E)
    (harr : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack_perm
      seg bytes shift = ok (.None, after)) :
    (row.incarnation.idle = .Off →
      after.incarnation.probes_unanswered = row.incarnation.probes_unanswered) ∧
    (row.incarnation.idle = .On → after.incarnation.probes_unanswered = 0#u8 ∧
      after.incarnation.last_heard = clock ∧ after.incarnation.keep_alive_from = clock) ∧
    after.incarnation.last_ack_sent = after.incarnation.recv.next ∧
    after.incarnation.karn =
      { row.incarnation.karn with active := after.incarnation.karn.active } ∧
    (after.incarnation.karn.active = true → row.incarnation.karn.active = true) ∧
    (after.incarnation.agreed.stamps = .Off →
      after.incarnation.karn.active = row.incarnation.karn.active) ∧
    (after.incarnation.agreed.stamps = .On → ∃ p, seg.stamps = some p ∧
      after.incarnation.ts_recent = p.1 ∧ after.incarnation.recv_cold.ts_recent_at = clock) ∧
    (row.incarnation.agreed.ecn = .On → after.incarnation.agreed.ecn = .On) ∧
    (row.incarnation.ecn.enabled = .On → ((seg.flags &&& arrive.ECE) != 0#u8) = true →
      ((seg.flags &&& arrive.CWR) != 0#u8) = true → after.incarnation.agreed.ecn = .On) ∧
    (after.incarnation.karn.active = true → after.incarnation.agreed.stamps = .Off) := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, -, harr'⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
  rw [harr] at harr'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj harr')
  obtain ⟨d, hd, hoffH, honH⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
    { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [hheard] at hd
  have hcd := TcpLayerArrive.ok_inj hd
  have hc1 : c1.incarnation.karn = row.incarnation.karn ∧ c1.incarnation.ecn = row.incarnation.ecn ∧
      c1.incarnation.agreed = row.incarnation.agreed ∧
      c1.incarnation.state = row.incarnation.state ∧ c1.now = clock := by
    cases hid : row.incarnation.idle with
    | Off =>
      have e := hoffH hid
      subst hcd
      subst e
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | On =>
      obtain ⟨tm, e, -⟩ := honH hid
      subst hcd
      subst e
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hpOff : row.incarnation.idle = .Off →
      c1.incarnation.probes_unanswered = row.incarnation.probes_unanswered := by
    intro hid
    have e := hoffH hid
    subst hcd
    subst e
    rfl
  have hpOn : row.incarnation.idle = .On → c1.incarnation.probes_unanswered = 0#u8 ∧
      c1.incarnation.last_heard = clock ∧ c1.incarnation.keep_alive_from = clock := by
    intro hid
    obtain ⟨tm, e, -⟩ := honH hid
    subst hcd
    subst e
    exact ⟨rfl, rfl, rfl⟩
  generalize hX : ({ c1 with
      incarnation :=
        { c1.incarnation with
          last_ack_sent := nxt
          recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
          recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } } : conn.Conn B E) = X
    at hagree
  have hXst : X.incarnation.state = .SynSent := by subst hX; exact hc1.2.2.2.1.trans hst
  have hXk : X.incarnation.karn = row.incarnation.karn := by subst hX; exact hc1.1
  have hXe : X.incarnation.ecn = row.incarnation.ecn := by subst hX; exact hc1.2.1
  have hXa : X.incarnation.agreed = row.incarnation.agreed := by subst hX; exact hc1.2.2.1
  have hXn : X.now = clock := by subst hX; exact hc1.2.2.2.2
  have hXl : X.incarnation.last_ack_sent = X.incarnation.recv.next := by subst hX; rfl
  have hXpOff : row.incarnation.idle = .Off →
      X.incarnation.probes_unanswered = row.incarnation.probes_unanswered := by
    subst hX; exact hpOff
  have hXpOn : row.incarnation.idle = .On → X.incarnation.probes_unanswered = 0#u8 ∧
      X.incarnation.last_heard = clock ∧ X.incarnation.keep_alive_from = clock := by
    subst hX; exact hpOn
  obtain ⟨_, _, _, _, -, -, -, hc2, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.agree_synSent_shape bR bM eR eM X mss ws seg.stamps
      sack_perm shift c2 _ hXst rfl hagree
  subst hc2
  refine ⟨hXpOff, hXpOn, hXl,
    agreeTs_karn_eta (TcpLayerUser.connSynTimestampOffer X) X seg.stamps hXk,
    fun ha => ?_, fun hoffS => ?_, fun hon => ?_, fun he => ?_, fun hen hece hcwr => ?_,
    fun ha => ?_⟩
  · rw [← hXk]
    exact agreeTs_karn_imp (TcpLayerUser.connSynTimestampOffer X) X seg.stamps ha
  · have e := stamps_of_ite _ _ _ hoffS (by rfl)
    rw [← hXk]
    exact agreeTs_karn_off (TcpLayerUser.connSynTimestampOffer X) X seg.stamps e
  · have e := stamps_of_ite _ _ _ hon (by rfl)
    obtain ⟨p, hp, h1, h2⟩ := agreeTs_ts_on (TcpLayerUser.connSynTimestampOffer X) X seg.stamps e
    exact ⟨p, hp, h1, h2.trans hXn⟩
  · exact ite_ecn_on _ _ _ (by rfl) (by
      show X.incarnation.agreed.ecn = _
      rw [hXa]
      exact he)
  · exact ite_ecn_pos _ _ _ (by
      unfold TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup
      show ((match X.incarnation.ecn.enabled with | .On => true | .Off => false) &&
        ((seg.flags &&& arrive.ECE) != 0#u8) && ((seg.flags &&& arrive.CWR) != 0#u8)) = true
      rw [hXe, hen, hece, hcwr]
      try rfl) (by rfl)
  · refine stamps_ite_of _ _ _ (by rfl) ?_
    exact agreeTs_stamps_of_active (TcpLayerUser.connSynTimestampOffer X) X seg.stamps ha

end TcpLayerTopHandshakeSynSentCrossingSync

#print axioms TcpLayerTopHandshakeSynSentCrossingSync.foldl_inv
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.peerSyns_noProc
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.ecnMayMark_noProc
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.rtoProbeSince_none_noProc
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.stalledSince_snoc_crossing
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.probeTransmissions_snoc_crossing
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.sameStall_snoc_crossing
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.crossing_hclose
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.crossing_ts_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.crossing_ecn_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.crossing_alive_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.crossing_karn_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.crossing_retrans_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.agreeTs_karn_eta
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.agreeTs_karn_imp
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.agreeTs_karn_off
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.agreeTs_ts_on
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.stamps_of_ite
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.ite_ecn_on
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.ite_ecn_pos
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native
