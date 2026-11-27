import TcpLayerTopDataKept
import TcpProtoSpec.ResetProgress

/-! # Frozen protocol-level reclaim/abort reset & close lemmas (`TcpLayerTopDataReclaimCore`)

Builds the clean protocol-level ingredients for finishing any live TCP incarnation
at time `t` using only `Own` events (`Entry.reclaimed t`, optional bare `<RST>`
when `abortMayRst = true`, `.wire (.closed t c)`, and `.report t ...`):
* `abortRstSeg`, `abortRstTx`, `abortRstTx_encodes`, `abortRst_sendRules`, `abortRst_sendOk`
* `ackDeadlinesOk_snoc_noRx_lt`: appending any non-`received` event at time `t` preserves
  `AckDeadlinesOk` whenever every unacked arrival `rx` satisfies `t < rx.t + ackDelayMs`.
* `validTrace_snoc_abortRst`: appending `.sent (abortRstTx ...)` preserves `ValidTrace`.
* `validFinishedTrace_snoc_closed`: appending `.closed t c` achieves `ValidFinishedTrace`
  and `ended = true`.
-/

open TcpProtoSpec TcpProtoSpec.Progress TcpProtoSpec.ResetProgress TcpProtoSpec.WireRoundTrip
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataReclaimCore

/-! ## Bare abort `<SEQ=seq><CTL=RST>` segment and `SendOk` -/

def abortRstSeg (srcPort dstPort : UInt16) (seq : UInt32) : Segment :=
  { header :=
      { srcPort := srcPort, dstPort := dstPort, seq := seq, ack := 0,
        dataOffset := 5, reserved := 0,
        flags := { cwr := false, ece := false, urg := false, ack := false, psh := false,
                   rst := true, syn := false, fin := false },
        window := 0, checksum := 0, urgent := 0 },
    options := [], data := [] }

def abortRstTx (net : Network) (srcPort dstPort : UInt16) (seq : UInt32) (t : Nat) : Tx :=
  { t := t, bytes := encode net (abortRstSeg srcPort dstPort seq),
    seg := sent net (abortRstSeg srcPort dstPort seq), ect := false,
    loc := { rcvWnd := 0, ipOptionSize := 0, sndUp := none, held := fun _ => false } }

theorem abortRstTx_length (net : Network) (sp dp : UInt16) (seq : UInt32) (t : Nat) :
    (abortRstTx net sp dp seq t).bytes.length = 20 := by
  simp [abortRstTx, encode, abortRstSeg, optionAreaOf, optionBytes]

theorem abortRstTx_encodes (net : Network) (sp dp : UInt16) (seq : UInt32) (t : Nat) :
    Encodes net (abortRstTx net sp dp seq t).seg (abortRstTx net sp dp seq t).bytes :=
  encode_encodes net (abortRstSeg sp dp seq)
    ⟨by simp [abortRstSeg], by simp [abortRstSeg, optionAreaOf, optionBytes]⟩
    (by cases net <;> simp [abortRstSeg, optionAreaOf, optionBytes, maxSegmentLen])

theorem abortRstTx_seg (net : Network) (sp dp : UInt16) (seq : UInt32) (t : Nat) :
    (abortRstTx net sp dp seq t).seg.header.flags =
      { cwr := false, ece := false, urg := false, ack := false, psh := false,
        rst := true, syn := false, fin := false } ∧
    (abortRstTx net sp dp seq t).seg.options = [] ∧
    (abortRstTx net sp dp seq t).seg.data = [] ∧
    (abortRstTx net sp dp seq t).seg.header.window = 0 ∧
    (abortRstTx net sp dp seq t).seg.header.srcPort = sp ∧
    (abortRstTx net sp dp seq t).seg.header.dstPort = dp ∧
    (abortRstTx net sp dp seq t).seg.header.seq = seq ∧
    (abortRstTx net sp dp seq t).seg.header.ack = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem abortRst_sendRules (cfg : LocalConfig) (a : Agreed) (p : List Event)
    (net : Network) (sp dp : UInt16) (t : Nat)
    (hab : abortMayRst a p = true) :
    SendRules net cfg a p (abortRstTx net sp dp (sndState a p).nxt t) := by
  obtain ⟨hf, hopt, hdata, hwin, _, _, hseq, _⟩ := abortRstTx_seg net sp dp (sndState a p).nxt t
  have hloc : (abortRstTx net sp dp (sndState a p).nxt t).loc =
      { rcvWnd := 0, ipOptionSize := 0, sndUp := none, held := fun _ => false } := rfl
  have hect : (abortRstTx net sp dp (sndState a p).nxt t).ect = false := rfl
  unfold SendRules
  cases ho : owedReplies a p <;>
    simp [hf, hopt, hdata, hwin, hseq, hloc, hect, hab, Segment.mssValues, Segment.wsValues,
      Segment.tsValues, Segment.sackValues, Segment.hasSackPermitted, Segment.isSynAck,
      Segment.isEcnSetupSynAck, SendSequenceOk, DataWindowOk, OfferedEdgeOk, keepAliveForm, newData]

theorem abortRst_sendOk {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {p : List Event}
    (sp dp : UInt16) (t : Nat)
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hab : abortMayRst a p = true) :
    SendOk net (cfgOf secret) a p (abortRstTx net sp dp (sndState a p).nxt t) := by
  have hlen := abortRstTx_length net sp dp (sndState a p).nxt t
  have hpl : fixedHeaderLen ≤ pathLimit ((cfgOf secret).pathVersion net.version) p := by
    apply pathLimit_ge _ _ hv.2.2.2.2.1
    intro e he t0 n hn
    obtain ⟨q, hq⟩ := withPrefixAux_mem [] p e he
    have hev := hv.2.2.2.2.2.2.2.2.2.2 (q, e) hq
    rcases hn with rfl | rfl <;> exact hev.2.2.2.2.2.2.1
  have hmax : 20 ≤ maxSegmentLen net := by cases net <;> simp [maxSegmentLen]
  refine ⟨abortRstTx_encodes net sp dp _ t, abortRst_sendRules _ a p net sp dp t hab,
    ?_, ?_, ?_, ?_⟩
  · intro _ _
    refine ⟨rfl, ?_⟩
    change (abortRstTx net sp dp (sndState a p).nxt t).bytes.length + 0 ≤
      pathLimit ((cfgOf secret).pathVersion net.version) p
    rw [hlen]
    exact hpl
  · change (abortRstTx net sp dp (sndState a p).nxt t).bytes.length + 0 ≤ maxSegmentLen net
    rw [hlen]
    exact hmax
  · change (abortRstTx net sp dp (sndState a p).nxt t).bytes.length + 0 ≤
      pathLimit ((cfgOf secret).pathVersion net.version) p
    rw [hlen]
    exact hpl
  · unfold SegmentSizeOk
    rw [(abortRstTx_seg net sp dp _ t).2.2.1]
    exact Nat.zero_le _

/-! ## `AckDeadlinesOk` and `ValidTrace` preservation for non-arrival events at time `t` -/

/-- Appending any non-`received` event at time `t` preserves `AckDeadlinesOk`
whenever every unacked past arrival still has `t < rx.t + ackDelayMs`. -/
theorem ackDeadlinesOk_snoc_noRx_lt {e : Event} (he : e.rx? = none) (a : Agreed) (p : List Event)
    (hdead : AckDeadlinesOk a p)
    (hfresh : ∀ i r, p[i]? = some (.received r) → needsAck a (p.take i) r = true →
      r.t + ackDelayMs ≤ e.time →
      ∃ k tx, i < k ∧ k < p.length ∧ p[k]? = some (.sent tx) ∧ tx.t < r.t + ackDelayMs ∧
        acksRx a (p.take i) r tx = true) :
    AckDeadlinesOk a (p ++ [e]) := by
  intro i j r hij hi hn ⟨x, hx, hlate⟩
  have hilen : i < p.length := by
    have := (List.getElem?_eq_some_iff.1 hi).1
    simp only [List.length_append, List.length_singleton] at this
    rcases Nat.lt_or_ge i p.length with h' | h'
    · exact h'
    · exfalso
      have hi' : i = p.length := by omega
      subst hi'
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp [Event.rx?] at he
  have hi' : p[i]? = some (.received r) := by rwa [List.getElem?_append_left hilen] at hi
  have htake : (p ++ [e]).take i = p.take i := List.take_append_of_le_length (Nat.le_of_lt hilen)
  rw [htake] at hn ⊢
  rcases Nat.lt_or_ge j p.length with hj | hj
  · rw [List.getElem?_append_left hj] at hx
    obtain ⟨k, tx, hik, hkj, hk, htime, hacks⟩ := hdead i j r hij hi' hn ⟨x, hx, hlate⟩
    exact ⟨k, tx, hik, hkj, by rw [List.getElem?_append_left (by omega)]; exact hk, htime, hacks⟩
  · have hjl : j = p.length := by
      have := (List.getElem?_eq_some_iff.1 hx).1
      simp only [List.length_append, List.length_singleton] at this
      omega
    subst hjl
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hx
    subst hx
    obtain ⟨k, tx, hik, hkl, hk, htime, hacks⟩ := hfresh i r hi' hn hlate
    exact ⟨k, tx, hik, hkl, by rw [List.getElem?_append_left hkl]; exact hk, htime, hacks⟩

theorem agreedOk_of_validUntimed {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} {p : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a p) :
    AgreedOk net.version (cfgOf secret).rcvShiftWanted p a := by
  rcases List.eq_nil_or_concat p with rfl | ⟨l, x, h⟩
  · simp [AgreedOk, peerSyn, handshakeSeen, rxs]
  · rw [List.concat_eq_append] at h; subst h
    have := hv.2.2.2.2.2.2.2.2.2.2 (l, x) (by rw [withPrefix_append]; simp)
    exact this.1

theorem validTraceUntimed_snoc_abortRst {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {sp dp : UInt16} {t : Nat}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hend : ended p = false)
    (_haw : awaitingRstClose p = false)
    (hpa : pendingAbort a p = false)
    (hab : abortMayRst a p = true)
    (hports : ∀ ep ∈ p.filterMap (fun e => match e with
      | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), ep = (sp, dp))
    (htime : ∀ last, p.getLast? = some last → last.time ≤ t) :
    let tx := abortRstTx net sp dp (sndState a p).nxt t
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.sent tx]) := by
  intro tx
  have hseg := abortRstTx_seg net sp dp (sndState a p).nxt t
  change tx.seg.header.flags = _ ∧ tx.seg.options = [] ∧ tx.seg.data = [] ∧
    tx.seg.header.window = 0 ∧ tx.seg.header.srcPort = sp ∧ tx.seg.header.dstPort = dp ∧
    tx.seg.header.seq = (sndState a p).nxt ∧ tx.seg.header.ack = 0 at hseg
  obtain ⟨hf, hopt, hdata, hwin, hsp, hdp, hseq, _⟩ := hseg
  have hrst : tx.seg.header.flags.rst = true := by rw [hf]
  have hsyn : tx.seg.isSyn = false := by simp [Segment.isSyn, hf]
  have hini : tx.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, hf]
  have htxs : txs (p ++ [.sent tx]) = txs p ++ [tx] := by simp [txs, List.filterMap_append, Event.tx?]
  have hrxs : rxs (p ++ [.sent tx]) = rxs p := by simp [rxs, List.filterMap_append, Event.rx?]
  have hsyns : ourSyns (p ++ [.sent tx]) = ourSyns p := by simp [ourSyns, htxs, hsyn]
  have hpsyn : peerSyn (p ++ [.sent tx]) = peerSyn p := by simp [peerSyn, hrxs]
  have hpsyns : peerSyns (p ++ [.sent tx]) = peerSyns p := by
    unfold peerSyns; rw [hrxs, withPrefix_append, List.findSome?_append]; simp
  have hcross : crossingAckSeen (p ++ [.sent tx]) = crossingAckSeen p := by
    unfold crossingAckSeen; rw [htxs, hrxs, List.find?_append]
    simp only [List.find?_cons, hini, List.find?_nil]
    cases (txs p).find? (·.seg.isInitialSyn) with
    | none => rfl
    | some ours => simp [List.filter_append, hsyn]
  have hag : AgreedOk net.version (cfgOf secret).rcvShiftWanted (p ++ [.sent tx]) a := by
    have hag0 := agreedOk_of_validUntimed hv
    unfold AgreedOk handshakeSeen crossingSyns windowScaleSeen crossingOptionsSettled at hag0 ⊢
    rw [hpsyn, hpsyns, hsyns, hcross, hrxs]
    exact hag0
  have hsnd : sndState a (p ++ [.sent tx]) = sndState a p := sndState_rst hrst p a
  have hacks : acksSpent a (p ++ [.sent tx]) = acksSpent a p := by
    unfold acksSpent; rw [withPrefix_append, List.filter_append]
    simp [bareAck, hrst]
  have hbytes : bytesSent (p ++ [.sent tx]) = bytesSent p := by
    funext t'
    simp only [bytesSent, htxs, List.filter_append, List.map_append, List.sum_append,
      List.filter_cons, List.filter_nil]
    split <;> simp [hdata]
  have hab_parts : synced a p = true ∧ closing a p = false ∧ lastAck a p = false ∧ timeWait a p = false := by
    unfold abortMayRst at hab
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hab
    exact ⟨hab.1.1.1, hab.1.1.2, hab.1.2, hab.2⟩
  rcases hv with ⟨hPorts, hm1, hm2, hCap, hp1, hp2, hTimes, hTsClk, hIsnClk, hAckCnt, hEvs⟩
  refine ⟨?_, hm1, hm2, ?_, hp1, hp2, timesOk_snoc p (.sent tx) hTimes htime, ?_, ?_, ?_, ?_⟩
  · unfold ConnectionPortsOk at hPorts ⊢
    rw [List.filterMap_append]
    simp only [List.filterMap_cons, List.filterMap_nil, hsp, hdp]
    intro x hx y hy
    rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
    · exact hPorts x hx y hy
    · simp only [List.mem_singleton] at hy; subst hy; exact hports x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact (hports y hy).symm
    · simp only [List.mem_singleton] at hx hy; rw [hx, hy]
  · intro cap hcap; rw [hsnd]; exact hCap cap hcap
  · intro hts; rw [hbytes]
    apply hTsClk
    rw [htxs, List.any_append] at hts
    rcases Bool.or_eq_true_iff.mp hts with h1 | h2
    · exact h1
    · simp only [Segment.tsValues, List.any_cons, List.any_nil, Bool.or_false,
        List.any_eq_true, List.mem_filterMap] at h2
      rcases h2 with ⟨_, ⟨x, hx, _⟩, _⟩
      rw [hopt] at hx; cases hx
  · rw [hsyns]; exact hIsnClk
  · refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n ≤ p.length
      · rw [List.take_append_of_le_length hn]; exact hAckCnt.1 n
      · have hge : (p ++ [Event.sent tx]).length ≤ n := by simp; omega
        rw [List.take_of_length_le hge, hacks, hrxs]
        have := hAckCnt.1 p.length; rwa [List.take_length] at this
    · intro pe hpe
      rw [withPrefix_append, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with hpe | rfl
      · exact hAckCnt.2 pe hpe
      · intro hba; simp [bareAck, hrst] at hba
  · intro pe hpe
    rw [withPrefix_append, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with hpe | rfl
    · exact hEvs pe hpe
    · refine ⟨hag, hend, (fun _ => ⟨tx, rfl⟩), (fun h => by rw [hpa] at h; cases h),
        (fun hl => by rw [hab_parts.2.2.1] at hl; cases hl),
        (fun ht => by rw [hab_parts.2.2.2] at ht; cases ht),
        abortRst_sendOk sp dp t ⟨hPorts, hm1, hm2, hCap, hp1, hp2, hTimes, hTsClk, hIsnClk, hAckCnt, hEvs⟩ hab⟩

theorem validTraceUntimed_snoc_closed {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {t : Nat} {c : CloseCause}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hend : ended p = false)
    (haw : awaitingRstClose p = false)
    (hpa : pendingAbort a p = true → c = .abort)
    (hla : lastAck a p = true → ourFinAcked a p = true → c = .finished)
    (htw : timeWait a p = true → twAnchor a p + 2 * mslMs ≤ t → c = .timeWaitDone)
    (hclose : CloseOk a p t c)
    (htime : ∀ last, p.getLast? = some last → last.time ≤ t) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.closed t c]) := by
  have hq : Quiet (.closed t c) := ⟨rfl, rfl⟩
  have hag : AgreedOk net.version (cfgOf secret).rcvShiftWanted (p ++ [.closed t c]) a :=
    (agreedOk_quiet hq p _ _ _).mpr (agreedOk_of_validUntimed hv)
  rcases hv with ⟨hPorts, hm1, hm2, hCap, hp1, hp2, hTimes, hTsClk, hIsnClk, hAckCnt, hEvs⟩
  refine ⟨(portsOk_quiet hq p).mpr hPorts, hm1, hm2, ?_, hp1, hp2,
    timesOk_snoc p (.closed t c) hTimes htime, ?_, ?_, ?_, ?_⟩
  · intro cap hcap; rw [sndState_quiet hq]; exact hCap cap hcap
  · rw [txs_quiet hq, bytesSent_quiet hq]; exact hTsClk
  · rw [ourSyns_quiet hq]; exact hIsnClk
  · refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n ≤ p.length
      · rw [List.take_append_of_le_length hn]; exact hAckCnt.1 n
      · have hge : (p ++ [Event.closed t c]).length ≤ n := by simp; omega
        rw [List.take_of_length_le hge, acksSpent_quiet hq, rxs_quiet hq]
        have := hAckCnt.1 p.length; rwa [List.take_length] at this
    · intro pe hpe
      rw [withPrefix_append, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with hpe | rfl
      · exact hAckCnt.2 pe hpe
      · trivial
  · intro pe hpe
    rw [withPrefix_append, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with hpe | rfl
    · exact hEvs pe hpe
    · refine ⟨hag, hend, (fun h => by rw [haw] at h; cases h),
        (fun h => ⟨t, by rw [hpa h]⟩),
        (fun h1 h2 => ⟨t, by rw [hla h1 h2]⟩),
        (fun h1 h2 => ⟨t, by rw [htw h1 h2]⟩), hclose⟩

theorem validFinishedTrace_snoc_closed {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {t : Nat} {c : CloseCause}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hdead : AckDeadlinesOk a p)
    (hend : ended p = false)
    (haw : awaitingRstClose p = false)
    (hpa : pendingAbort a p = true → c = .abort)
    (hla : lastAck a p = true → ourFinAcked a p = true → c = .finished)
    (htw : timeWait a p = true → twAnchor a p + 2 * mslMs ≤ t → c = .timeWaitDone)
    (hclose : CloseOk a p t c)
    (htime : ∀ last, p.getLast? = some last → last.time ≤ t)
    (hfresh : ∀ i r, p[i]? = some (.received r) → needsAck a (p.take i) r = true →
      r.t + ackDelayMs ≤ t →
      ∃ k tx, i < k ∧ k < p.length ∧ p[k]? = some (.sent tx) ∧ tx.t < r.t + ackDelayMs ∧
        acksRx a (p.take i) r tx = true) :
    ValidFinishedTrace cfgOf secret net tolPpm a (p ++ [.closed t c]) := by
  have hv_u := validTraceUntimed_snoc_closed hv hend haw hpa hla htw hclose htime
  have hdead' := ackDeadlinesOk_snoc_noRx_lt (e := .closed t c) rfl a p hdead hfresh
  have hvalid : ValidTrace cfgOf secret net tolPpm a (p ++ [.closed t c]) :=
    ⟨hv_u.1, hv_u.2.1, hv_u.2.2.1, hv_u.2.2.2.1, hv_u.2.2.2.2.1, hv_u.2.2.2.2.2.1,
     hv_u.2.2.2.2.2.2.1, hv_u.2.2.2.2.2.2.2.1, hv_u.2.2.2.2.2.2.2.2.1, hdead',
     hv_u.2.2.2.2.2.2.2.2.2.1, hv_u.2.2.2.2.2.2.2.2.2.2⟩
  have hend' : ended (p ++ [.closed t c]) = true := by
    rw [ended_append]; simp
  refine ⟨hvalid, ?_, ?_, ?_, fun _ => hend'⟩
  · rw [owedReplies_append]; rfl
  · simp [pendingAbort]
  · intro i r hi hn
    have hlti : i < p.length := by
      have h1 := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_append, List.length_singleton] at h1
      by_contra hge
      have heq : i = p.length := by omega
      subst heq; simp at hi
    rw [List.getElem?_append_left hlti] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlti)] at hn ⊢
    by_cases hle : r.t + ackDelayMs ≤ t
    · obtain ⟨k, tx, hik, hkl, hk, htk, hacks⟩ := hfresh i r hi hn hle
      exact Or.inl ⟨k, tx, hik, by rw [List.getElem?_append_left hkl]; exact hk, htk, hacks⟩
    · refine Or.inr ⟨p.length, .closed t c, hlti, ?_, by simp [Event.time]; omega, ?_⟩
      · simp
      · have hlen : (p ++ [Event.closed t c]).length = p.length + 1 := by simp
        rw [List.take_of_length_le (by omega)]
        exact hend'

#print axioms abortRstTx_encodes
#print axioms abortRst_sendOk
#print axioms ackDeadlinesOk_snoc_noRx_lt
#print axioms validTraceUntimed_snoc_abortRst
#print axioms validTraceUntimed_snoc_closed
#print axioms validFinishedTrace_snoc_closed

end TcpLayerTopDataReclaimCore
