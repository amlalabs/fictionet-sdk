import TcpLayerTopHandshakeReclaim

/-! # The reset a bad ACK owes, against `rfc/tcp`

RFC 9293 §3.10.7.3 (SYN-SENT, first check) and §3.10.7.4 (SYN-RECEIVED,
fifth check): an arriving segment whose acknowledgment is not acceptable is
answered with `<SEQ=SEG.ACK><CTL=RST>` ("form a reset segment
<SEQ=SEG.ACK><CTL=RST> and send it"). In `rfc/tcp` the arrival is
`RxAction.replyRst`, which owes `Reply.rst SEG`, and the reset is the `.sent`
that answers it (`ReplyOk ... (.rst SEG)` = `RstFormOk`).

Pure `TcpProtoSpec` (no Aeneas, no `TcpLayerTopInv`):
* `replyRstTx`: the reset segment for an arriving segment `sIn` with ACK set,
  as a `Tx` (`WireRoundTrip.encode`).
* `rstFormOk_replyRst`: it has the form `RstFormOk sIn` requires.
* `validTraceUntimed_snoc_replyRst`: `ValidTraceUntimed` across `p ++ [.sent tx]`
  when `.rst sIn` is owed after `p` behind replies that are not resets (RFC 9293
  §3.10.7.4 fifth check; the reset answers it and the others stay owed in order).
* `owedReplies_snoc_replyRst`, `pendingAbort_snoc_replyRst`,
  `sndState_snoc_replyRst`, `ended_snoc_replyRst`: what the reset changes.
-/

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvRstRfc

/-! ## The reset segment -/

/-- The options of the reset: a Timestamps option `<TSval=0, TSecr=e>` when the
arriving segment carried TSval `e` (RFC 7323 §4.2), else none. -/
def rstOpts : Option UInt32 → List TcpOption
  | none => []
  | some e => [.timestamps 0 e]

/-- `<SEQ=SEG.ACK><CTL=RST>` for the arriving segment `sIn`, ports swapped,
the options `rstOpts stamp`, no data, zero window and urgent pointer. -/
def replyRstBase (sIn : Segment) (stamp : Option UInt32) : Segment where
  header :=
    { srcPort := sIn.header.dstPort
      dstPort := sIn.header.srcPort
      seq := sIn.header.ack
      ack := 0
      dataOffset := 5
      reserved := 0
      flags := Flags.ofNat 4
      window := 0
      checksum := 0
      urgent := 0 }
  options := rstOpts stamp
  data := []

/-- The octets of the reset: the fixed header and its option area. -/
def rstLen (stamp : Option UInt32) : Nat :=
  20 + (WireRoundTrip.optionAreaOf (rstOpts stamp)).length

theorem rstLen_none : rstLen none = fixedHeaderLen := by
  simp [rstLen, rstOpts, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes, fixedHeaderLen]

theorem rstLen_le (stamp : Option UInt32) : rstLen stamp ≤ fixedHeaderLen + 12 := by
  cases stamp <;>
    simp [rstLen, rstOpts, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes,
      WireRoundTrip.encodeOption, WireRoundTrip.be4, fixedHeaderLen]

theorem fixedHeaderLen_le_rstLen (stamp : Option UInt32) : fixedHeaderLen ≤ rstLen stamp := by
  simp [rstLen, fixedHeaderLen]

/-- The reset as sent at time `t`, encoded for `net`. `held` is the
out-of-order queue the connection keeps (`SendLocal.held`). -/
def replyRstTx (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) : Tx where
  t := t
  seg := WireRoundTrip.sent net (replyRstBase sIn stamp)
  bytes := WireRoundTrip.encode net (replyRstBase sIn stamp)
  loc :=
    { mmsS := rstLen stamp
      ipOptionSize := 0
      rcvWnd := 0
      held := held
      sndUp := none }
  ect := false
  dontFragment := true

theorem replyRstTx_bytes_length (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) :
    (replyRstTx net sIn t stamp held).bytes.length = rstLen stamp := by
  simp [replyRstTx, WireRoundTrip.encode, WireRoundTrip.headerBytes_length, replyRstBase, rstLen]

theorem replyRstTx_encodes (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) :
    Encodes net (replyRstTx net sIn t stamp held).seg (replyRstTx net sIn t stamp held).bytes := by
  apply WireRoundTrip.encode_encodes
  · cases stamp with
    | none =>
      exact ⟨(fun _ h => by simp [replyRstBase, rstOpts] at h),
        by simp [replyRstBase, rstOpts, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes]⟩
    | some e =>
      refine ⟨fun o ho => ?_, ?_⟩
      · simp only [replyRstBase, rstOpts, List.mem_singleton] at ho
        subst ho; trivial
      · simp [replyRstBase, rstOpts, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes,
          WireRoundTrip.encodeOption, WireRoundTrip.be4]
  · have h := rstLen_le stamp
    simp only [rstLen] at h
    cases net <;> simp only [replyRstBase, List.length_nil, Nat.add_zero, maxSegmentLen,
      fixedHeaderLen] at h ⊢ <;> omega

theorem replyRstTx_fields (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) :
    let s := (replyRstTx net sIn t stamp held).seg
    s.header.srcPort = sIn.header.dstPort ∧
    s.header.dstPort = sIn.header.srcPort ∧
    s.header.seq = sIn.header.ack ∧
    s.header.ack = 0 ∧
    s.header.flags = Flags.ofNat 4 ∧
    s.header.window = 0 ∧
    s.header.urgent = 0 ∧
    s.options = rstOpts stamp ∧
    s.data = [] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The reset's option lists: no MSS, Window Scale, SACK or SACK-Permitted,
and at most the one Timestamps option `<0, e>`. -/
theorem replyRstTx_opts (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) :
    let s := (replyRstTx net sIn t stamp held).seg
    s.mssValues = [] ∧ s.wsValues = [] ∧ s.sackValues = [] ∧ s.hasSackPermitted = false ∧
    (∀ q ∈ s.tsValues, q.1 = 0) := by
  cases stamp <;>
    simp [replyRstTx, WireRoundTrip.sent, replyRstBase, rstOpts, Segment.mssValues,
      Segment.wsValues, Segment.sackValues, Segment.hasSackPermitted, Segment.tsValues]

theorem replyRstTx_flags (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) :
    let f := (replyRstTx net sIn t stamp held).seg.header.flags
    f.rst = true ∧ f.syn = false ∧ f.ack = false ∧ f.fin = false ∧ f.urg = false ∧
    f.psh = false ∧ f.cwr = false ∧ f.ece = false := by
  intro f
  have hf : f = Flags.ofNat 4 := (replyRstTx_fields net sIn t stamp held).2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf]; decide
  · rw [hf]; decide
  · rw [hf]; decide
  · rw [hf]; decide
  · rw [hf]; decide
  · rw [hf]; decide
  · rw [hf]; decide
  · rw [hf]; decide

/-- The reset has the form `rfc/tcp` gives the reply to a segment with ACK set
(RFC 9293 §3.10.7.3/§3.10.7.4: `<SEQ=SEG.ACK><CTL=RST>`). -/
theorem rstFormOk_replyRst (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool)
    (hack : sIn.header.flags.ack = true) :
    RstFormOk sIn (replyRstTx net sIn t stamp held).seg := by
  obtain ⟨hsp, hdp, hseq, -, -, -, -, -, -⟩ := replyRstTx_fields net sIn t stamp held
  obtain ⟨hrst, hsyn, hack', hfin, hurg, hpsh, -, -⟩ := replyRstTx_flags net sIn t stamp held
  unfold RstFormOk
  refine ⟨hsp, hdp, hpsh, hrst, hsyn, hfin, hurg, ?_⟩
  simp only [hack, ↓reduceIte]
  exact ⟨hack', hseq⟩

/-! ## What the reset changes in the protocol log -/

section snoc

variable (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool)

theorem sndState_snoc_replyRst (a : Agreed) (p : List Event) :
    sndState a (p ++ [.sent (replyRstTx net sIn t stamp held)]) = sndState a p := by
  have hrst := (replyRstTx_flags net sIn t stamp held).1
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, sndStep, hrst, Bool.true_or, ↓reduceIte]

/-- A reset of the form `RstFormOk sIn` answers the owed `.rst sIn` behind
replies that are not resets, and leaves those replies owed in order
(RFC 9293 §3.10.7.4 fifth check; `removeAnsweredRst`). -/
theorem removeAnsweredRst_behind (s : Segment) (hf : RstFormOk sIn s) :
    ∀ (pre rest : List Reply), (∀ o, Reply.rst o ∉ pre) →
      removeAnsweredRst s (pre ++ .rst sIn :: rest) = some (pre ++ rest)
  | [], rest, _ => by simp [removeAnsweredRst, hf]
  | r :: pre, rest, hpre => by
    have ih := removeAnsweredRst_behind s hf pre rest
      (fun o ho => hpre o (List.mem_cons_of_mem _ ho))
    cases r with
    | rst o => exact absurd (List.mem_cons_self ..) (hpre o)
    | ack n => simp [removeAnsweredRst, ih]
    | ackData => simp [removeAnsweredRst, ih]
    | synAck => simp [removeAnsweredRst, ih]

theorem owedStep_sent_replyRst (a : Agreed) (p : List Event) (pre rest : List Reply)
    (hpre : ∀ o, Reply.rst o ∉ pre) (hack : sIn.header.flags.ack = true) :
    owedStep a (pre ++ .rst sIn :: rest) (p, .sent (replyRstTx net sIn t stamp held)) =
      pre ++ rest := by
  have hrst := (replyRstTx_flags net sIn t stamp held).1
  have hrm := removeAnsweredRst_behind sIn _ (rstFormOk_replyRst net sIn t stamp held hack) pre rest hpre
  simp only [owedStep, hrst, ↓reduceIte, hrm]

theorem owedReplies_snoc_replyRst (a : Agreed) (p : List Event) (pre rest : List Reply)
    (howed : owedReplies a p = pre ++ .rst sIn :: rest) (hpre : ∀ o, Reply.rst o ∉ pre)
    (hack : sIn.header.flags.ack = true) :
    owedReplies a (p ++ [.sent (replyRstTx net sIn t stamp held)]) = pre ++ rest := by
  unfold owedReplies at howed ⊢
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, howed]
  exact owedStep_sent_replyRst net sIn t stamp held a p pre rest hpre hack

theorem pendingAbort_snoc_replyRst (a : Agreed) (p : List Event) (pre rest : List Reply)
    (howed : owedReplies a p = pre ++ .rst sIn :: rest) (hack : sIn.header.flags.ack = true) :
    pendingAbort a (p ++ [.sent (replyRstTx net sIn t stamp held)]) = false := by
  have hrst := (replyRstTx_flags net sIn t stamp held).1
  have hform := rstFormOk_replyRst net sIn t stamp held hack
  unfold pendingAbort
  have hgl : (p ++ [Event.sent (replyRstTx net sIn t stamp held)]).getLast? =
      some (Event.sent (replyRstTx net sIn t stamp held)) := by simp
  have hdl : (p ++ [Event.sent (replyRstTx net sIn t stamp held)]).dropLast = p := by simp
  rw [hgl, hdl]
  dsimp only
  rw [howed, hrst]
  simp [List.any_append, List.any_cons, hform]

theorem ended_snoc_replyRst (p : List Event) (hne : ended p = false)
    (hnrst : awaitingRstClose p = false) :
    ended (p ++ [.sent (replyRstTx net sIn t stamp held)]) = false := by
  have h : ended (p ++ [.sent (replyRstTx net sIn t stamp held)]) = (ended p || awaitingRstClose p) := by
    unfold ended
    rw [withPrefix_snoc, List.any_append]
    simp
  rw [h, hne, hnrst]; rfl

end snoc

/-! ## `ValidTraceUntimed` across the reset -/

private theorem mem_withPrefixAux_of_mem (e : Event) :
    ∀ (xs acc : List Event), e ∈ xs → ∃ pre, (pre, e) ∈ withPrefixAux acc xs
  | [], _, h => by cases h
  | x :: xs, acc, h => by
    rw [List.mem_cons] at h
    rcases h with rfl | hxs
    · exact ⟨acc, List.mem_cons_self ..⟩
    · obtain ⟨pre, hpre⟩ := mem_withPrefixAux_of_mem e xs (acc ++ [x]) hxs
      exact ⟨pre, List.mem_cons_of_mem _ hpre⟩

theorem pathLimit_ge_fixedHeaderLen (net : Network) (cfg : LocalConfig) (a : Agreed)
    (p : List Event) (hPl1 : fixedHeaderLen ≤ cfg.initialPathLimit)
    (hEvs : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) :
    fixedHeaderLen ≤ pathLimit cfg p := by
  unfold pathLimit
  suffices ∀ (xs : List Event) (acc : Nat), fixedHeaderLen ≤ acc →
      (∀ e ∈ xs, (∀ t n, e = .pathMtuReduced t n → fixedHeaderLen ≤ n) ∧
                 (∀ t n, e = .pathMtuConfirmed t n → fixedHeaderLen ≤ n)) →
      fixedHeaderLen ≤ xs.foldl (fun limit e =>
        match e with
        | .pathMtuReduced _ n => min limit n
        | .pathMtuConfirmed _ n => min cfg.initialPathLimit n
        | _ => limit) acc by
    refine this p cfg.initialPathLimit hPl1 (fun e he => ?_)
    obtain ⟨pre, hmem⟩ := mem_withPrefixAux_of_mem e p [] he
    have hok := (hEvs (pre, e) hmem).2.2.2.2.2.2
    exact ⟨fun t n h => by rw [h] at hok; exact hok.1,
      fun t n h => by rw [h] at hok; exact hok.1⟩
  intro xs
  induction xs with
  | nil => intro acc hacc _; exact hacc
  | cons e rest ih =>
    intro acc hacc hmem
    simp only [List.foldl_cons]
    have he := hmem e (List.mem_cons_self ..)
    have hr : ∀ e' ∈ rest, (∀ t n, e' = .pathMtuReduced t n → fixedHeaderLen ≤ n) ∧
        (∀ t n, e' = .pathMtuConfirmed t n → fixedHeaderLen ≤ n) :=
      fun e' h => hmem e' (List.mem_cons_of_mem _ h)
    cases e with
    | pathMtuReduced t n => exact ih (min acc n) (Nat.le_min.mpr ⟨hacc, he.1 t n rfl⟩) hr
    | pathMtuConfirmed t n =>
      exact ih (min cfg.initialPathLimit n) (Nat.le_min.mpr ⟨hPl1, he.2 t n rfl⟩) hr
    | _ => exact ih acc hacc hr

/-- The reset `<SEQ=SEG.ACK><CTL=RST>` answering the owed reply `.rst sIn`
(behind any replies owed before it) keeps the protocol log valid. `held`
must hold only queued octets (`SendRules`). -/
theorem validTraceUntimed_snoc_replyRst {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (p : List Event) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool)
    (pre rest : List Reply)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (ht : ∀ ev ∈ p, ev.time ≤ t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hnpab : pendingAbort a p = false)
    (hnla : ¬ (lastAck a p = true ∧ ourFinAcked a p = true))
    (hntw : ¬ (timeWait a p = true ∧ twAnchor a p + 2 * mslMs ≤ t))
    (howed : owedReplies a p = pre ++ .rst sIn :: rest)
    (hack : sIn.header.flags.ack = true)
    (hheld : ∀ y, held y = true →
      ∃ q, receiveState a p = some q ∧ y ∈ q.queued ∧ q.fin ≠ some y)
    (hports : ∀ pe ∈ p.filterMap (fun ev => match ev with
        | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
        | .received x => some (x.seg.header.dstPort, x.seg.header.srcPort)
        | _ => none),
      pe = (sIn.header.dstPort, sIn.header.srcPort))
    (hpl : rstLen stamp ≤ pathLimit (cfgOf secret) p) :
    let tx := replyRstTx net sIn t stamp held
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.sent tx]) := by
  intro tx
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed
      ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have htxf :
      tx.seg.header.srcPort = sIn.header.dstPort ∧
      tx.seg.header.dstPort = sIn.header.srcPort ∧
      tx.seg.header.seq = sIn.header.ack ∧
      tx.seg.header.ack = 0 ∧
      tx.seg.header.flags = Flags.ofNat 4 ∧
      tx.seg.header.window = 0 ∧
      tx.seg.header.urgent = 0 ∧
      tx.seg.options = rstOpts stamp ∧
      tx.seg.data = [] :=
    replyRstTx_fields net sIn t stamp held
  have hbl : tx.bytes.length = rstLen stamp := replyRstTx_bytes_length net sIn t stamp held
  obtain ⟨hmss0, hws0, hsack0, hsp0, hts0⟩ := replyRstTx_opts net sIn t stamp held
  have hle12 := rstLen_le stamp
  have hge20 := fixedHeaderLen_le_rstLen stamp
  have hflags :
      tx.seg.header.flags.rst = true ∧ tx.seg.header.flags.syn = false ∧
      tx.seg.header.flags.ack = false ∧ tx.seg.header.flags.fin = false ∧
      tx.seg.header.flags.urg = false ∧ tx.seg.header.flags.psh = false ∧
      tx.seg.header.flags.cwr = false ∧ tx.seg.header.flags.ece = false :=
    replyRstTx_flags net sIn t stamp held
  obtain ⟨hrst, hsyn, hackf, hfin, hurg, hpsh, hcwr, hece⟩ := hflags
  have hrxs : rxs (p ++ [Event.sent tx]) = rxs p := by
    simp [rxs, List.filterMap_append, Event.rx?]
  have htxs : txs (p ++ [Event.sent tx]) = txs p ++ [tx] := by
    simp [txs, List.filterMap_append, Event.tx?]
  have hoss : ourSyns (p ++ [Event.sent tx]) = ourSyns p := by
    unfold ourSyns; rw [htxs, List.map_append, List.filter_append]
    simp [Segment.isSyn, hsyn]
  have hsnd : sndState a (p ++ [Event.sent tx]) = sndState a p :=
    sndState_snoc_replyRst net sIn t stamp held a p
  have hAg' : AgreedOk net.version (cfgOf secret).rcvShiftWanted (p ++ [Event.sent tx]) a := by
    have hps : peerSyn (p ++ [Event.sent tx]) = peerSyn p := by unfold peerSyn; rw [hrxs]
    have hpss : peerSyns (p ++ [Event.sent tx]) = peerSyns p := by
      unfold peerSyns
      rw [hrxs, withPrefix_snoc, List.findSome?_append]
      simp
    have hhs : handshakeSeen (p ++ [Event.sent tx]) = handshakeSeen p := by
      unfold handshakeSeen; rw [hps, hoss]
    have hcs : crossingSyns (p ++ [Event.sent tx]) = crossingSyns p := by
      unfold crossingSyns; rw [hoss, hrxs]
    have hws : windowScaleSeen (p ++ [Event.sent tx]) = windowScaleSeen p := by
      unfold windowScaleSeen; rw [hpss, hoss]
    have hcas : crossingAckSeen (p ++ [Event.sent tx]) = crossingAckSeen p := by
      unfold crossingAckSeen
      have hfind : (txs (p ++ [Event.sent tx])).find? (·.seg.isInitialSyn) =
          (txs p).find? (·.seg.isInitialSyn) := by
        rw [htxs, List.find?_append]
        have hnis : tx.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, hsyn]
        simp [hnis]
      rw [hfind, hrxs]
      cases (txs p).find? (·.seg.isInitialSyn) with
      | none => rfl
      | some ours =>
        have hflt : (txs (p ++ [Event.sent tx])).filter
            (fun t => t.seg.isSyn && t.seg.header.seq == ours.seg.header.seq) =
            (txs p).filter (fun t => t.seg.isSyn && t.seg.header.seq == ours.seg.header.seq) := by
          rw [htxs, List.filter_append]
          simp [Segment.isSyn, hsyn]
        simp only [hflt]
    have hcos : crossingOptionsSettled (p ++ [Event.sent tx]) = crossingOptionsSettled p := by
      unfold crossingOptionsSettled; rw [hcas, hoss, hpss]
    unfold AgreedOk at hAg ⊢
    rw [hps, hhs, hpss, hoss, hcs, hws, hcos]
    exact hAg
  have hSendRules : SendRules net (cfgOf secret) a p tx := by
    unfold SendRules
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · unfold SendSequenceOk
      simp [htxf.2.2.2.2.2.2.2.2, hsyn, hfin]
    · intro _; exact ⟨hfin, hurg, hpsh⟩
    · rw [howed]
      have hform := rstFormOk_replyRst net sIn t stamp held hack
      obtain ⟨r, rs, hrs⟩ : ∃ r rs, pre ++ Reply.rst sIn :: rest = r :: rs := by
        cases pre with
        | nil => exact ⟨_, _, rfl⟩
        | cons r rs => exact ⟨_, _, rfl⟩
      rw [hrs]
      refine Or.inr (Or.inl ⟨hrst, ?_⟩)
      rw [← hrs]
      simp [List.any_append, List.any_cons]
      exact Or.inr (Or.inl hform)
    · intro h; simp [hsyn] at h
    · intro h; simp [hsyn] at h
    · intro h; simp [hsyn] at h
    · intro _ h; simp [hrst] at h
    · intro v hv; rw [hmss0] at hv; cases hv
    · intro c hc; rw [hws0] at hc; cases hc
    · simp only [hsyn, Bool.false_eq_true, ↓reduceIte, htxf.2.2.2.2.2.1]
      exact ⟨by simp [tx, replyRstTx], by simp [tx, replyRstTx]⟩
    · intro h _; simp [Segment.isSynAck, hsyn] at h
    · intro _ h; simp [hrst] at h
    · intro q hq; exact ⟨Or.inr ⟨hrst, hts0 q hq⟩, fun h => by simp [hackf] at h⟩
    · intro h; rw [hsp0] at h; cases h
    · intro bs hbs; rw [hsack0] at hbs; cases hbs
    · intro y hy; exact hheld y hy
    · intro h; simp [hrst] at h
    · intro up hup; simp [tx, replyRstTx] at hup
    · unfold DataWindowOk; simp [htxf.2.2.2.2.2.2.2.2]
    · intro h; simp [Segment.isEcnSetupSynAck, Segment.isSynAck, hsyn] at h
    · intro h; simp [tx, replyRstTx] at h
    · intro h; simp [hcwr] at h
    · intro _ _ _ hnew; simp [newData, htxf.2.2.2.2.2.2.2.2] at hnew
    · intro _ _ _; exact hcwr
    · intro _ _ h; simp [hrst] at h
    · simp [OfferedEdgeOk, hrst]
  refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
  · -- ConnectionPortsOk
    unfold ConnectionPortsOk at hPorts ⊢
    dsimp only at hPorts ⊢
    intro x hx y hy
    rw [List.filterMap_append] at hx hy
    simp only [List.filterMap_cons, List.filterMap_nil, List.mem_append, List.mem_singleton,
      htxf.1, htxf.2.1] at hx hy
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · exact hPorts x hx y hy
    · exact hports x hx
    · exact (hports y hy).symm
    · rfl
  · intro cap hc; rw [hsnd]; exact hCap cap hc
  · exact timesOk_snoc p (.sent tx) hTimes ht
  · -- TsClockOk
    intro hany
    rw [htxs, List.any_append] at hany
    have hnot : (tx.seg.tsValues.any fun q => !tx.seg.header.flags.rst || q.1 != 0) = false := by
      rw [List.any_eq_false]; intro q hq; simp [hrst, hts0 q hq]
    simp only [List.any_cons, List.any_nil, hnot, Bool.or_false] at hany
    have h1 := hTsClk hany
    have hfn : bytesSent (p ++ [Event.sent tx]) = bytesSent p := by
      funext t0
      unfold bytesSent
      rw [htxs, List.filter_append, List.map_append, List.sum_append]
      by_cases hle : tx.t ≤ t0 <;> simp [hle, htxf.2.2.2.2.2.2.2.2]
    rw [hfn]; exact h1
  · intro hne_syn; rw [hoss] at hne_syn; exact hIsn hne_syn
  · -- AckCountOk
    have hba : bareAck a p tx.seg = false := by simp [bareAck, hackf]
    refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n ≤ p.length
      · rw [take_snoc_le p _ hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.sent tx]).take n = p ++ [Event.sent tx] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, hrxs]
        have hackSpent : acksSpent a (p ++ [Event.sent tx]) = acksSpent a p := by
          unfold acksSpent
          rw [withPrefix_snoc, List.filter_append]
          simp [hba]
        rw [hackSpent]
        have := hAckCnt.1 p.length
        rwa [List.take_length] at this
    · intro pe hpe
      rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h1 | rfl
      · exact hAckCnt.2 pe h1
      · intro hch; simp [hba] at hch
  · -- EventOk
    intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h1 | rfl
    · exact hEvs pe h1
    · have hmax : rstLen stamp ≤ maxSegmentLen net := by
        have h32 : fixedHeaderLen + 12 ≤ maxSegmentLen net := by
          cases net <;> simp [fixedHeaderLen, maxSegmentLen]
        omega
      have hmms : tx.loc.mmsS = rstLen stamp := rfl
      refine ⟨hAg', hne, fun h => absurd h (by simp [hnrst]),
        fun h => absurd h (by simp [hnpab]),
        fun h1 h2 => False.elim (hnla ⟨h1, h2⟩),
        fun h1 h2 => False.elim (hntw ⟨h1, h2⟩),
        replyRstTx_encodes net sIn t stamp held,
        hSendRules, ?_, ?_, ?_, by rw [hmms]; exact hge20, by rw [hmms]; exact hmax, ?_⟩
      · intro _ _
        refine ⟨rfl, ?_⟩
        show rstLen stamp ≤ pathLimit (cfgOf secret) p ∧
          tx.bytes.length + 0 ≤ pathLimit (cfgOf secret) p
        exact ⟨hpl, by omega⟩
      · show tx.bytes.length + 0 ≤ maxSegmentLen net
        omega
      · show tx.bytes.length + 0 ≤ rstLen stamp
        omega
      · unfold SegmentSizeOk; rw [htxf.2.2.2.2.2.2.2.2]; exact Nat.zero_le _

end TcpLayerTopHandshakeSynRecvRstRfc
