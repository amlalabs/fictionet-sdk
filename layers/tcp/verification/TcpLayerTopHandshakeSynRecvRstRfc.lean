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

/-- The options of the reset: a Timestamps option `<TSval=tsval, TSecr=e>` when the
arriving segment carried TSval `e` (RFC 7323 §4.2), else none. -/
def rstOpts (stamp : Option UInt32) (tsval : UInt32 := 0) : List TcpOption :=
  match stamp with
  | none => []
  | some e => [.timestamps tsval e]

/-- `<SEQ=SEG.ACK><CTL=RST>` for the arriving segment `sIn`, ports swapped,
the options `rstOpts stamp (tsval := tsval)`, no data, zero window and urgent pointer. -/
def replyRstBase (sIn : Segment) (stamp : Option UInt32) (tsval : UInt32 := 0) : Segment where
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
  options := rstOpts stamp (tsval := tsval)
  data := []

/-- The octets of the reset: the fixed header and its option area. -/
def rstLen (stamp : Option UInt32) (tsval : UInt32 := 0) : Nat :=
  20 + (WireRoundTrip.optionAreaOf (rstOpts stamp (tsval := tsval))).length

theorem rstLen_none (tsval : UInt32 := 0) : rstLen none (tsval := tsval) = fixedHeaderLen := by
  simp [rstLen, rstOpts, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes, fixedHeaderLen]

theorem rstLen_le (stamp : Option UInt32) (tsval : UInt32 := 0) : rstLen stamp (tsval := tsval) ≤ fixedHeaderLen + 12 := by
  cases stamp <;>
    simp [rstLen, rstOpts, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes,
      WireRoundTrip.encodeOption, WireRoundTrip.be4, fixedHeaderLen]

theorem fixedHeaderLen_le_rstLen (stamp : Option UInt32) (tsval : UInt32 := 0) : fixedHeaderLen ≤ rstLen stamp (tsval := tsval) := by
  simp [rstLen, fixedHeaderLen]

/-- The reset as sent at time `t`, encoded for `net`. `held` is the
out-of-order queue the connection keeps (`SendLocal.held`). -/
def replyRstTx (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) (tsval : UInt32 := 0) : Tx where
  t := t
  seg := WireRoundTrip.sent net (replyRstBase sIn stamp (tsval := tsval))
  bytes := WireRoundTrip.encode net (replyRstBase sIn stamp (tsval := tsval))
  loc :=
    { ipOptionSize := 0
      rcvWnd := 0
      held := held
      sndUp := none }
  ect := false
  dontFragment := true

theorem replyRstTx_bytes_length (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) (tsval : UInt32 := 0) :
    (replyRstTx net sIn t stamp held (tsval := tsval)).bytes.length = rstLen stamp (tsval := tsval) := by
  simp [replyRstTx, WireRoundTrip.encode, WireRoundTrip.headerBytes_length, replyRstBase, rstLen]

theorem replyRstTx_encodes (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) (tsval : UInt32 := 0) :
    Encodes net (replyRstTx net sIn t stamp held (tsval := tsval)).seg (replyRstTx net sIn t stamp held (tsval := tsval)).bytes := by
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
  · have h := rstLen_le stamp (tsval := tsval)
    simp only [rstLen] at h
    cases net <;> simp only [replyRstBase, List.length_nil, Nat.add_zero, maxSegmentLen,
      fixedHeaderLen] at h ⊢ <;> omega

theorem replyRstTx_fields (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) (tsval : UInt32 := 0) :
    let s := (replyRstTx net sIn t stamp held (tsval := tsval)).seg
    s.header.srcPort = sIn.header.dstPort ∧
    s.header.dstPort = sIn.header.srcPort ∧
    s.header.seq = sIn.header.ack ∧
    s.header.ack = 0 ∧
    s.header.flags = Flags.ofNat 4 ∧
    s.header.window = 0 ∧
    s.header.urgent = 0 ∧
    s.options = rstOpts stamp (tsval := tsval) ∧
    s.data = [] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The reset's option lists: no MSS, Window Scale, SACK or SACK-Permitted,
and at most the one Timestamps option `<tsval, e>`. -/
theorem replyRstTx_opts (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) (tsval : UInt32 := 0) :
    let s := (replyRstTx net sIn t stamp held (tsval := tsval)).seg
    s.mssValues = [] ∧ s.wsValues = [] ∧ s.sackValues = [] ∧ s.hasSackPermitted = false ∧
    (∀ q ∈ s.tsValues, q.1 = tsval) := by
  cases stamp <;>
    simp [replyRstTx, WireRoundTrip.sent, replyRstBase, rstOpts, Segment.mssValues,
      Segment.wsValues, Segment.sackValues, Segment.hasSackPermitted, Segment.tsValues]

theorem replyRstTx_flags (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) (tsval : UInt32 := 0) :
    let f := (replyRstTx net sIn t stamp held (tsval := tsval)).seg.header.flags
    f.rst = true ∧ f.syn = false ∧ f.ack = false ∧ f.fin = false ∧ f.urg = false ∧
    f.psh = false ∧ f.cwr = false ∧ f.ece = false := by
  intro f
  have hf : f = Flags.ofNat 4 := (replyRstTx_fields net sIn t stamp held (tsval := tsval)).2.2.2.2.1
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
    (hack : sIn.header.flags.ack = true) (tsval : UInt32 := 0) :
    RstFormOk sIn (replyRstTx net sIn t stamp held (tsval := tsval)).seg := by
  obtain ⟨hsp, hdp, hseq, -, -, -, -, -, -⟩ := replyRstTx_fields net sIn t stamp held (tsval := tsval)
  obtain ⟨hrst, hsyn, hack', hfin, hurg, hpsh, -, -⟩ := replyRstTx_flags net sIn t stamp held (tsval := tsval)
  unfold RstFormOk
  refine ⟨hsp, hdp, hpsh, hrst, hsyn, hfin, hurg, ?_⟩
  simp only [hack, ↓reduceIte]
  exact ⟨hack', hseq⟩

/-! ## The reset for either form of the arriving segment

RFC 9293 §3.5.2: "If the incoming segment has the ACK bit set, the reset takes
its sequence number from the ACK field of the segment; otherwise, the reset has
sequence number zero and the ACK field is set to the sum of the sequence number
and segment length of the incoming segment." `rstTx` is `replyRstTx` for a
segment with ACK set (`rstTx_of_ack`), and
`<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>` otherwise. -/

/-- `<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>` for the arriving segment `sIn`,
ports swapped, the options `rstOpts stamp (tsval := tsval)`, no data, zero window and urgent
pointer. -/
def replyRstAckBase (sIn : Segment) (stamp : Option UInt32) (tsval : UInt32 := 0) : Segment where
  header :=
    { srcPort := sIn.header.dstPort
      dstPort := sIn.header.srcPort
      seq := 0
      ack := sIn.header.seq + UInt32.ofNat sIn.segLen
      dataOffset := 5
      reserved := 0
      flags := Flags.ofNat 20
      window := 0
      checksum := 0
      urgent := 0 }
  options := rstOpts stamp (tsval := tsval)
  data := []

/-- The reset `RstFormOk sIn` prescribes, by the ACK bit of `sIn`. -/
def rstBase (sIn : Segment) (stamp : Option UInt32) (tsval : UInt32 := 0) : Segment :=
  if sIn.header.flags.ack then replyRstBase sIn stamp (tsval := tsval) else replyRstAckBase sIn stamp (tsval := tsval)

/-- The reset of `rstBase` as sent at time `t`, encoded for `net`. -/
def rstTx (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) (tsval : UInt32 := 0) : Tx where
  t := t
  seg := WireRoundTrip.sent net (rstBase sIn stamp (tsval := tsval))
  bytes := WireRoundTrip.encode net (rstBase sIn stamp (tsval := tsval))
  loc :=
    { ipOptionSize := 0
      rcvWnd := 0
      held := held
      sndUp := none }
  ect := false
  dontFragment := true

section rstTx

variable (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool)

theorem rstTx_of_ack (hack : sIn.header.flags.ack = true) (tsval : UInt32 := 0) :
    rstTx net sIn t stamp held (tsval := tsval) = replyRstTx net sIn t stamp held (tsval := tsval) := by
  simp only [rstTx, replyRstTx, rstBase, hack, ↓reduceIte]

theorem rstBase_options (tsval : UInt32 := 0) : (rstBase sIn stamp (tsval := tsval)).options = rstOpts stamp (tsval := tsval) := by
  unfold rstBase; split <;> rfl

theorem rstBase_data (tsval : UInt32 := 0) : (rstBase sIn stamp (tsval := tsval)).data = [] := by
  unfold rstBase; split <;> rfl

theorem rstTx_fields (tsval : UInt32 := 0) :
    let s := (rstTx net sIn t stamp held (tsval := tsval)).seg
    s.header.srcPort = sIn.header.dstPort ∧
    s.header.dstPort = sIn.header.srcPort ∧
    s.header.window = 0 ∧
    s.header.urgent = 0 ∧
    s.options = rstOpts stamp (tsval := tsval) ∧
    s.data = [] := by
  unfold rstTx rstBase
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rstTx_flags (tsval : UInt32 := 0) :
    let f := (rstTx net sIn t stamp held (tsval := tsval)).seg.header.flags
    f.rst = true ∧ f.syn = false ∧ f.ack = !sIn.header.flags.ack ∧ f.fin = false ∧ f.urg = false ∧
    f.psh = false ∧ f.cwr = false ∧ f.ece = false := by
  cases hack : sIn.header.flags.ack
  · have hf : (rstTx net sIn t stamp held (tsval := tsval)).seg.header.flags = Flags.ofNat 20 := by
      simp only [rstTx, rstBase, hack, Bool.false_eq_true, ↓reduceIte]; rfl
    simp only [hf, Bool.not_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  · rw [rstTx_of_ack net sIn t stamp held (tsval := tsval) hack]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := replyRstTx_flags net sIn t stamp held (tsval := tsval)
    exact ⟨h1, h2, by rw [h3]; rfl, h4, h5, h6, h7, h8⟩

theorem rstTx_noAck_fields (hack : sIn.header.flags.ack = false) (tsval : UInt32 := 0) :
    let s := (rstTx net sIn t stamp held (tsval := tsval)).seg
    s.header.seq = 0 ∧ s.header.ack = sIn.header.seq + UInt32.ofNat sIn.segLen ∧
    s.header.flags = Flags.ofNat 20 := by
  simp only [rstTx, rstBase, hack, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, rfl⟩

theorem rstTx_bytes_length (tsval : UInt32 := 0) : (rstTx net sIn t stamp held (tsval := tsval)).bytes.length = rstLen stamp (tsval := tsval) := by
  simp only [rstTx, WireRoundTrip.encode, List.length_append, WireRoundTrip.headerBytes_length,
    rstBase_data, List.length_nil, Nat.add_zero, rstLen, rstBase_options]

theorem rstTx_encodes (tsval : UInt32 := 0) :
    Encodes net (rstTx net sIn t stamp held (tsval := tsval)).seg (rstTx net sIn t stamp held (tsval := tsval)).bytes := by
  apply WireRoundTrip.encode_encodes
  · rw [rstBase_options (tsval := tsval)]
    cases stamp with
    | none =>
      exact ⟨(fun _ h => by simp [rstOpts] at h),
        by simp [rstOpts, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes]⟩
    | some e =>
      refine ⟨fun o ho => ?_, ?_⟩
      · simp only [rstOpts, List.mem_singleton] at ho
        subst ho; trivial
      · simp [rstOpts, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes,
          WireRoundTrip.encodeOption, WireRoundTrip.be4]
  · have h := rstLen_le stamp (tsval := tsval)
    simp only [rstLen] at h
    rw [rstBase_options (tsval := tsval), rstBase_data (tsval := tsval)]
    cases net <;> simp only [List.length_nil, Nat.add_zero, maxSegmentLen,
      fixedHeaderLen] at h ⊢ <;> omega

/-- The reset's option lists: no MSS, Window Scale, SACK or SACK-Permitted,
and at most the one Timestamps option `<tsval, e>`, `e` the echo `stamp`. -/
theorem rstTx_opts (tsval : UInt32 := 0) :
    let s := (rstTx net sIn t stamp held (tsval := tsval)).seg
    s.mssValues = [] ∧ s.wsValues = [] ∧ s.sackValues = [] ∧ s.hasSackPermitted = false ∧
    (∀ q ∈ s.tsValues, q.1 = tsval ∧ stamp = some q.2) := by
  have ho : (rstTx net sIn t stamp held (tsval := tsval)).seg.options = rstOpts stamp (tsval := tsval) := (rstTx_fields net sIn t stamp held (tsval := tsval)).2.2.2.2.1
  simp only [Segment.mssValues, Segment.wsValues, Segment.sackValues, Segment.hasSackPermitted,
    Segment.tsValues, ho]
  cases stamp <;> simp [rstOpts]

/-- The reset has the form `rfc/tcp` gives the reply to `sIn`
(RFC 9293 §3.5.2, `RstFormOk`). -/
theorem rstFormOk_rstTx (tsval : UInt32 := 0) : RstFormOk sIn (rstTx net sIn t stamp held (tsval := tsval)).seg := by
  cases hack : sIn.header.flags.ack
  · obtain ⟨hsp, hdp, -, -, -, -⟩ := rstTx_fields net sIn t stamp held (tsval := tsval)
    obtain ⟨hrst, hsyn, hack', hfin, hurg, hpsh, -, -⟩ := rstTx_flags net sIn t stamp held (tsval := tsval)
    obtain ⟨hseq, hak, -⟩ := rstTx_noAck_fields net sIn t stamp held (tsval := tsval) hack
    unfold RstFormOk
    refine ⟨hsp, hdp, hpsh, hrst, hsyn, hfin, hurg, ?_⟩
    simp only [hack, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [hack', hack]; rfl, hseq, hak⟩
  · rw [rstTx_of_ack net sIn t stamp held (tsval := tsval) hack]
    exact rstFormOk_replyRst net sIn t stamp held (tsval := tsval) hack

end rstTx

/-! ## What the reset changes in the protocol log -/

section snoc

variable (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool)

theorem sndState_snoc_replyRst (a : Agreed) (p : List Event) (tsval : UInt32 := 0) :
    sndState a (p ++ [.sent (replyRstTx net sIn t stamp held (tsval := tsval))]) = sndState a p := by
  have hrst := (replyRstTx_flags net sIn t stamp held (tsval := tsval)).1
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

theorem sndState_snoc_rstTx (a : Agreed) (p : List Event) (tsval : UInt32 := 0) :
    sndState a (p ++ [.sent (rstTx net sIn t stamp held (tsval := tsval))]) = sndState a p := by
  have hrst := (rstTx_flags net sIn t stamp held (tsval := tsval)).1
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, sndStep, hrst, Bool.true_or, ↓reduceIte]

theorem owedStep_sent_rstTx (a : Agreed) (p : List Event) (pre rest : List Reply)
    (hpre : ∀ o, Reply.rst o ∉ pre) (tsval : UInt32 := 0) :
    owedStep a (pre ++ .rst sIn :: rest) (p, .sent (rstTx net sIn t stamp held (tsval := tsval))) =
      pre ++ rest := by
  have hrst := (rstTx_flags net sIn t stamp held (tsval := tsval)).1
  have hrm := removeAnsweredRst_behind sIn _ (rstFormOk_rstTx net sIn t stamp held (tsval := tsval)) pre rest hpre
  simp only [owedStep, hrst, ↓reduceIte, hrm]

theorem owedStep_sent_replyRst (a : Agreed) (p : List Event) (pre rest : List Reply)
    (hpre : ∀ o, Reply.rst o ∉ pre) (hack : sIn.header.flags.ack = true) (tsval : UInt32 := 0) :
    owedStep a (pre ++ .rst sIn :: rest) (p, .sent (replyRstTx net sIn t stamp held (tsval := tsval))) =
      pre ++ rest := by
  rw [← rstTx_of_ack net sIn t stamp held (tsval := tsval) hack]
  exact owedStep_sent_rstTx net sIn t stamp held (tsval := tsval) a p pre rest hpre

theorem owedReplies_snoc_rstTx (a : Agreed) (p : List Event) (pre rest : List Reply)
    (howed : owedReplies a p = pre ++ .rst sIn :: rest) (hpre : ∀ o, Reply.rst o ∉ pre) (tsval : UInt32 := 0) :
    owedReplies a (p ++ [.sent (rstTx net sIn t stamp held (tsval := tsval))]) = pre ++ rest := by
  unfold owedReplies at howed ⊢
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, howed]
  exact owedStep_sent_rstTx net sIn t stamp held (tsval := tsval) a p pre rest hpre

theorem owedReplies_snoc_replyRst (a : Agreed) (p : List Event) (pre rest : List Reply)
    (howed : owedReplies a p = pre ++ .rst sIn :: rest) (hpre : ∀ o, Reply.rst o ∉ pre)
    (hack : sIn.header.flags.ack = true) (tsval : UInt32 := 0) :
    owedReplies a (p ++ [.sent (replyRstTx net sIn t stamp held (tsval := tsval))]) = pre ++ rest := by
  rw [← rstTx_of_ack net sIn t stamp held (tsval := tsval) hack]
  exact owedReplies_snoc_rstTx net sIn t stamp held (tsval := tsval) a p pre rest howed hpre

theorem pendingAbort_snoc_rstTx (a : Agreed) (p : List Event) (pre rest : List Reply)
    (howed : owedReplies a p = pre ++ .rst sIn :: rest) (tsval : UInt32 := 0) :
    pendingAbort a (p ++ [.sent (rstTx net sIn t stamp held (tsval := tsval))]) = false := by
  have hrst := (rstTx_flags net sIn t stamp held (tsval := tsval)).1
  have hform := rstFormOk_rstTx net sIn t stamp held (tsval := tsval)
  unfold pendingAbort
  have hgl : (p ++ [Event.sent (rstTx net sIn t stamp held (tsval := tsval))]).getLast? =
      some (Event.sent (rstTx net sIn t stamp held (tsval := tsval))) := by simp
  have hdl : (p ++ [Event.sent (rstTx net sIn t stamp held (tsval := tsval))]).dropLast = p := by simp
  rw [hgl, hdl]
  dsimp only
  rw [howed, hrst]
  simp [List.any_append, List.any_cons, hform]

theorem pendingAbort_snoc_replyRst (a : Agreed) (p : List Event) (pre rest : List Reply)
    (howed : owedReplies a p = pre ++ .rst sIn :: rest) (hack : sIn.header.flags.ack = true) (tsval : UInt32 := 0) :
    pendingAbort a (p ++ [.sent (replyRstTx net sIn t stamp held (tsval := tsval))]) = false := by
  rw [← rstTx_of_ack net sIn t stamp held (tsval := tsval) hack]
  exact pendingAbort_snoc_rstTx net sIn t stamp held (tsval := tsval) a p pre rest howed

theorem ended_snoc_rstTx (p : List Event) (hne : ended p = false)
    (hnrst : awaitingRstClose p = false) (tsval : UInt32 := 0) :
    ended (p ++ [.sent (rstTx net sIn t stamp held (tsval := tsval))]) = false := by
  have h : ended (p ++ [.sent (rstTx net sIn t stamp held (tsval := tsval))]) = (ended p || awaitingRstClose p) := by
    unfold ended
    rw [withPrefix_snoc, List.any_append]
    simp
  rw [h, hne, hnrst]; rfl

theorem ended_snoc_replyRst (p : List Event) (hne : ended p = false)
    (hnrst : awaitingRstClose p = false) (tsval : UInt32 := 0) :
    ended (p ++ [.sent (replyRstTx net sIn t stamp held (tsval := tsval))]) = false := by
  have h : ended (p ++ [.sent (replyRstTx net sIn t stamp held (tsval := tsval))]) = (ended p || awaitingRstClose p) := by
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

/-- The reset `rstTx` (`RstFormOk sIn`, RFC 9293 §3.5.2) answering the owed reply
`.rst sIn` (behind any replies owed before it) keeps the protocol log valid.
`held` must hold only queued octets (`SendRules`); when the reset carries an
ACK (`sIn` has none), its Timestamps echo is a TSval of the last segment
received (RFC 7323 §5.2, `SendRules`). -/
theorem validTraceUntimed_snoc_rstTxWithTimestamp {Secret : Type}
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
    (hstamp : sIn.header.flags.ack = false → ∀ e, stamp = some e → e ∈ lastRxTsVals p)
    (hheld : ∀ y, held y = true →
      ∃ q, receiveState a p = some q ∧ y ∈ q.queued ∧ q.fin ≠ some y)
    (hports : ∀ pe ∈ p.filterMap (fun ev => match ev with
        | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
        | .received x => some (x.seg.header.dstPort, x.seg.header.srcPort)
        | _ => none),
      pe = (sIn.header.dstPort, sIn.header.srcPort))
    (tsval : UInt32)
    (hpl : rstLen stamp (tsval := tsval) ≤ pathLimit ((cfgOf secret).pathVersion net.version) p)
    (htsval : stamp.isSome = true →
      tsval = (cfgOf secret).tsValue net sIn.header.dstPort sIn.header.srcPort t ∨
        (tsval = 0 ∧ tsOkNow a p = false))
    (htsClock : stamp.isSome = true → tsval ≠ 0 → TsClockOk (cfgOf secret).clock tolPpm (bytesSent p) mslMs) :
    let tx := rstTx net sIn t stamp held (tsval := tsval)
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.sent tx]) := by
  intro tx
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed
      ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have htxf :
      tx.seg.header.srcPort = sIn.header.dstPort ∧
      tx.seg.header.dstPort = sIn.header.srcPort ∧
      tx.seg.header.window = 0 ∧
      tx.seg.header.urgent = 0 ∧
      tx.seg.options = rstOpts stamp (tsval := tsval) ∧
      tx.seg.data = [] :=
    rstTx_fields net sIn t stamp held (tsval := tsval)
  have hbl : tx.bytes.length = rstLen stamp (tsval := tsval) := rstTx_bytes_length net sIn t stamp held (tsval := tsval)
  obtain ⟨hmss0, hws0, hsack0, hsp0, hts0⟩ := rstTx_opts net sIn t stamp held (tsval := tsval)
  have hle12 := rstLen_le stamp (tsval := tsval)
  have hge20 := fixedHeaderLen_le_rstLen stamp (tsval := tsval)
  have hflags :
      tx.seg.header.flags.rst = true ∧ tx.seg.header.flags.syn = false ∧
      tx.seg.header.flags.ack = !sIn.header.flags.ack ∧ tx.seg.header.flags.fin = false ∧
      tx.seg.header.flags.urg = false ∧ tx.seg.header.flags.psh = false ∧
      tx.seg.header.flags.cwr = false ∧ tx.seg.header.flags.ece = false :=
    rstTx_flags net sIn t stamp held (tsval := tsval)
  obtain ⟨hrst, hsyn, hackf, hfin, hurg, hpsh, hcwr, hece⟩ := hflags
  have hrxs : rxs (p ++ [Event.sent tx]) = rxs p := by
    simp [rxs, List.filterMap_append, Event.rx?]
  have htxs : txs (p ++ [Event.sent tx]) = txs p ++ [tx] := by
    simp [txs, List.filterMap_append, Event.tx?]
  have hoss : ourSyns (p ++ [Event.sent tx]) = ourSyns p := by
    unfold ourSyns; rw [htxs, List.map_append, List.filter_append]
    simp [Segment.isSyn, hsyn]
  have hsnd : sndState a (p ++ [Event.sent tx]) = sndState a p :=
    sndState_snoc_rstTx net sIn t stamp held (tsval := tsval) a p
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
      simp [htxf.2.2.2.2.2, hsyn, hfin]
    · intro _; exact ⟨hfin, hurg, hpsh⟩
    · rw [howed]
      have hform := rstFormOk_rstTx net sIn t stamp held (tsval := tsval)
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
    · simp only [hsyn, Bool.false_eq_true, ↓reduceIte, htxf.2.2.1]
      exact ⟨by simp [tx, rstTx], by simp [tx, rstTx]⟩
    · intro h _; simp [Segment.isSynAck, hsyn] at h
    · intro _ h; simp [hrst] at h
    · intro q hq
      refine ⟨?_, fun h => Or.inr ⟨hrst, ?_⟩⟩
      · have present : stamp.isSome = true := by rw [(hts0 q hq).2]; rfl
        rw [(hts0 q hq).1, htxf.1, htxf.2.1]
        exact (htsval present).imp_right (fun hz => ⟨hrst, Or.inr (Or.inr hz.2), hz.1⟩)
      have hno : sIn.header.flags.ack = false := by
        rw [hackf] at h; simpa using h
      exact hstamp hno q.2 (hts0 q hq).2
    · intro h; rw [hsp0] at h; cases h
    · intro bs hbs; rw [hsack0] at hbs; cases hbs
    · intro y hy; exact hheld y hy
    · intro h; simp [hrst] at h
    · intro up hup; simp [tx, rstTx] at hup
    · unfold DataWindowOk; simp [htxf.2.2.2.2.2]
    · intro h; simp [Segment.isEcnSetupSynAck, Segment.isSynAck, hsyn] at h
    · intro h; simp [tx, rstTx] at h
    · intro h; simp [hcwr] at h
    · intro _ _ _ hnew; simp [newData, htxf.2.2.2.2.2] at hnew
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
    have hfn : bytesSent (p ++ [Event.sent tx]) = bytesSent p := by
      funext t0
      unfold bytesSent
      rw [htxs, List.filter_append, List.map_append, List.sum_append]
      by_cases hle : tx.t ≤ t0 <;> simp [hle, htxf.2.2.2.2.2]
    rw [hfn]
    by_cases hz : tsval = 0 ∨ stamp = none
    · rw [htxs, List.any_append] at hany
      have hnot : (tx.seg.tsValues.any fun q => !tx.seg.header.flags.rst || q.1 != 0) = false := by
        rw [List.any_eq_false]
        intro q hq
        rcases hz with zero | absent
        · simp [hrst, (hts0 q hq).1, zero]
        · have impossible := (hts0 q hq).2
          rw [absent] at impossible
          cases impossible
      simp only [List.any_cons, List.any_nil, hnot, Bool.or_false] at hany
      exact hTsClk hany
    · have present : stamp.isSome = true := Option.isSome_iff_ne_none.mpr (fun he => hz (.inr he))
      exact htsClock present (fun he => hz (.inl he))
  · intro hne_syn; rw [hoss] at hne_syn; exact hIsn hne_syn
  · -- AckCountOk
    have hba : bareAck a p tx.seg = false := by simp [bareAck, hrst]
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
    · have hmax : rstLen stamp (tsval := tsval) ≤ maxSegmentLen net := by
        have h32 : fixedHeaderLen + 12 ≤ maxSegmentLen net := by
          cases net <;> simp [fixedHeaderLen, maxSegmentLen]
        omega
      have fits : tx.bytes.length + tx.loc.ipOptionSize ≤
          pathLimit ((cfgOf secret).pathVersion net.version) p := by
        change tx.bytes.length + 0 ≤ pathLimit ((cfgOf secret).pathVersion net.version) p
        omega
      refine ⟨hAg', hne, fun h => absurd h (by simp [hnrst]),
        fun h => absurd h (by simp [hnpab]),
        fun h1 h2 => False.elim (hnla ⟨h1, h2⟩),
        fun h1 h2 => False.elim (hntw ⟨h1, h2⟩),
        rstTx_encodes net sIn t stamp held (tsval := tsval),
        hSendRules, ?_, ?_, ?_, ?_⟩
      · exact fun _ _ => ⟨rfl, fits⟩
      · show tx.bytes.length + 0 ≤ maxSegmentLen net
        omega
      · exact fits
      · unfold SegmentSizeOk; rw [htxf.2.2.2.2.2]; exact Nat.zero_le _


theorem validTraceUntimed_snoc_rstTx {Secret : Type}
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
    (hstamp : sIn.header.flags.ack = false → ∀ e, stamp = some e → e ∈ lastRxTsVals p)
    (hheld : ∀ y, held y = true →
      ∃ q, receiveState a p = some q ∧ y ∈ q.queued ∧ q.fin ≠ some y)
    (hports : ∀ pe ∈ p.filterMap (fun ev => match ev with
        | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
        | .received x => some (x.seg.header.dstPort, x.seg.header.srcPort)
        | _ => none),
      pe = (sIn.header.dstPort, sIn.header.srcPort))
    (hpl : rstLen stamp ≤ pathLimit ((cfgOf secret).pathVersion net.version) p)
    (hoff : stamp.isSome = true → tsOkNow a p = false) :
    let tx := rstTx net sIn t stamp held
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.sent tx]) := by
  exact validTraceUntimed_snoc_rstTxWithTimestamp cfgOf secret net tolPpm a p sIn t stamp held
    pre rest hvu ht hne hnrst hnpab hnla hntw howed hstamp hheld hports 0 hpl
    (fun present => .inr ⟨rfl, hoff present⟩) (fun _ h => (h rfl).elim)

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
    (hpl : rstLen stamp ≤ pathLimit ((cfgOf secret).pathVersion net.version) p)
    (hoff : stamp.isSome = true → tsOkNow a p = false) :
    let tx := replyRstTx net sIn t stamp held
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.sent tx]) := by
  rw [← rstTx_of_ack net sIn t stamp held hack]
  exact validTraceUntimed_snoc_rstTx cfgOf secret net tolPpm a p sIn t stamp held pre rest hvu ht hne
    hnrst hnpab hnla hntw howed (fun h => by rw [hack] at h; cases h) hheld hports hpl hoff

end TcpLayerTopHandshakeSynRecvRstRfc
