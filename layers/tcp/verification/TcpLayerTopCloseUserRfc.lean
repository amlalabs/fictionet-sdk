import TcpLayerTopHandshakeReclaim
import TcpLayerTopRecoverable

/-! # Pure `TcpProtoSpec` snoc lemmas for live `CLOSE` and `ABORT` (Phase 3)

100% pure `TcpProtoSpec` + `WireRoundTrip` + `HostForm` (ZERO Aeneas/Rust
dependence). Proves the endpoint-level and `HostReads` snoc preservation lemmas
needed by live `call_close` and live `call_abort`:

* `validTraceUntimed_snoc_closed`: `ValidTraceUntimed` across `p ++ [.closed t cause]`
  for any `CloseCause` (both `.userClose` and `.abort`).
* `abortRstSeg` / `abortRstTx`: canonical `<SEQ=SND.NXT><CTL=RST>` segment and
  `Tx` via `WireRoundTrip.encode_encodes`.
* `validTraceUntimed_snoc_abort_rst`: `ValidTraceUntimed` and `pendingAbort = true`
  across `p ++ [.sent tx]` for an ABORT `<RST>`.
* `endpoint_snoc_close_sync`: `EndpointTraceUntimed ∧ NoPendingEndpointObligations`
  across `tr ++ [.user t .close]` in `SYN-RECEIVED` / `ESTABLISHED` / `CLOSE-WAIT`.
* `endpoint_snoc_abort_user`: `EndpointTraceUntimed ∧ NoPendingEndpointObligations`
  across `tr ++ [.user t .abort]` on any live connection.
* `endpoint_snoc_closed_after_abort`: `EndpointTraceUntimed ∧ NoPendingEndpointObligations`
  across `tr ++ [.wire (.closed t .abort)]` after `.user t .abort` (works for both
  `abort_noRst` and `abort_rst`!).
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseUserRfc

/-! ## Helper lemmas on `proj`, `prefixes`, and `Event` -/

theorem proj_snoc_user {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    (hnc : c ≠ .close) :
    proj (tr ++ [Entry.user t c]) = proj tr := by
  unfold proj; cases c <;> simp_all [List.filterMap_append, Entry.event?]

theorem proj_snoc_close_user {M : Type} (tr : List (Entry M)) (t : Nat) :
    proj (tr ++ [Entry.user t .close]) = proj tr ++ [.closeRequested t] := by
  unfold proj; simp [List.filterMap_append, Entry.event?]

theorem txs_snoc_closeRequested (p : List Event) (t : Nat) :
    txs (p ++ [Event.closeRequested t]) = txs p := by
  unfold txs; simp [List.filterMap_append, Event.tx?]

theorem rxs_snoc_closeRequested (p : List Event) (t : Nat) :
    rxs (p ++ [Event.closeRequested t]) = rxs p := by
  unfold rxs; simp [List.filterMap_append, Event.rx?]

theorem sndState_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    sndState a (p ++ [Event.closeRequested t]) = sndState a p := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append]
  rfl

theorem bytesSent_snoc_closeRequested (p : List Event) (t t0 : Nat) :
    bytesSent (p ++ [Event.closeRequested t]) t0 = bytesSent p t0 := by
  unfold bytesSent; rw [txs_snoc_closeRequested]

theorem ourSyns_snoc_closeRequested (p : List Event) (t : Nat) :
    ourSyns (p ++ [Event.closeRequested t]) = ourSyns p := by
  unfold ourSyns; rw [txs_snoc_closeRequested]

theorem acksSpent_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    acksSpent a (p ++ [Event.closeRequested t]) = acksSpent a p := by
  unfold acksSpent; rw [withPrefix_snoc, List.filter_append]; simp

theorem agreedOk_snoc_closeRequested (v : IpVersion) (r : Nat) (p : List Event) (t : Nat)
    (a : Agreed) (h : AgreedOk v r p a) :
    AgreedOk v r (p ++ [Event.closeRequested t]) a := by
  have hrxs : rxs (p ++ [Event.closeRequested t]) = rxs p := rxs_snoc_closeRequested p t
  have htxs : txs (p ++ [Event.closeRequested t]) = txs p := txs_snoc_closeRequested p t
  have hps : peerSyn (p ++ [Event.closeRequested t]) = peerSyn p := by unfold peerSyn; rw [hrxs]
  have hpss : peerSyns (p ++ [Event.closeRequested t]) = peerSyns p := by
    unfold peerSyns
    rw [hrxs, withPrefix_snoc, List.findSome?_append]
    simp
  have hoss : ourSyns (p ++ [Event.closeRequested t]) = ourSyns p := ourSyns_snoc_closeRequested p t
  have hhs : handshakeSeen (p ++ [Event.closeRequested t]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hoss]
  have hcs : crossingSyns (p ++ [Event.closeRequested t]) = crossingSyns p := by
    unfold crossingSyns; rw [hoss, hrxs]
  have hws : windowScaleSeen (p ++ [Event.closeRequested t]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hpss, hoss]
  have hcas : crossingAckSeen (p ++ [Event.closeRequested t]) = crossingAckSeen p := by
    unfold crossingAckSeen; rw [htxs, hrxs]
  have hcos : crossingOptionsSettled (p ++ [Event.closeRequested t]) = crossingOptionsSettled p := by
    unfold crossingOptionsSettled; rw [hcas, hoss, hpss]
  unfold AgreedOk at h ⊢
  rw [hps, hhs, hpss, hoss, hcs, hws, hcos]
  exact h

/-- `ValidTraceUntimed` is preserved across `p ++ [.closeRequested t]`. -/
theorem validTraceUntimed_snoc_closeRequested {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (p : List Event) (t : Nat)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (ht : ∀ ev ∈ p, ev.time ≤ t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hnpab : pendingAbort a p = false)
    (hnla : ¬ (lastAck a p = true ∧ ourFinAcked a p = true))
    (hntw : ¬ (timeWait a p = true ∧ twAnchor a p + 2 * mslMs ≤ t)) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.closeRequested t]) := by
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ConnectionPortsOk at hPorts ⊢
    dsimp only at hPorts ⊢
    rw [List.filterMap_append]
    simpa using hPorts
  · intro cap hc; rw [sndState_snoc_closeRequested]; exact hCap cap hc
  · exact timesOk_snoc p (.closeRequested t) hTimes ht
  · intro hany
    rw [txs_snoc_closeRequested] at hany
    have h1 := hTsClk hany
    have hfn : bytesSent (p ++ [.closeRequested t]) = bytesSent p := by
      funext t0; exact bytesSent_snoc_closeRequested p t t0
    rw [hfn]; exact h1
  · intro hne_syn
    rw [ourSyns_snoc_closeRequested] at hne_syn
    exact hIsn hne_syn
  · refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n ≤ p.length
      · rw [take_snoc_le p _ hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.closeRequested t]).take n = p ++ [Event.closeRequested t] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, acksSpent_snoc_closeRequested, rxs_snoc_closeRequested]
        have := hAckCnt.1 p.length
        rwa [List.take_length] at this
    · intro pe hpe
      rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h1 | rfl
      · exact hAckCnt.2 pe h1
      · trivial
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h1 | rfl
    · exact hEvs pe h1
    · refine ⟨agreedOk_snoc_closeRequested _ _ p t a hAg, hne,
        fun h => absurd h (by simp [hnrst]),
        fun h => absurd h (by simp [hnpab]),
        fun h1 h2 => False.elim (hnla ⟨h1, h2⟩),
        fun h1 h2 => False.elim (hntw ⟨h1, h2⟩),
        trivial⟩

theorem proj_snoc_report {M : Type} (tr : List (Entry M)) (t : Nat) (r : Report) :
    proj (tr ++ [Entry.report t r]) = proj tr := by
  unfold proj; simp [List.filterMap_append, Entry.event?]

theorem proj_snoc_sent {M : Type} (tr : List (Entry M)) (x : Tx) (m : SendMore) :
    proj (tr ++ [Entry.sent x m]) = proj tr ++ [.sent x] := by
  unfold proj; simp [List.filterMap_append, Entry.event?]

private theorem range_filter_snoc {n : Nat} {p : Nat → Bool} (hlast : p n = false) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append]; simp [hlast]

private theorem forall_prefixes_snoc {α : Type} {P : List α × α → Prop} {xs : List α} {e : α}
    (hxs : ∀ pe ∈ prefixes xs, P pe) (he : P (xs, e)) :
    ∀ pe ∈ prefixes (xs ++ [e]), P pe := by
  intro pe hpe
  rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact hxs pe h
  · exact he

private theorem lt_of_inResponse' {M : Type} {tr : List (Entry M)} {j i : Nat}
    (h : inResponse tr j i = true) : j < i := by
  unfold inResponse at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-! ## `ValidTraceUntimed` on `p ++ [.closed t cause]` -/

theorem validTraceUntimed_snoc_closed {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (p : List Event) (t : Nat) (cause : CloseCause)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (ht : ∀ ev ∈ p, ev.time ≤ t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hpab : pendingAbort a p = true → cause = .abort)
    (hnla : lastAck a p = true → ourFinAcked a p = true → cause = .finished)
    (hntw : timeWait a p = true → twAnchor a p + 2 * mslMs ≤ t → cause = .timeWaitDone)
    (hclose : CloseOk a p t cause) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.closed t cause]) := by
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ConnectionPortsOk at hPorts ⊢
    dsimp only at hPorts ⊢
    rw [List.filterMap_append]
    simpa using hPorts
  · intro cap hc; rw [sndState_snoc_closed]; exact hCap cap hc
  · exact timesOk_snoc p (.closed t cause) hTimes ht
  · intro hany
    rw [txs_snoc_closed] at hany
    have h1 := hTsClk hany
    have hfn : bytesSent (p ++ [.closed t cause]) = bytesSent p := by
      funext t0; exact bytesSent_snoc_closed p t cause t0
    rw [hfn]; exact h1
  · intro hne_syn
    rw [ourSyns_snoc_closed] at hne_syn
    exact hIsn hne_syn
  · refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n ≤ p.length
      · rw [take_snoc_le p _ hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.closed t cause]).take n = p ++ [Event.closed t cause] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, acksSpent_snoc_closed, rxs_snoc_closed]
        have := hAckCnt.1 p.length
        rwa [List.take_length] at this
    · intro pe hpe
      rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h1 | rfl
      · exact hAckCnt.2 pe h1
      · trivial
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h1 | rfl
    · exact hEvs pe h1
    · refine ⟨agreedOk_snoc_closed _ _ p t cause a hAg, hne,
        fun h => absurd h (by simp [hnrst]),
        fun hpa => ⟨t, by rw [hpab hpa]⟩,
        fun h1 h2 => ⟨t, by rw [hnla h1 h2]⟩,
        fun h1 h2 => ⟨t, by rw [hntw h1 h2]⟩,
        hclose⟩

/-! ## Canonical ABORT `<SEQ=SND.NXT><CTL=RST>` segment and `ValidTraceUntimed` -/

/-- Base `<SEQ=seqNo><CTL=RST>` segment (empty data, zero ack/window/urgent,
optional RFC 7323 Timestamps option). -/
def abortRstBase (srcPort dstPort : UInt16) (seqNo : UInt32)
    (ts : Option (UInt32 × UInt32) := none) : Segment where
  header :=
    { srcPort := srcPort
      dstPort := dstPort
      seq := seqNo
      ack := 0
      dataOffset := match ts with | none => 5 | some _ => 8
      reserved := 0
      flags := Flags.ofNat 4
      window := 0
      checksum := 0
      urgent := 0 }
  options := match ts with | none => [] | some (tv, te) => [.timestamps tv te]
  data := []

/-- Encoded ABORT `<RST>` wire `Tx` at time `t` (with optional RFC 7323 Timestamps). -/
def abortRstTx (net : Network) (srcPort dstPort : UInt16) (seqNo : UInt32) (t : Nat)
    (ts : Option (UInt32 × UInt32) := none) : Tx where
  t := t
  seg := WireRoundTrip.sent net (abortRstBase srcPort dstPort seqNo ts)
  bytes := WireRoundTrip.encode net (abortRstBase srcPort dstPort seqNo ts)
  loc :=
    { mmsS := match ts with | none => fixedHeaderLen | some _ => 32
      ipOptionSize := 0
      rcvWnd := 0
      held := fun _ => false
      sndUp := none }
  ect := false
  dontFragment := true

theorem abortRstTx_bytes_length (net : Network) (srcPort dstPort : UInt16) (seqNo : UInt32) (t : Nat)
    (ts : Option (UInt32 × UInt32) := none) :
    (abortRstTx net srcPort dstPort seqNo t ts).bytes.length =
      match ts with | none => fixedHeaderLen | some _ => 32 := by
  cases ts with
  | none =>
    simp [abortRstTx, WireRoundTrip.encode, WireRoundTrip.headerBytes_length,
      abortRstBase, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes, fixedHeaderLen]
  | some p =>
    rcases p with ⟨tv, te⟩
    simp [abortRstTx, WireRoundTrip.encode, WireRoundTrip.headerBytes_length,
      abortRstBase, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes,
      WireRoundTrip.encodeOption, WireRoundTrip.be4, fixedHeaderLen]

theorem abortRstTx_encodes (net : Network) (srcPort dstPort : UInt16) (seqNo : UInt32) (t : Nat)
    (ts : Option (UInt32 × UInt32) := none) :
    Encodes net (abortRstTx net srcPort dstPort seqNo t ts).seg
      (abortRstTx net srcPort dstPort seqNo t ts).bytes := by
  apply WireRoundTrip.encode_encodes
  · cases ts with
    | none =>
      exact ⟨(fun _ h => by cases h),
        by simp [abortRstBase, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes]⟩
    | some p =>
      rcases p with ⟨tv, te⟩
      refine ⟨fun o ho => ?_, ?_⟩
      · simp only [abortRstBase, List.mem_singleton] at ho; subst ho; trivial
      · simp [abortRstBase, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes,
          WireRoundTrip.encodeOption, WireRoundTrip.be4]
  · cases ts with
    | none =>
      cases net <;> simp [abortRstBase, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes, maxSegmentLen]
    | some p =>
      rcases p with ⟨tv, te⟩
      cases net <;> simp [abortRstBase, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes,
        WireRoundTrip.encodeOption, WireRoundTrip.be4, maxSegmentLen]

theorem abortRstTx_fields (net : Network) (srcPort dstPort : UInt16) (seqNo : UInt32) (t : Nat)
    (ts : Option (UInt32 × UInt32) := none) :
    (abortRstTx net srcPort dstPort seqNo t ts).seg.header.srcPort = srcPort ∧
    (abortRstTx net srcPort dstPort seqNo t ts).seg.header.dstPort = dstPort ∧
    (abortRstTx net srcPort dstPort seqNo t ts).seg.header.seq = seqNo ∧
    (abortRstTx net srcPort dstPort seqNo t ts).seg.header.ack = 0 ∧
    (abortRstTx net srcPort dstPort seqNo t ts).seg.header.flags = Flags.ofNat 4 ∧
    (abortRstTx net srcPort dstPort seqNo t ts).seg.header.window = 0 ∧
    (abortRstTx net srcPort dstPort seqNo t ts).seg.header.urgent = 0 ∧
    (abortRstTx net srcPort dstPort seqNo t ts).seg.options =
      (match ts with | none => [] | some (tv, te) => [.timestamps tv te]) ∧
    (abortRstTx net srcPort dstPort seqNo t ts).seg.data = [] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem abortRstTx_pendingAbort (a : Agreed) (p : List Event)
    (net : Network) (srcPort dstPort : UInt16) (seqNo : UInt32) (t : Nat)
    (ts : Option (UInt32 × UInt32) := none)
    (hnoRst : ∀ o, Reply.rst o ∉ owedReplies a p) :
    pendingAbort a (p ++ [Event.sent (abortRstTx net srcPort dstPort seqNo t ts)]) = true := by
  unfold pendingAbort
  have hgl : (p ++ [Event.sent (abortRstTx net srcPort dstPort seqNo t ts)]).getLast? =
      some (Event.sent (abortRstTx net srcPort dstPort seqNo t ts)) := by
    simp
  have hdl : (p ++ [Event.sent (abortRstTx net srcPort dstPort seqNo t ts)]).dropLast = p := by
    simp
  rw [hgl, hdl]
  dsimp only
  have hrst : (abortRstTx net srcPort dstPort seqNo t ts).seg.header.flags.rst = true := by
    rw [(abortRstTx_fields net srcPort dstPort seqNo t ts).2.2.2.2.1]; decide
  rw [hrst, Bool.true_and, Bool.not_eq_true', List.any_eq_false]
  intro q hq
  cases q with
  | rst o => exact absurd hq (hnoRst o)
  | _ => simp

private theorem mem_withPrefixAux_of_mem (e : Event) :
    ∀ (xs acc : List Event), e ∈ xs → ∃ pre, (pre, e) ∈ withPrefixAux acc xs
  | [], _, h => by cases h
  | x :: xs, acc, h => by
    rw [List.mem_cons] at h
    rcases h with rfl | hxs
    · exact ⟨acc, List.mem_cons_self ..⟩
    · obtain ⟨pre, hpre⟩ := mem_withPrefixAux_of_mem e xs (acc ++ [x]) hxs
      exact ⟨pre, List.mem_cons_of_mem _ hpre⟩

private theorem pathLimit_ge_fixedHeaderLen (net : Network) (cfg : LocalConfig) (a : Agreed)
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
    | pathMtuConfirmed t n => exact ih (min cfg.initialPathLimit n) (Nat.le_min.mpr ⟨hPl1, he.2 t n rfl⟩) hr
    | _ => exact ih acc hacc hr

theorem validTraceUntimed_snoc_abort_rst {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (p : List Event) (srcPort dstPort : UInt16) (t : Nat)
    (ts : Option (UInt32 × UInt32) := none)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (ht : ∀ ev ∈ p, ev.time ≤ t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hnpab : pendingAbort a p = false)
    (habMay : abortMayRst a p = true)
    (hnla : ¬ (lastAck a p = true ∧ ourFinAcked a p = true))
    (hntw : ¬ (timeWait a p = true ∧ twAnchor a p + 2 * mslMs ≤ t))
    (hports : ∀ pe ∈ p.filterMap (fun ev => match ev with
        | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
        | .received x => some (x.seg.header.dstPort, x.seg.header.srcPort)
        | _ => none),
      pe = (srcPort, dstPort))
    (hts_val : ∀ tv te, ts = some (tv, te) → tv = (cfgOf secret).tsValue net srcPort dstPort t)
    (hts_clk : ts.isSome = true → TsClockOk (cfgOf secret).clock tolPpm (bytesSent p) mslMs)
    (hpl_ts : ts.isSome = true → 32 ≤ pathLimit (cfgOf secret) p) :
    let tx := abortRstTx net srcPort dstPort (sndState a p).nxt t ts
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.sent tx]) := by
  intro tx
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have htxf := abortRstTx_fields net srcPort dstPort (sndState a p).nxt t ts
  have hbl := abortRstTx_bytes_length net srcPort dstPort (sndState a p).nxt t ts
  have hopts_none : ts = none → tx.seg.options = [] := fun h => by
    rw [htxf.2.2.2.2.2.2.2.1, h]
  have hopts_some : ∀ tv te, ts = some (tv, te) → tx.seg.options = [.timestamps tv te] := fun tv te h => by
    rw [htxf.2.2.2.2.2.2.2.1, h]
  have hdata : tx.seg.data = [] := htxf.2.2.2.2.2.2.2.2
  have hwnd : tx.seg.header.window = 0 := htxf.2.2.2.2.2.1
  have hrst : tx.seg.header.flags.rst = true := by rw [htxf.2.2.2.2.1]; decide
  have hsyn : tx.seg.header.flags.syn = false := by rw [htxf.2.2.2.2.1]; decide
  have hack : tx.seg.header.flags.ack = false := by rw [htxf.2.2.2.2.1]; decide
  have hfin : tx.seg.header.flags.fin = false := by rw [htxf.2.2.2.2.1]; decide
  have hurg : tx.seg.header.flags.urg = false := by rw [htxf.2.2.2.2.1]; decide
  have hpsh : tx.seg.header.flags.psh = false := by rw [htxf.2.2.2.2.1]; decide
  have hcwr : tx.seg.header.flags.cwr = false := by rw [htxf.2.2.2.2.1]; decide
  have hece : tx.seg.header.flags.ece = false := by rw [htxf.2.2.2.2.1]; decide
  have hrxs : rxs (p ++ [Event.sent tx]) = rxs p := by simp [rxs, List.filterMap_append, Event.rx?]
  have htxs : txs (p ++ [Event.sent tx]) = txs p ++ [tx] := by simp [txs, List.filterMap_append, Event.tx?]
  have hoss : ourSyns (p ++ [Event.sent tx]) = ourSyns p := by
    unfold ourSyns; rw [htxs, List.map_append, List.filter_append]
    simp [Segment.isSyn, hsyn]
  have hsnd : sndState a (p ++ [Event.sent tx]) = sndState a p := by
    unfold sndState
    rw [withPrefix_snoc, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, sndStep, hrst, Bool.true_or, ↓reduceIte]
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
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- SendSequenceOk
      unfold SendSequenceOk
      simp [tx, htxf.2.2.2.2.2.2.2.2, hsyn, hfin]
    · intro _; exact ⟨hfin, hurg, hpsh⟩
    · cases owedReplies a p with
      | nil => intro _; exact ⟨habMay, htxf.2.2.1, hack, hsyn⟩
      | cons _ _ => exact Or.inr (Or.inr ⟨hrst, habMay, htxf.2.2.1, hack, hsyn⟩)
    · intro h; simp [hsyn] at h
    · intro h; simp [hsyn] at h
    · intro h; simp [hsyn] at h
    · intro _ h; simp [hrst] at h
    · intro v hv
      cases hts : ts with
      | none => simp [Segment.mssValues, hopts_none hts] at hv
      | some p0 => rcases p0 with ⟨tv, te⟩; simp [Segment.mssValues, hopts_some tv te hts] at hv
    · intro c hc
      cases hts : ts with
      | none => simp [Segment.wsValues, hopts_none hts] at hc
      | some p0 => rcases p0 with ⟨tv, te⟩; simp [Segment.wsValues, hopts_some tv te hts] at hc
    · simp only [hsyn, Bool.false_eq_true, ↓reduceIte, hwnd]
      exact ⟨by simp [tx, abortRstTx], by simp [tx, abortRstTx]⟩
    · intro h _; simp [Segment.isSynAck, hsyn] at h
    · intro _ h; simp [hrst] at h
    · intro q hq
      cases hts : ts with
      | none => simp [Segment.tsValues, hopts_none hts] at hq
      | some p0 =>
        rcases p0 with ⟨tv, te⟩
        simp [Segment.tsValues, hopts_some tv te hts] at hq
        subst hq
        exact ⟨Or.inl (by rw [htxf.1, htxf.2.1]; exact hts_val tv te hts),
          fun h => by rw [hack] at h; cases h⟩
    · intro h
      cases hts : ts with
      | none => simp [Segment.hasSackPermitted, hopts_none hts] at h
      | some p0 => rcases p0 with ⟨tv, te⟩; simp [Segment.hasSackPermitted, hopts_some tv te hts] at h
    · intro bs hbs
      cases hts : ts with
      | none => simp [Segment.sackValues, hopts_none hts] at hbs
      | some p0 => rcases p0 with ⟨tv, te⟩; simp [Segment.sackValues, hopts_some tv te hts] at hbs
    · intro y hy; simp [tx, abortRstTx] at hy
    · intro h; simp [hrst] at h
    · intro up hup; simp [tx, abortRstTx] at hup
    · unfold DataWindowOk; simp [hdata]
    · intro h; simp [Segment.isEcnSetupSynAck, Segment.isSynAck, hsyn] at h
    · intro h; simp [tx, abortRstTx] at h
    · intro h; simp [hcwr] at h
    · intro _ _ _ hnew; simp [newData, hdata] at hnew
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
      by_cases hle : tx.t ≤ t0 <;> simp [hle, hdata]
    rw [hfn]
    cases hts : ts with
    | none =>
      rw [htxs, List.any_append] at hany
      have hnot : (tx.seg.tsValues.any fun q => !tx.seg.header.flags.rst || q.1 != 0) = false := by
        simp [Segment.tsValues, hopts_none hts]
      simp only [List.any_cons, List.any_nil, hnot, Bool.or_false] at hany
      exact hTsClk hany
    | some _ => exact hts_clk (by simp [hts])
  · intro hne_syn; rw [hoss] at hne_syn; exact hIsn hne_syn
  · -- AckCountOk
    have hba : bareAck a p tx.seg = false := by simp [bareAck, hack]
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
    · refine ⟨hAg', hne, fun h => absurd h (by simp [hnrst]),
        fun h => absurd h (by simp [hnpab]),
        fun h1 h2 => False.elim (hnla ⟨h1, h2⟩),
        fun h1 h2 => False.elim (hntw ⟨h1, h2⟩),
        abortRstTx_encodes net srcPort dstPort (sndState a p).nxt t ts,
        hSendRules, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _
        refine ⟨rfl, ?_⟩
        cases ts with
        | none =>
          have hpl := pathLimit_ge_fixedHeaderLen net (cfgOf secret) a p hPl1 hEvs
          show fixedHeaderLen ≤ pathLimit (cfgOf secret) p ∧
            tx.bytes.length + 0 ≤ pathLimit (cfgOf secret) p
          exact ⟨hpl, by rw [hbl]; omega⟩
        | some _ =>
          have hpl := hpl_ts rfl
          show 32 ≤ pathLimit (cfgOf secret) p ∧
            tx.bytes.length + 0 ≤ pathLimit (cfgOf secret) p
          exact ⟨hpl, by rw [hbl]; omega⟩
      · show tx.bytes.length + 0 ≤ maxSegmentLen net
        rw [hbl]
        cases ts with
        | none => cases net <;> simp [fixedHeaderLen, maxSegmentLen]
        | some _ => cases net <;> simp [maxSegmentLen]
      · show tx.bytes.length + 0 ≤ tx.loc.mmsS
        rw [hbl]
        cases ts <;> simp [tx, abortRstTx, fixedHeaderLen]
      · show fixedHeaderLen ≤ tx.loc.mmsS
        cases ts <;> simp [tx, abortRstTx, fixedHeaderLen]
      · show tx.loc.mmsS ≤ maxSegmentLen net
        cases ts with
        | none => cases net <;> simp [tx, abortRstTx, fixedHeaderLen, maxSegmentLen]
        | some _ => cases net <;> simp [tx, abortRstTx, maxSegmentLen]
      · unfold SegmentSizeOk; rw [hdata]; exact Nat.zero_le _

/-! ## Unified snoc for `.user t .close` (sync), `.user t .abort`, and `.wire (.closed t .abort)` -/

/-- Unified preservation of `EndpointTraceUntimed` and `NoPendingEndpointObligations`
when appending `e` where `e` is:
* `.user t .close` (on a live, non-closing, `synReceived`/`synchronized` connection), OR
* `.user t .abort` (on any live connection), OR
* `.wire (.closed t .abort)` (after `.user t .abort` with no later `.icmp`). -/
theorem endpoint_snoc_user_or_abort_close
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (e : Entry M)
    (he_kind : e = .user t .close ∨ e = .user t .abort ∨ e = .wire (.closed t .abort))
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [e])))
    (hclose_ok : e = .user t .close →
      connectionLive a tr reopened = true ∧ tr.any Entry.closeCall = false ∧
      phase a (proj tr) ≠ .start ∧ phase a (proj tr) ≠ .synSent)
    (habort_user : e = .user t .abort → connectionLive a tr reopened = true)
    (habort_close : e = .wire (.closed t .abort) →
      ∃ j_ab < tr.length, tr[j_ab]? = some (.user t .abort) ∧
        ∀ i t0 ie, j_ab < i → tr[i]? ≠ some (.icmp t0 ie)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [e]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [e]) reopened := by
  let tr' : List (Entry M) := tr ++ [e]
  have he_time : e.time = t := by rcases he_kind with rfl | rfl | rfl <;> rfl
  have hnr : e.isReaction = false := by rcases he_kind with rfl | rfl | rfl <;> rfl
  have htxs_eq : txs (proj tr') = txs (proj tr) := by
    rcases he_kind with rfl | rfl | rfl
    · rw [proj_snoc_close_user, txs_snoc_closeRequested]
    · rw [proj_snoc_user (hnc := by decide)]
    · rw [proj_snoc_closed, txs_snoc_closed]
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) := by
    rcases he_kind with rfl | rfl | rfl
    · rw [proj_snoc_close_user, rxs_snoc_closeRequested]
    · rw [proj_snoc_user (hnc := by decide)]
    · rw [proj_snoc_closed, rxs_snoc_closed]
  have hne_sent : ∀ x m, e ≠ .sent x m := by rcases he_kind with rfl | rfl | rfl <;> (intro _ _; simp)
  have hne_recv : ∀ x m, e ≠ .received x m := by rcases he_kind with rfl | rfl | rfl <;> (intro _ _; simp)
  have hne_ref : ∀ t0 c er, e ≠ .refused t0 c er := by rcases he_kind with rfl | rfl | rfl <;> (intro _ _ _; simp)
  have hne_tim : ∀ t0, e ≠ .timerExpired t0 := by rcases he_kind with rfl | rfl | rfl <;> (intro _; simp)
  have hne_rtt : ∀ t0 r, e ≠ .rtt t0 r := by rcases he_kind with rfl | rfl | rfl <;> (intro _ _; simp)
  have hne_cong : ∀ t0 c, e ≠ .congestion t0 c := by rcases he_kind with rfl | rfl | rfl <;> (intro _ _; simp)
  have hne_cwnd : ∀ t0, e ≠ .wire (.cwndReduced t0) := by rcases he_kind with rfl | rfl | rfl <;> (intro _; simp)
  have hne_rep : ∀ t0 r, e ≠ .report t0 r := by rcases he_kind with rfl | rfl | rfl <;> (intro _ _; simp)
  have hne_icmp : ∀ t0 ie, e ≠ .icmp t0 ie := by rcases he_kind with rfl | rfl | rfl <;> (intro _ _; simp)
  have hne_loss : ∀ t0 y, e ≠ .lossDetected t0 y := by rcases he_kind with rfl | rfl | rfl <;> (intro _ _; simp)
  have hne_cl_to : ∀ t0 c, (c = .timeout ∨ c = .toListenTimeout) → e ≠ .wire (.closed t0 c) := by
    rcases he_kind with rfl | rfl | rfl <;> (intro _ _ hc; rcases hc with rfl | rfl <;> simp)
  have hne_cl_uc : ∀ t0, e ≠ .wire (.closed t0 .userClose) := by rcases he_kind with rfl | rfl | rfl <;> (intro _; simp)
  have hne_cl_fin : ∀ t0 c, (c = .finished ∨ c = .timeWaitDone) → e ≠ .wire (.closed t0 c) := by
    rcases he_kind with rfl | rfl | rfl <;> (intro _ _ hc; rcases hc with rfl | rfl <;> simp)
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, _,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, hIcmp, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  constructor
  · refine ⟨?_, ?_, hCfgV, hTsEq, hvalid',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- ShapeOk
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact hShape x h
      · rcases he_kind with rfl | rfl | rfl <;> trivial
    -- EntryTimesOk
    · intro i j hij x y hx hy
      have hjlt : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hy).1; simpa [tr'] using this
      by_cases hjeq : j = tr.length
      · subst hjeq
        have hy' : y = e := Option.some.inj (by simpa [tr'] using hy.symm)
        subst hy'
        rw [getElem?_snoc_lt (by omega)] at hx
        rw [he_time]; exact ht x (List.mem_of_getElem? hx)
      · rw [getElem?_snoc_lt (by omega)] at hx
        rw [getElem?_snoc_lt (by omega)] at hy
        exact hTimes i j hij x y hx hy
    -- RttClearOk, RetransmitTimingOk
    · exact forall_prefixes_snoc hRttClear (by rcases he_kind with rfl | rfl | rfl <;> trivial)
    · exact forall_prefixes_snoc hRetxTim (by rcases he_kind with rfl | rfl | rfl <;> trivial)
    -- TimeoutResendOk
    · intro i j t0 hij hi hne
      dsimp only
      intro x m hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hne hsack
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hlt
      rw [take_snoc_le tr e (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
        hmid k hik hkj r m' (by rwa [getElem?_snoc_lt (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend i j t0 hij hi hne x m hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, y, n, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)], hocc⟩
    -- RttSamplesOk
    · intro k tk r hk
      have hklt := lt_of_getElem?_snoc_ne hk (hne_rtt tk r).symm
      rw [getElem?_snoc_lt hklt] at hk
      obtain ⟨j, x, m, hjk, htrig, hnrtt, hacks, hsrc⟩ := hRttSamp k tk r hk
      refine ⟨j, x, m, hjk, by rwa [take_snoc_le tr e (by omega)],
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], ?_⟩
      rcases hsrc with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ |
        ⟨hts_on, ts_i, ts_s, ts_n, hts_lt, hts_at, hts_r, hts_ts⟩
      · exact Or.inl ⟨i, s, n, hij, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], hr,
          by rwa [take_snoc_le tr e (by omega)]⟩
      · exact Or.inr ⟨by rwa [take_snoc_le tr e (by omega)], ts_i, ts_s, ts_n, hts_lt,
          by rwa [getElem?_snoc_lt (by omega)], hts_r, hts_ts⟩
    -- RttPerRttOk
    · intro i j s n x m hij _ hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss honce
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hjlt], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
    -- R1Ok
    · intro i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent z n).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss1
      rw [take_snoc_le tr e (by omega)] at hss2 hreach hpa
      have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
          streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
        fun k hik hkj w o hk hsw =>
          hmid k hik hkj w o (by rwa [getElem?_snoc_lt (by omega)])
            (by rwa [take_snoc_le tr e (by omega)])
      obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hR1 i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid'
      refine ⟨⟨k1, t1, h1a, h1b, by rwa [getElem?_snoc_lt (by omega)]⟩, fun hron => ?_⟩
      rw [take_snoc_le tr e (by omega)] at hron
      obtain ⟨k2, t2, h2s, h2r, hk2⟩ := hrep hron
      have hk2lt : k2 < tr.length := by have := h2s.1; omega
      refine ⟨k2, t2, ⟨h2s.1, ?_, ?_⟩, by rwa [take_snoc_le tr e (by omega)],
        by rwa [getElem?_snoc_lt hk2lt]⟩
      · intro l hkl hlj
        rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)]
        exact h2s.2.1 l hkl hlj
      · intro l r m hkl hlj hl ha hp
        rw [getElem?_snoc_lt (by omega)] at hl
        rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)]
        exact h2s.2.2 l r m hkl hlj hl ha hp
    -- R2Ok
    · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent z n).symm
        rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hss hout hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout r2 hr2
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
        have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
        obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hph, hpo, hk⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)],
            Or.inl (by rwa [getElem?_snoc_lt hklt])⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)],
            Or.inr ⟨by rwa [take_snoc_le tr e (by omega)],
              by rwa [take_snoc_le tr e (by omega)],
              by rwa [getElem?_snoc_lt hklt]⟩⟩
    -- TimeoutCloseOk
    · intro i ti c hc hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_to ti c hc).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)]
      rcases hTimClose i ti c hc hi with
        ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
      · have hjlt : j < i := lt_of_inResponse' hir
        left
        refine ⟨j, te, y, r2, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], ?_⟩
        rw [take_snoc_le tr e (by omega)]
        exact ⟨hpa, heo, hr2, hreach, hsyn⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    -- KeepAliveOk
    · exact forall_prefixes_snoc hKeepAlive (by rcases he_kind with rfl | rfl | rfl <;> trivial)
    -- CongestionRecordsOk
    · refine ⟨forall_prefixes_snoc hCongRec.1 (by rcases he_kind with rfl | rfl | rfl <;> trivial),
        fun i ti hi hest hcs heo j x m hij hj hss hdata => ?_,
        fun i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hest hcs heo
        rw [take_snoc_le tr e (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
          hCongRec.2.1 i ti hi hest hcs heo j x m hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hcwnd,
          fun hnr0 => by rw [take_snoc_le tr e (by omega)] at hnr0 ⊢; exact hss2 hnr0⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hacks hrec hlep hpc
        rw [take_snoc_le tr e (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
          hCongRec.2.2 i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hle⟩
    -- CaPerRttOk
    · intro i j s n x m hij hi hj hss hout
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hre_eq := reactionEnd_snoc_nonReaction tr e hnr hjlt
      have hre_le := reactionEnd_le_length tr hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      dsimp only
      rw [hre_eq, maxSmssInRange_snoc_lt tr e hhi_lt]
      simp only [tr', List.length_append, List.length_singleton]
      rw [range_filter_snoc (by simp; omega)]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x m hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
    -- CwndBoundOk
    · exact forall_prefixes_snoc hCwndBnd (by rcases he_kind with rfl | rfl | rfl <;> trivial)
    -- EceTimerOk
    · refine ⟨fun i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hmay hred hcv
        rw [take_snoc_le tr e (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [rtoAtReaction_snoc_nonReaction cfg.rto a tr e hnr hilt]⟩
      · have hklt := lt_of_getElem?_snoc_ne hk (hne_tim tk).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
        rw [take_snoc_le tr e (by omega)] at hmay hred hcv
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with | .timerExpired _ => False | _ => True) :=
          fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
        rw [rtoAtReaction_snoc_nonReaction cfg.rto a tr e hnr hilt]
        exact hEceTim.2 i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
    -- EcnResponseOk
    · intro i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hest hmay hcv hred
      rw [take_snoc_le tr e (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
    -- CwndReducedOk
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect j x m hij hj hnsyn hnd hnp => ?_,
        fun i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hcv hrec hect
        rw [take_snoc_le tr e (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hest hect
        rw [take_snoc_le tr e (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hest hmay hect hcv hred
        rw [take_snoc_le tr e (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cwnd ti).symm
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_snoc_lt (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [take_snoc_le tr e (by omega)], hlt, by rwa [take_snoc_le tr e (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_snoc_lt (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_snoc_lt (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rwa [getElem?_snoc_lt (by omega)], h1, h2,
            by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩))
    -- CloseReportOk
    · intro i _
      refine ⟨fun x m hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoReset i x m hi hact
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x m hi hact
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]; exact hk⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_fin ti cl hfin).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    -- UrgentReportOk
    · intro i x m hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hn⟩
    -- SendUrgentOk
    · exact forall_prefixes_snoc hSendUrg (by rcases he_kind with rfl | rfl | rfl <;> trivial)
    -- WindowUpdateBackedOk
    · intro i x m hi
      dsimp only
      intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      have hilt := lt_of_getElem?_snoc_ne hi (hne_sent x m).symm
      have hjlt : j < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hba hwu hall ⊢
      rw [take_snoc_le tr e (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_snoc_lt (by omega)])
      exact hWinUpd i x m hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
    -- UserCallsStateOk
    · refine forall_prefixes_snoc hUserState ?_
      rcases he_kind with rfl | rfl | rfl
      · obtain ⟨hlv, hnc, -, -⟩ := hclose_ok rfl
        exact ⟨hlv, fun ⟨hc, _⟩ => by rw [hnc] at hc; cases hc⟩
      · exact habort_user rfl
      · trivial
    -- OpenOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x m hij hj hsyn => ?_⟩
      · by_cases hilt : i < tr.length
        · rw [getElem?_snoc_lt hilt] at hi
          obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
          refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x m hij hj hsyn hmid => ?_), h3⟩
          · obtain ⟨hla, hs, hr⟩ := h1 l hl
            refine ⟨hla, fun x m hx => ?_, fun x m hx => ?_⟩
            · rw [List.mem_append, List.mem_singleton] at hx
              rcases hx with h | h
              · exact hs x m h
              · exact absurd h.symm (hne_sent x m)
            · rw [List.mem_append, List.mem_singleton] at hx
              rcases hx with h | h
              · exact hr x m h
              · exact absurd h.symm (hne_recv x m)
          · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
            rw [getElem?_snoc_lt hjlt] at hj
            have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
                y.seg.header.flags.syn = false :=
              fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_snoc_lt (by omega)])
            obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x m hij hj hsyn hmid'
            exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
              fun n hjn => haddr n (by rwa [getElem?_snoc_lt hjlt] at hjn)⟩
        · have hieq : i = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
          subst hieq
          have heq : e = .user ti ci := Option.some.inj (by simpa [tr'] using hi)
          rcases he_kind with rfl | rfl | rfl <;> cases heq <;>
            exact ⟨(fun _ h => by rcases h with ⟨_, _, h⟩ | h <;> cases h),
              (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x m hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
    -- PushOk
    · intro hnf; exact forall_prefixes_snoc (hPush hnf) (by rcases he_kind with rfl | rfl | rfl <;> trivial)
    -- IcmpOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_rep ti _).symm
        rw [getElem?_snoc_lt hilt] at hi
        exact hIcmp.1 i ti ci hi
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie).symm
        rw [getElem?_snoc_lt hilt] at hi
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [take_snoc_le tr e (by omega)] at hinf hron
          have hi1 : i + 1 < tr.length := hNoIcmp i ti ie hi hsoft hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [getElem?_snoc_lt hi1]⟩
        · refine ⟨fun x m hk hrst => ?_, fun tk hk => ?_⟩
          · have hklt := lt_of_getElem?_snoc_ne hk (hne_sent x m).symm
            have hi1 : i + 1 < tr.length := by omega
            rw [getElem?_snoc_lt hklt] at hk
            rw [take_snoc_le tr e (by omega)]
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').1 x m hk hrst
          · by_cases hklt : k < tr.length
            · have hi1 : i + 1 < tr.length := by omega
              rw [getElem?_snoc_lt hklt] at hk
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                fun j hij hjk => by
                  obtain ⟨t', r, hj⟩ := hrep j hij hjk
                  exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
              exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').2 tk hk
            · have hkeq : k = tr.length := by
                have := (List.getElem?_eq_some_iff.mp hk).1; simp [tr'] at this; omega
              subst hkeq
              rcases he_kind with rfl | rfl | rfl
              · simp [tr'] at hk
              · simp [tr'] at hk
              · obtain ⟨j_ab, hab_lt, hab_at, hno_icmp_after⟩ := habort_close rfl
                have hi_lt_ab : i < j_ab := by
                  by_contra hge
                  by_cases heq : i = j_ab
                  · subst heq; rw [hab_at] at hi; cases hi
                  · exact hno_icmp_after i ti ie (by omega) hi
                obtain ⟨t', r, hrep_j⟩ := hrep j_ab hi_lt_ab hab_lt
                rw [getElem?_snoc_lt hab_lt, hab_at] at hrep_j
                cases hrep_j
    -- IpFieldsOk
    · exact forall_prefixes_snoc hIpFields (by rcases he_kind with rfl | rfl | rfl <;> trivial)
    -- LossRecoveryOk
    · refine ⟨fun i ti y hi _ hep => ?_, fun i j s n x m ep hij hi hj hss hep hout => ?_,
        fun i x m hi hrep _ => ?_, fun i x m hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hr => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
          by rwa [getElem?_snoc_lt hklt], hle⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hss hep
        rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
        simp only [tr', List.length_append, List.length_singleton]
        rw [range_filter_snoc (by rcases he_kind with rfl | rfl | rfl <;> simp)]
        refine le_trans (le_of_eq (congrArg List.length ?_))
          (hLossRec.2.1 i j s n x m ep hij hi hj hss hep hout)
        apply List.filter_congr
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp hk
        rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega), take_snoc_le tr e (show i ≤ tr.length by omega)]
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
          by rwa [getElem?_snoc_lt hklt], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
        have hklt := lt_of_getElem?_snoc_ne hk (hne_cong tk cv).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
        rw [take_snoc_le tr e (by omega)] at hrep
        rw [take_snoc_le tr e (by omega)] at hcub hpc
        rw [reactionEnd_snoc_nonReaction tr e hnr hilt] at hrek
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ j →
                 ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hjk e' hj
          have hm := hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hre pc' hpc'
            exact hm (by rw [reactionEnd_snoc_nonReaction tr e hnr hilt]; exact hre) pc'
              (by rwa [take_snoc_le tr e (by omega)])
          | _ => exact hm
        exact hLossRec.2.2.2.1 i x m hi hrep k tk cv hrek hk hcub hmid' pc hpc
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x' m').symm
        have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
        have hi'lt : i' < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hi'lt] at hi'; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hrep
        rw [take_snoc_le tr e (by omega)] at hss
        rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
        have hre_eq := reactionEnd_snoc_nonReaction tr e hnr hjlt
        have hre_le := reactionEnd_le_length tr hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        rw [hre_eq] at hmid ⊢
        rw [maxSmssInRange_snoc_lt tr e hhi_lt]
        simp only [tr', List.length_append, List.length_singleton]
        rw [range_filter_snoc (by simp; omega)]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hkh e' hk
          have hm := hmid k hik hkh e' (by rwa [getElem?_snoc_lt (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hre pc' hpc'
            exact hm (by rw [reactionEnd_snoc_nonReaction tr e hnr hilt]; exact hre) pc'
              (by rwa [take_snoc_le tr e (by omega)])
          | _ => exact hm
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
      · dsimp only
        intro hdisj
        have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
          by rwa [getElem?_snoc_lt hklt], hpc, h1, h2, h3, h4⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_sent s n).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hss hep hr
        simp only [tr', List.length_append, List.length_singleton]
        rw [range_filter_snoc (by rcases he_kind with rfl | rfl | rfl <;> simp)]
        refine le_trans (le_of_eq (congrArg List.length ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hr)
        apply List.filter_congr
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp hk
        rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
    -- LocalAddressOk
    · intro i j x m hij hj
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j x m hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [getElem?_snoc_lt hilt] at hi),
        fun y n hi => h2 y n (by rwa [getElem?_snoc_lt hilt] at hi)⟩
    -- ReturnRouteFromOptionOk
    · intro x m hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | h
      · exact hRetRoute x m h
      · exact absurd h.symm (hne_recv x m)
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · exact forall_prefixes_snoc hSendData (by rcases he_kind with rfl | rfl | rfl <;> trivial)
    · exact forall_prefixes_snoc hSendAfter (by rcases he_kind with rfl | rfl | rfl <;> trivial)
    · exact forall_prefixes_snoc hFinAfter (by rcases he_kind with rfl | rfl | rfl <;> trivial)
    · exact forall_prefixes_snoc hAbortCall (fun _ => by rcases he_kind with rfl | rfl | rfl <;> trivial)
    · exact forall_prefixes_snoc hRecvData (by rcases he_kind with rfl | rfl | rfl <;> trivial)
    -- AbortCloseOk
    · intro i ti hi
      by_cases hilt : i < tr.length
      · rw [getElem?_snoc_lt hilt] at hi
        rcases hAbortClose i ti hi with
          ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
          ⟨j, hji, tj, ie, hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
        · exact Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩
        · exact Or.inr (Or.inl ⟨j, hji, tj, bs, er, by rwa [getElem?_snoc_lt (by omega)], hrec,
            by rw [htxs_eq]; exact ht1, by rw [hrxs_eq]; exact hr1⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie, by rwa [getElem?_snoc_lt (by omega)], hhard,
            by rwa [take_snoc_le tr e (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩))))
        · have hjl := TcpProtoSpec.lt_of_inResponse hji
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
            by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [take_snoc_le tr e (by omega)]⟩))))
      · have hieq : i = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
        subst hieq
        rcases he_kind with rfl | rfl | rfl
        · simp [tr'] at hi
        · simp [tr'] at hi
        · obtain ⟨j_ab, hab_lt, hab_at, -⟩ := habort_close rfl
          exact Or.inl ⟨j_ab, hab_lt, t, by rwa [getElem?_snoc_lt hab_lt]⟩
    -- RefusedOk
    · exact forall_prefixes_snoc hRefused (by rcases he_kind with rfl | rfl | rfl <;> trivial)
    -- CloseCallOk
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_uc ti).symm
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      · by_cases hilt : i < tr.length
        · rw [getElem?_snoc_lt hilt] at hi
          rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
          obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
          refine ⟨fun _ => ?_, fun hq _ => ?_⟩
          · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
            have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
          · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
            have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
        · have hieq : i = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
          subst hieq
          rcases he_kind with rfl | rfl | rfl
          · obtain ⟨-, -, hns, hnss⟩ := hclose_ok rfl
            rw [take_snoc_le tr _ (le_refl _), List.take_length] at hph
            rcases hph with h | h
            · exact absurd h hns
            · exact absurd h hnss
          · simp [tr'] at hi
          · simp [tr'] at hi
    -- LossDetectedOk, SynRequiresOpenOk
    · exact forall_prefixes_snoc hLossDet (by rcases he_kind with rfl | rfl | rfl <;> trivial)
    · exact forall_prefixes_snoc hSynReq (by rcases he_kind with rfl | rfl | rfl <;> trivial)
    -- UserTimeoutOk
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hexp
        have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt],
            fun j hij hjk x m => by rw [getElem?_snoc_lt (by omega)]; exact hns j hij hjk x m⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_to ti .timeout (Or.inl rfl)).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_snoc_le tr e (by omega)])
        · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [inResponse_snoc_le tr e (by omega)], by rwa [inResponse_snoc_le tr e (by omega)]⟩
    -- ReportSoundOk
    · intro i ti r hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_rep ti r).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hrs := hRepSound i ti r hi
      cases r with
      | closedNormally =>
        obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
        have hji := lt_of_inResponse' hir
        exact ⟨j, tc, cl, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hfin⟩
      | aborted =>
        rcases hrs with ⟨j, x, m, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
          ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
        · have hji := lt_of_inResponse' hir
          exact Or.inl ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], hact⟩
        · have hji := lt_of_inResponse' hir
          exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)
        · have hji := lt_of_inResponse' hir
          exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩))
        · have hji := lt_of_inResponse' hir
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)))
        · have hji := lt_of_inResponse' hir
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)))
      | refused =>
        obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
        have hji := lt_of_inResponse' hir
        exact ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)]⟩
      | closing =>
        obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
        have hji := lt_of_inResponse' hir
        exact ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
      | urgent n =>
        obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
        exact ⟨j, x, m, hji, by rwa [reactionEnd_snoc_nonReaction tr e hnr (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
          uOff, by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      | icmp ipv6 typ code =>
        obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
        have hji := lt_of_inResponse' hir
        exact ⟨j, t0, ie, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], h1, h2, h3, h4,
          by rwa [take_snoc_le tr e (by omega)]⟩
      | excessiveRetransmission =>
        rw [take_snoc_le tr e (by omega)]; exact hrs
      | userTimeout =>
        rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
        · have hji := lt_of_inResponse' hir
          exact Or.inl ⟨j, te, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
        · have hji := lt_of_inResponse' hir
          exact Or.inr ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
  -- NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x m hi hact
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      have := hNoReset i x m hi hact
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_fin ti cl hfin).symm
      rw [getElem?_snoc_lt hilt] at hi
      have := hNoClosed i ti cl hi hfin
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i x m hi hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hn⟩
    · intro i ti ie hi hsoft hinf hron
      have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hinf hron
      have := hNoIcmp i ti ie hi hsoft hinf hron
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i ti hi hlv hph
      by_cases hilt : i < tr.length
      · rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
        obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
        simp only [tr', List.length_append, List.length_singleton]
        exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
      · have hieq : i = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
        subst hieq
        rcases he_kind with rfl | rfl | rfl
        · obtain ⟨-, -, hns, hnss⟩ := hclose_ok rfl
          rw [take_snoc_le tr _ (le_refl _), List.take_length] at hph
          rcases hph with h | h
          · exact absurd h hns
          · exact absurd h hnss
        · simp [tr'] at hi
        · simp [tr'] at hi
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
      have := hNoR2 i ti hi y heo r2 hr2 hreach hpa
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · intro i x m hi hrep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hpc, h1, h2, h3, h4⟩
    · intro i j s n x m hij hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss honce
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hjlt], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hexp
      have := hNoUtExp i ti hi hexp
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl_to ti .timeout (Or.inl rfl)).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_snoc_le tr e (by omega)])
      · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [inResponse_snoc_le tr e (by omega)], by rwa [inResponse_snoc_le tr e (by omega)]⟩

/-- Corollary 1: appending `.user t .close` on a live, non-closing, `synReceived`/
`synchronized` connection preserves `EndpointTraceUntimed ∧ NoPendingEndpointObligations`. -/
theorem endpoint_snoc_close_sync {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.closeRequested t]))
    (hlv : connectionLive a tr reopened = true)
    (hnc : tr.any Entry.closeCall = false)
    (hns : phase a (proj tr) ≠ .start)
    (hnss : phase a (proj tr) ≠ .synSent) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.user t .close]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [.user t .close]) reopened :=
  endpoint_snoc_user_or_abort_close cfgOf secret net tolPpm cfg a tr reopened t (.user t .close)
    (Or.inl rfl) htr hno ht
    (by rw [proj_snoc_close_user]; exact hvalid')
    (fun _ => ⟨hlv, hnc, hns, hnss⟩) (fun h => by cases h) (fun h => by cases h)

/-- Corollary 2: appending `.user t .abort` on any live connection preserves
`EndpointTraceUntimed ∧ NoPendingEndpointObligations`. -/
theorem endpoint_snoc_abort_user {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hlv : connectionLive a tr reopened = true) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.user t .abort]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [.user t .abort]) reopened :=
  endpoint_snoc_user_or_abort_close cfgOf secret net tolPpm cfg a tr reopened t (.user t .abort)
    (Or.inr (Or.inl rfl)) htr hno ht
    (by rw [proj_snoc_user (hnc := by decide)]; exact htr.2.2.2.2.1)
    (fun h => by cases h) (fun _ => hlv) (fun h => by cases h)

/-- Corollary 3: appending `.wire (.closed t .abort)` after `.user t .abort` (with
no later `.icmp`) preserves `EndpointTraceUntimed ∧ NoPendingEndpointObligations`. -/
theorem endpoint_snoc_closed_after_abort {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (j_ab : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.closed t .abort]))
    (hab_lt : j_ab < tr.length)
    (hab_at : tr[j_ab]? = some (.user t .abort))
    (hno_icmp : ∀ i t0 ie, j_ab < i → tr[i]? ≠ some (.icmp t0 ie)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.wire (.closed t .abort)]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [.wire (.closed t .abort)]) reopened :=
  endpoint_snoc_user_or_abort_close cfgOf secret net tolPpm cfg a tr reopened t
    (.wire (.closed t .abort)) (Or.inr (Or.inr rfl)) htr hno ht
    (by rw [proj_snoc_closed]; exact hvalid')
    (fun h => by cases h) (fun h => by cases h)
    (fun _ => ⟨j_ab, hab_lt, hab_at, hno_icmp⟩)

end TcpLayerTopCloseUserRfc

#print axioms TcpLayerTopCloseUserRfc.validTraceUntimed_snoc_closed
#print axioms TcpLayerTopCloseUserRfc.validTraceUntimed_snoc_abort_rst
#print axioms TcpLayerTopCloseUserRfc.endpoint_snoc_close_sync
#print axioms TcpLayerTopCloseUserRfc.endpoint_snoc_abort_user
#print axioms TcpLayerTopCloseUserRfc.endpoint_snoc_closed_after_abort
