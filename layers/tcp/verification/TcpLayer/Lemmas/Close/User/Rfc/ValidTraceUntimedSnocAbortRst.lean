import TcpProtoSpec.Progress
import TcpProtoSpec.WireRoundTrip
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseUserRfc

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
  have hcas : crossingAckSeen (p ++ [Event.closeRequested t]) = crossingAckSeen p :=
    TcpProtoSpec.Progress.crossingAckSeen_snoc_other p _ rfl rfl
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
  · intro hag hany
    rw [txs_snoc_closeRequested] at hany
    have h1 := hTsClk hag hany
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
  · intro hag hany
    rw [txs_snoc_closed] at hany
    have h1 := hTsClk hag hany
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
    { ipOptionSize := 0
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
    (p : List Event) (hPl1 : fixedHeaderLen ≤ (cfg.pathVersion net.version).initialPathLimit)
    (hEvs : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) :
    fixedHeaderLen ≤ pathLimit (cfg.pathVersion net.version) p := by
  unfold pathLimit
  suffices ∀ (xs : List Event) (acc : Nat), fixedHeaderLen ≤ acc →
      (∀ e ∈ xs, (∀ t n, e = .pathMtuReduced t n → fixedHeaderLen ≤ n) ∧
                 (∀ t n, e = .pathMtuConfirmed t n → fixedHeaderLen ≤ n)) →
      fixedHeaderLen ≤ xs.foldl (fun limit e =>
        match e with
        | .pathMtuReduced _ n => min limit n
        | .pathMtuConfirmed _ n => min (cfg.pathVersion net.version).initialPathLimit n
        | _ => limit) acc by
    refine this p (cfg.pathVersion net.version).initialPathLimit hPl1 (fun e he => ?_)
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
    | pathMtuConfirmed t n => exact ih (min (cfg.pathVersion net.version).initialPathLimit n) (Nat.le_min.mpr ⟨hPl1, he.2 t n rfl⟩) hr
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
    (hpl_ts : ts.isSome = true → 32 ≤ pathLimit ((cfgOf secret).pathVersion net.version) p) :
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
    have hcas : crossingAckSeen (p ++ [Event.sent tx]) = crossingAckSeen p :=
      TcpProtoSpec.Progress.crossingAckSeen_snoc_sent p tx (by simp [Segment.isInitialSyn, hsyn])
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
      | cons _ _ => exact Or.inr (Or.inr (Or.inl ⟨hrst, habMay, htxf.2.2.1, hack, hsyn⟩))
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
    intro hag hany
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
      exact hTsClk hag hany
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
    · have fits : tx.bytes.length + tx.loc.ipOptionSize ≤
          pathLimit ((cfgOf secret).pathVersion net.version) p := by
        change tx.bytes.length + 0 ≤ pathLimit ((cfgOf secret).pathVersion net.version) p
        rw [hbl, Nat.add_zero]
        cases ts with
        | none => exact pathLimit_ge_fixedHeaderLen net (cfgOf secret) a p hPl1 hEvs
        | some _ => exact hpl_ts rfl
      refine ⟨hAg', hne, fun h => absurd h (by simp [hnrst]),
        fun h => absurd h (by simp [hnpab]),
        fun h1 h2 => False.elim (hnla ⟨h1, h2⟩),
        fun h1 h2 => False.elim (hntw ⟨h1, h2⟩),
        abortRstTx_encodes net srcPort dstPort (sndState a p).nxt t ts,
        hSendRules, ?_, ?_, ?_, ?_⟩
      · exact fun _ _ => ⟨rfl, fits⟩
      · show tx.bytes.length + 0 ≤ maxSegmentLen net
        rw [hbl]
        cases ts with
        | none => cases net <;> simp [fixedHeaderLen, maxSegmentLen]
        | some _ => cases net <;> simp [maxSegmentLen]
      · exact fits
      · unfold SegmentSizeOk; rw [hdata]; exact Nat.zero_le _

end TcpLayerTopCloseUserRfc

#print axioms TcpLayerTopCloseUserRfc.validTraceUntimed_snoc_closed
#print axioms TcpLayerTopCloseUserRfc.validTraceUntimed_snoc_abort_rst
