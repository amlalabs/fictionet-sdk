import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

/-! # TcpLayerTopRecoverable: the synchronized-state abort RST: construction and the observers it keeps -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable
variable {Message : Type}

/-! ## Pure `TcpProtoSpec` endpoint finishing lemmas (normal close, report, abort `<RST>`) -/

section EndpointFinish

open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-! ### Synchronized-state abort `<RST>` construction and preservation -/

/-- Unframed abort `<RST>` segment `<SEQ=SND.NXT><CTL=RST>` for `pair`. -/
def abortSeg (pair : Pair Address) (seqNo : UInt32) : Segment :=
  { header :=
      { srcPort := pair.localSocket.port
        dstPort := pair.remoteSocket.port
        seq := seqNo
        ack := 0
        dataOffset := 5
        reserved := 0
        flags := { cwr := false, ece := false, urg := false, ack := false,
                   psh := false, rst := true, syn := false, fin := false }
        window := 0
        checksum := 0
        urgent := 0 }
    options := []
    data := [] }

/-- Framed and encoded abort `<RST>` transmission at time `t`. -/
def abortTx (net : Network) (pair : Pair Address) (seqNo : UInt32) (t : Nat) : Tx :=
  let s := abortSeg pair seqNo
  { t := t
    seg := WireRoundTrip.sent net s
    bytes := WireRoundTrip.encode net s
    ect := false
    dontFragment := true
    loc := { rcvWnd := 0, held := fun _ => false, sndUp := none, ipOptionSize := 0 } }

/-- IP send metadata (`ttl`, `diffserv`, `localAddress`, `sourceRoute`) for the abort `<RST>`. -/
def abortMore (cfg : EndpointConfig) (tr : List (Entry Message)) (pair : Pair Address) : SendMore :=
  { ttl := ttlNow cfg tr
    diffserv := diffservNow cfg tr
    localAddress := pair.localSocket.address
    sourceRoute :=
      match userRoute tr with
      | some r => some r
      | none => if openedPassively tr then (returnRoutes tr).head? else none }

theorem abortTx_encodes (net : Network) (pair : Pair Address) (seqNo : UInt32) (t : Nat) :
    Encodes net (abortTx net pair seqNo t).seg (abortTx net pair seqNo t).bytes := by
  apply WireRoundTrip.encode_encodes
  · exact ⟨fun _ h => (by cases h), by simp [abortSeg, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes]⟩
  · unfold maxSegmentLen; cases net <;> simp [abortSeg, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes]

theorem abortTx_fields (net : Network) (pair : Pair Address) (seqNo : UInt32) (t : Nat) :
    (abortTx net pair seqNo t).seg.header.srcPort = pair.localSocket.port ∧
    (abortTx net pair seqNo t).seg.header.dstPort = pair.remoteSocket.port ∧
    (abortTx net pair seqNo t).seg.header.seq = seqNo ∧
    (abortTx net pair seqNo t).seg.header.ack = 0 ∧
    (abortTx net pair seqNo t).seg.header.flags =
      { cwr := false, ece := false, urg := false, ack := false,
        psh := false, rst := true, syn := false, fin := false } ∧
    (abortTx net pair seqNo t).seg.header.window = 0 ∧
    (abortTx net pair seqNo t).seg.options = [] ∧
    (abortTx net pair seqNo t).seg.data = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem abortTx_sndState (net : Network) (pair : Pair Address) (a : Agreed) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    sndState a (p ++ [.sent (abortTx net pair seqNo t)]) = sndState a p := by
  unfold sndState
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
  simp [sndStep, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]

theorem abortTx_rxs (net : Network) (pair : Pair Address) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    rxs (p ++ [.sent (abortTx net pair seqNo t)]) = rxs p := by
  simp [rxs, List.filterMap_append, Event.rx?]

theorem abortTx_ourSyns (net : Network) (pair : Pair Address) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    ourSyns (p ++ [.sent (abortTx net pair seqNo t)]) = ourSyns p := by
  simp [ourSyns, txs, List.filterMap_append, Event.tx?, List.filter_append,
    abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.isSyn]

theorem abortTx_ourFinSeq (net : Network) (pair : Pair Address) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    ourFinSeq (p ++ [.sent (abortTx net pair seqNo t)]) = ourFinSeq p := by
  simp [ourFinSeq, txs, List.filterMap_append, Event.tx?, List.find?_append,
    abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]

theorem abortTx_established (net : Network) (pair : Pair Address) (a : Agreed) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    established a (p ++ [.sent (abortTx net pair seqNo t)]) = established a p := by
  unfold established
  rw [show peerSyn (p ++ [.sent (abortTx net pair seqNo t)]) = peerSyn p from by
    unfold peerSyn; rw [abortTx_rxs], abortTx_sndState]

theorem abortTx_phase (net : Network) (pair : Pair Address) (a : Agreed) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    phase a (p ++ [.sent (abortTx net pair seqNo t)]) = phase a p := by
  unfold phase
  rw [abortTx_established, show peerSyn (p ++ [.sent (abortTx net pair seqNo t)]) = peerSyn p from by
    unfold peerSyn; rw [abortTx_rxs], abortTx_ourFinSeq, abortTx_ourSyns]

theorem abortTx_ended (net : Network) (pair : Pair Address) (p : List Event)
    (seqNo : UInt32) (t : Nat) (hnrst : awaitingRstClose p = false) (hne : ended p = false) :
    ended (p ++ [.sent (abortTx net pair seqNo t)]) = false := by
  rw [Uniq.ended_snoc, hne, hnrst]; rfl

theorem abortTx_awaitingRstClose (net : Network) (pair : Pair Address) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    awaitingRstClose (p ++ [.sent (abortTx net pair seqNo t)]) = false := by
  simp [awaitingRstClose, lastRxTx, List.filter_append]

theorem abortTx_pendingAbort (net : Network) (pair : Pair Address) (a : Agreed) (p : List Event)
    (seqNo : UInt32) (t : Nat)
    (hno_rst : ∀ o, Reply.rst o ∉ owedReplies a p) :
    pendingAbort a (p ++ [.sent (abortTx net pair seqNo t)]) = true := by
  unfold pendingAbort
  simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
    List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
    List.append_nil]
  have hrst : (abortTx net pair seqNo t).seg.header.flags.rst = true := rfl
  rw [hrst, Bool.true_and]
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false]
  intro q hq
  cases q with
  | rst o => exact absurd hq (hno_rst o)
  | ack _ | ackData | synAck => simp

theorem abortTx_activeClose (net : Network) (pair : Pair Address) (a : Agreed) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    activeClose a (p ++ [.sent (abortTx net pair seqNo t)]) = activeClose a p := by
  unfold activeClose
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.find?_append]
  cases List.find? (fun pe => match pe.2 with
      | .closeRequested _ => true
      | .sent x => x.seg.header.flags.fin && !x.seg.header.flags.rst
      | _ => false) (withPrefix p) with
  | some _ => rfl
  | none => simp [abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]

theorem abortTx_lastAck (net : Network) (pair : Pair Address) (a : Agreed) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    lastAck a (p ++ [.sent (abortTx net pair seqNo t)]) = lastAck a p := by
  unfold lastAck peerFinSeq
  rw [abortTx_activeClose, abortTx_ourFinSeq]
  cases h1 : receiveState a p with
  | none =>
    have h2 : receiveState a (p ++ [.sent (abortTx net pair seqNo t)]) = none := by
      rw [Uniq.receiveState_snoc, h1]; rfl
    rw [h2]
  | some q =>
    have h2 : receiveState a (p ++ [.sent (abortTx net pair seqNo t)]) =
        some { q with queued := q.queued.filter fun y =>
          (abortTx net pair seqNo t).loc.held y || q.fin == some y } := by
      rw [Uniq.receiveState_snoc, h1]; rfl
    rw [h2]; rfl

theorem abortTx_timeWait (net : Network) (pair : Pair Address) (a : Agreed) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    timeWait a (p ++ [.sent (abortTx net pair seqNo t)]) = timeWait a p := by
  unfold timeWait ourFinAcked peerFinSeq
  rw [abortTx_activeClose, abortTx_ourFinSeq, abortTx_sndState]
  cases h1 : receiveState a p with
  | none =>
    have h2 : receiveState a (p ++ [.sent (abortTx net pair seqNo t)]) = none := by
      rw [Uniq.receiveState_snoc, h1]; rfl
    rw [h2]
  | some q =>
    have h2 : receiveState a (p ++ [.sent (abortTx net pair seqNo t)]) =
        some { q with queued := q.queued.filter fun y =>
          (abortTx net pair seqNo t).loc.held y || q.fin == some y } := by
      rw [Uniq.receiveState_snoc, h1]; rfl
    rw [h2]; rfl

theorem agreedOk_snoc_abortTx (v : IpVersion) (r : Nat) (net : Network) (pair : Pair Address)
    (p : List Event) (seqNo : UInt32) (t : Nat) (a : Agreed)
    (h : AgreedOk v r p a) :
    AgreedOk v r (p ++ [.sent (abortTx net pair seqNo t)]) a := by
  have hrxs := abortTx_rxs net pair p seqNo t
  have hoss := abortTx_ourSyns net pair p seqNo t
  have hps : peerSyn (p ++ [.sent (abortTx net pair seqNo t)]) = peerSyn p := by
    unfold peerSyn; rw [hrxs]
  have hpss : peerSyns (p ++ [.sent (abortTx net pair seqNo t)]) = peerSyns p := by
    unfold peerSyns
    rw [hrxs, TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.findSome?_append]
    simp
  have hhs : handshakeSeen (p ++ [.sent (abortTx net pair seqNo t)]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hoss]
  have hcs : crossingSyns (p ++ [.sent (abortTx net pair seqNo t)]) = crossingSyns p := by
    unfold crossingSyns; rw [hoss, hrxs]
  have hws : windowScaleSeen (p ++ [.sent (abortTx net pair seqNo t)]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hpss, hoss]
  have hcas : crossingAckSeen (p ++ [.sent (abortTx net pair seqNo t)]) = crossingAckSeen p :=
    TcpProtoSpec.Progress.crossingAckSeen_snoc_sent p _ (by
      simp [abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.isInitialSyn])
  have hcos : crossingOptionsSettled (p ++ [.sent (abortTx net pair seqNo t)]) = crossingOptionsSettled p := by
    unfold crossingOptionsSettled; rw [hcas, hoss, hpss]
  unfold AgreedOk at h ⊢
  rw [hps, hhs, hpss, hoss, hcs, hws, hcos]
  exact h

/-- `ValidTraceUntimed` preserved when appending `.sent (abortTx net pair (sndState a p).nxt t)`. -/
theorem validTraceUntimed_snoc_abortTx (net : Network) (pair : Pair Address) (a : Agreed)
    (p : List Event) (t : Nat)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (ht : ∀ ev ∈ p, ev.time ≤ t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hnpa : pendingAbort a p = false)
    (hab : abortMayRst a p = true)
    (hports : (∀ x, Event.sent x ∈ p →
        x.seg.header.srcPort = pair.localSocket.port ∧ x.seg.header.dstPort = pair.remoteSocket.port) ∧
      (∀ x, Event.received x ∈ p →
        x.seg.header.dstPort = pair.localSocket.port ∧ x.seg.header.srcPort = pair.remoteSocket.port)) :
    ValidTraceUntimed cfgOf secret net tolPpm a
      (p ++ [.sent (abortTx net pair (sndState a p).nxt t)]) := by
  set tx := abortTx net pair (sndState a p).nxt t
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hns : lastAck a p = false ∧ timeWait a p = false := by
    unfold abortMayRst at hab
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hab
    exact ⟨hab.1.2, hab.2⟩
  refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
  · -- ConnectionPortsOk
    unfold ConnectionPortsOk
    dsimp only
    rw [List.filterMap_append]
    have hall : ∀ q ∈ p.filterMap (fun e => match e with
        | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
        | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
        | _ => none), q = (pair.localSocket.port, pair.remoteSocket.port) := by
      intro q hq
      obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
      cases e with
      | sent x =>
        simp only [Option.some.injEq] at hfe
        have ⟨h1, h2⟩ := hports.1 x he
        rw [← hfe, h1, h2]
      | received x =>
        simp only [Option.some.injEq] at hfe
        have ⟨h1, h2⟩ := hports.2 x he
        rw [← hfe, h1, h2]
      | _ => simp at hfe
    intro x hx y hy
    rw [List.mem_append] at hx hy
    have hxe : x = (pair.localSocket.port, pair.remoteSocket.port) := by
      rcases hx with h1 | h2
      · exact hall x h1
      · simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg] at h2; exact h2
    have hye : y = (pair.localSocket.port, pair.remoteSocket.port) := by
      rcases hy with h1 | h2
      · exact hall y h1
      · simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg] at h2; exact h2
    rw [hxe, hye]
  · intro cap hc; rw [abortTx_sndState]; exact hCap cap hc
  · exact timesOk_snoc p (.sent tx) hTimes ht
  · intro hag hany
    have hany' : (txs p).any (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true := by
      simp only [txs, List.filterMap_append, List.any_append] at hany
      rcases Bool.or_eq_true _ _ |>.mp hany with h1 | h2
      · exact h1
      · simp [Event.tx?, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.tsValues] at h2
    have h1 := hTsClk hag hany'
    have hfn : bytesSent (p ++ [.sent tx]) = bytesSent p := by
      funext t0
      simp only [bytesSent, txs, List.filterMap_append, Event.tx?, List.filter_append,
        List.map_append, List.sum_append]
      have h0 : ((([Event.sent tx].filterMap Event.tx?).filter (·.t ≤ t0)).map (·.seg.data.length)).sum = 0 := by
        simp only [List.filterMap_cons, Event.tx?, List.filterMap_nil, List.filter_cons, List.filter_nil]
        split <;> simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]
      rw [h0, Nat.add_zero]
    rw [hfn]; exact h1
  · intro hne_syn
    rw [abortTx_ourSyns] at hne_syn
    exact hIsn hne_syn
  · refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n ≤ p.length
      · rw [take_snoc_le p _ hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.sent tx]).take n = p ++ [Event.sent tx] :=
          List.take_of_length_le (by simp; omega)
        have has : acksSpent a (p ++ [.sent tx]) = acksSpent a p := by
          unfold acksSpent
          rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.filter_append]
          simp [bareAck, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]
        rw [htk, has, abortTx_rxs]
        have := hAckCnt.1 p.length
        rwa [List.take_length] at this
    · intro pe hpe
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h1 | rfl
      · exact hAckCnt.2 pe h1
      · intro hba; simp [bareAck, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg] at hba
  · intro pe hpe
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h1 | rfl
    · exact hEvs pe h1
    · have hlen_tx : tx.bytes.length = 20 := by
        show (WireRoundTrip.encode net (abortSeg pair (sndState a p).nxt)).length = 20
        rw [WireRoundTrip.encode_length]
        simp [abortSeg, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes]
      have hpl_ge : fixedHeaderLen ≤ pathLimit ((cfgOf secret).pathVersion net.version) p := by
        have hgo_pl : ∀ (acc : Nat) (xs : List Event), fixedHeaderLen ≤ acc →
            (∀ e ∈ xs, match e with
              | .pathMtuReduced _ n | .pathMtuConfirmed _ n => fixedHeaderLen ≤ n
              | _ => True) →
            fixedHeaderLen ≤ xs.foldl (fun limit e =>
              match e with
              | .pathMtuReduced _ n => min limit n
              | .pathMtuConfirmed _ n => min ((cfgOf secret).pathVersion net.version).initialPathLimit n
              | _ => limit) acc := by
          intro acc xs
          induction xs generalizing acc with
          | nil => intro h _; exact h
          | cons e0 r0 ih0 =>
            intro hacc hall
            simp only [List.foldl_cons]
            apply ih0 _ _ (fun e he => hall e (List.mem_cons_of_mem _ he))
            have h0 := hall e0 List.mem_cons_self
            cases e0 with
            | pathMtuReduced _ n => exact Nat.le_min.mpr ⟨hacc, h0⟩
            | pathMtuConfirmed _ n => exact Nat.le_min.mpr ⟨hPl1, h0⟩
            | _ => exact hacc
        apply hgo_pl _ p hPl1
        intro e he
        obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp he
        have hev := hEvs (p.take idx, e) (Uniq.mem_withPrefix_of_getElem? p hidx)
        cases e with
        | pathMtuReduced _ n => exact hev.2.2.2.2.2.2.1
        | pathMtuConfirmed _ n => exact hev.2.2.2.2.2.2.1
        | _ => trivial
      refine ⟨agreedOk_snoc_abortTx _ _ net pair p _ t a hAg, hne,
        fun h => absurd h (by simp [hnrst]),
        fun h => absurd h (by simp [hnpa]),
        fun h1 _ => absurd h1 (by simp [hns.1]),
        fun h1 _ => absurd h1 (by simp [hns.2]),
        abortTx_encodes net pair _ t, ?_,
        fun _ _ => ⟨rfl, by rw [hlen_tx]; simp only [tx, abortTx, Nat.add_zero]; exact hpl_ge⟩,
        by rw [hlen_tx]; cases net <;> simp [maxSegmentLen, tx, abortTx],
        by rw [hlen_tx]; simpa [mmsSFor, tx, abortTx, fixedHeaderLen] using hpl_ge,
        by simp [SegmentSizeOk, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]⟩
      -- `SendRules (cfgOf secret) a p tx`
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [SendSequenceOk, keepAliveForm, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]
      · intro _; exact ⟨rfl, rfl, rfl⟩
      · cases owedReplies a p with
        | nil => intro _; exact ⟨hab, rfl, rfl, rfl⟩
        | cons _ _ => exact Or.inr (Or.inr (Or.inl ⟨rfl, hab, rfl, rfl, rfl⟩))
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro _ h; cases h
      · intro v hv; simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.mssValues] at hv
      · intro c hc; simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.wsValues] at hc
      · simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]
      · intro h; simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.isSynAck] at h
      · intro _ h; cases h
      · intro q hq; simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.tsValues] at hq
      · intro h; simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.hasSackPermitted] at h
      · intro bs hbs; simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.sackValues] at hbs
      · intro y hy; simp [tx, abortTx] at hy
      · intro h; cases h
      · intro _ _ _ h; cases h
      · simp [DataWindowOk, keepAliveForm, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]
      · intro h; simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.isEcnSetupSynAck] at h
      · intro h; cases h
      · intro h; cases h
      · intro _ _ _ hnd; simp [newData, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg] at hnd
      · intro _ _ _; rfl
      · intro _ h; cases h
      · simp [OfferedEdgeOk, keepAliveForm, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]

theorem ackDeadlinesOkCalls_and_no_missed_snoc_abortTx
    {l : List (HostCalls.CallsEv Message)} {nm : Nat} {net : Network} {pair : Pair Address}
    {a : Agreed} {p : List Event} {seqNo : UInt32} {t : Nat}
    (hackd : HostCalls.AckDeadlinesOkCalls l nm a p)
    (hno_missed : ∀ i r, p[i]? = some (.received r) → needsAck a (p.take i) r = true →
      (∃ k tx, i < k ∧ p[k]? = some (.sent tx) ∧
        (tx.t < r.t + ackDelayMs ∨ HostCalls.AckDeferredBelow l nm r) ∧
        acksRx a (p.take i) r tx = true) ∨
      t < r.t + ackDelayMs ∨ HostCalls.AckDeferredBelow l nm r) :
    let p' := p ++ [.sent (abortTx net pair seqNo t)]
    HostCalls.AckDeadlinesOkCalls l nm a p' ∧
    ∀ i r, p'[i]? = some (.received r) → needsAck a (p'.take i) r = true →
      (∃ k tx, i < k ∧ p'[k]? = some (.sent tx) ∧
        (tx.t < r.t + ackDelayMs ∨ HostCalls.AckDeferredBelow l nm r) ∧
        acksRx a (p'.take i) r tx = true) ∨
      t < r.t + ackDelayMs ∨ HostCalls.AckDeferredBelow l nm r := by
  set tx0 := abortTx net pair seqNo t
  constructor
  · intro i j r hij hi hna ⟨e, hj, hle⟩
    have hjlt : j < p.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
    have hilt : i < p.length := by omega
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le p _ (by omega)] at hna
    by_cases hjeq : j = p.length
    · subst hjeq
      have he' : e = .sent tx0 := Option.some.inj (by simpa using hj.symm)
      subst he'
      rcases hno_missed i r hi hna with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
      · rcases htime with hkt | hdef
        · have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact Or.inl ⟨k, tx, hik, hklt, by rwa [getElem?_snoc_lt hklt], hkt,
            by rwa [take_snoc_le p _ (by omega)]⟩
        · exact Or.inr hdef
      · exact False.elim (by simp [Event.time, tx0, abortTx] at hle; omega)
      · exact Or.inr hdef
    · have hj' : j < p.length := by omega
      rw [getElem?_snoc_lt hj'] at hj
      rcases hackd i j r hij hi hna ⟨e, hj, hle⟩ with ⟨k, tx, hik, hkj, hk, hkt, hacks⟩ | hdef
      · exact Or.inl ⟨k, tx, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hkt,
          by rwa [take_snoc_le p _ (by omega)]⟩
      · exact Or.inr hdef
  · intro i r hi hna
    have hilt := lt_of_getElem?_snoc_ne hi (by simp)
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le p _ (by omega)] at hna
    rcases hno_missed i r hi hna with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
    · have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact Or.inl ⟨k, tx, hik, by rwa [getElem?_snoc_lt hklt], htime,
        by rwa [take_snoc_le p _ (by omega)]⟩
    · exact Or.inr (Or.inl hlt_t)
    · exact Or.inr (Or.inr hdef)

end EndpointFinish

end TcpLayerTopRecoverable
