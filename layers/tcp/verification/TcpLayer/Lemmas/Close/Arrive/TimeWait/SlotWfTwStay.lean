import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.TwBranchEnv
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerTopCloseArriveTwClassify
open TcpLayerTopDataRfc (getElem?_snoc_lt take_snoc_of_le lt_length_of_getElem?_snoc_ne)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTimeWait

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # A `TIME-WAIT` row that stays in `TIME-WAIT`: slot well-formedness

`slotWf_tw_stay` proves `SlotWf` for a `TimeWait` row staying in `TimeWait`
(`TwStayRel`), and `TwStayOpen` names the observer facts the stay needs. The
finishers that use them are `finish_tw_stay` and `finish_tw_reset`.
-/

/-! ## Section 1: Pure `entries` / `proto` preservation helpers for `.received x m` -/

theorem lastCall_snoc_received {M α : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (f : UserCall → Option α) :
    lastCall (tr ++ [.received x m]) f = lastCall tr f := by
  unfold lastCall; simp [List.reverse_append]

theorem settings_snoc_received {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    nagleOn tcpEndpointConfig (tr ++ [.received x m]) = nagleOn tcpEndpointConfig tr ∧
    cubicOn (tr ++ [.received x m]) = cubicOn tr ∧
    r2Now tcpEndpointConfig (tr ++ [.received x m]) = r2Now tcpEndpointConfig tr ∧
    userTimeoutNow (tr ++ [.received x m]) = userTimeoutNow tr ∧
    keepAliveNow tcpEndpointConfig (tr ++ [.received x m]) = keepAliveNow tcpEndpointConfig tr ∧
    reportsOn tcpEndpointConfig (tr ++ [.received x m]) = reportsOn tcpEndpointConfig tr ∧
    diffservNow tcpEndpointConfig (tr ++ [.received x m]) = diffservNow tcpEndpointConfig tr ∧
    ttlNow tcpEndpointConfig (tr ++ [.received x m]) = ttlNow tcpEndpointConfig tr ∧
    openedPassively (tr ++ [.received x m]) = openedPassively tr := by
  have keep (defaults : Settings) : Settings.read defaults (tr ++ [.received x m]) = Settings.read defaults tr := by
    rw [Settings.read_append]
    rfl
  simp only [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow, ttlNow,
    settingsNow, keep, openedPassively, lastCall_snoc_received, and_self]

theorem streams_snoc_received {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    sendStream (tr ++ [Entry.received x m]) = sendStream tr ∧
    receivedStream (tr ++ [Entry.received x m]) = receivedStream tr ∧
    written (tr ++ [Entry.received x m]) = written tr ∧
    (tr ++ [Entry.received x m]).any Entry.closeCall = tr.any Entry.closeCall ∧
    (tr ++ [Entry.received x m]).any Entry.abortCall = tr.any Entry.abortCall := by
  have hss : sendStream (tr ++ [Entry.received x m]) = sendStream tr := by
    unfold sendStream; rw [List.filterMap_append]; simp
  refine ⟨hss, ?_, ?_, ?_, ?_⟩
  · unfold receivedStream; rw [List.filterMap_append]; simp
  · unfold written; rw [hss]
  · rw [List.any_append]; simp [Entry.closeCall]
  · rw [List.any_append]; simp [Entry.abortCall]

theorem listening_snoc_received_false {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (hps : (peerSyn (proj tr)).isSome = true) :
    listening (tr ++ [Entry.received x m]) = false := by
  unfold listening
  have hps' : (peerSyn (proj (tr ++ [Entry.received x m]))).isNone = false := by
    have hproj : proj (tr ++ [Entry.received x m]) = proj tr ++ [.received x] := by
      simp [proj, List.filterMap_append, Entry.event?]
    rw [hproj]
    unfold peerSyn rxs at hps ⊢
    rw [List.filterMap_append]
    cases h0 : (proj tr).filterMap Event.rx? with
    | nil => rw [h0] at hps; cases hps
    | cons a rest =>
      rw [h0] at hps
      cases h1 : (a :: rest).find? (fun r => r.seg.isSyn && r.d.action == .process) with
      | none => rw [h1] at hps; cases hps
      | some s =>
        rw [List.find?_append, h1]; rfl
  rw [hps']; simp

theorem sentBefore_snoc_tw {a : Agreed} {p : List Event} {x : Rx} (y : UInt32)
    (hiss : (sndState a p).iss.isSome = true)
    (huna_nxt : (sndState a p).una = (sndState a p).nxt)
    (hnsyn_i : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    sentBefore a (p ++ [.received x]) y = sentBefore a p y := by
  unfold sentBefore sentOctets
  have hwp : withPrefix (p ++ [.received x]) = withPrefix p ++ [(p, .received x)] := by
    have haux : ∀ acc xs, withPrefixAux acc (xs ++ [.received x]) = withPrefixAux acc xs ++ [(acc ++ xs, .received x)] := by
      intro acc xs; induction xs generalizing acc with
      | nil => simp [withPrefixAux]
      | cons u v ihv =>
        simp only [List.cons_append, withPrefixAux, ihv (acc ++ [u]), List.append_assoc,
          List.singleton_append, List.nil_append]
    simpa [withPrefix] using haux [] p
  rw [hwp, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  have hst := sndState_snoc_tw hiss huna_nxt hnsyn_i
  have hlt : lt32 (sndState a p).una (sndState a (p ++ [.received x])).una = false := by
    rw [hst.2.1]
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    unfold TcpProtoSpec.Before.lt32
    simp [UInt32.sub_self]
  rw [hlt]; rfl

theorem connectionLive_snoc_received {M : Type} (a : Agreed) (tr : List (Entry M))
    (reopened : Bool) (x : Rx) (m : RecvMore)
    (hlive : connectionLive a tr reopened = true)
    (hact_stay : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .process)
    (hph_eq : phase a (proj tr ++ [.received x]) = phase a (proj tr)) :
    connectionLive a (tr ++ [.received x m]) reopened = true := by
  unfold connectionLive at hlive ⊢
  have hproj : proj (tr ++ [.received x m]) = proj tr ++ [.received x] := by
    simp [proj, List.filterMap_append, Entry.event?]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hlive ⊢
  rw [hproj, ended_snoc_tw_stay hlive.2 hact_stay, hph_eq]
  refine ⟨?_, rfl⟩
  rw [List.any_append, Bool.or_eq_true]
  exact hlive.1.imp Or.inl id

theorem recvOctets_held_lookup_mem_queued {a : Agreed} {p : List Event} {rs : ReceiveState}
    {y : UInt32} {v : UInt8}
    (hrs : receiveState a p = some rs)
    (hlk : (recvOctets a p).held.lookup y = some v) :
    rs.queued.contains y = true := by
  have hmem_of_lookup : ∀ (xs : List (UInt32 × UInt8)), xs.lookup y = some v → (y, v) ∈ xs := by
    intro xs; induction xs with
    | nil => intro h; cases h
    | cons hd tl ih =>
      rcases hd with ⟨k, u⟩
      intro h; simp only [List.lookup_cons] at h
      cases hky : (y == k)
      · rw [hky] at h; exact List.mem_cons_of_mem _ (ih h)
      · rw [hky] at h; obtain rfl := Option.some.inj h; obtain rfl := beq_iff_eq.mp hky
        exact List.mem_cons_self ..
  have hsub : ∀ (q : List Event) (pair : UInt32 × UInt8),
      pair ∈ (recvOctets a q).held →
      match receiveState a q with
      | some c => c.queued.contains pair.1 = true
      | none => False := by
    intro q
    induction q using List.reverseRecOn with
    | nil => intro _ h; cases h
    | append_singleton pre e ih =>
      intro pair hmem
      have hwp : withPrefix (pre ++ [e]) = withPrefix pre ++ [(pre, e)] := by
        have haux : ∀ acc xs, withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
          intro acc xs; induction xs generalizing acc with
          | nil => simp [withPrefixAux]
          | cons u v ihv =>
            simp only [List.cons_append, withPrefixAux, ihv (acc ++ [u]), List.append_assoc,
              List.singleton_append, List.nil_append]
        simpa [withPrefix] using haux [] pre
      unfold recvOctets at hmem
      rw [hwp, List.foldl_append, List.foldl_cons, List.foldl_nil] at hmem
      change pair ∈ (recvOctetStep a (recvOctets a pre) (pre, e)).held at hmem
      cases e with
      | received r =>
        unfold recvOctetStep at hmem
        cases hc : receiveState a (pre ++ [.received r]) with
        | none =>
          rw [hc] at hmem
          have hpre := ih pair hmem
          cases hp : receiveState a pre with
          | none => rw [hp] at hpre; exact hpre
          | some c0 =>
            unfold receiveState at hc
            rw [hwp, List.foldl_append, List.foldl_cons, List.foldl_nil] at hc
            change receiveStep a (receiveState a pre) (pre, .received r) = none at hc
            rw [hp] at hc; unfold receiveStep receiveArrival at hc; dsimp only [Option.getD] at hc
            cases ht : r.taken
            · simp only [ht, Bool.not_false, ↓reduceIte] at hc; cases hc
            · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
              cases hf : c0.finDone
              · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hc; cases hc
              · simp only [hf, ↓reduceIte] at hc; cases hc
        | some c =>
          rw [hc] at hmem
          exact (List.mem_filter.mp hmem).2
      | sent t =>
        unfold recvOctetStep at hmem
        cases hc : receiveState a (pre ++ [.sent t]) with
        | none =>
          rw [hc] at hmem
          have hpre := ih pair hmem
          cases hp : receiveState a pre with
          | none => rw [hp] at hpre; exact hpre
          | some c0 =>
            unfold receiveState at hc
            rw [hwp, List.foldl_append, List.foldl_cons, List.foldl_nil] at hc
            change receiveStep a (receiveState a pre) (pre, .sent t) = none at hc
            rw [hp] at hc; simp [receiveStep] at hc
        | some c =>
          rw [hc] at hmem
          exact (List.mem_filter.mp hmem).2
      | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ | closeRequested _ | closed _ =>
        unfold recvOctetStep at hmem
        unfold receiveState; rw [hwp, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact ih pair hmem
  have h0 := hsub p (y, v) (hmem_of_lookup _ hlk)
  rw [hrs] at h0; exact h0

theorem peerFinSeq_snoc_tw {a : Agreed} {p : List Event} {rs : ReceiveState} {x : Rx}
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true) (hq : x.d.queued = rs.queued) :
    peerFinSeq a (p ++ [.received x]) = peerFinSeq a p := by
  unfold peerFinSeq
  rw [hrs, receiveState_snoc_tw hrs hdone hq]

/-! ## Section 2: `RowMatchesInc` and `SlotWf` for `TIME-WAIT` Stay -/

theorem keepAlive_snoc_process (a : Agreed) (p : List Event) (x : Rx)
    (hp : x.d.action = .process) :
    keepAlivesUnanswered a (p ++ [.received x]) = 0 ∧
    lastKeepAliveTime a (p ++ [.received x]) = none := by
  constructor
  · unfold keepAlivesUnanswered
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [hp]
  · unfold lastKeepAliveTime
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [hp]

/-- The credit after an arrival: one more, or one after an ACK; a withheld reply gives none. -/
theorem ackAllowance_snoc_received (a : Agreed) (p : List Event) (x : Rx) :
    ackAllowance a (p ++ [.received x]) =
      if x.replyWithheld then ackAllowance a p else
        (if (ackAllowance a p).2 then 1 else (ackAllowance a p).1 + 1, false) := by
  unfold ackAllowance
  rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  generalize List.foldl _ _ _ = credit
  obtain ⟨count, sent⟩ := credit
  cases x.replyWithheld <;> cases sent <;> rfl

theorem tsState_isSome_snoc_tw (a : Agreed) (p : List Event) (x : Rx)
    (hps : (peerSyn p).isSome = true) (hs : (tsState a p).isSome = true) :
    (tsState a (p ++ [.received x])).isSome = true := by
  conv_lhs => unfold tsState
  rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (tsStep a (tsState a p) (p, .received x)).isSome = true
  cases hc : tsState a p with
  | none => rw [hc] at hs; cases hs
  | some tc =>
    unfold tsStep rxEffect
    have hps' : (peerSyn p).isNone = false := by
      cases hp : peerSyn p <;> simp [hp] at hps ⊢
    simp only [hps', Bool.false_eq_true, ↓reduceIte]
    by_cases ht : tsOkNow a p = true <;> simp [ht]

theorem rtoRecoveryPoint_snoc_tw {a : Agreed} {tr : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna_nxt : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    rtoRecoveryPoint a (tr ++ [.received x m]) = rtoRecoveryPoint a tr := by
  conv_lhs => unfold rtoRecoveryPoint
  rw [TcpLayerTopCloseArriveOpenFinRfc.prefixes_snoc_of, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  have han : acksNew a (proj tr) x = false := acksNew_tw_false hiss huna_nxt hnsyn
  change (match rtoRecoveryPoint a tr with
    | none => none
    | some rp => if (acksNew a (proj tr) x && le32 rp (sndState a (proj (tr ++ [.received x m]))).una) = true
        then none else rtoRecoveryPoint a tr) = rtoRecoveryPoint a tr
  cases h : rtoRecoveryPoint a tr <;> simp [han, h]

theorem rtoAfter_snoc_tw (p : RtoProfile) {a : Agreed} {tr : List (Entry Msg)} {x : Rx}
    {m : RecvMore}
    (hest : established a (proj (tr ++ [.received x m])) = established a (proj tr)) :
    rtoAfter p a (tr ++ [.received x m]) = rtoAfter p a tr := by
  conv_lhs => unfold rtoAfter
  rw [TcpLayerTopCloseArriveOpenFinRfc.prefixes_snoc_of, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  show rtoStep p a (rtoAfter p a tr) (tr, Entry.received x m) = rtoAfter p a tr
  unfold rtoStep
  simp [hest]

theorem crossingOptionsSettled_snoc_tw {p : List Event} {x : Rx}
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hsettled : crossingSyns p = true → crossingOptionsSettled p = true)
    (h : crossingOptionsSettled p = true) :
    crossingOptionsSettled (p ++ [.received x]) = true := by
  unfold crossingOptionsSettled at h ⊢
  rw [ourSyns_snoc_received_tw, (peerSyns_snoc_tw_settled hnsyn hsettled).1]
  have hack : crossingAckSeen p = true → crossingAckSeen (p ++ [.received x]) = true :=
    TcpProtoSpec.Progress.crossingAckSeen_mono_snoc p _
  simp only [Bool.or_eq_true] at h ⊢
  exact h.imp hack id

/-- The facts the TIME-WAIT stay needs that neither the current source nor the shared
invariant gives. Each is an open item, named here and nowhere else:

1. `probes_idle_off`: a processed segment on a row with idle Off leaves `probes_unanswered`
   (`heard` returns early), while the log's `keepAlivesUnanswered` drops to zero.
2. `probes_answered`: TIME-WAIT `accept_ack` writes neither `send.window` nor
   `probe_answered`, while the log's `probesAnswered` follows the window of a processed ACK.
3. `ce_ignored`: the Rust sets ECN-Echo for a CE mark on a segment without ACK (dropped) or
   out of the window (RFC 3168 section 6.1.5), where the log takes no CE.
4. `zero_window_ack`: a processed segment the zero-window allowance passes with no length
   owes an ACK, unless the pacing withheld it.
5. `ece_ecn_off`: no invariant says a row without ECN owes no ECN-Echo. -/
structure TwStayOpen {Bf Rn : Type} (row c' : conn.Conn Bf Rn) (inc : Inc Msg) (x : Rx) : Prop where
  probes_idle_off : x.d.action = .process → row.idle = conn.Idle.Off → row.probes_unanswered = 0#u8
  ce_ignored : x.d.ceHonored = false →
    (x.d.action = .dropSilent ∧ x.seg.header.flags.ack = false ∨
      x.d.action = .process ∧ x.d.inWindow = false) →
    c'.ecn.ece_owed = true → eceOn (inc.proto ++ [.received x]) = true
  zero_window_ack : x.d.action = .process → x.d.verdict = .outsideWindow → x.seg.segLen = 0 →
    x.replyWithheld = false → c'.ack_owed = true
  ece_ecn_off : x.d.action = .process → row.agreed.ecn = conn.Ecn.Off → row.ecn.ece_owed = false

variable {M Bf Rn Rw Ow : Type}

theorem slotWf_tw_stay
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {i : Usize} {row c' : conn.Conn Bf Rn} {inc : Inc Msg} {now1 : U64} {x : Rx} {m : RecvMore}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hact : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (htw : row.state = conn.State.TimeWait)
    (hnow_le : row.now.val ≤ now1.val)
    (hstay : TwStayRel deviceMtu row c' now1 inc x)
    (hlast' : (cs' (slotRecordId i c')).getLast? =
      some (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))))
    (hrmi' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId i c') c'
      (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m)))) :
    SlotWf laws config deviceMtu cs' l' i c' := by
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hwf0 := hRows.slot_wf i row hact.1
  have h1 := hwf0.recv_ring
  have h2 := hwf0.send_ring
  have h3 := hwf0.recv_storage
  have h4 := hwf0.send_storage
  have h5 := hwf0.early_rows
  have h6 := hwf0.sacked_rows
  have h7 := hwf0.sack_board
  have h8 := hwf0.early_runs
  have h9 := hwf0.ack_delay_le
  have h11 := hwf0.keep_alive_ms_ok
  have h12 := hwf0.user_timeout_ms_ok
  have h13 := hwf0.idle_off_iff
  have h16 := hwf0.connected
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, -, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20,
    -, f22, -, -, f25, f26, f27, f28, f29, f30⟩ := h16 h4t
  have hsb_inv' : TcpLayerSackInv.SackBoardInv (runsLaw laws) c' := by
    unfold TcpLayerSackInv.SackBoardInv at h7 ⊢
    rw [hstay.sacked, hstay.send_una, hstay.send_max]; exact h7
  have htx_ok' : TxChecksumAndMtuOk c' := by
    unfold TxChecksumAndMtuOk at f25 ⊢
    rw [hstay.ends, hstay.tx_base_sum, hstay.tx_max_len]; exact f25
  refine ⟨hstay.recv_buf_wf (bufLaw laws) h1, hstay.send_buf_wf (bufLaw laws) h2,
    by rw [hstay.recv_buf_storage]; exact h3, by rw [hstay.send_buf_storage]; exact h4,
    by rw [hstay.early]; exact h5, by rw [hstay.sacked]; exact h6,
    hsb_inv', by rw [hstay.recv, hstay.recv_buf_storage, hstay.recv_buf_len, hstay.early]; exact h8, by rw [hstay.ack_delay_ms]; exact h9,
    hstay.challenge_le, by rw [hstay.keep_alive_ms]; exact h11,
    by rw [hstay.user_timeout_ms]; exact h12,
    by rw [hstay.settings]; exact hwf0.keep_alive_intvl_ms_ok,
    by rw [hstay.settings]; exact hwf0.keep_alive_probes_ok,
    by rw [hstay.idle, hstay.keep_alive_ms, hstay.user_timeout_ms]; exact h13,
    (fun h => by rw [hstay.state] at h; cases h),
    (fun h => by rw [hstay.state] at h; cases h),
    fun _ => ⟨by rw [hstay.send_iss]; exact f1, by rw [hstay.send_iss, hstay.send_una]; exact f2,
      by rw [hstay.send_una, hstay.send_next]; exact f3, by rw [hstay.send_next, hstay.send_max]; exact f4,
      by rw [hstay.send_max]; exact f5, ⟨by rw [hstay.send_max, hstay.send_una, hstay.send_fin]; exact f6.1,
        by unfold sendEnd textStart; rw [hstay.send_iss, hstay.send_una, hstay.send_fin, hstay.send_buf_len,
          isnRoom_congr hstay.isn]; exact f6.2⟩,
      by rw [hstay.send_window]; exact f7, hstay.send_max_window_le,
      by rw [hstay.agreed]; exact f9, by rw [hstay.agreed]; exact f10,
      by rw [hstay.recv]; exact f11, by rw [hstay.recv]; exact f12,
      by rw [hstay.recv]; exact f13, by rw [hstay.recv]; exact f14,
      by rw [hstay.recv, hstay.agreed]; exact f15, by rw [hstay.recv]; exact f16,
      by rw [hstay.rtt_config]; exact f17, by rw [hstay.rtt]; exact f18,
      by rw [hstay.rtt]; exact f19, by rw [hstay.rtt]; exact f20,
      by rw [hstay.now]; exact hstay.times_le.1,
      by rw [hstay.retrans, hstay.now]; exact Nat.le_trans f22 hnow_le,
      by rw [hstay.now]; exact hstay.times_le.2.1,
      by rw [hstay.now]; exact hstay.times_le.2.2,
      htx_ok', by rw [hstay.congestion, hstay.cc]; exact f26,
      fun at' hfin => by
        rw [hstay.send_fin] at hfin; unfold textStart
        rw [hstay.send_una, hstay.send_iss, hstay.send_buf_len]; exact f27 at' hfin,
      by rw [hstay.recv, hstay.recv_buf_storage, hstay.recv_buf_len]; exact f28,
      by rw [hstay.retrans, hstay.now]; exact f29.imp_right (fun h => Nat.le_trans h hnow_le),
      _, hlast', hrmi', by rw [hstay.generation]; obtain ⟨_, _, _, hg⟩ := f30; exact hg⟩,
    by rw [hstay.flight, hstay.send_iss, hstay.send_una, hstay.send_max, hstay.send_buf_len]
       exact hwf0.flight,
    hwf0.initial_none.of_frame hstay.send_iss (by rw [hstay.send_cold]) (by rw [hstay.send_max]),
    fun h => by rw [hstay.state] at h; cases h,
    by rw [hstay.retrans, hstay.send_una, hstay.send_max]; exact hwf0.deferred_first⟩

/-- The segment `decode_received` accepts: what `Tcp.take_general` decodes, read as the RFC
segment the octets are received as (`decode_received_rfc_with_options`), with the fields
`arrive.seg_of` copies. -/
theorem decode_received_seg_facts {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg) :
    ∃ segSpec : TcpProtoSpec.Segment,
      Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) ∧
      TcpSegmentRfc.Rep decoded.options segSpec.options ∧
      seg.text.val = segSpec.data.length ∧
      seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)) ∧
      segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val ∧
      segSpec.header.seq = UInt32.ofNat seg.seq.val ∧
      segSpec.header.ack = UInt32.ofNat seg.ack.val ∧
      segSpec.header.window = UInt16.ofNat seg.window.val ∧
      segSpec.header.srcPort = UInt16.ofNat decoded.fields.source_port.val ∧
      segSpec.header.dstPort = UInt16.ofNat decoded.fields.destination_port.val := by
  have h := TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec
  dsimp only at h
  obtain ⟨sS, hrec, hhdr, hrep⟩ := h
  obtain ⟨_, _, _, h4do, hph⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨seg0, hseg0, hsq, hak, hfl, hwn, _, _, htxt, hstmp⟩ := seg_of_spec decoded bytes h4do
  rw [hseg] at hseg0; obtain rfl := Result.ok_injective hseg0
  have hrec' : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept sS) := by
    cases net <;> exact hrec
  have hdata := hrec'.2.2.2.2.2.2.1
  have hdo : decoded.fields.data_offset.val = (TcpProtoSpec.parseHeader (tcpOcts bytes.val)).dataOffset := by
    have := congrArg TcpProtoSpec.Header.dataOffset hph; simpa [TcpSegmentRfc.hdrOf] using this
  refine ⟨sS, received_netSwap hrec', hrep, ?_,
    by rw [hstmp]; cases decoded.options.timestamps <;> rfl,
    by rw [hhdr, hfl], by rw [hhdr, hsq], by rw [hhdr, hak], by rw [hhdr, hwn],
    by rw [hhdr], by rw [hhdr]⟩
  rw [hdata, htxt]
  unfold payload headerLen
  rw [List.length_drop]
  have hlen : (tcpOcts bytes.val).length = bytes.length := by simp [tcpOcts, Slice.length]
  rw [hlen, hdo]; rfl

/-! ## Section 5: Top-level theorem `arrive_phase3_timeWait` -/

/-- A non-reset segment addressed to the live TIME-WAIT record uses the
control path when the reset queue has no room. -/
theorem timeWait_controlOnly
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {pre : List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {segment : TcpProtoSpec.Segment}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (last : cs (slotRecordId i row) = pre ++ [inc])
    (state : row.state = .TimeWait)
    (addr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (wire : Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segment))
    (localAddress : inc.pair.localSocket.address = toAddr dst)
    (remoteAddress : inc.pair.remoteSocket.address = toAddr src)
    (localPort : inc.pair.localSocket.port = segment.header.dstPort)
    (remotePort : inc.pair.remoteSocket.port = segment.header.srcPort)
    (noReset : segment.header.flags.rst = false) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨input, read, dataRead, _⟩ := below_transport_eq h proto dg addr network data
  have header : parseHeader input.bytes = segment.header := by
    rw [dataRead]; exact wire.2.2.2.2.2.1.symm
  have four : HasFourTuple row.state := by rw [state]; trivial
  have matched := active.2.2.2
  have tw := matched.state_sync four
  rw [state] at tw
  let nm := slotRecordId i row
  have readers := reads.1 nm matched.in_names
  have currentRow : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) := by
    have total : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm) := by
      simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length readers.2.2.2.2.2.1
    rw [total, last, TcpLayerTopHandshakeHostLog.current_end]
    rfl
  rw [read]
  exact ⟨cs, reads, Or.inr (Or.inr ⟨by rw [header]; exact noReset,
    slotRecordId i row, matched.in_names, inc, inc.log, currentRow, matched.not_ended,
    localAddress, remoteAddress, by rw [header]; exact localPort, by rw [header]; exact remotePort,
    Or.inr (Or.inl tw.1)⟩)⟩

end TcpLayerTopCloseArriveTimeWait
