import TcpLayer.Lemmas.Stream.Closed
import TcpLayer.Lemmas.Sack.Newest.Fin
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Classify
import TcpLayer.Lemmas.Close.Arrive.Reopen
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc
import TcpLayer.Lemmas.Handshake.RowSpecs
import TcpLayer.Lemmas.Timers.Tick.Calm.Rel
import TcpProtoSpec.Progress
import TcpLayer.Lemmas.ClockFrame
/-! # Phase 3 (close): non-reopen `TIME-WAIT` arrival (`arrive_phase3_timeWait`)

Proves `ArriveObl mem laws config key s l h now b` for any Phase 3 arrival on a
live `TimeWait` row (`isTimeWaitDue = false`, `user_timeout_at` not due) with
`reopenTwScope row seg = false`:
1. `rmi_tw_stay` & `slotWf_tw_stay`: proves `RowMatchesInc` and `SlotWf` for a
   `TimeWait` row staying in `TimeWait` (`TwStayRel`).
2. `finish_tw_stay`: unified `ArriveObl` finisher for all 9 non-reset branches
   (`x.d.action ∈ { .dropSilent, .replyAck, .process }`), using
   `endpoint_snoc_tw_stay`, `hostReads_snoc_conn_received`, and
   `ack_and_fin_snoc_tw_stay`.
3. `finish_tw_reset`: unified `ArriveObl` finisher for exact-seq `<RST>`
   (`x.d.action = .reset`), emitting the 2-event burst
   `[.host (.conn nmId xTag), .queueReport nmId now1.val .aborted]` via
   `endpoint_snoc_tw_reset`, `hostReads_snoc_conn_received`,
   `TcpLayerTopRecoverable.hostReads_snoc`, and `ack_and_fin_snoc_tw_reset`.
4. `arrive_phase3_timeWait`: top-level assembly.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveReopenRfc TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerTopCloseArriveTwClassify
open TcpLayerTopDataRfc (getElem?_snoc_lt take_snoc_of_le lt_length_of_getElem?_snoc_ne)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTimeWait

/-! ## Section 1: Pure `entries` / `proto` preservation helpers for `.received x m` -/

private theorem lastCall_snoc_received {M α : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (f : UserCall → Option α) :
    lastCall (tr ++ [.received x m]) f = lastCall tr f := by
  unfold lastCall; simp [List.reverse_append]

private theorem settings_snoc_received {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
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

private theorem streams_snoc_received {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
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

private theorem listening_snoc_received_false {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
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

private theorem sentBefore_snoc_tw {a : Agreed} {p : List Event} {x : Rx} (y : UInt32)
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

private theorem listens_extendLast_received (inc : Inc Msg) (x : Rx) (m : RecvMore) :
    listens (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))).log = listens inc.log := by
  unfold listens
  rw [entries_extendLast_entry inc (.received x m), lastCall_snoc_received]

private theorem rst_false_of_action_process {net : TcpProtoSpec.Network} {cfg : LocalConfig}
    {a : Agreed} {p : List Event} {x : Rx}
    (hph : phase a p = .synchronized)
    (hrec : RecvOk net cfg a p x)
    (hproc : x.d.action = .process) :
    x.seg.header.flags.rst = false := by
  have hact := hrec.2.2.2.2.2.2.2.1
  by_cases hdisc : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = true
  · simp only [hdisc, ↓reduceIte, hproc] at hact; cases hact
  · simp only [hdisc, Bool.false_eq_true, ↓reduceIte] at hact
    unfold ActionOk at hact
    cases hr : x.seg.header.flags.rst
    · rfl
    · exfalso
      have hsync_f : SyncedActionOk cfg a p x x.d.action → False := by
        intro hs
        simp [SyncedActionOk, ChallengeOk, hph, hr, hproc] at hs
      dsimp only at hact
      rw [hph, hr] at hact
      by_cases hre : (Phase.synchronized != Phase.start && true && !rstEchoAccepted cfg a p x) = true
      · simp only [hre, ↓reduceIte, hproc] at hact; cases hact
      · simp only [hre, Bool.false_eq_true, ↓reduceIte] at hact
        rcases hact with ⟨_, _, hf, _⟩ | hact2
        · cases hf
        · by_cases hv1 : x.d.verdict = PawsVerdict.rejectSendAck
          · simp only [hv1, ↓reduceIte, hproc] at hact2; cases hact2
          · simp only [hv1, ↓reduceIte] at hact2
            by_cases hv2 : x.d.verdict = PawsVerdict.dropMissingTs
            · simp only [hv2, ↓reduceIte, hproc] at hact2; cases hact2
            · simp only [hv2, true_and, true_or, and_true, ↓reduceIte] at hact2
              by_cases h5961 : cfg.rfc5961Rst = true
              · simp only [h5961, ↓reduceIte] at hact2; exact hsync_f hact2
              · simp only [h5961, Bool.false_eq_true, ↓reduceIte] at hact2
                by_cases hiw : x.d.inWindow = true
                · simp only [hiw, ↓reduceIte] at hact2; exact hsync_f hact2
                · simp only [hiw, Bool.false_eq_true, ↓reduceIte] at hact2
                  split_ifs at hact2
                  · exact hsync_f hact2
                  · rcases hact2 with h1 | ⟨_, hf, _⟩ | ⟨_, _, _, hs⟩
                    · rw [hproc] at h1; cases h1
                    · cases hf
                    · exact hsync_f hs

private theorem connectionLive_snoc_received {M : Type} (a : Agreed) (tr : List (Entry M))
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

private theorem recvOctets_held_lookup_mem_queued {a : Agreed} {p : List Event} {rs : ReceiveState}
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

private theorem peerFinSeq_snoc_tw {a : Agreed} {p : List Event} {rs : ReceiveState} {x : Rx}
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true) (hq : x.d.queued = rs.queued) :
    peerFinSeq a (p ++ [.received x]) = peerFinSeq a p := by
  unfold peerFinSeq
  rw [hrs, receiveState_snoc_tw hrs hdone hq]

/-! ## Section 2: `RowMatchesInc` and `SlotWf` for `TIME-WAIT` Stay -/

private theorem keepAlive_snoc_process (a : Agreed) (p : List Event) (x : Rx)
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

private theorem ackAllowance_snoc_received (a : Agreed) (p : List Event) (x : Rx) :
    ackAllowance a (p ++ [.received x]) =
      (if (ackAllowance a p).2 then 1 else (ackAllowance a p).1 + 1, false) := by
  unfold ackAllowance
  rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  split <;> simp_all

private theorem tsState_isSome_snoc_tw (a : Agreed) (p : List Event) (x : Rx)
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

private theorem rtoRecoveryPoint_snoc_tw {a : Agreed} {tr : List (Entry Msg)} {x : Rx} {m : RecvMore}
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

private theorem rtoAfter_snoc_tw (p : RtoProfile) {a : Agreed} {tr : List (Entry Msg)} {x : Rx}
    {m : RecvMore}
    (hest : established a (proj (tr ++ [.received x m])) = established a (proj tr)) :
    rtoAfter p a (tr ++ [.received x m]) = rtoAfter p a tr := by
  conv_lhs => unfold rtoAfter
  rw [TcpLayerTopCloseArriveOpenFinRfc.prefixes_snoc_of, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  show rtoStep p a (rtoAfter p a tr) (tr, Entry.received x m) = rtoAfter p a tr
  unfold rtoStep
  simp [hest]

private theorem crossingOptionsSettled_snoc_tw {p : List Event} {x : Rx}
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
   owes an ACK in the log, but the Go tail sets `ack_owed` only for a segment with length.
5. `ece_ecn_off`: no invariant says a row without ECN owes no ECN-Echo. -/
structure TwStayOpen {Bf Rn : Type} (row c' : conn.Conn Bf Rn) (inc : Inc Msg) (x : Rx) : Prop where
  probes_idle_off : x.d.action = .process → row.idle = conn.Idle.Off → row.probes_unanswered = 0#u8
  ce_ignored : x.d.ceHonored = false →
    (x.d.action = .dropSilent ∧ x.seg.header.flags.ack = false ∨
      x.d.action = .process ∧ x.d.inWindow = false) →
    c'.ecn.ece_owed = true → eceOn (inc.proto ++ [.received x]) = true
  zero_window_ack : x.d.action = .process → x.d.verdict = .outsideWindow → x.seg.segLen = 0 →
    c'.ack_owed = true
  ece_ecn_off : x.d.action = .process → row.agreed.ecn = conn.Ecn.Off → row.ecn.ece_owed = false

theorem rmi_tw_stay {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {i : Usize} {row c' : conn.Conn Bf Rn} {inc : Inc Msg} {now1 : U64}
    {x : Rx} {m : RecvMore} {rs : ReceiveState}
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (htw : row.state = conn.State.TimeWait)
    (huna_max : row.send.una = row.send.max)
    (hiss_lt : row.send.iss.val < row.send.max.val)
    (hnow_le : row.now.val ≤ now1.val)
    (hlh_le : row.last_heard.val ≤ row.now.val)
    (hkaf_le : row.keep_alive_from.val ≤ row.now.val)
    (hxt : x.t = now1.val)
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hact_stay : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .process)
    (hrs : receiveState inc.agreed inc.proto = some rs)
    (hdone : rs.finDone = true) (hq : x.d.queued = rs.queued) (hrn : x.d.rcvNxt = rs.next)
    (hfinAt : rs.fin = some (rs.next - 1))
    (hps_some : (peerSyn inc.proto).isSome = true)
    (hbounds : TcpLayerTopFrame.RowBounds row)
    (hstay : TwStayRel row c' now1 inc x)
    (hopen : TwStayOpen row c' inc x)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.received x m]) inc.start.isReopened)
    (hnm_in' : slotRecordId i c' ∈ names (toHostLog l'))
    (hsettled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true)
    (hen : row.recv.edge.val - row.recv.next.val ≤ 1073741824) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId i c') c'
      (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))) := by
  set inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.received x m)) with hinc'_def
  have hag' : inc'.agreed = inc.agreed := rfl
  have hrmi := hact.2.2.2
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hnsr : row.state ≠ .SynSent := by rw [htw]; intro h; cases h
  have hent' : entries inc'.log = entries inc.log ++ [.received x m] :=
    entries_extendLast_entry inc (.received x m)
  have hproto' : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = _
    rw [hent']; simp [proj, List.filterMap_append, Entry.event?]; rfl
  have htw_proto : timeWait inc.agreed inc.proto = true := by
    have := (hrmi.state_sync h4t).1; rw [htw] at this; exact this
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    have := hrmi.phase_eq; unfold rowPhase at this; rw [htw] at this; exact this
  obtain ⟨hsnd_iss, hsnd_una, hsnd_nxt, hsnd_sa, hsnd_mw, -⟩ := hrmi.snd_sync h4t hiss_lt
  have huna_nxt_p : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt := by
    rw [hsnd_una, hsnd_nxt, huna_max]
  have hnsyn_i : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process :=
    hnsyn.imp (fun h => by unfold Segment.isInitialSyn; unfold Segment.isSyn at h; simp [h]) id
  have hst_tw := state_snoc_tw htw_proto hph_sync (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn
  have hsnd' := sndState_snoc_tw (x := x) (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn_i
  have hset' := settings_snoc_received (entries inc.log) x m
  have hstr' := streams_snoc_received (entries inc.log) x m
  have hne_rc : x.d.action ≠ .rstClose := by
    rcases hact_stay with h | h | h <;> rw [h] <;> decide
  have htext_eq : textStart c' = textStart row := by
    unfold textStart; rw [hstay.send_una, hstay.send_iss]
  have hiss_some : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true := by
    show (sndState inc.agreed inc.proto).iss.isSome = true; rw [hsnd_iss]; rfl
  have hrcv0 := hrmi.rcv_sync h4t hnsr
  obtain ⟨rs0, hrs0, hnxt0, hfd0, hfin_f0, hpf0, hsa1, hsa2, hqb⟩ := hrcv0
  rw [hrs] at hrs0; obtain rfl := Option.some.inj hrs0
  have hrfin : row.recv.fin = true := hfd0.symm.trans hdone
  have hrx : x.d.rcvNxt = UInt32.ofNat row.recv.next.val := hrn.trans hnxt0
  have hrxs : rxs inc'.proto = rxs inc.proto ++ [x] := by
    rw [hproto', TcpLayerTopDataRfcRx.rxs_snoc_received]
  have hle_self : le32 (UInt32.ofNat row.recv.next.val) (UInt32.ofNat row.recv.next.val) = true := by
    simp [le32]
  have hid : slotRecordId i c' = slotRecordId i row := by unfold slotRecordId; rw [hstay.generation]
  rw [hid] at hnm_in' ⊢
  refine TcpLayerTopFrame.rowMatchesInc_frame_extendLast hrmi (fun _ => hbounds)
    [.sendMaxWindow, .sendBuffer, .recvBuffer, .recvColdFin, .recvColdTs, .recvColdLast, .tsRecent, .ackOwed, .ecnState, .ecnEnabled, .timersAck, .timersRetransmit, .probesUnanswered, .lastHeard, .keepAliveFrom, .keepAliveOwed, .probeAnswered, .outstandingSince, .rxAckWindow, .resend]
    (fun p hp => by
      cases p <;> first
        | exact absurd (by decide) hp
        | (show row.now.val ≤ c'.now.val; rw [hstay.now]; exact hnow_le)
        | (simp only [TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer, hstay.state, htw,
            hstay.ends, hstay.bound, hstay.agreed, hstay.recv, hstay.early, hstay.opened,
            hstay.reopen_from_tw, hstay.send_iss, hstay.send_una, hstay.send_next, hstay.send_max,
            hstay.send_fin, hstay.send_wl1, hstay.send_wl2, hstay.send_window, hstay.nagle,
            hstay.retrans, hstay.user_timeout_ms, hstay.keep_alive_ms, hstay.tos, hstay.hop_limit,
            hstay.idle, hstay.rtt, hstay.congestion, hstay.karn, hstay.send_cold, hstay.settings,
            hstay.recv_cold_urg, hstay.recv_cold_cons, hstay.cc, hstay.last_ack_sent,
            conn.Conn.offer_timestamps, and_self]))
    [.pfx] (fun o ho => by
      rw [List.mem_singleton] at ho
      subst ho
      simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf]
      exact ⟨_, TcpLayerTopFrame.appendOwn_entries _ _⟩) ?_
  frame_rest
  case in_names =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .in_names
    exact hnm_in'
  case not_ended =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .not_ended
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hproto']; exact ended_snoc_tw_stay hrmi.not_ended hact_stay
  case not_awaiting_rst =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .not_awaiting_rst
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hproto']; exact awaitingRstClose_snoc_tw hne_rc
  case not_pending_abort =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .not_pending_abort
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hag', hproto']; exact pendingAbort_snoc_tw inc.agreed inc.proto x
  case no_abort_call =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .no_abort_call
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hent', hstr'.2.2.2.2]; exact hrmi.no_abort_call
  case no_owed_rst =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .no_owed_rst
    exact fun o hmem => by
        rw [hag', hproto', owedReplies_snoc_tw hph_sync] at hmem
        rcases hact_stay with ha | ha | ha
        · simp only [ha] at hmem; exact hrmi.no_owed_rst o hmem
        · simp only [ha, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hmem
          exact hrmi.no_owed_rst o hmem
        · simp only [ha] at hmem
          split_ifs at hmem
          · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hmem
            exact hrmi.no_owed_rst o hmem
          · exact hrmi.no_owed_rst o hmem
  case no_pending_obl =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .no_pending_obl
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hag', hent']; exact hno'
  case sent_le_now =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .sent_le_now
    exact fun t ht => by
        rw [hproto', TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx,
          TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]
        rw [hstay.now] at ht ⊢
        rw [hrmi.sent_le_now t (by omega), hrmi.sent_le_now now1.val hnow_le]
  case phase_eq =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .phase_eq
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hag', hproto', hst_tw.2.2.2.2.2]; unfold rowPhase; rw [hstay.state]
  case listening_eq =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .listening_eq
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hent', listening_snoc_received_false _ x m hps_some, hstay.state]
  case listen_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .listen_sync
    exact fun h => by rw [hstay.state] at h; cases h
  case syn_sent_syns =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .syn_sent_syns
    exact fun h => by rw [hstay.state] at h; cases h
  case syn_recv_passive =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .syn_recv_passive
    exact fun h => by rw [hstay.state] at h; cases h
  case syn_recv_listen_carried =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .syn_recv_listen_carried
    exact fun h => by rw [hstay.state] at h; cases h
  case agreed_scaling_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .agreed_scaling_sync
    exact fun _ _ => by
        rw [hstay.agreed, hproto', (peerSyns_snoc_tw_settled hnsyn hsettled).1]
        exact hrmi.agreed_scaling_sync h4t hnsr
  case agreed_sack_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .agreed_sack_sync
    exact fun _ _ h => absurd hstay.state h
  case live_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .live_sync
    exact fun _ =>
        ⟨by rw [hag', hent']; exact connectionLive_snoc_received inc.agreed (entries inc.log)
              inc.start.isReopened x m (hrmi.live_sync h4t).1 hact_stay
              (hst_tw.2.2.2.2.2.trans hph_sync.symm),
         fun h => by rw [hstay.state] at h; cases h⟩
  case state_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .state_sync
    exact fun _ => by
        rw [hag', hproto', hstay.state]
        exact ⟨hst_tw.1, hst_tw.2.1, hst_tw.2.2.1, hst_tw.2.2.2.1⟩
  case fin_called_iff =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .fin_called_iff
    exact fun _ => by
        rw [hstay.send_fin, hent', hstr'.2.2.2.1]; exact hrmi.fin_called_iff h4t
  case fin_sent_iff =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .fin_sent_iff
    exact fun _ => by
        rw [hstay.send_fin, hproto', ourFinSeq_snoc_received]; exact hrmi.fin_sent_iff h4t
  case snd_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .snd_sync
    exact fun _ _ => by
        rw [hag', hproto', hstay.send_iss, hstay.send_una, hstay.send_max]
        exact ⟨by rw [hsnd'.1]; exact hsnd_iss, by rw [hsnd'.2.1]; exact hsnd_una,
          by rw [hsnd'.2.2.1]; exact hsnd_nxt, by rw [hsnd'.2.2.2.1]; exact hsnd_sa,
          hstay.send_max_window_eq.symm, fun h => absurd hstay.state h, fun h => absurd hstay.state h⟩
  case unsent_syn_no_syns =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .unsent_syn_no_syns
    exact fun _ heq => by
        rw [hstay.send_max, hstay.send_iss] at heq; omega
  case rcv_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .rcv_sync
    exact fun _ _ => by
        rw [hag', hproto', hstay.recv, hstay.early, sentAcks_snoc_received]
        simp only [hps_some, ↓reduceIte]
        refine ⟨rs, receiveState_snoc_tw hrs hdone hq, hnxt0, hfd0,
          (fun fresh => by rw [hrfin] at fresh; cases fresh),
          by rw [peerFinSeq_snoc_tw hrs hdone hq]; exact hpf0, ?_, ?_, hqb⟩
        · intro w hw y hle hin
          simp only [List.mem_filterMap] at hw
          obtain ⟨sa, hsa, hrw⟩ := hw
          rw [hrx] at hrw
          obtain ⟨hw1, hw2⟩ := hsa2 sa hsa w hrw
          rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at hin ⊢
          change decide ((y - w.1).toNat < w.2) = true at hin
          change decide ((y - UInt32.ofNat row.recv.next.val).toNat <
            row.recv.edge.val - row.recv.next.val) = true
          rw [hw1] at hin
          simp only [decide_eq_true_eq] at hin ⊢
          omega
        · intro sa hsa w hrw
          simp only [List.mem_filterMap] at hsa
          obtain ⟨sa0, hsa0, hrw0⟩ := hsa
          rw [hrx] at hrw0
          obtain ⟨hsa1', hsa2'⟩ := hsa2 sa0 hsa0 sa hrw0
          unfold remainingWindow at hrw
          rw [hsa1'] at hrw
          have hsub_self : (UInt32.ofNat row.recv.next.val - UInt32.ofNat row.recv.next.val).toNat = 0 := by
            change ((UInt32.ofNat row.recv.next.val).toBitVec -
              (UInt32.ofNat row.recv.next.val).toBitVec).toNat = 0
            simp
          simp only [hle_self, ↓reduceIte, hsub_self, Nat.sub_zero] at hrw
          by_cases hpos : 0 < sa.2
          · simp only [hpos, ↓reduceIte] at hrw
            injection hrw with hw_eq
            subst hw_eq
            exact ⟨rfl, hsa2'⟩
          · simp only [hpos, ↓reduceIte] at hrw
            cases hrw
  case rx_ack_window_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .rx_ack_window_sync
    exact fun _ => by
        rw [hrxs, List.filter_append]
        rcases hstay.rx_ack with ⟨hp, hk, hh, hl⟩ | ⟨hnp, hh, hl⟩
        · have hf : [x].filter (fun r => r.d.action == .process && r.seg.header.flags.ack) = [x] := by
            simp [hp, hk]
          rw [hf, List.getLast?_append, hh]
          simp [hl]
        · have hf : [x].filter (fun r => r.d.action == .process && r.seg.header.flags.ack) = [] := by
            simp [hnp]
          rw [hf, List.append_nil, hh, hl]; exact hrmi.rx_ack_window_sync h4t
  case rx_urgent_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .rx_urgent_sync
    exact fun _ _ hf => by rw [hstay.recv, hrfin] at hf; cases hf
  case agreed_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .agreed_sync
    exact fun _ _ => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hrmi.agreed_sync h4t hnsr
        rw [hag', hstay.agreed, hstay.ends]
        refine ⟨a1, a2, a3, a4, a5, fun hest hcr => ?_⟩
        rw [hproto', hst_tw.2.2.2.2.1] at hest
        rw [hproto', crossingSyns_snoc_tw hnsyn] at hcr
        rw [hproto']
        exact crossingOptionsSettled_snoc_tw hnsyn hsettled (a6 hest hcr)
  case our_syns_ws =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .our_syns_ws
    exact fun hnc => by
        rw [hproto', ourSyns_snoc_received_tw]
        rw [hproto', crossingSyns_snoc_tw hnsyn] at hnc
        exact hrmi.our_syns_ws hnc
  case ts_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .ts_sync
    exact fun _ hst => by
        have hst0 : row.agreed.stamps = conn.Stamps.On := by rw [← hstay.agreed]; exact hst
        obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hrmi.ts_sync h4t hst0
        have hsome0 := p1 hnsr
        obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp hsome0
        obtain ⟨-, -, -, -, q5, q6⟩ := p7 tc0 htc0
        rw [hag', hproto', hstay.send_cold, hstay.now]
        refine ⟨fun _ => tsState_isSome_snoc_tw _ _ _ hps_some hsome0, p2, by omega,
          fun t => by simp only [TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]; exact p4 t,
          by simp only [TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]; exact p5,
          fun t ht => by simp only [TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]; exact p6 t ht,
          fun tc htc => ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := hstay.ts_sync' hst tc htc
        refine ⟨h1, h2, h3, by rw [hstay.now] at h4; exact h4, ?_, ?_⟩
        · rw [hstay.last_ack_sent, hstay.recv]; exact q5
        · rw [hstay.recv, hstay.last_ack_sent]; exact q6
  case settings_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .settings_sync
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hent', hset'.1, hset'.2.1, hset'.2.2.1, hset'.2.2.2.1, hset'.2.2.2.2.1,
      hset'.2.2.2.2.2.1, hset'.2.2.2.2.2.2.1, hset'.2.2.2.2.2.2.2.1, hset'.2.2.2.2.2.2.2.2,
      hstay.nagle, hstay.user_timeout_ms, hstay.keep_alive_ms, hstay.tos, hstay.hop_limit,
      hstay.opened, hstay.settings]
    exact hrmi.settings_sync
  case cong_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .cong_sync
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    intro _ hest
    have hest0 : established inc.agreed inc.proto = true := by
      rw [hag', hproto', hst_tw.2.2.2.2.1] at hest; exact hest
    have previous := hrmi.cong_sync h4t hest0
    unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory rowRepairHistory at previous ⊢
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, _⟩ := previous
    rw [hag', hent', hproto', congestionNow_snoc_received,
      dupAcks_snoc_tw hiss_some huna_nxt_p hnsyn_i, inRecovery_snoc_tw hiss_some huna_nxt_p hnsyn_i,
      lossEpisode_snoc_tw hiss_some huna_nxt_p hnsyn_i, rtoRecoveryPoint_snoc_tw hiss_some huna_nxt_p hnsyn_i,
      hstay.congestion, hstay.agreed, hstay.ends, hstay.send_una, hstay.send_max, hstay.send_cold,
      TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    refine ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, ?_, hc9, ?_, ?_, hc12, ?_, ?_⟩
    · intro ep hep
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hc8 ep hep
      exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.received x m])
        (fun e he s n h => by subst h; simp at he)
        e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
    · rcases hstay.rx_ack with ⟨hp, hk, hh, -⟩ | ⟨hnp, hh, -⟩
      · rw [hh]; simp [hp, hk]
      · have hf : [x].filter (fun r => r.d.action == .process && r.seg.header.flags.ack) = [] := by
          simp [hnp]
        rw [hf, List.append_nil, hh]; exact hc10
    · intro r hr
      rcases hstay.rx_ack with ⟨hp, hk, -, hl⟩ | ⟨hnp, -, hl⟩
      · have hf : [x].filter (fun r => r.d.action == .process && r.seg.header.flags.ack) = [x] := by
          simp [hp, hk]
        rw [hf, List.getLast?_append] at hr
        simp at hr; subst hr
        rw [← hl, UInt16.toNat_ofNat_of_lt' (by
          have hb := c'.last_rx_ack_window.hBounds; simp [UScalarTy.numBits] at hb; omega)]
      · have hf : [x].filter (fun r => r.d.action == .process && r.seg.header.flags.ack) = [] := by
          simp [hnp]
        rw [hf, List.append_nil] at hr
        rw [hl]; exact hc11 r hr
    · dsimp only
      intro _ _ _ _ _ _ y low high _
      rw [huna_max] at low
      exact (Nat.not_lt.mpr low high).elim
    · dsimp only
      intro _ _ _ _ _ _ _
      refine ⟨fun impossible => (impossible hstay.state).elim, ?_⟩
      intro _ _ _ _ _ _ _ y low high _
      rw [huna_max] at low
      exact (Nat.not_lt.mpr low high).elim
  case cubic_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .cubic_sync
    exact fun _ notTimeWait => (notTimeWait hstay.state).elim
  case ecn_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .ecn_sync
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    intro _
    obtain ⟨he1, he2, he3, he4, he5, he6, he7, -, he10⟩ := hrmi.ecn_sync h4t
    have hreq : ecnRequired (inc.proto ++ [.received x]) = ecnRequired inc.proto := by
      unfold ecnRequired
      rw [TcpLayerTopDataRfcRx.txs_snoc_received, (peerSyns_snoc_tw_settled hnsyn hsettled).1]
    rw [hag', hproto', hent', hstay.agreed, hstay.ecn_cwr, hstay.ecn_red, hstay.send_una,
      TcpLayerTier1.eceDataEnd_congr hstay.send_fin hstay.send_max,
      TcpLayerTier1.ecnReductionCeiling_congr hstay.send_iss hstay.send_max]
    refine ⟨by rw [ectEver_snoc_received]; exact he1,
      by rw [ecnMayMark_snoc_tw_settled hnsyn hsettled]; exact he2,
      by rw [hreq, peerSyn_snoc_tw hnsyn]; exact he3, ⟨hstay.ecn_ece_imp, fun hece => ?_⟩,
      by rw [cwrPending_snoc_received]; exact he5,
      fun hc hect => by rw [cwrPending_snoc_received]; rw [ectEver_snoc_received] at hect; exact he6 hc hect,
      fun hlt => by rw [reducedThisWindow_snoc_tw hiss_some huna_nxt_p hnsyn_i]; exact he7 hlt,
      fun h => absurd hstay.state h,
      TcpLayerTopInv.reductionWindow_keep he10 (lastReductionOffset_snoc_received _ _ _ _)
        (sentNew_snoc_received _ _ _ _) (ackedStreamOffset_snoc_tw hiss_some huna_nxt_p hnsyn_i)
        rfl rfl rfl rfl (fun g => Or.imp_right (fun h => by rw [hstay.state] at h; cases h) g)
        (by rw [hstay.send_iss])⟩
    rw [eceOn_snoc_received]
    rcases hstay.ecn_ece with ⟨hh, -⟩ | ⟨-, -, -, -, hf⟩ | ⟨hh, hnc, heq⟩
    · simp [hh]
    · rw [hf] at hece; cases hece
    · rw [hh]
      have hold : eceOn inc.proto = true := he4.mpr (by rw [← heq]; exact hece)
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hcp : (x.seg.header.flags.cwr && x.d.action == .process) = true
      · exfalso
        simp only [Bool.and_eq_true, beq_iff_eq] at hcp
        cases he : row.agreed.ecn
        · have := hopen.ece_ecn_off hcp.2 he; rw [← heq, hece] at this; cases this
        · exact hnc ⟨hcp.2, hcp.1, he⟩
      · simp only [hcp, Bool.false_eq_true, ↓reduceIte]; exact hold
  case owed_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .owed_sync
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    intro _ r hr
    rw [hag', hproto', owedReplies_snoc_tw hph_sync] at hr
    have hold : r ∈ owedReplies inc.agreed inc.proto →
        (∃ n, r = .ack n ∧ c'.ack_owed = true ∧ le32 n (UInt32.ofNat c'.recv.next.val) = true ∧
          (UInt32.ofNat c'.recv.next.val - n).toNat + (c'.recv.edge.val - c'.recv.next.val) <
            2147483648) ∨
        (r = .ackData ∧ c'.ack_owed = true ∧ c'.send.next = c'.send.max ∧
          c'.send.una = c'.send.max ∧ c'.incarnation.resend = conn.Resend.No ∧
          c'.send.iss.val < c'.send.una.val) ∨ (r = .synAck ∧ c'.send.next = c'.send.iss) := by
      intro hr0
      rw [hstay.recv, hstay.send_next, hstay.send_iss, hstay.send_una, hstay.send_max, hstay.resend]
      rcases hrmi.owed_sync h4t r hr0 with ⟨n, h1, h2, h3⟩ | ⟨h1, h2, hsendA⟩ | h3
      · exact Or.inl ⟨n, h1, hstay.ack_owed_mono h2, h3⟩
      · exact Or.inr (Or.inl ⟨h1, hstay.ack_owed_mono h2, hsendA⟩)
      · exact Or.inr (Or.inr h3)
    -- the new ACK owes RCV.NXT, whose serial window is the offered window
    have hnew : c'.ack_owed = true →
        (∃ n, Reply.ack x.d.rcvNxt = .ack n ∧ c'.ack_owed = true ∧
          le32 n (UInt32.ofNat c'.recv.next.val) = true ∧
          (UInt32.ofNat c'.recv.next.val - n).toNat + (c'.recv.edge.val - c'.recv.next.val) <
            2147483648) := fun ha =>
      ⟨x.d.rcvNxt, rfl, ha, by rw [hstay.recv, hrx]; exact hle_self,
        by rw [hstay.recv, hrx]; exact TcpLayerTopInv.owedWindow_self _ _ hen⟩
    rcases hact_stay with ha | ha | ha
    · simp only [ha] at hr; exact hold hr
    · simp only [ha, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hold hr
      · exact Or.inl (hnew (hstay.ack_owed_reply ha))
    · simp only [ha] at hr
      split_ifs at hr with hv
      · simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact hold hr
        · have hv' : x.d.verdict = .outsideWindow := by simpa using hv
          exact Or.inl (hnew (hstay.ack_owed_outside ha hv'))
      · exact hold hr
  case path_room =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .path_room
    exact fun e he t n hpm => by
        rw [hproto'] at he
        rcases List.mem_append.mp he with h | h
        · exact hrmi.path_room e h t n hpm
        · simp only [List.mem_singleton] at h; subst h
          rcases hpm with h | h <;> cases h
  case syn_unacked_no_text =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .syn_unacked_no_text
    exact fun _ _ h => by rw [hstay.state] at h; cases h
  case syn_ack_peer_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .syn_ack_peer_sync
    exact fun _ h => by rw [hstay.state] at h; cases h
  case ecn_setup_syn_ack =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .ecn_setup_syn_ack
    exact fun _ _ h => by
        exfalso; rw [hstay.send_una, hstay.send_iss, huna_max] at h
        have := congrArg UScalar.val h; omega
  case urgent_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .urgent_sync
    exact fun _ => by
        have h0 := hrmi.urgent_sync h4t
        rw [hent', TcpLayerTopDataArriveRfcCore.urgentEndOffset_snoc_rx, hag', hproto',
          ackedStreamOffset_snoc_tw (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn_i, hstay.send_cold,
          hstay.send_iss]
        exact h0
  case alive_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .alive_sync
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    intro _
    obtain ⟨al1, al2, _⟩ := hrmi.alive_sync h4t
    rw [hag', hproto']
    by_cases hp : x.d.action = .process
    · obtain ⟨hk0, hl0⟩ := keepAlive_snoc_process inc.agreed inc.proto x hp
      rw [hk0, hl0, TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
      refine ⟨?_, fun hon => ?_, fun active => (active hstay.state).elim,
        fun active => (active hstay.state).elim⟩
      · rcases hstay.alive with ⟨-, -, h0, -⟩ | ⟨hoff, h0, -⟩
        · rw [h0]; simp
        · rw [h0, hopen.probes_idle_off hp (hoff hp)]; simp
      · rcases hstay.alive with ⟨-, -, -, hlh, hkf, -⟩ | ⟨hoff, -⟩
        · rw [hlh, hkf]
          have hon0 : row.idle = conn.Idle.On := by rw [← hstay.idle]; exact hon
          obtain ⟨b1, b2, -⟩ := al2 hon0
          refine ⟨fun r hr => ?_, fun r hr => ?_, fun t0 ht0 => by cases ht0⟩
          · rcases List.mem_append.mp hr with hr | hr
            · have := b1 r hr; omega
            · simp only [List.mem_filter, List.mem_singleton] at hr; exact le_of_eq (by rw [hr.1, hxt])
          · rcases List.mem_append.mp hr with hr | hr
            · have := b2 r hr; omega
            · simp only [List.mem_filter, List.mem_singleton] at hr; exact le_of_eq (by rw [hr.1, hxt])
        · rw [hstay.idle, hoff hp] at hon; cases hon
    · rw [TcpLayerTopDataArriveRfcCore.keepAlivesUnanswered_snoc_nonProcess _ _ _ hp,
        TcpLayerTopDataArriveRfcCore.lastKeepAliveTime_snoc_nonProcess _ _ _ hp,
        TcpLayerTopDataArriveRfcCore.rxs_process_snoc_nonProcess _ _ hp]
      rcases hstay.alive with ⟨h, -⟩ | ⟨-, hpr, hlh, hkf, -⟩
      · exact absurd h hp
      · rw [hpr, hlh, hkf, hstay.idle]
        exact ⟨al1, al2, fun active => (active hstay.state).elim, fun active => (active hstay.state).elim⟩
  case ack_allowance_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .ack_allowance_sync
    exact fun _ _ => by
        obtain ⟨k1, k2, k3⟩ := hrmi.ack_allowance_sync h4t hnsr
        rw [hag', hproto', ackAllowance_snoc_received, hstay.recv]
        refine ⟨?_, fun h => by simp at h, fun _ => Or.inl (by dsimp only; split <;> omega)⟩
        dsimp only
        split
        · next h => rw [k2 h]; simp
        · omega
  case ack_owed_read =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .ack_owed_read
    exact fun _ _ _ h0 _ => by
        rw [hag', hproto'] at h0
        have := ackAllowance_snoc_received_pos inc.agreed inc.proto x
        omega
  case ack_timer_unacked =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .ack_timer_unacked
    exact fun _ _ hne => by
        rw [hstay.recv]
        rcases hstay.ack_eq_or_owed with h | ⟨h, -, -⟩
        · rw [h] at hne; exact hrmi.ack_timer_unacked h4t hnsr hne
        · exact absurd h hne
  case syn_probe_unanswered =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .syn_probe_unanswered
    exact fun _ h => by
        exfalso; rw [hstay.send_una, hstay.send_iss, huna_max] at h
        have := congrArg UScalar.val h; omega
  case tw_una_max =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .tw_una_max
    exact fun _ => ⟨by rw [hstay.send_una, hstay.send_max]; exact huna_max,
      hstay.idle_far.2.2.2.elim id (fun kept => kept.trans (hrmi.tw_probe_clear htw))⟩
  case tw_retransmit_clear =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .tw_retransmit_clear
    exact fun _ => hstay.retx_eq_or_far.elim
        (fun kept => kept.trans (hrmi.tw_retransmit_clear htw)) id
  case settings_reads =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .settings_reads
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    obtain ⟨e1, e2, e3⟩ := settingsReads_append_noSettings inc.agreed inc'.agreed
      inc.start.isReopened inc'.start.isReopened (entries inc.log) [.received x m]
      (by simp [Entry.setting])
    rw [hent', e1, e2, e3, hstay.settings]
    exact hrmi.settings_reads
  case retrans_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .retrans_sync
    exact fun _ hlt => by
        rw [hstay.send_una, hstay.send_max, huna_max] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  case probe_at_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .probe_at_sync
    exact fun _ hne => absurd hstay.state hne
  case rto_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .rto_sync
    exact fun _ => by
        rw [hag', hent', rtoAfter_snoc_tw _ (by rw [TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received _ x m]; exact hst_tw.2.2.2.2.1),
          hstay.rtt]
        exact hrmi.rto_sync h4t
  case retrans_timer_ge_lastSend =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .retrans_timer_ge_lastSend
    exact fun _ _ hlt => by
        rw [hstay.send_una, hstay.send_max, huna_max] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  case last_send_rto =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .last_send_rto
    exact fun _ _ y _ _ hout _ => by
        rw [hag', hproto'] at hout
        unfold outstanding inRange32 at hout
        rw [hsnd'.2.1, hsnd'.2.2.1] at hout
        rw [huna_nxt_p, UInt32.sub_self, UInt32.toNat_zero] at hout
        cases distance : SerialArithmetic.distance SerialArithmetic.tcpBits
            (sndState inc.agreed inc.proto).nxt.toNat y.toNat <;> simp [distance] at hout
  case karn_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .karn_sync
    exact fun _ => by
        have hk0 := hrmi.karn_sync h4t
        rw [hstay.karn, hstay.send_una, hstay.send_max]
        refine ⟨fun ha => by have h1 := (hk0.1 ha).1; have h2 := (hk0.1 ha).2.1; rw [huna_max] at h1; omega,
          fun _ _ _ _ _ _ _ _ _ y hge hlt => by rw [huna_max] at hge; omega,
          fun ha => by have h1 := (hk0.1 ha).1; have h2 := (hk0.1 ha).2.1; rw [huna_max] at h1; omega⟩
  case sent_before =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .sent_before
    exact fun _ y h1 h2 => by
        rw [htext_eq] at h1 h2
        rw [hstay.send_buf_len, hstay.send_una] at h2
        rw [hag', hproto', hstay.send_max,
          sentBefore_snoc_tw (UInt32.ofNat y) (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn_i]
        exact hrmi.sent_before h4t y h1 h2
  case written_eq =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .written_eq
    exact fun _ => by
        rw [hag', hent', hstr'.2.2.1, sentNew_snoc_received, htext_eq, hstay.send_buf_len, hstay.send_max]
        exact hrmi.written_eq h4t
  case send_buf_bytes =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .send_buf_bytes
    exact fun _ => by
        rw [hent', hstr'.1, htext_eq, hstay.send_fin, hstay.send_una, hstay.send_iss, hstay.send_buf_len]
        obtain ⟨hlen0, hbytes0⟩ := hrmi.send_buf_bytes h4t
        refine ⟨hlen0, fun k hk => ?_⟩
        rw [hstay.send_buf_byte (bufLaw laws) k hk]
        exact hbytes0 k hk
  case recv_buf_bytes =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .recv_buf_bytes
    exact fun _ _ => by
        have hrb0 := hrmi.recv_buf_bytes h4t hnsr
        rw [hag', hent', hproto', hstr'.2.1, hstay.recv, hstay.recv_buf_len, hstay.recv_cold_urg, hstay.recv_cold_cons,
          rcvdData_snoc_tw hrs hdone hq]
        refine ⟨hrb0.1, hrb0.2.1, hrb0.2.2.1, fun k hk => ?_⟩
        rw [hstay.recv_buf_byte (bufLaw laws) k (.inl hk)]
        obtain ⟨hp0, ha0⟩ := hrb0.2.2.2 k hk
        refine ⟨?_, acceptedBytes_snoc_sub ha0⟩
        unfold peerOctets at hp0 ⊢
        rw [recvOctets_snoc_tw_stream hrs hdone hq]; exact hp0
  case recv_early_bytes =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .recv_early_bytes
    exact fun _ _ r hr p hp1 hp2 => by
        have hre0 := hrmi.recv_early_bytes h4t hnsr
        rw [hstay.early] at hr
        have hearly : 0 < row.early.len.val :=
          Nat.pos_of_ne_zero (fun z => by simp [TcpLayerSackInv.boardOf, z] at hr)
        rw [hstay.recv, hstay.recv_buf_len]
        intro k b
        have hb : b = ringByteAt (bufLaw laws) row.recv_buffer k :=
          hstay.recv_buf_byte (bufLaw laws) k (.inr hearly)
        rw [hb]
        obtain ⟨hlk, hab⟩ := hre0 r hr p hp1 hp2
        have hmem_q : rs.queued.contains (UInt32.ofNat p) = true :=
          recvOctets_held_lookup_mem_queued hrs hlk
        rw [hag', hproto']
        exact ⟨by rw [recvOctets_snoc_tw_held_lookup hrs hdone hq hmem_q]; exact hlk, acceptedBytes_snoc_sub hab⟩
  case kept_fin_backed =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .kept_fin_backed
    exact fun _ active => by
        have done : c'.recv.fin = true := by rw [hstay.recv, hrfin]
        simp [keptPeerFin, done] at active
  case rx_urgent_floor =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .rx_urgent_floor
    exact fun _ _ hf => by rw [hstay.recv, hrfin] at hf; cases hf
  case crossing_offers =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .crossing_offers
    exact fun _ _ hcr hset => by
        rw [hproto', crossingSyns_snoc_tw hnsyn] at hcr
        rw [hproto'] at hset
        have settled := crossingOptionsSettled_snoc_tw hnsyn hsettled (hsettled hcr)
        rw [hset] at settled
        cases settled
  case syn_recv_crossing_offer =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .syn_recv_crossing_offer
    exact fun h _ => by rw [hstay.state] at h; cases h
  case early_fin_below_edge =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .early_fin_below_edge
    exact fun _ hf => by rw [hstay.recv, hrfin] at hf; cases hf
  case syn_unacked_syn_acks =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .syn_unacked_syn_acks
    exact fun _ h _ _ _ _ => by
        exfalso; rw [hstay.send_una, hstay.send_iss, huna_max] at h
        have := congrArg UScalar.val h; omega
  case syn_ack_ts_stamps =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .syn_ack_ts_stamps
    exact TcpLayerTopInv.syn_ack_ts_stamps_of_live hrmi h4t (by rw [hstay.state]; intro h; cases h) (by rw [hstay.agreed]) (by rw [hproto', ourSyns_snoc_received_tw])
  case syn_ack_ts_offer =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .syn_ack_ts_offer
    exact fun _ h _ _ _ _ => by
        exfalso; rw [hstay.send_una, hstay.send_iss, huna_max] at h
        have := congrArg UScalar.val h; omega
  case unacked_rx_le =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .unacked_rx_le
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hproto']
    exact TcpLayerTopInv.unackedRxLe_append hrmi.unacked_rx_le (fun _ => h4t)
      (fun h => by rw [hstay.state] at h; cases h)
      (fun _ => ⟨hag', Nat.le_of_eq (by rw [hstay.recv]), Nat.le_of_eq (by rw [hstay.recv])⟩)
      (fun h => by rw [hstay.state] at h; cases h)
      (fun _ j rx q _ hx hn _ _ => by
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq,
            TcpProtoSpec.Event.received.injEq] at hx
          subst hx
          have htake : (inc.proto ++ [TcpProtoSpec.Event.received x]).take
              (inc.proto.length + 0) = inc.proto := by simp
          have hnf : TcpProtoSpec.needsAck inc.agreed inc.proto x = false := by
            unfold TcpProtoSpec.needsAck TcpProtoSpec.receiveArrival
            rw [hrs]
            cases ht : x.taken
            · rfl
            · have hself : TcpProtoSpec.lt32 rs.next rs.next = false := by
                rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
                unfold TcpProtoSpec.Before.lt32
                simp
              simp [ht, hdone, hself]
          rw [htake, hag', hnf] at hn
          cases hn
        | succ j => simp at hx)
  case stream_closed =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .stream_closed
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    show StreamClosed (network inc.pair) inc.agreed (entries inc'.log)
    rw [hent']
    have htwL : twLive inc.agreed (proj (entries inc.log ++ [.received x m])) = true := by
      have hp : proj (entries inc.log ++ [.received x m]) = inc.proto ++ [.received x] := by
        rw [← hent']; exact hproto'
      have hi : (sndState inc.agreed inc.proto).iss.isSome = true := hiss_some
      rw [hp]; unfold twLive; rw [hst_tw.1, hsnd'.1, hi]; rfl
    refine hrmi.stream_closed.append_ok ?_ (fun _ => htwL)
    intro j e hj
    rcases j with _ | j <;> simp at hj
    subst hj
    right; right; right; left
    exact TcpLayerTopStreamClosed.rxClosed_of_timeWait
      (by rw [TcpLayerTopStreamClosed.take_len_add]; simpa using
        acksNew_tw_false hiss_some huna_nxt_p hnsyn_i) htwL
  case early_last_newest =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ c' inc' .early_last_newest
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    refine TcpLayerTopSackNewest.earlyLastNewest_of_none fun y hy _ => ?_
    rw [hproto'] at hy
    change newestOctet inc.agreed (inc.proto ++ [.received x]) y = true at hy
    rw [TcpLayerTopSackNewest.newestOctet_snoc_received_finDone _ _ x hrs hfinAt hps_some hrn] at hy
    cases hy
theorem slotWf_tw_stay {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {i : Usize} {row c' : conn.Conn Bf Rn} {inc : Inc Msg} {now1 : U64} {x : Rx} {m : RecvMore}
    (hRows : RowsInv mem laws config key s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (htw : row.state = conn.State.TimeWait)
    (hnow_le : row.now.val ≤ now1.val)
    (hstay : TwStayRel row c' now1 inc x)
    (hlast' : (cs' (slotRecordId i c')).getLast? =
      some (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))))
    (hrmi' : RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId i c') c'
      (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m)))) :
    SlotWf laws config cs' l' i c' := by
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
      _, hlast', hrmi', by rw [hstay.generation]; obtain ⟨_, _, _, hg⟩ := f30; exact hg⟩⟩

/-! ## Section 3: Unified Stay finisher (`finish_tw_stay`) -/

private theorem finish_tw_stay {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {i : Usize} {row c' : conn.Conn Bf Rn} {rows_final : Rw}
    {cs : Nat → List (Inc Msg)} {pre : List (Inc Msg)} {inc : Inc Msg}
    {segSpec : TcpProtoSpec.Segment} {x : Rx} {rs : ReceiveState} {now1 : U64}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (hcs_eq : cs (slotRecordId i row) = pre ++ [inc])
    (htw : row.state = conn.State.TimeWait)
    (huna_max : row.send.una = row.send.max)
    (hiss_lt : row.send.iss.val < row.send.max.val)
    (hclk_le : s.clock.val ≤ now1.val)
    (hnow1_clk : now1.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hb_eq : b = .Upward (.Transport proto dg))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hrem_a : toAddr src = inc.pair.remoteSocket.address)
    (hloc_a : toAddr dst = inc.pair.localSocket.address)
    (hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port)
    (hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port)
    (hnet_pair : network inc.pair = some (netSwap (TcpSegmentRfc.netOf net)))
    (harr : (tcpTakes mem).arrive s now b = ok (.Done, { s with clock := now1, rows := rows_final }))
    (hcnt_f : mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hget_fi : mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some c'))
    (hget_fne : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hxt : x.t = now1.val) (hxb : x.bytes = tcpOcts bytes.val) (hxarr : x.arrival = dgArrival dg net segSpec)
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hact_stay : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .process)
    (hrecv_ok : RecvOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes key)
      inc.agreed inc.proto x)
    (offer : x.d.timestampOffer = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    (challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hag_ok : AgreedOk (netSwap (TcpSegmentRfc.netOf net)).version
      (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted (inc.proto ++ [.received x]) inc.agreed)
    (hrs : receiveState inc.agreed inc.proto = some rs) (hq : x.d.queued = rs.queued) (hdone : rs.finDone = true)
    (hstay : TwStayRel row c' now1 inc x)
    (hports : ∀ y ∈ inc.proto.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (htw_lt : x.t < twAnchor inc.agreed inc.proto + 2 * mslMs)
    (hsettled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true)
    (hopen : TwStayOpen row c' inc x)
    (hnd : Lookup.discardsIngress x.arrival = false) :
    TimeWaitTakenRecords mem laws config key s cs l h now b := by
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows_final }
  let net' := netSwap (TcpSegmentRfc.netOf net)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  let nmId : Nat := slotRecordId i row
  let xTag : Tagged Msg := { pair := some inc.pair, opens := none, ev := .entry (.received x m) }
  let es : List (CallsEv Msg) := [.host (.conn nmId xTag)]
  let l' : List (CallsEv Msg) := l ++ es
  let inc' : Inc Msg := TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))
  let cs' : Nat → List (Inc Msg) := TcpLayerTopRecoverable.csSnoc cs nmId pre inc (.entry (.received x m))
  have hClk := hrel.clock_inv
  have hQ := hrel.host_queue
  have hslot := hact.1
  have hrmi := hact.2.2.2
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have h4t' : HasFourTuple c'.state := by rw [hstay.state]; trivial
  have hinc_mem : inc ∈ cs nmId := by rw [hcs_eq]; simp
  obtain ⟨net0, hnet0_p, hev_inc, het_inc⟩ := (hR.1 nmId hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet0_eq : net0 = net' := by rw [hnet_pair] at hnet0_p; exact (Option.some.inj hnet0_p).symm
  subst hnet0_eq
  have hhost_eq : toHostLog l' = toHostLog l ++ [HostEv.conn nmId xTag] := by
    dsimp only [l', es]; rw [toHostLog_append]; rfl
  have hcs'_nm : cs' nmId = pre ++ [inc'] := by simp [cs', TcpLayerTopRecoverable.csSnoc, inc']
  have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by simp [cs', TcpLayerTopRecoverable.csSnoc, hn]
  have hinc'_ent : entries inc'.log = entries inc.log ++ [.received x m] :=
    entries_extendLast_entry inc (.received x m)
  have hinc'_proto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = _
    rw [hinc'_ent]; simp [proj, List.filterMap_append, Entry.event?]; rfl
  have hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ x.t := fun e he ta hta =>
    by rw [hxt]; exact Nat.le_trans (hClk.host_time_le e he ta hta) hclk_le
  have htr_le : ∀ e ∈ entries inc.log, e.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_le hrmi.in_names inc hinc_mem
  have hm_loc : m.localAddress = net'.localAddress := by
    show toAddr dst = net'.localAddress
    rw [hloc_a]
    have hnp : network inc.pair = some net' := hnet_pair
    cases h1 : inc.pair.localSocket.address <;> cases h2 : inc.pair.remoteSocket.address <;>
      simp [network, h1, h2] at hnp
    · rw [← hnp]; rfl
    · rw [← hnp]; rfl
  have htw_proto : timeWait inc.agreed inc.proto = true := by
    have := (hrmi.state_sync h4t).1; rw [htw] at this; exact this
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    have := hrmi.phase_eq; unfold rowPhase at this; rw [htw] at this; exact this
  obtain ⟨hsnd_iss, hsnd_una, hsnd_nxt, -, -⟩ := hrmi.snd_sync h4t hiss_lt
  have huna_nxt_p : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt := by
    rw [hsnd_una, hsnd_nxt, huna_max]
  obtain ⟨het', hno'⟩ := endpoint_snoc_tw_stay
    (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened x m het_inc hrmi.no_pending_obl
    hports htr_le hrmi.not_ended hrmi.not_awaiting_rst hrmi.not_pending_abort htw_proto hph_sync
    (by show (sndState inc.agreed inc.proto).iss.isSome = true; rw [hsnd_iss]; rfl) huna_nxt_p htw_lt hnsyn hact_stay
    (fun _ hc => by simp [tcpLocalConfigOf] at hc) hag_ok hrecv_ok hrmi.no_abort_call hm_loc (by rw [hxarr]; rfl) offer challenge
  -- `HostReads` on `l'`, `cs'`
  have hok' : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net', hnet_pair, ?_, by rw [hinc'_ent]; exact het'⟩
    intro ev hev
    simp only [inc', TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hev
    rcases hev with h0 | rfl
    · exact hev_inc ev h0
    · trivial
  have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
  have hrec_nm := hR.1 nmId hrmi.in_names
  have hlen_sub : (subLog nmId (toHostLog l)).length = TcpLayerTopRecoverable.total pre + inc.own.length := by
    have hflat := hrec_nm.2.2.2.2.2.1; rw [hcs_eq] at hflat
    have := congrArg List.length hflat; simp only [List.length_map] at this
    rw [this]; simp [TcpLayerTopRecoverable.total]
  have hcur_nm : current (pre ++ [inc]) (TcpLayerTopRecoverable.total pre + inc.own.length) = some (inc, inc.log) :=
    TcpLayerTopRecoverable.current_last inc pre
  have hph_ne_start : (phase inc.agreed inc.proto == .start) = false := by rw [hph_sync]; rfl
  have hrecAt_nm : recordAt cs (toHostLog l) nmId = ⟨[inc.pair], []⟩ := by
    unfold recordAt stateOf; rw [hcs_eq, hlen_sub, hcur_nm]; dsimp only
    rw [show proj (entries inc.log) = inc.proto from rfl, hrmi.not_ended, hph_ne_start]; rfl
  have hdisp : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨hnd, rfl, List.mem_flatMap.mpr ⟨nmId, hrmi.in_names, by rw [hrecAt_nm]; simp⟩⟩
  have hnsyn_i : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process :=
    hnsyn.imp (fun h0 => by unfold Segment.isInitialSyn; unfold Segment.isSyn at h0; simp [h0]) id
  have hiss_eq : (sndState inc.agreed inc'.proto).iss = (sndState inc.agreed inc.proto).iss := by
    rw [hinc'_proto]; exact (sndState_snoc_tw (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn_i).1
  have hre' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc']) :=
    incReopens_extendLast_nonToListen hR hrmi.in_names hcs_eq hhost_le rfl
      (fun r m0 he => by
        obtain ⟨rfl, rfl⟩ := Entry.received.inj (Ev.entry.inj he)
        rcases hact_stay with ha | ha | ha <;> rw [ha] <;> decide)
      (fun _ h0 => by cases h0) hiss_eq hok'
  have hend'_f : ended inc'.proto = false := by rw [hinc'_proto]; exact ended_snoc_tw_stay hrmi.not_ended hact_stay
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' := by
    rw [hhost_eq]
    exact TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received hR hrmi.in_names hcs_eq hrmi.not_ended
      (by rw [hph_sync]; decide) hhost_le hok'
      ⟨by rw [hxs]; exact hloc_port, by rw [hxs]; exact hrem_port, hloc_a⟩
      ⟨by rcases hact_stay with ha | ha | ha <;> rw [ha] <;> decide,
       by rcases hact_stay with ha | ha | ha <;> rw [ha] <;> decide⟩ hre' hdisp
  -- Slot / record helpers
  have hnames' : names (toHostLog l') = names (toHostLog l) ++ [nmId] := by
    rw [hhost_eq, TcpLayerTopRecoverable.names_append]; rfl
  have hnm_in' : nmId ∈ names (toHostLog l') := by rw [hnames']; simp
  have hnames_sub : ∀ n, n ∈ names (toHostLog l') → n ∈ names (toHostLog l) := by
    intro n hn; rw [hnames', List.mem_append, List.mem_singleton] at hn
    rcases hn with h0 | rfl; exact h0; exact hrmi.in_names
  have hslot_back : ∀ j r', SlotSome mem s' j r' → (j = i ∧ r' = c') ∨ (j ≠ i ∧ SlotSome mem s j r') := by
    intro j r' ⟨n, hn, hjlt, hrj⟩
    rw [hcnt_f] at hn
    by_cases hji : j = i
    · subst hji; rw [hget_fi] at hrj; exact Or.inl ⟨rfl, (Option.some.inj (Result.ok_injective hrj)).symm⟩
    · rw [hget_fne j hji] at hrj; exact Or.inr ⟨hji, n, hn, hjlt, hrj⟩
  have hslot_i' : SlotSome mem s' i c' := by
    obtain ⟨n, hn, hilt, -⟩ := hslot; exact ⟨n, by rw [hcnt_f]; exact hn, hilt, hget_fi⟩
  have hslot_other_fwd : ∀ j r, j ≠ i → SlotSome mem s j r → SlotSome mem s' j r := by
    intro j r hji ⟨n, hn, hjlt, hrj⟩
    exact ⟨n, by rw [hcnt_f]; exact hn, hjlt, by rw [hget_fne j hji]; exact hrj⟩
  have hid_c' : slotRecordId i c' = nmId := by
    dsimp only [nmId]; unfold slotRecordId; rw [hstay.generation]
  have hne_nm_other : ∀ j (r : conn.Conn Bf Rn), j ≠ i → slotRecordId j r ≠ nmId := by
    intro j r hji heq; unfold slotRecordId nmId at heq
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hlast_c' : (cs' (slotRecordId i c')).getLast? = some inc' := by rw [hid_c', hcs'_nm]; simp
  have hps_some : (peerSyn inc.proto).isSome = true := by
    have hvu0 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net' 0 inc.agreed inc.proto :=
      het_inc.2.2.2.2.1
    have h := receiveState_isSome_iff_peerSyn_of_valid hvu0.2.2.2.2.2.2.2.2.2.2
    rw [hrs] at h; exact h.symm
  have hfinAt : rs.fin = some (rs.next - 1) :=
    TcpLayerTopCloseArriveTwSpec.receiveState_fin_of_finDone
      het_inc.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hrs hdone
  have hrn : x.d.rcvNxt = rs.next := by
    have hsy : synced inc.agreed inc.proto = true := by unfold synced; rw [hph_sync]
    have hrn0 := (hrecv_ok.2.2.2.2.2.2.2.2.2.2 hsy).2.1
    unfold RcvNxtOk at hrn0; rw [hrs] at hrn0; exact hrn0
  have hun_le0 := ((hRows.slot_wf i row hslot).connected h4t).una_le_next
  have hnm_le0 := ((hRows.slot_wf i row hslot).connected h4t).next_le_max
  have hen0 := ((hRows.slot_wf i row hslot).connected h4t).window_limit
  have hkaf_le0 := ((hRows.slot_wf i row hslot).connected h4t).keep_alive_from
  have hlh_le0 := ((hRows.slot_wf i row hslot).connected h4t).last_heard
  have hrmi' : RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId i c') c' inc' :=
    rmi_tw_stay hact htw huna_max hiss_lt (Nat.le_trans (hClk.row_now_le i row hslot) hclk_le)
      hlh_le0 hkaf_le0 hxt hnsyn hact_stay hrs hdone hq hrn hfinAt hps_some
      (TcpLayerTopFrame.rowBounds_of_rowsInv hRows hslot h4t) hstay hopen hno'
      (by rw [hid_c']; exact hnm_in') hsettled hen0
  have hslotWf' : SlotWf laws config cs' l' i c' :=
    slotWf_tw_stay hRows hact htw (Nat.le_trans (hClk.row_now_le i row hslot) hclk_le) hstay hlast_c' hrmi'
  have hact_new : ActiveRowInc mem laws s' cs' l' i c' inc' :=
    ⟨hslot_i', (by rw [hstay.state]; intro h0; cases h0), hlast_c', hrmi'⟩
  have hact_back : ∀ j r' c0, ActiveRowInc mem laws s' cs' l' j r' c0 →
      (j = i ∧ r' = c' ∧ c0 = inc' ∧ slotRecordId j r' = nmId) ∨
      (j ≠ i ∧ slotRecordId j r' ≠ nmId ∧ ActiveRowInc mem laws s cs l j r' c0) := by
    intro j r' c0 ⟨hsl', hne_cl', hlast', _⟩
    rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · rw [hlast_c'] at hlast'; obtain rfl := Option.some.inj hlast'
      exact Or.inl ⟨rfl, rfl, rfl, hid_c'⟩
    · have hne_n := hne_nm_other j r' hji
      rw [hcs'_ne _ hne_n] at hlast'
      have hwfj := hRows.slot_wf j r' hsl0
      by_cases hlis : r'.state = .Listen
      · obtain ⟨-, c1, hlast1, hrmi1, -⟩ := hwfj.listener hlis
        rw [hlast'] at hlast1; obtain rfl := Option.some.inj hlast1
        exact Or.inr ⟨hji, hne_n, hsl0, hne_cl', hlast', hrmi1⟩
      · have hftj : HasFourTuple r'.state := by
          cases h0 : r'.state <;> first | exact absurd h0 hne_cl' | exact absurd h0 hlis | trivial
        obtain ⟨_, hlast1, hrmi1, -⟩ := (hwfj.connected hftj).matched
        rw [hlast'] at hlast1; obtain rfl := Option.some.inj hlast1
        exact Or.inr ⟨hji, hne_n, hsl0, hne_cl', hlast', hrmi1⟩
  -- `ClockInv`
  have hlat_l' : (tcpHostForm config.receive_bytes key).latest l' = now1.val := by
    rw [TcpLayerTopCloseLog.latest_append]
    have hlat_es : (tcpHostForm config.receive_bytes key).latest es = now1.val := by
      simp [es, Machines.Rfc.latest, tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time,
        xTag, Ev.time, Entry.time, hxt]
    rw [hlat_es, ← hClk.clock_eq]; omega
  have hClk' : ClockInv mem laws config.receive_bytes key s' l' := by
    refine hClk.frame [.log, .clock, .rows] ?_ ?_
    · clock_same
    · clock_rest
      case clock_lt_far => show now1.val < seq.FAR.val; rw [hnow1_clk]; exact hClk.call_lt_far now
      case non_decreasing =>
        simpa [l', es] using nonDecreasing_insert (l := l) (m := []) (e := .host (.conn nmId xTag)) (t := now1.val)
          (by simpa using hClk.non_decreasing) (by simp [CallsEv.time, HostEv.time, xTag, Ev.time, Entry.time, hxt])
          (fun a ha ta hta => Nat.le_trans (time_le_latest config.receive_bytes key l a ha ta hta)
            (by rw [← hClk.clock_eq]; exact hclk_le))
          (fun _ hb => by cases hb)
      case clock_eq => exact hlat_l'.symm
      case host_time_le =>
        intro e he ta hta
        rw [hhost_eq, List.mem_append, List.mem_singleton] at he
        rcases he with h0 | rfl
        · exact Nat.le_trans (hClk.host_time_le e h0 ta hta) hclk_le
        · simp [HostEv.time, xTag, Ev.time, Entry.time, hxt] at hta; show ta ≤ now1.val; omega
      case row_now_le =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hstay.now]
        · exact Nat.le_trans (hClk.row_now_le j r' hsl0) hclk_le
      case row_ecn_hold_clock =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact EcnHoldClock.of_time_wait hstay.state
        · exact (hClk.row_ecn_hold_clock j r' previous).clock_mono hclk_le
      case row_fresh_isn =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact FreshIsnClock.of_time_wait hstay.state
        · exact (hClk.row_fresh_isn j r' previous).clock_mono hclk_le
  -- `HostQueueInv`
  have howed_l' : owedState l' = owedState l := by
    unfold owedState; rw [show l' = l ++ es from rfl, owedFrom_append]
    obtain ⟨ost, host, -⟩ := hQ.owed_match; unfold owedState at host; rw [host]
    simp [es, owedFrom, HostCalls.owedStep, noDeferredReply, xTag]
  have hrep_l' : pendingReports l' = pendingReports l := by
    unfold pendingReports; rw [show l' = l ++ es from rfl, pendingReportsFrom_append]
    obtain ⟨prs, hprs, -⟩ := hQ.pending_reports_match; unfold pendingReports at hprs; rw [hprs]
    simp [es, pendingReportsFrom, reportsStep, xTag]
  have hrow_get : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hQ' : HostQueueInv mem laws s' l' := by
    obtain ⟨ost, host, hlen, hk1, hnd, hab1, hab2⟩ := hQ.owed_match
    obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hQ.pending_reports_match
    refine
      { owed_match := ⟨ost, by rw [howed_l']; exact host, hlen, hk1, hnd, ?_, ?_⟩
        deferred_rows_sync := ?_, deferred_row_logged := ?_, deferred_tw_live := ?_,
        deferred_owed_imp := hQ.deferred_owed_imp, deferred_mask_bits := hQ.deferred_mask_bits,
        deferred_at_far := hQ.deferred_at_far, reports_owed_sound := ?_,
        advice_owed_sound := fun hao j r' hsl' => by
          rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
          · rw [hstay.retrans]; exact hQ.advice_owed_sound hao j row hslot
          · exact hQ.advice_owed_sound hao j r' hsl0,
        pending_reports_match := ⟨prs, by rw [hrep_l']; exact hprs, hpnd, ?_, ?_⟩ }
    · intro nm entry hmem
      obtain ⟨j, r, ends0, seqNo, tos, hop, tp, tv, te, hsl0, hid0, hre0, hm0⟩ := hab1 nm entry hmem
      by_cases hji : j = i
      · subst hji; obtain ⟨_, _, _, hr0⟩ := hsl0
        rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
        have hnr := hRows.live_no_reset j row hslot (by rw [htw]; intro h0; cases h0)
        rw [hnr] at hre0; cases hre0
      · exact ⟨j, r, ends0, seqNo, tos, hop, tp, tv, te, hslot_other_fwd j r hji hsl0, hid0, hre0, hm0⟩
    · intro j r' ends0 seqNo tos hop tp tv te hsl' hre'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hstay.reset] at hre'; cases hre'
      · exact hab2 j r' ends0 seqNo tos hop tp tv te hsl0 hre'
    · rintro ⟨j, r', hsl', hst', hdef'⟩
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact hQ.deferred_rows_sync ⟨j, row, hslot, (by rw [htw]; intro h0; cases h0), by rwa [← hstay.cold_def_eq]⟩
      · exact hQ.deferred_rows_sync ⟨j, r', hsl0, hst', hdef'⟩
    · intro j r' hsl' hst' hdef'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hid_c']
        exact List.mem_append_left _ (hQ.deferred_row_logged j row hslot (by rw [htw]; intro h0; cases h0)
          (by rwa [← hstay.cold_def_eq]))
      · exact List.mem_append_left _ (hQ.deferred_row_logged j r' hsl0 hst' hdef')
    · intro j r' hsl' hst' hdef'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · -- A TIME-WAIT arrival: the anchor stays (and the arrival came below its
        -- deadline) or moves to the arrival; `deferred_at` is at most the clock.
        have hdm : s.deferred_mask ≠ 0#u8 := fun h0 => by
          apply hQ.deferred_rows_sync ⟨j, row, hslot, (by rw [htw]; intro h1; cases h1),
            by rwa [← hstay.cold_def_eq]⟩
          rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
        have hda : s.deferred_at.val ≤ x.t := by
          rw [hxt]; exact Nat.le_trans (hClk.deferred_clock hdm) hclk_le
        refine TcpLayerTopInv.DeferredTwLive.of_exact hstay.tw_exact ?_
        have hmsl : 0 < 2 * mslMs := by decide
        have hda' : s'.deferred_at.val ≤ x.t := hda
        rcases TcpLayerTopCloseArriveRfc.twAnchor_snoc_received_cases inc.agreed inc.proto x with h | h
        · rw [h]; omega
        · rw [h]; omega
      · exact hQ.deferred_tw_live j r' hsl0 hst' hdef'
    · intro hro j r' hsl'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hstay.reports]; exact hQ.reports_owed_sound hro j row hslot
      · exact hQ.reports_owed_sound hro j r' hsl0
    · intro j r' hsl'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · unfold rowPendingReports; rw [hstay.reports]; exact hp1 j row hslot
      · exact hp1 j r' hsl0
    · intro nm rr; rw [hp2]; constructor
      · rintro ⟨j, r, hsl0, hid0, hin⟩
        by_cases hji : j = i
        · subst hji; obtain ⟨_, _, _, hr0⟩ := hsl0
          rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
          exact ⟨j, c', hslot_i', hid_c'.trans hid0, by unfold rowPendingReports; rw [hstay.reports]; exact hin⟩
        · exact ⟨j, r, hslot_other_fwd j r hji hsl0, hid0, hin⟩
      · rintro ⟨j, r', hsl', hid', hin⟩
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · unfold rowPendingReports at hin; rw [hstay.reports] at hin
          exact ⟨j, row, hslot, hid_c'.symm.trans hid', hin⟩
        · exact ⟨j, r', hsl0, hid', hin⟩
  -- `RowsInv`
  have hreop_no_data' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      ∀ y0 m0, (inc0.start = .reopened ∧
        inc0.carried.getLast? = some (.entry (.received y0 m0))) → y0.d.queued = [] ∧ y0.seg.header.flags.fin = false := by
    intro nm hnm inc0 hinc0 y0 m0 hcar
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.reopen_no_syn_data nmId hrmi.in_names inc0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre) y0 m0 hcar
      · exact hRows.reopen_no_syn_data nmId hrmi.in_names inc hinc_mem y0 m0 hcar
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.reopen_no_syn_data nm (hnames_sub nm hnm) inc0 hinc0 y0 m0 hcar
  have hall_ws' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      crossingSyns inc0.proto = false →
      (∀ s1 ∈ ourSyns inc0.proto, ∀ s2 ∈ ourSyns inc0.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc0.proto, ∀ s2 ∈ peerSyns inc0.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    intro nm hnm inc0 hinc0 hnc
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.all_syns_ws nmId hrmi.in_names inc0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnc
      · rw [hinc'_proto, ourSyns_snoc_received_tw, (peerSyns_snoc_tw_settled hnsyn hsettled).1]
        rw [hinc'_proto, crossingSyns_snoc_tw hnsyn] at hnc
        exact hRows.all_syns_ws nmId hrmi.in_names inc hinc_mem hnc
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.all_syns_ws nm (hnames_sub nm hnm) inc0 hinc0 hnc
  have hlisten' : ∀ nm ∈ names (toHostLog l'), Uniq.AllListenStartClean (cs' nm) := by
    intro nm hnm inc0 hinc0 hnext
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.listen_start_clean nmId hrmi.in_names inc0
          (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnext
      · have last : inc'.toConn.proto.getLast? = some (.received x) := by
          rw [hinc'_proto]
          simp
        rw [nextStart, last] at hnext
        rcases hact_stay with h | h | h <;> simp [h] at hnext
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.listen_start_clean nm (hnames_sub nm hnm) inc0 hinc0 hnext
  have hRows' : RowsInv mem laws config key s' cs' l' :=
    { count_ok := by obtain ⟨n, hn, hle⟩ := hRows.count_ok; exact ⟨n, by rw [hcnt_f]; exact hn, hle⟩
      gen_mono := fun j r' g hsl' hg => by
        have hg0 := hnames_sub _ hg
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hstay.generation]; exact hRows.gen_mono j row g hslot hg0
        · exact hRows.gen_mono j r' g hsl0 hg0
      cold_mask_sound := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · exact hstay.cold_sound
        · exact hRows.cold_mask_sound j r' hsl0
      live_no_reset := fun j r' hsl' hst => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · exact hstay.reset
        · exact hRows.live_no_reset j r' hsl0 hst
      live_no_close_report := fun j r' hsl' hst => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hstay.reports]; exact hRows.live_no_close_report j row hslot (by rw [htw]; intro h0; cases h0)
        · exact hRows.live_no_close_report j r' hsl0 hst
      est_fin_none := fun j r' hsl' established => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hstay.state] at established; cases established
        · exact hRows.est_fin_none j r' hsl0 established
      est_recv_fin := fun j r' hsl' established => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hstay.state] at established; cases established
        · exact hRows.est_recv_fin j r' hsl0 established
      rx_shift_eq := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hstay.recv_buf_storage]; exact hRows.rx_shift_eq j row hslot
        · exact hRows.rx_shift_eq j r' hsl0
      pre_sync_clean := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hstay.state]; exact ⟨(fun h0 => by cases h0), (fun h0 => by cases h0), (fun h0 => by cases h0)⟩
        · exact hRows.pre_sync_clean j r' hsl0
      send_max_le_buf := fun j r' hsl' hft => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · unfold textStart; rw [hstay.send_max, hstay.send_una, hstay.send_iss, hstay.send_buf_len, hstay.send_fin]
          exact hRows.send_max_le_buf j row hslot h4t
        · exact hRows.send_max_le_buf j r' hsl0 hft
      retrans_limits_wf := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hstay.retrans]; exact hRows.retrans_limits_wf j row hslot
        · exact hRows.retrans_limits_wf j r' hsl0
      syn_una_iss_sync := fun j r' hsl' hft => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · have h0 := hRows.syn_una_iss_sync j row hslot h4t
          rw [htw] at h0; rw [hstay.state, hstay.send_una, hstay.send_iss]; exact h0
        · exact hRows.syn_una_iss_sync j r' hsl0 hft
      ts_offset_sync := fun j r' hsl' hft => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hstay.send_cold, hstay.ends]; exact hRows.ts_offset_sync j row hslot h4t
        · exact hRows.ts_offset_sync j r' hsl0 hft
      receive_shift_sync := fun j r' hsl' hft => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · have h0 := hRows.receive_shift_sync j row hslot h4t
          rw [htw] at h0; rw [hstay.agreed, hstay.state]; exact h0
        · exact hRows.receive_shift_sync j r' hsl0 hft
      listen_start_clean := hlisten'
      reopen_no_syn_data := hreop_no_data'
      all_syns_ws := hall_ws'
      slot_wf := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
        · exact hslotWf'
        · exact slotWf_other_slot (xs := [xTag]) hji (fun _ _ => hne_nm_other j r' hji)
            hcs'_ne hhost_eq (hne_nm_other j r' hji) (hRows.slot_wf j r' hsl0)
      closed_inc_ended := fun nm hnm c0 hc0 hna' => by
        have hack_of_end : ended c0.proto = true →
            (tcpHostForm config.receive_bytes key).Recoverable l'
                ((tcpHostForm config.receive_bytes key).latest l') →
              AckDeadlinesOkCalls l' nm c0.agreed c0.proto ∧
              FinishedAckOkCalls l' nm c0.agreed c0.proto := fun hend hrec' =>
          closed_inc_ack_of_recoverable hR' (hreop_no_data' nm hnm)
            (hlisten' nm hnm) (hall_ws' nm hnm c0 hc0)
            (fun e he ta hta => by rw [hlat_l']; exact hClk'.host_time_le e he ta hta)
            hrec' hnm hc0 hend
        by_cases hnn : nm = nmId
        · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hpre | rfl
          · have hc0_old : c0 ∈ cs nmId := by rw [hcs_eq]; exact List.mem_append_left _ hpre
            have hna0 : ¬ ActiveRowOwns mem laws s l nmId c0 := by
              rintro ⟨_, _, _, _, _, hrmi0⟩
              have hlink := (hR.1 nmId hrmi.in_names).2.1; rw [hcs_eq] at hlink
              have hend0 := ended_pre_of_linked none pre inc hlink c0 hpre
              rw [hrmi0.not_ended] at hend0; cases hend0
            have hold := hRows.closed_inc_ended nmId hrmi.in_names c0 hc0_old hna0
            exact ⟨hold.1, hold.2.1, hack_of_end hold.1⟩
          · exfalso; exact hna' ⟨i, c', hslot_i', (by rw [hstay.state]; intro h0; cases h0), hid_c',
              (by rw [hid_c'] at hrmi'; exact hrmi')⟩
        · have hc0_old : c0 ∈ cs nm := by rw [hcs'_ne nm hnn] at hc0; exact hc0
          have hna0 : ¬ ActiveRowOwns mem laws s l nm c0 := by
            rintro ⟨j, r, hsl0, hst0, hid0, hrmi0⟩
            have hji : j ≠ i := by
              intro heq; subst heq; obtain ⟨_, _, _, hr0⟩ := hsl0
              rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
              exact hnn hid0.symm
            exact hna' ⟨j, r, hslot_other_fwd j r hji hsl0, hst0, hid0, rmi_other_slot (xs := [xTag]) hnn hhost_eq hrmi0⟩
          have hold := hRows.closed_inc_ended nm (hnames_sub nm hnm) c0 hc0_old hna0
          exact ⟨hold.1, hold.2.1, hack_of_end hold.1⟩
      unique_tcb := fun j1 j2 r1 r2 hne hsl1 hsl2 hft1 hft2 => by
        rcases hslot_back j1 r1 hsl1 with ⟨rfl, rfl⟩ | ⟨_, hsl10⟩ <;>
          rcases hslot_back j2 r2 hsl2 with ⟨rfl, rfl⟩ | ⟨_, hsl20⟩
        · exact absurd rfl hne
        · rw [hstay.ends]; exact hRows.unique_tcb j1 j2 row r2 hne hslot hsl20 h4t hft2
        · rw [hstay.ends]; exact hRows.unique_tcb j1 j2 r1 row hne hsl10 hslot hft1 h4t
        · exact hRows.unique_tcb j1 j2 r1 r2 hne hsl10 hsl20 hft1 hft2
      unique_listen := fun j1 j2 r1 r2 hne hsl1 hsl2 hl1 hl2 => by
        rcases hslot_back j1 r1 hsl1 with ⟨rfl, rfl⟩ | ⟨_, hsl10⟩ <;>
          rcases hslot_back j2 r2 hsl2 with ⟨rfl, rfl⟩ | ⟨_, hsl20⟩
        · exact absurd rfl hne
        · rw [hstay.state] at hl1; cases hl1
        · rw [hstay.state] at hl2; cases hl2
        · exact hRows.unique_listen j1 j2 r1 r2 hne hsl10 hsl20 hl1 hl2
      reopen_saved_sync := fun j r' c0 hact' hftw' => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, hne_n, hact0⟩
        · rw [hstay.reopen_from_tw] at hftw'
          have := (hRows.reopen_saved_sync j row inc hact hftw').1
          rw [htw] at this; cases this
        · rw [hcs'_ne _ hne_n]; exact hRows.reopen_saved_sync j r' c0 hact0 hftw' }
  -- `NotBeforeInv`
  have hNb' : NotBeforeInv mem laws s' cs' l' :=
    { rto_floor := fun j r' c0 hact' hne => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rcases hstay.retx_eq_or_far with hrt | hrt
          · obtain ⟨ta, hta1, hta2⟩ := hNb.rto_floor j row inc hact (by rwa [← hrt])
            exact ⟨ta, by rw [hstay.now]; exact Nat.le_trans hta1 (Nat.le_trans (hClk.row_now_le j row hslot) hclk_le),
              by rw [hrt, hstay.rtt]; exact hta2⟩
          · exact absurd hrt hne
        · exact hNb.rto_floor j r' c0 hact0 hne
      persist_floor := fun j r' c0 hact' hne => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rcases hstay.persist_eq_or_far with hp | hp
          · obtain ⟨ta, hta1, hta2⟩ := hNb.persist_floor j row inc hact (by rwa [← hp])
            exact ⟨ta, by rw [hstay.now]; exact Nat.le_trans hta1 (Nat.le_trans (hClk.row_now_le j row hslot) hclk_le),
              by rw [hp]; exact hta2⟩
          · exact absurd hp hne
        · exact hNb.persist_floor j r' c0 hact0 hne
      persist_at_una := fun j r' c0 hact' => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · intro _; left
          rw [hstay.send_next, hstay.send_una]
          apply UScalar.eq_of_val_eq
          rw [huna_max] at hun_le0 ⊢; omega
        · exact (hNb.persist_at_una j r' c0 hact0).clock_mono hclk_le
      time_wait_exact := fun j r' c0 hact' htw' => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hinc'_proto]; exact hstay.tw_exact
        · exact hNb.time_wait_exact j r' c0 hact0 htw'
      time_wait_only := fun j r' hsl' hne_tw => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd hstay.state hne_tw
        · exact hNb.time_wait_only j r' hsl0 hne_tw
      user_timeout_valid := fun j r' hsl' hne_ut => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd hstay.idle_far.2.2.1 hne_ut
        · exact hNb.user_timeout_valid j r' hsl0 hne_ut
      idle_positive_and_eligible := fun j r' hsl' hne_id => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd hstay.idle_far.1 hne_id
        · exact hNb.idle_positive_and_eligible j r' hsl0 hne_id
      idle_deadlines_exact := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · obtain ⟨-, hka0, hoff0, -⟩ := hNb.idle_deadlines_exact j row hslot
          refine ⟨by rw [hstay.idle_far.1, hstay.idle_far.2.1, hstay.idle_far.2.2.1, Nat.min_self],
            fun hms => ?_, fun hoff => ⟨hstay.idle_far.2.1, hstay.idle_far.2.2.1, ?_⟩, fun _ => ?_,
            (fun ho _ => by
              rcases hstay.idle_far.2.2.2 with h | h
              · rw [h] at ho; cases ho
              · rw [h, hrmi.tw_probe_clear htw] at ho; cases ho)⟩
          · rcases hstay.idle_far.2.2.2 with h | h
            · exact h
            · rw [h]; exact hka0 (by rw [← hstay.keep_alive_ms]; exact hms)
          · rcases hstay.idle_far.2.2.2 with h | h
            · exact h
            · rw [h]; exact (hoff0 (by rw [← hstay.idle]; exact hoff)).2.2
          · have hkd : keepAliveDeadline r' = seq.FAR.val := by unfold keepAliveDeadline; simp [hstay.state]
            have hut : userTimeoutDeadline r' = seq.FAR.val := by unfold userTimeoutDeadline; simp [hstay.state]
            rw [hstay.idle_far.2.1, hstay.idle_far.2.2.1, hkd, hut]; exact ⟨rfl, rfl⟩
        · exact hNb.idle_deadlines_exact j r' hsl0
      rtt_min_floor := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hstay.rtt_config]; exact hNb.rtt_min_floor j row hslot
        · exact hNb.rtt_min_floor j r' hsl0
      timers_wake_eq := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact hstay.wake_eq
        · exact hNb.timers_wake_eq j r' hsl0 }
  -- `DueInv`
  have hDue' : DueInv mem laws s' cs' l' :=
    { owed_conn_replies := fun j r' c0 hact' hne => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hinc'_proto] at hne
          exact hstay.owed_ready hne (hDue.owed_conn_replies j row inc hact)
        · exact hDue.owed_conn_replies j r' c0 hact0 hne
      active_open_syn_due := fun j r' c0 hact' hss hnxt => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hstay.state] at hss; cases hss
        · exact (hDue.active_open_syn_due j r' c0 hact0 hss hnxt).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by show seq.FAR.val ≤ now1.val + _; omega)⟩)
      ack_deadline_armed := fun j r' c0 idx rx hact' hidx hna hnoack => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hinc'_proto] at hidx hna hnoack
          have hilt : idx < inc.proto.length := by
            have hi_le : idx < inc.proto.length + 1 := by
              have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
            by_cases hieq : idx = inc.proto.length
            · subst hieq
              simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
                Option.some.injEq, Event.received.injEq] at hidx
              subst hidx
              rw [List.take_append_of_le_length (le_refl _), List.take_length] at hna
              have hna_f : needsAck inc'.agreed inc.proto x = false := needsAck_tw_false hrs hdone
              rw [hna_f] at hna
              cases hna
            · omega
          rw [List.getElem?_append_left hilt] at hidx
          rw [List.take_append_of_le_length (le_of_lt hilt)] at hna
          have hnoack0 : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
              acksRx inc.agreed (inc.proto.take idx) rx tx = false := fun k tx hik hk => by
            have hklt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
            have := hnoack k tx hik (by rwa [List.getElem?_append_left hklt])
            rwa [List.take_append_of_le_length (le_of_lt hilt)] at this
          obtain ⟨_, _, _, hdisj⟩ := hDue.ack_deadline_armed j row inc idx rx hact hidx hna hnoack0
          refine ⟨(by rw [hstay.state]; intro h0; cases h0), (by rw [hstay.state]; intro h0; cases h0),
            (by rw [hstay.state]; intro h0; cases h0), ?_⟩
          rcases hdisj with ⟨ha, ho⟩ | ⟨ha, hd, hdb⟩ | ⟨ht_ne, ht_lt⟩
          · exact Or.inl ⟨hstay.ack_owed_mono ha, hstay.owes_mono ho⟩
          · exact Or.inr (Or.inl ⟨hstay.ack_owed_mono ha, by rw [hstay.cold_def_eq]; exact hd,
              hdb.imp (fun h0 => by rw [hid_c']; exact TcpLayerTopRecoverable.ackDeferredBelow_append_right h0)
                (fun h0 => by show rx.t + ackDelayMs ≤ now1.val; omega)⟩)
          · rcases hstay.ack_eq_or_owed with hak_eq | ⟨_, hao, how⟩
            · exact Or.inr (Or.inr ⟨by rw [hak_eq]; exact ht_ne, by rw [hak_eq]; exact ht_lt⟩)
            · exact Or.inl ⟨hao, how⟩
        · obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed j r' c0 idx rx hact0 hidx hna hnoack
          refine ⟨h1, h2, h3, ?_⟩
          rcases hdisj with ha | ⟨ha, hb, hd⟩ | hc
          · exact Or.inl ha
          · exact Or.inr (Or.inl ⟨ha, hb, hd.imp TcpLayerTopRecoverable.ackDeferredBelow_append_right
              (fun h0 => by show rx.t + ackDelayMs ≤ now1.val; omega)⟩)
          · exact Or.inr (Or.inr hc)
      unacked_rto_armed := fun j r' c0 t0 hact' heo => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hinc'_proto] at heo
          unfold earliestOutstanding at heo
          have hst' := sndState_snoc_tw (x := x) (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn_i
          have hun : (sndState inc'.agreed (inc.proto ++ [.received x])).una =
              (sndState inc'.agreed (inc.proto ++ [.received x])).nxt := by
            show (sndState inc.agreed (inc.proto ++ [.received x])).una =
              (sndState inc.agreed (inc.proto ++ [.received x])).nxt
            rw [hst'.2.1, hst'.2.2.1, huna_nxt_p]
          dsimp only at heo; rw [hun] at heo; simp at heo
        · obtain ⟨h1, hdisj⟩ := hDue.unacked_rto_armed j r' c0 t0 hact0 heo
          exact ⟨h1, hdisj.imp id (fun h2 => h2.imp id (fun h3 => h3.clock_mono (by change _ ≤ now1.val; omega)))⟩
      unacked_retransmit_armed := fun j r' c0 hact' hlt => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hstay.send_una, hstay.send_max, (timeWait_send_clean hR hRows hNb hact htw).1] at hlt
          exact absurd hlt (Nat.lt_irrefl _)
        · exact (hDue.unacked_retransmit_armed j r' c0 hact0 hlt).imp id
            (fun h2 => h2.imp (fun h3 => h3.clock_mono (by change _ ≤ now1.val; omega)) id)
      zwp_armed := fun j r' c0 b0 hact' hpw hbuf => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hstay.send_buf_len] at hbuf
          have hbuf0 := (timeWait_send_clean hR hRows hNb hact htw).2.2.1
          rw [hbuf0] at hbuf; cases hbuf
        · obtain ⟨h1, h2⟩ := hDue.zwp_armed j r' c0 b0 hact0 hpw hbuf
          exact ⟨fun h0 => (h1 h0).imp id (fun h' => h'.imp id (fun hz3 => hz3.imp id (fun h'' => h''.clock_mono (by change _ ≤ now1.val; omega)))),
            fun h0 => (h2 h0).imp id (fun h' => h'.imp id (fun h'' => h''.clock_mono (by change _ ≤ now1.val; omega)))⟩
      fin_queued_progress := fun j r' c0 hact' hfq => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hstay.send_fin] at hfq
          have hofa : ourFinAcked inc.agreed inc.proto = true := by
            have := (hrmi.state_sync h4t).2.2.2; rw [htw] at this; exact this
          have hnone := (hrmi.fin_sent_iff h4t).2 (Or.inr hfq)
          unfold ourFinAcked at hofa; rw [hnone] at hofa; cases hofa
        · rcases hDue.fin_queued_progress j r' c0 hact0 hfq with hrd | hlt | hp | hsat
          · exact Or.inl hrd
          · exact Or.inr (Or.inl hlt)
          · exact Or.inr (Or.inr (Or.inl hp))
          · exact Or.inr (Or.inr (Or.inr (by show seq.FAR.val ≤ now1.val + _; omega)))
      fin_queued_ready := fun j r' c0 hact' hfq => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hstay.send_fin] at hfq
          have hofa : ourFinAcked inc.agreed inc.proto = true := by
            have := (hrmi.state_sync h4t).2.2.2; rw [htw] at this; exact this
          have hnone := (hrmi.fin_sent_iff h4t).2 (Or.inr hfq)
          unfold ourFinAcked at hofa; rw [hnone] at hofa; cases hofa
        · exact hDue.fin_queued_ready j r' c0 hact0 hfq
      unsent_progress := fun j r' c0 hact' hft hnss hbuf heq => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hstay.send_buf_len] at hbuf
          have hbuf0 := (timeWait_send_clean hR hRows hNb hact htw).2.2.1
          rw [hbuf0] at hbuf; cases hbuf
        · rcases hDue.unsent_progress j r' c0 hact0 hft hnss hbuf heq with hrd | hp | hsat
          · exact Or.inl hrd
          · exact Or.inr (Or.inl hp)
          · exact Or.inr (Or.inr (by show seq.FAR.val ≤ now1.val + _; omega))
      pending_reset_tracked := fun j r' hsl' hne => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd hstay.reset hne
        · exact hDue.pending_reset_tracked j r' hsl0 hne
      pending_report_pullable := fun j r' c0 hact' hnot => by
        rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
        · rw [hinc'_ent] at hnot; exact absurd hno' hnot
        · exact hDue.pending_report_pullable j r' c0 hact0 hnot }
  have hIcmp' : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig l' := by
    apply unmatchedIcmpOk_append hrel.kept.allowed.2.2.2.2.1
    intro ev member time err
    simp only [es, List.mem_singleton] at member
    subst ev
    intro impossible
    cases impossible
  have hThrottle' : HostChallengeThrottleOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig l' :=
    TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl
  -- `Kept`
  have hkept' : Kept (tcpHostForm config.receive_bytes key) tcpReading l' (h ++ [.below b]) := by
    obtain ⟨hal, hbe, hab, hu, hd⟩ := hrel.kept
    refine ⟨⟨⟨cs', hR'⟩, ⟨_, hQ'.owed_match.choose_spec.1⟩,
        ⟨_, hQ'.pending_reports_match.choose_spec.1⟩, hClk'.non_decreasing, hIcmp', hThrottle'⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append]; congr 1
      rw [hb_eq]
      have hbl := below_transport_exact h proto dg haddr hnet hbytes
      simp only [tookBelow, List.filterMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nil_append, List.map_cons, List.map_nil, hbl]
      simp only [es, tcpHostForm, HostCalls.form, CallsEv.below, hostBelowToCalls,
        HostEv.below, Tagged.below, xTag, TcpProtoSpec.Ev.below, Rx.input, hxb, hxarr, dgArrival, m,
        hrem_a, hloc_a, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
      have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src := by
        obtain ⟨_, _, _, readAddrs, readNet, _, _, family⟩ := dg_addresses_ok dg
        rw [haddr] at readAddrs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective readAddrs)
        rw [hnet] at readNet
        obtain rfl := Option.some.inj (Result.ok_injective readNet)
        rcases family with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
      rw [source, hrem_a]
    · rw [List.flatMap_append, hab, tookAbove_append]
      simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, xTag,
        TcpProtoSpec.Ev.above]
    · have hups : ups (h ++ [.below b]) = ups h := by simp [ups, Calls.Ev.asUp]
      have hmade : (tcpHostForm config.receive_bytes key).madeUp l' =
          (tcpHostForm config.receive_bytes key).madeUp l := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, xTag,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen]
      rw [hups, hmade]; exact hu
    · have hdowns : downs (h ++ [.below b]) = downs h := by simp [downs, Calls.Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes key).madeDown l' =
          (tcpHostForm config.receive_bytes key).madeDown l := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, xTag,
          TcpProtoSpec.Ev.down]
      rw [hdowns, hmade]; exact hd
  have hrel' : TcpTopRel mem laws config key s' l' (h ++ [.below b]) :=
    { kept := hkept'
      clock_inv := hClk'
      host_queue := hQ'
      witness := ⟨cs', hR', hRows', hNb', hDue'⟩
      no_wire_close := by
        rw [hhost_eq]
        exact hrel.no_wire_close.append (NoWireClose.conn (by intro _ equal; cases equal))
      no_rtt_cleared := by
        rw [hhost_eq]
        exact hrel.no_rtt_cleared.append (NoRttClearLog.conn (by intro _ equal; cases equal))
      open_first := by
        rw [hhost_eq]
        exact hrel.open_first.append (NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal)) }
  -- `OnTime`
  have honTime : OnTime (tcpHostForm config.receive_bytes key) l es
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← hnow1_clk]
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable hClk hR hRows hclk_le hrec
    have haf_inc' := ack_and_fin_snoc_tw_stay (es := es)
      (hack_l nmId hrmi.in_names inc hinc_mem) (hlive_l i row inc hact) hrs hdone hxt
    refine TcpLayerTopRecoverable.recoverable_of_rel_at hClk' hQ' hR' hRows' (le_refl _) ?_ ?_ ?_ hIcmp'
    · intro n hn c0 hc0
      by_cases hnn : n = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl
        · exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right
            (hack_l nmId hrmi.in_names c0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre))
        · rw [hinc'_proto]; exact haf_inc'.1
      · rw [hcs'_ne n hnn] at hc0
        exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right (hack_l n (hnames_sub n hn) c0 hc0)
    · intro n hn c0 hc0 hna'
      by_cases hnn : n = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl
        · have hc0_old : c0 ∈ cs nmId := by rw [hcs_eq]; exact List.mem_append_left _ hpre
          have hend0 : ended c0.proto = true :=
            (hRows'.closed_inc_ended nmId hn c0 (by rw [hcs'_nm]; exact List.mem_append_left _ hpre) hna').1
          have hna0 : ¬ ActiveRowOwns mem laws s l nmId c0 := by
            rintro ⟨_, _, _, _, _, hr0⟩; rw [hr0.not_ended] at hend0; cases hend0
          exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_l nmId hrmi.in_names c0 hc0_old hna0)
        · exfalso; exact hna' ⟨i, c', hslot_i', (by rw [hstay.state]; intro h0; cases h0), hid_c',
            (by rw [hid_c'] at hrmi'; exact hrmi')⟩
      · have hc0_old : c0 ∈ cs n := by rw [hcs'_ne n hnn] at hc0; exact hc0
        have hend0 : ended c0.proto = true := (hRows'.closed_inc_ended n hn c0 hc0 hna').1
        have hna0 : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨_, _, _, _, _, hr0⟩; rw [hr0.not_ended] at hend0; cases hend0
        exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_l n (hnames_sub n hn) c0 hc0_old hna0)
    · intro j r' c0 hact' idx rx hri hna
      rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
      · rw [hinc'_proto] at hri hna ⊢; rw [hid_c']; exact haf_inc'.2 idx rx hri hna
      · rcases hlive_l j r' c0 hact0 idx rx hri hna with
          ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
        · exact Or.inl ⟨k, tx, hik, hk, htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
        · exact Or.inr (Or.inl hlt_t)
        · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef))
  refine ⟨s', es, harr, hrel', ⟨cs', hR', hRows', hNb', hDue', fun hold => ?_⟩, ?_, honTime⟩
  · have hnow_le : row.now.val ≤ now1.val := Nat.le_trans (hClk.row_now_le i row hslot) hclk_le
    have hchal : c'.challenge = row.challenge ∨
        (c'.challenge.window_ms.val ≤ c'.now.val ∧
          ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
            TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc.agreed
              (entries inc.log ++ [.received x m]) c'.challenge.window_ms.val) := by
      rcases hstay.challenge_write with hsame | ⟨c0, hch0, _, hnow0, hwin, hcnt, hans⟩
      · exact Or.inl hsame
      · right
        have hreads : TcpLayerTopRowReads.RowReads row inc := ((hold i row hslot).last inc hact.2.2.1).2.1
        obtain ⟨hw0, hc0⟩ := hreads.challenge_sync h4t
        have hch0' : c0.incarnation.challenge = row.incarnation.challenge := hch0
        have hw0' : c0.incarnation.challenge.window_ms.val ≤ c0.now.val := by
          rw [hch0', hnow0]
          exact Nat.le_trans hw0 hnow_le
        have hwrite := fun (rb : Usize) (k : Std.Array U8 32#usize) =>
          TcpLayerTopCloseArriveSyncSpec.challenge_window_count_of_write
            (lcfg := tcpLocalConfigOf rb k) (a := inc.agreed) (tr := entries inc.log) (x := x) (m := m)
            (c := c0) (ch := c'.incarnation.challenge)
            (by rw [hxt, hnow0]) hw0' (by rw [hch0']; exact hc0 rb k) hwin hcnt
            (fun hav => hans hav rb k)
        refine ⟨?_, fun rb k => (hwrite rb k).2⟩
        have hw1 := (hwrite config.receive_bytes key).1
        rw [hnow0] at hw1
        rw [hstay.now]
        exact hw1
    exact TcpLayerTopRowsInvPlusClose.recordsInv_tw_stay hold hcnt_f hget_fne hslot hget_fi hcs_eq
      hcs'_nm hcs'_ne htw hstay
      (TcpLayerTopRowsInvPlusClose.established_of_timeWait_row hR hRows hNb hact htw)
      huna_max hiss_lt hsnd_una hsnd_nxt
      ((sndState_snoc_tw (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn_i).2.1.trans hsnd_una)
      hnow_le (Nat.le_of_eq (by rw [hstay.last_send]))
      (fun hm => by rw [ecnMayMark_snoc_tw_settled hnsyn hsettled]; exact hm) hchal
  intro y hy t' ht'
  rw [List.mem_singleton] at hy; subst hy
  simp only [tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time, xTag,
    TcpProtoSpec.Ev.time, Entry.time, hxt, Option.some.injEq] at ht'
  show t' = (tcpHostForm config.receive_bytes key).clock l now
  rw [← hnow1_clk]; exact ht'.symm

/-! ## Section 4: Unified Reset finisher (`finish_tw_reset`) -/

private theorem finish_tw_reset {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {i : Usize} {row c' : conn.Conn Bf Rn} {rows_final : Rw}
    {cs : Nat → List (Inc Msg)} {pre : List (Inc Msg)} {inc : Inc Msg}
    {segSpec : TcpProtoSpec.Segment} {x : Rx} {rs : ReceiveState} {now1 : U64}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (hcs_eq : cs (slotRecordId i row) = pre ++ [inc])
    (htw : row.state = conn.State.TimeWait)
    (huna_max : row.send.una = row.send.max)
    (hiss_lt : row.send.iss.val < row.send.max.val)
    (hclk_le : s.clock.val ≤ now1.val)
    (hnow1_clk : now1.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hb_eq : b = .Upward (.Transport proto dg))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hrem_a : toAddr src = inc.pair.remoteSocket.address)
    (hloc_a : toAddr dst = inc.pair.localSocket.address)
    (hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port)
    (hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port)
    (hnet_pair : network inc.pair = some (netSwap (TcpSegmentRfc.netOf net)))
    (harr : (tcpTakes mem).arrive s now b = ok (.Done, { s with clock := now1, rows := rows_final, reports_owed := true }))
    (hcnt_f : mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hget_fi : mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some c'))
    (hget_fne : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hxt : x.t = now1.val) (hxb : x.bytes = tcpOcts bytes.val) (hxarr : x.arrival = dgArrival dg net segSpec)
    (hact_rst : x.d.action = .reset)
    (hrecv_ok : RecvOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes key)
      inc.agreed inc.proto x)
    (offer : x.d.timestampOffer = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    (challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hag_ok : AgreedOk (netSwap (TcpSegmentRfc.netOf net)).version
      (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted (inc.proto ++ [.received x]) inc.agreed)
    (hrs : receiveState inc.agreed inc.proto = some rs) (hdone : rs.finDone = true)
    (hrst : TwResetRel row c' now1)
    (hports : ∀ y ∈ inc.proto.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (htw_lt : x.t < twAnchor inc.agreed inc.proto + 2 * mslMs)
    (hsettled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true)
    (hnd : Lookup.discardsIngress x.arrival = false) :
    TimeWaitTakenRecords mem laws config key s cs l h now b := by
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows_final, reports_owed := true }
  let net' := netSwap (TcpSegmentRfc.netOf net)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  let nmId : Nat := slotRecordId i row
  let e1 : Ev Msg := .entry (.received x m)
  let e2 : Ev Msg := .entry (.report now1.val .aborted)
  let x1 : Tagged Msg := { pair := some inc.pair, opens := none, ev := e1 }
  let x2 : Tagged Msg := { pair := none, opens := none, ev := e2 }
  let es : List (CallsEv Msg) := [.host (.conn nmId x1), .queueReport nmId now1.val .aborted]
  let l' : List (CallsEv Msg) := l ++ es
  let inc1 : Inc Msg := TcpLayerTopRecoverable.extendLast inc e1
  let inc2 : Inc Msg := TcpLayerTopRecoverable.extendLast inc1 e2
  let cs1 : Nat → List (Inc Msg) := TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1
  let cs' : Nat → List (Inc Msg) := TcpLayerTopRecoverable.csSnoc cs1 nmId pre inc1 e2
  have hClk := hrel.clock_inv
  have hQ := hrel.host_queue
  have hslot := hact.1
  have hrmi := hact.2.2.2
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hinc_mem : inc ∈ cs nmId := by rw [hcs_eq]; simp
  obtain ⟨net0, hnet0_p, hev_inc, het_inc⟩ := (hR.1 nmId hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet0_eq : net0 = net' := by rw [hnet_pair] at hnet0_p; exact (Option.some.inj hnet0_p).symm
  subst hnet0_eq
  have hhost_eq : toHostLog l' = (toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2] := by
    dsimp only [l', es]; rw [toHostLog_append]; simp [toHostLog, x1, x2, e1, e2]
  have hcs1_nm : cs1 nmId = pre ++ [inc1] := by simp [cs1, TcpLayerTopRecoverable.csSnoc, inc1]
  have hcs'_nm : cs' nmId = pre ++ [inc2] := by simp [cs', TcpLayerTopRecoverable.csSnoc, inc2]
  have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
    simp [cs', cs1, TcpLayerTopRecoverable.csSnoc, hn]
  have hinc1_ent : entries inc1.log = entries inc.log ++ [.received x m] :=
    entries_extendLast_entry inc (.received x m)
  have hinc2_ent : entries inc2.log = entries inc.log ++ [.received x m, .report x.t .aborted] := by
    rw [entries_extendLast_entry, hinc1_ent, hxt]; simp
  have hinc1_proto : inc1.proto = inc.proto ++ [.received x] := by
    show proj (entries inc1.log) = _
    rw [hinc1_ent]; simp [proj, List.filterMap_append, Entry.event?]; rfl
  have hinc2_proto : inc2.proto = inc.proto ++ [.received x] := by
    show proj (entries inc2.log) = _
    rw [hinc2_ent]; simp [proj, List.filterMap_append, Entry.event?]; rfl
  have hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ x.t := fun e he ta hta =>
    by rw [hxt]; exact Nat.le_trans (hClk.host_time_le e he ta hta) hclk_le
  have htr_le : ∀ e ∈ entries inc.log, e.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_le hrmi.in_names inc hinc_mem
  have hm_loc : m.localAddress = net'.localAddress := by
    show toAddr dst = net'.localAddress
    rw [hloc_a]
    have hnp : network inc.pair = some net' := hnet_pair
    cases h1 : inc.pair.localSocket.address <;> cases h2 : inc.pair.remoteSocket.address <;>
      simp [network, h1, h2] at hnp
    · rw [← hnp]; rfl
    · rw [← hnp]; rfl
  have htw_proto : timeWait inc.agreed inc.proto = true := by
    have := (hrmi.state_sync h4t).1; rw [htw] at this; exact this
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    have := hrmi.phase_eq; unfold rowPhase at this; rw [htw] at this; exact this
  obtain ⟨hsnd_iss, hsnd_una, hsnd_nxt, -, -⟩ := hrmi.snd_sync h4t hiss_lt
  have huna_nxt_p : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt := by
    rw [hsnd_una, hsnd_nxt, huna_max]
  have hnp_rst : x.d.action ≠ .process := by rw [hact_rst]; decide
  have het1 := endpoint_snoc_tw_core (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened x m het_inc hrmi.no_pending_obl
    hports htr_le hrmi.not_ended hrmi.not_awaiting_rst hrmi.not_pending_abort htw_proto hph_sync
    (by show (sndState inc.agreed inc.proto).iss.isSome = true; rw [hsnd_iss]; rfl) huna_nxt_p htw_lt (Or.inr hnp_rst)
    (fun _ hc => by simp [tcpLocalConfigOf] at hc) hag_ok hrecv_ok hrmi.no_abort_call hm_loc (by rw [hxarr]; rfl) offer challenge
  obtain ⟨het2, hno2, howed2, hpab2, hend2, hret2, hact2⟩ := endpoint_snoc_tw_reset
    (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened x m het_inc hrmi.no_pending_obl
    hports htr_le hrmi.not_ended hrmi.not_awaiting_rst hrmi.not_pending_abort htw_proto hph_sync
    (by show (sndState inc.agreed inc.proto).iss.isSome = true; rw [hsnd_iss]; rfl) huna_nxt_p htw_lt hact_rst hag_ok hrecv_ok hrmi.no_abort_call hm_loc (by rw [hxarr]; rfl) offer challenge
  -- `HostReads` step 1 (`cs1`) and step 2 (`cs'`)
  have hok1 : inc1.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net', hnet_pair, ?_, by rw [hinc1_ent]; exact het1⟩
    intro ev hev; simp only [inc1, TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hev
    rcases hev with h0 | rfl; exact hev_inc ev h0; trivial
  have hok2 : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net', hnet_pair, ?_, by rw [hinc2_ent]; exact het2⟩
    intro ev hev; simp only [inc2, inc1, TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hev
    rcases hev with (h0 | rfl) | rfl; exact hev_inc ev h0; trivial; trivial
  have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
  have hrec_nm := hR.1 nmId hrmi.in_names
  have hlen_sub : (subLog nmId (toHostLog l)).length = TcpLayerTopRecoverable.total pre + inc.own.length := by
    have hflat := hrec_nm.2.2.2.2.2.1; rw [hcs_eq] at hflat
    have := congrArg List.length hflat; simp only [List.length_map] at this
    rw [this]; simp [TcpLayerTopRecoverable.total]
  have hcur_nm : current (pre ++ [inc]) (TcpLayerTopRecoverable.total pre + inc.own.length) = some (inc, inc.log) :=
    TcpLayerTopRecoverable.current_last inc pre
  have hph_ne_start : (phase inc.agreed inc.proto == .start) = false := by rw [hph_sync]; rfl
  have hrecAt_nm : recordAt cs (toHostLog l) nmId = ⟨[inc.pair], []⟩ := by
    unfold recordAt stateOf; rw [hcs_eq, hlen_sub, hcur_nm]; dsimp only
    rw [show proj (entries inc.log) = inc.proto from rfl, hrmi.not_ended, hph_ne_start]; rfl
  have hdisp : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨hnd, rfl, List.mem_flatMap.mpr ⟨nmId, hrmi.in_names, by rw [hrecAt_nm]; simp⟩⟩
  have hend2_p : ended inc2.proto = true := by rw [hinc2_proto]; exact ended_snoc_tw_reset hact_rst
  have hiss1 : (sndState inc.agreed inc1.proto).iss = (sndState inc.agreed inc.proto).iss := by
    rw [hinc1_proto]; exact (sndState_snoc_tw (by rw [hsnd_iss]; rfl) huna_nxt_p (Or.inr hnp_rst)).1
  have hre1 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc1]) :=
    incReopens_extendLast_nonToListen hR hrmi.in_names hcs_eq hhost_le rfl
      (fun r m0 he => by
        obtain ⟨rfl, rfl⟩ := Entry.received.inj (Ev.entry.inj he)
        rw [hact_rst]; decide) (fun _ h0 => by dsimp only [e1] at h0; cases h0) hiss1 hok1
  have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l ++ [HostEv.conn nmId x1]) cs1 :=
    TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received hR hrmi.in_names hcs_eq hrmi.not_ended
      (by rw [hph_sync]; decide) hhost_le hok1
      ⟨by rw [hxs]; exact hloc_port, by rw [hxs]; exact hrem_port, hloc_a⟩
      ⟨by rw [hact_rst]; decide, by rw [hact_rst]; decide⟩ hre1 hdisp
  have hhost_le1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nmId x1], ∀ ta, e.time = some ta → ta ≤ now1.val := by
    intro e he ta hta; rw [List.mem_append, List.mem_singleton] at he
    rcases he with h0 | rfl
    · exact Nat.le_trans (hClk.host_time_le e h0 ta hta) hclk_le
    · simp [x1, e1, HostEv.time, Ev.time, Entry.time, hxt] at hta; omega
  have hnm1 : nmId ∈ names (toHostLog l ++ [HostEv.conn nmId x1]) := by
    rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hrmi.in_names
  have hre2 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc2]) :=
    incReopens_extendLast_closeAbort hR1 hnm1 hcs1_nm hhost_le1 rfl
      (fun _ _ h0 => by dsimp only [e2] at h0; cases h0)
      (fun _ h0 => by dsimp only [e2] at h0; cases h0)
      (by rw [hinc2_proto, hinc1_proto]) hok2
  have hnext2 : ended inc2.toConn.proto = true → nextStart inc2.toConn = Start.fresh := fun _ => by
    have hl : inc2.toConn.proto.getLast? = some (.received x) := by
      show inc2.proto.getLast? = _; rw [hinc2_proto]; simp
    unfold nextStart; rw [hl]
    simp [hact_rst]
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' := by
    rw [hhost_eq]
    exact TcpLayerTopRecoverable.hostReads_snoc hR1 hnm1 hcs1_nm x2 hhost_le1 rfl
      (tagOk_none inc1.pair (.report now1.val .aborted) rfl rfl rfl) rfl rfl (fun _ _ => trivial)
      hnext2 (fun p hp => by rw [stateOf_end_tcbs_empty pre inc1 e2 _ hend2_p] at hp; cases hp) hok2 hre2
  -- Slot / record helpers
  have hnames' : names (toHostLog l') = names (toHostLog l) ++ [nmId, nmId] := by
    rw [hhost_eq, TcpLayerTopRecoverable.names_append, TcpLayerTopRecoverable.names_append]; simp [names]
  have hnames_sub : ∀ n, n ∈ names (toHostLog l') → n ∈ names (toHostLog l) := by
    intro n hn; rw [hnames', List.mem_append] at hn
    rcases hn with h0 | h0; exact h0
    simp at h0; subst h0; exact hrmi.in_names
  have hslot_back : ∀ j r', SlotSome mem s' j r' → (j = i ∧ r' = c') ∨ (j ≠ i ∧ SlotSome mem s j r') := by
    intro j r' ⟨n, hn, hjlt, hrj⟩
    rw [hcnt_f] at hn
    by_cases hji : j = i
    · subst hji; rw [hget_fi] at hrj; exact Or.inl ⟨rfl, (Option.some.inj (Result.ok_injective hrj)).symm⟩
    · rw [hget_fne j hji] at hrj; exact Or.inr ⟨hji, n, hn, hjlt, hrj⟩
  have hslot_i' : SlotSome mem s' i c' := by
    obtain ⟨n, hn, hilt, -⟩ := hslot; exact ⟨n, by rw [hcnt_f]; exact hn, hilt, hget_fi⟩
  have hslot_other_fwd : ∀ j r, j ≠ i → SlotSome mem s j r → SlotSome mem s' j r := by
    intro j r hji ⟨n, hn, hjlt, hrj⟩
    exact ⟨n, by rw [hcnt_f]; exact hn, hjlt, by rw [hget_fne j hji]; exact hrj⟩
  have hid_c' : slotRecordId i c' = nmId := by
    dsimp only [nmId]; unfold slotRecordId; rw [hrst.generation]
  have hne_nm_other : ∀ j (r : conn.Conn Bf Rn), j ≠ i → slotRecordId j r ≠ nmId := by
    intro j r hji heq; unfold slotRecordId nmId at heq
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hact_back : ∀ j r' c0, ActiveRowInc mem laws s' cs' l' j r' c0 →
      j ≠ i ∧ slotRecordId j r' ≠ nmId ∧ ActiveRowInc mem laws s cs l j r' c0 := by
    intro j r' c0 ⟨hsl', hne_cl', hlast', _⟩
    rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · exact absurd hrst.state hne_cl'
    · have hne_n := hne_nm_other j r' hji
      rw [hcs'_ne _ hne_n] at hlast'
      have hwfj := hRows.slot_wf j r' hsl0
      by_cases hlis : r'.state = .Listen
      · obtain ⟨-, c1, hlast1, hrmi1, -⟩ := hwfj.listener hlis
        rw [hlast'] at hlast1; obtain rfl := Option.some.inj hlast1
        exact ⟨hji, hne_n, hsl0, hne_cl', hlast', hrmi1⟩
      · have hftj : HasFourTuple r'.state := by
          cases h0 : r'.state <;> first | exact absurd h0 hne_cl' | exact absurd h0 hlis | trivial
        obtain ⟨_, hlast1, hrmi1, -⟩ := (hwfj.connected hftj).matched
        rw [hlast'] at hlast1; obtain rfl := Option.some.inj hlast1
        exact ⟨hji, hne_n, hsl0, hne_cl', hlast', hrmi1⟩
  -- `ClockInv`
  have hlat_l' : (tcpHostForm config.receive_bytes key).latest l' = now1.val := by
    rw [TcpLayerTopCloseLog.latest_append]
    have hlat_es : (tcpHostForm config.receive_bytes key).latest es = now1.val := by
      simp [es, Machines.Rfc.latest, tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time,
        x1, e1, Ev.time, Entry.time, hxt]
    rw [hlat_es, ← hClk.clock_eq]; omega
  have hnd1 : NonDecreasing (l ++ [.host (.conn nmId x1)]) := by
    simpa using nonDecreasing_insert (l := l) (m := []) (e := .host (.conn nmId x1)) (t := now1.val)
      (by simpa using hClk.non_decreasing) (by simp [CallsEv.time, HostEv.time, x1, e1, Ev.time, Entry.time, hxt])
      (fun a ha ta hta => Nat.le_trans (time_le_latest config.receive_bytes key l a ha ta hta)
        (by rw [← hClk.clock_eq]; exact hclk_le))
      (fun _ hb => by cases hb)
  have hnd2 : NonDecreasing l' := by
    have h2 : NonDecreasing ((l ++ [.host (.conn nmId x1)]) ++ [.queueReport nmId now1.val .aborted]) := by
      have h := nonDecreasing_insert (l := l ++ [.host (.conn nmId x1)]) (m := [])
        (e := .queueReport nmId now1.val .aborted) (t := now1.val)
        (by simpa using hnd1) rfl
        (fun a ha ta hta => by
          rw [List.mem_append, List.mem_singleton] at ha
          rcases ha with h0 | rfl
          · exact Nat.le_trans (time_le_latest config.receive_bytes key l a h0 ta hta)
              (by rw [← hClk.clock_eq]; exact hclk_le)
          · simp [CallsEv.time, HostEv.time, x1, e1, Ev.time, Entry.time, hxt] at hta; omega)
        (fun _ hb => by cases hb)
      simpa only [List.append_nil] using h
    simpa [l', es, List.append_assoc] using h2
  have hClk' : ClockInv mem laws config.receive_bytes key s' l' := by
    refine hClk.frame [.log, .clock, .rows] ?_ ?_
    · clock_same
    · clock_rest
      case clock_lt_far => show now1.val < seq.FAR.val; rw [hnow1_clk]; exact hClk.call_lt_far now
      case non_decreasing => exact hnd2
      case clock_eq => exact hlat_l'.symm
      case host_time_le =>
        intro e he ta hta
        rw [hhost_eq, List.mem_append, List.mem_singleton] at he
        rcases he with h0 | rfl
        · exact hhost_le1 e h0 ta hta
        · simp [HostEv.time, x2, e2, Ev.time, Entry.time] at hta; show ta ≤ now1.val; omega
      case row_now_le =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrst.now]
        · exact Nat.le_trans (hClk.row_now_le j r' hsl0) hclk_le
      case row_ecn_hold_clock =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact EcnHoldClock.of_closed hrst.state
        · exact (hClk.row_ecn_hold_clock j r' previous).clock_mono hclk_le
      case row_fresh_isn =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact FreshIsnClock.of_closed hrst.state
        · exact (hClk.row_fresh_isn j r' previous).clock_mono hclk_le
  -- `HostQueueInv`
  have hrow_get : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hQ' : HostQueueInv mem laws s' l' := by
    obtain ⟨ost, host, hlen, hk1, hnd, hab1, hab2⟩ := hQ.owed_match
    obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hQ.pending_reports_match
    have howed_l' : owedState l' = some ost := by
      unfold owedState at host ⊢; rw [show l' = l ++ es from rfl, owedFrom_append, host]
      simp [es, owedFrom, HostCalls.owedStep, noDeferredReply, x1]
    have hprs' : pendingReports l' = some (prs ++ [(nmId, .aborted)]) := by
      unfold pendingReports at hprs ⊢; rw [show l' = l ++ es from rfl, pendingReportsFrom_append, hprs]
      simp [es, pendingReportsFrom, reportsStep, upsertReport_aborted]
    have hcl_none : row.reports.close = conn.CloseReport.None :=
      hRows.live_no_close_report i row hslot (by rw [htw]; intro h0; cases h0)
    have hrpr_c' (r : Report) :
        r ∈ rowPendingReports c' ↔ r = .aborted ∨ r ∈ rowPendingReports row := by
      unfold rowPendingReports
      rw [hrst.reports]
      simp [hcl_none, or_assoc, or_left_comm, or_comm]
    have hnot_mem_prs : (nmId, Report.aborted) ∉ prs := by
      intro hmem
      obtain ⟨j, rj, hslj, hidj, hrj⟩ := (hp2 nmId .aborted).mp hmem
      by_cases hji : j = i
      · subst hji; obtain ⟨_, _, _, hr0⟩ := hslj
        rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
        unfold rowPendingReports at hrj; simp [hcl_none] at hrj
      · exact hne_nm_other j rj hji hidj
    refine
      { owed_match := ⟨ost, howed_l', hlen, hk1, hnd, ?_, ?_⟩
        deferred_rows_sync := ?_, deferred_row_logged := ?_, deferred_tw_live := ?_,
        deferred_owed_imp := hQ.deferred_owed_imp, deferred_mask_bits := hQ.deferred_mask_bits,
        deferred_at_far := hQ.deferred_at_far,
        reports_owed_sound := (fun h0 => by cases h0),
        advice_owed_sound := fun hao j r' hsl' => by
          rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
          · rw [hrst.retrans]; exact hQ.advice_owed_sound hao j row hslot
          · exact hQ.advice_owed_sound hao j r' hsl0,
        pending_reports_match := ⟨prs ++ [(nmId, .aborted)], hprs',
          List.nodup_append.mpr ⟨hpnd, List.nodup_singleton _, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; intro heq; subst heq; exact hnot_mem_prs ha⟩,
          ?_, ?_⟩ }
    · intro nm entry hmem
      obtain ⟨j, r, ends0, seqNo, tos, hop, tp, tv, te, hsl0, hid0, hre0, hm0⟩ := hab1 nm entry hmem
      by_cases hji : j = i
      · subst hji; obtain ⟨_, _, _, hr0⟩ := hsl0
        rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
        have hnr := hRows.live_no_reset j row hslot (by rw [htw]; intro h0; cases h0)
        rw [hnr] at hre0; cases hre0
      · exact ⟨j, r, ends0, seqNo, tos, hop, tp, tv, te, hslot_other_fwd j r hji hsl0, hid0, hre0, hm0⟩
    · intro j r' ends0 seqNo tos hop tp tv te hsl' hre'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hrst.reset] at hre'; cases hre'
      · exact hab2 j r' ends0 seqNo tos hop tp tv te hsl0 hre'
    · rintro ⟨j, r', hsl', hst', hdef'⟩
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact absurd hrst.state hst'
      · exact hQ.deferred_rows_sync ⟨j, r', hsl0, hst', hdef'⟩
    · intro j r' hsl' hst' hdef'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact absurd hrst.state hst'
      · exact List.mem_append_left _ (hQ.deferred_row_logged j r' hsl0 hst' hdef')
    · intro j r' hsl' hst' hdef'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact absurd hrst.state hst'
      · deferred_tw (hQ.deferred_tw_live j r' hsl0 hst' hdef')
    · intro j r' hsl'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hrst.reports]
        constructor
        · intro _ empty
          have report := (hrpr_c' .aborted).mpr (.inl rfl)
          rw [empty] at report
          cases report
        · intro _
          rfl
      · exact hp1 j r' hsl0
    · intro nm rr; rw [List.mem_append, List.mem_singleton, hp2]; constructor
      · rintro (⟨j, r, hsl0, hid0, hin⟩ | heq)
        · by_cases hji : j = i
          · subst hji; obtain ⟨_, _, _, hr0⟩ := hsl0
            rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
            exact ⟨j, c', hslot_i', hid_c'.trans hid0, (hrpr_c' _).mpr (.inr hin)⟩
          · exact ⟨j, r, hslot_other_fwd j r hji hsl0, hid0, hin⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨i, c', hslot_i', hid_c', (hrpr_c' _).mpr (.inl rfl)⟩
      · rintro ⟨j, r', hsl', hid', hin⟩
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrpr_c'] at hin
          rcases hin with rfl | hin0
          · exact Or.inr (Prod.ext (hid'.symm.trans hid_c') rfl)
          · exact Or.inl ⟨j, row, hslot, hid_c'.symm.trans hid', hin0⟩
        · exact Or.inl ⟨j, r', hsl0, hid', hin⟩
  -- `SlotWf` for closed `c'`
  have hwf0 := hRows.slot_wf i row hslot
  have hslotWf_cl : SlotWf laws config cs' l' i c' := by
    have h1 := hwf0.recv_ring
    have h2 := hwf0.send_ring
    have h3 := hwf0.recv_storage
    have h4 := hwf0.send_storage
    have h5 := hwf0.early_rows
    have h6 := hwf0.sacked_rows
    have h9 := hwf0.ack_delay_le
    have h10 := hwf0.challenge_le
    have h11 := hwf0.keep_alive_ms_ok
    have h12 := hwf0.user_timeout_ms_ok
    have h13 := hwf0.idle_off_iff
    refine ⟨by rw [hrst.recv_buf]; exact ringWf_clear h1,
      by rw [hrst.send_buf]; exact ringWf_clear h2,
      by rw [hrst.recv_buf]; exact h3, by rw [hrst.send_buf]; exact h4,
      by rw [hrst.recv_early]; exact h5, by rw [hrst.sacked]; exact h6,
      by
        unfold TcpLayerSackInv.SackBoardInv
        rw [hrst.sacked]
        exact TcpLayerSackInv.runs_clear_inv (runsLaw laws) row.sacked _ _ _ rfl,
      by
        rw [hrst.recv_early]
        exact TcpLayerSackInv.runs_clear_inv (runsLaw laws) row.early _ _ _ rfl,
      by rw [hrst.ack_delay_ms]; exact h9, by rw [hrst.challenge, hrst.settings]; exact h10,
      by rw [hrst.keep_alive_ms]; exact h11, by rw [hrst.user_timeout_ms]; exact h12,
      by rw [hrst.idle, hrst.keep_alive_ms, hrst.user_timeout_ms]; exact h13,
      fun _ => ⟨by rw [hrst.owes, hrst.reset], by rw [hrst.timers]; unfold conn.Timers.NONE; rfl, hrst.cold_def0⟩,
      (fun h0 => by rw [hrst.state] at h0; cases h0),
      (fun h0 => by rw [hrst.state] at h0; cases h0)⟩
  -- `RowsInv`
  have hreop_no_data' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      ∀ y0 m0, (inc0.start = .reopened ∧
        inc0.carried.getLast? = some (.entry (.received y0 m0))) → y0.d.queued = [] ∧ y0.seg.header.flags.fin = false := by
    intro nm hnm inc0 hinc0 y0 m0 hcar
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.reopen_no_syn_data nmId hrmi.in_names inc0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre) y0 m0 hcar
      · exact hRows.reopen_no_syn_data nmId hrmi.in_names inc hinc_mem y0 m0 hcar
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.reopen_no_syn_data nm (hnames_sub nm hnm) inc0 hinc0 y0 m0 hcar
  have hall_ws' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      crossingSyns inc0.proto = false →
      (∀ s1 ∈ ourSyns inc0.proto, ∀ s2 ∈ ourSyns inc0.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc0.proto, ∀ s2 ∈ peerSyns inc0.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    intro nm hnm inc0 hinc0 hnc
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.all_syns_ws nmId hrmi.in_names inc0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnc
      · rw [hinc2_proto, ourSyns_snoc_received_tw, (peerSyns_snoc_tw_settled (Or.inr hnp_rst) hsettled).1]
        rw [hinc2_proto, crossingSyns_snoc_tw (Or.inr hnp_rst)] at hnc
        exact hRows.all_syns_ws nmId hrmi.in_names inc hinc_mem hnc
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.all_syns_ws nm (hnames_sub nm hnm) inc0 hinc0 hnc
  have hhost_eq_list : toHostLog l' = toHostLog l ++ [x1, x2].map (HostEv.conn nmId) := by
    rw [hhost_eq]; simp
  have hlisten' : ∀ nm ∈ names (toHostLog l'), Uniq.AllListenStartClean (cs' nm) := by
    intro nm hnm inc0 hinc0 hnext
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.listen_start_clean nmId hrmi.in_names inc0
          (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnext
      · rw [hnext2 hend2_p] at hnext; cases hnext
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.listen_start_clean nm (hnames_sub nm hnm) inc0 hinc0 hnext
  have hRows' : RowsInv mem laws config key s' cs' l' :=
    { count_ok := by obtain ⟨n, hn, hle⟩ := hRows.count_ok; exact ⟨n, by rw [hcnt_f]; exact hn, hle⟩
      gen_mono := fun j r' g hsl' hg => by
        have hg0 := hnames_sub _ hg
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrst.generation]; exact hRows.gen_mono j row g hslot hg0
        · exact hRows.gen_mono j r' g hsl0 hg0
      cold_mask_sound := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · exact hrst.cold_sound
        · exact hRows.cold_mask_sound j r' hsl0
      live_no_reset := fun j r' hsl' hst => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · exact absurd hrst.state hst
        · exact hRows.live_no_reset j r' hsl0 hst
      live_no_close_report := fun j r' hsl' hst => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · exact absurd hrst.state hst
        · exact hRows.live_no_close_report j r' hsl0 hst
      est_fin_none := fun j r' hsl' established => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrst.state] at established; cases established
        · exact hRows.est_fin_none j r' hsl0 established
      est_recv_fin := fun j r' hsl' established => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrst.state] at established; cases established
        · exact hRows.est_recv_fin j r' hsl0 established
      rx_shift_eq := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrst.recv_buf]; exact hRows.rx_shift_eq j row hslot
        · exact hRows.rx_shift_eq j r' hsl0
      pre_sync_clean := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · refine ⟨fun _ => ?_, (fun h0 => by rw [hrst.state] at h0; cases h0), (fun h0 => by rw [hrst.state] at h0; cases h0)⟩
          rw [hrst.recv_edge, hrst.recv_next]
          exact (hwf0.connected h4t).window_limit
        · exact hRows.pre_sync_clean j r' hsl0
      send_max_le_buf := fun j r' hsl' hft => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrst.state] at hft; cases hft
        · exact hRows.send_max_le_buf j r' hsl0 hft
      retrans_limits_wf := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrst.retrans]; exact hRows.retrans_limits_wf j row hslot
        · exact hRows.retrans_limits_wf j r' hsl0
      syn_una_iss_sync := fun j r' hsl' hft => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrst.state] at hft; cases hft
        · exact hRows.syn_una_iss_sync j r' hsl0 hft
      ts_offset_sync := fun j r' hsl' hft => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrst.state] at hft; cases hft
        · exact hRows.ts_offset_sync j r' hsl0 hft
      receive_shift_sync := fun j r' hsl' hft => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrst.state] at hft; cases hft
        · exact hRows.receive_shift_sync j r' hsl0 hft
      listen_start_clean := hlisten'
      reopen_no_syn_data := hreop_no_data'
      all_syns_ws := hall_ws'
      slot_wf := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
        · exact hslotWf_cl
        · exact slotWf_other_slot (xs := [x1, x2]) hji (fun _ _ => hne_nm_other j r' hji)
            hcs'_ne hhost_eq_list (hne_nm_other j r' hji) (hRows.slot_wf j r' hsl0)
      closed_inc_ended := fun nm hnm c0 hc0 hna' => by
        have hack_of_end : ended c0.proto = true →
            (tcpHostForm config.receive_bytes key).Recoverable l'
                ((tcpHostForm config.receive_bytes key).latest l') →
              AckDeadlinesOkCalls l' nm c0.agreed c0.proto ∧
              FinishedAckOkCalls l' nm c0.agreed c0.proto := fun hend hrec' =>
          closed_inc_ack_of_recoverable hR' (hreop_no_data' nm hnm)
            (hlisten' nm hnm) (hall_ws' nm hnm c0 hc0)
            (fun e he ta hta => by rw [hlat_l']; exact hClk'.host_time_le e he ta hta)
            hrec' hnm hc0 hend
        by_cases hnn : nm = nmId
        · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hpre | rfl
          · have hc0_old : c0 ∈ cs nmId := by rw [hcs_eq]; exact List.mem_append_left _ hpre
            have hna0 : ¬ ActiveRowOwns mem laws s l nmId c0 := by
              rintro ⟨_, _, _, _, _, hrmi0⟩
              have hlink := (hR.1 nmId hrmi.in_names).2.1; rw [hcs_eq] at hlink
              have hend0 := ended_pre_of_linked none pre inc hlink c0 hpre
              rw [hrmi0.not_ended] at hend0; cases hend0
            have hold := hRows.closed_inc_ended nmId hrmi.in_names c0 hc0_old hna0
            exact ⟨hold.1, hold.2.1, hack_of_end hold.1⟩
          · have hinc2_proj : proj (entries inc.log ++ [.received x m, .report x.t .aborted]) = inc2.proto := by
              rw [← hinc2_ent]; rfl
            refine ⟨hend2_p, ⟨net', hnet_pair, ?_, ?_, ?_, fun _ => hend2_p, ?_, fun _ => Or.inr hend2_p,
              fun _ => hend2_p, ?_, ?_⟩, hack_of_end hend2_p⟩
            · rw [hinc2_ent]; exact het2
            · rw [← hinc2_proj]; exact howed2
            · rw [← hinc2_proj]; exact hpab2
            · rw [hinc2_ent]; exact hno2
            · rw [hinc2_ent]; exact hret2
            · rw [hinc2_ent]; exact hact2
        · have hc0_old : c0 ∈ cs nm := by rw [hcs'_ne nm hnn] at hc0; exact hc0
          have hna0 : ¬ ActiveRowOwns mem laws s l nm c0 := by
            rintro ⟨j, r, hsl0, hst0, hid0, hrmi0⟩
            have hji : j ≠ i := by
              intro heq; subst heq; obtain ⟨_, _, _, hr0⟩ := hsl0
              rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
              exact hnn hid0.symm
            exact hna' ⟨j, r, hslot_other_fwd j r hji hsl0, hst0, hid0,
              rmi_other_slot (xs := [x1, x2]) hnn hhost_eq_list hrmi0⟩
          have hold := hRows.closed_inc_ended nm (hnames_sub nm hnm) c0 hc0_old hna0
          exact ⟨hold.1, hold.2.1, hack_of_end hold.1⟩
      unique_tcb := fun j1 j2 r1 r2 hne hsl1 hsl2 hft1 hft2 => by
        rcases hslot_back j1 r1 hsl1 with ⟨rfl, rfl⟩ | ⟨_, hsl10⟩ <;>
          rcases hslot_back j2 r2 hsl2 with ⟨rfl, rfl⟩ | ⟨_, hsl20⟩
        · exact absurd rfl hne
        · rw [hrst.state] at hft1; cases hft1
        · rw [hrst.state] at hft2; cases hft2
        · exact hRows.unique_tcb j1 j2 r1 r2 hne hsl10 hsl20 hft1 hft2
      unique_listen := fun j1 j2 r1 r2 hne hsl1 hsl2 hl1 hl2 => by
        rcases hslot_back j1 r1 hsl1 with ⟨rfl, rfl⟩ | ⟨_, hsl10⟩ <;>
          rcases hslot_back j2 r2 hsl2 with ⟨rfl, rfl⟩ | ⟨_, hsl20⟩
        · exact absurd rfl hne
        · rw [hrst.state] at hl1; cases hl1
        · rw [hrst.state] at hl2; cases hl2
        · exact hRows.unique_listen j1 j2 r1 r2 hne hsl10 hsl20 hl1 hl2
      reopen_saved_sync := fun j r' c0 hact' hftw' => by
        obtain ⟨_, hne_n, hact0⟩ := hact_back j r' c0 hact'
        rw [hcs'_ne _ hne_n]; exact hRows.reopen_saved_sync j r' c0 hact0 hftw' }
  -- `NotBeforeInv`
  have hNb' : NotBeforeInv mem laws s' cs' l' :=
    { rto_floor := fun j r' c0 hact' hne => hNb.rto_floor j r' c0 (hact_back j r' c0 hact').2.2 hne
      persist_floor := fun j r' c0 hact' hne => hNb.persist_floor j r' c0 (hact_back j r' c0 hact').2.2 hne
      persist_at_una := fun j r' c0 hact' =>
        (hNb.persist_at_una j r' c0 (hact_back j r' c0 hact').2.2).clock_mono hclk_le
      time_wait_exact := fun j r' c0 hact' htw' => hNb.time_wait_exact j r' c0 (hact_back j r' c0 hact').2.2 htw'
      time_wait_only := fun j r' hsl' hne_tw => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact ⟨by rw [hrst.timers]; unfold conn.Timers.NONE; rfl, hrst.reopen_tw_far⟩
        · exact hNb.time_wait_only j r' hsl0 hne_tw
      user_timeout_valid := fun j r' hsl' hne_ut => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd hrst.user_timeout_at hne_ut
        · exact hNb.user_timeout_valid j r' hsl0 hne_ut
      idle_positive_and_eligible := fun j r' hsl' hne_id => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hrst.timers] at hne_id; simp [conn.Timers.NONE] at hne_id
        · exact hNb.idle_positive_and_eligible j r' hsl0 hne_id
      idle_deadlines_exact := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact closed_idle_deadlines_exact hrst.state hrst.timers
            hrst.keep_alive_at hrst.user_timeout_at hrst.keep_alive_owed
        · exact hNb.idle_deadlines_exact j r' hsl0
      rtt_min_floor := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hrst.rtt_config]; exact hNb.rtt_min_floor j row hslot
        · exact hNb.rtt_min_floor j r' hsl0
      timers_wake_eq := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hrst.timers]; simp [conn.Timers.NONE]
        · exact hNb.timers_wake_eq j r' hsl0 }
  -- `DueInv`
  have hDue' : DueInv mem laws s' cs' l' :=
    { owed_conn_replies := fun j r' c0 hact' hne => hDue.owed_conn_replies j r' c0 (hact_back j r' c0 hact').2.2 hne
      active_open_syn_due := fun j r' c0 hact' hss hnxt =>
        (hDue.active_open_syn_due j r' c0 (hact_back j r' c0 hact').2.2 hss hnxt).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by show seq.FAR.val ≤ now1.val + _; omega)⟩)
      ack_deadline_armed := fun j r' c0 idx rx hact' hidx hna hnoack => by
        obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed j r' c0 idx rx (hact_back j r' c0 hact').2.2 hidx hna hnoack
        refine ⟨h1, h2, h3, ?_⟩
        rcases hdisj with ha | ⟨ha, hb, hd⟩ | hc
        · exact Or.inl ha
        · exact Or.inr (Or.inl ⟨ha, hb, hd.imp TcpLayerTopRecoverable.ackDeferredBelow_append_right
            (fun h0 => by show rx.t + ackDelayMs ≤ now1.val; omega)⟩)
        · exact Or.inr (Or.inr hc)
      unacked_rto_armed := fun j r' c0 t0 hact' heo => by
        obtain ⟨h1, hdisj⟩ := hDue.unacked_rto_armed j r' c0 t0 (hact_back j r' c0 hact').2.2 heo
        exact ⟨h1, hdisj.imp id (fun h2 => h2.imp id (fun h3 => h3.clock_mono (by change _ ≤ now1.val; omega)))⟩
      unacked_retransmit_armed := fun j r' c0 hact' hlt =>
        (hDue.unacked_retransmit_armed j r' c0 (hact_back j r' c0 hact').2.2 hlt).imp id
          (fun h2 => h2.imp (fun h3 => h3.clock_mono (by change _ ≤ now1.val; omega)) id)
      zwp_armed := fun j r' c0 b0 hact' hpw hbuf => by
        obtain ⟨h1, h2⟩ := hDue.zwp_armed j r' c0 b0 (hact_back j r' c0 hact').2.2 hpw hbuf
        exact ⟨fun h0 => (h1 h0).imp id (fun h' => h'.imp id (fun hz3 => hz3.imp id (fun h'' => h''.clock_mono (by change _ ≤ now1.val; omega)))),
          fun h0 => (h2 h0).imp id (fun h' => h'.imp id (fun h'' => h''.clock_mono (by change _ ≤ now1.val; omega)))⟩
      fin_queued_progress := fun j r' c0 hact' hfq => by
        rcases hDue.fin_queued_progress j r' c0 (hact_back j r' c0 hact').2.2 hfq with hrd | hlt | hp | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (Or.inl hp))
        · exact Or.inr (Or.inr (Or.inr (by show seq.FAR.val ≤ now1.val + _; omega)))
      fin_queued_ready := fun j r' c0 hact' hfq =>
        hDue.fin_queued_ready j r' c0 (hact_back j r' c0 hact').2.2 hfq
      unsent_progress := fun j r' c0 hact' hft hnss hbuf heq => by
        rcases hDue.unsent_progress j r' c0 (hact_back j r' c0 hact').2.2 hft hnss hbuf heq with hrd | hp | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hp)
        · exact Or.inr (Or.inr (by show seq.FAR.val ≤ now1.val + _; omega))
      pending_reset_tracked := fun j r' hsl' hne => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd hrst.reset hne
        · exact hDue.pending_reset_tracked j r' hsl0 hne
      pending_report_pullable := fun j r' c0 hact' hnot =>
        ⟨(hDue.pending_report_pullable j r' c0 (hact_back j r' c0 hact').2.2 hnot).1, rfl⟩ }
  have hIcmp' : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig l' := by
    apply unmatchedIcmpOk_append hrel.kept.allowed.2.2.2.2.1
    intro ev member time err
    simp only [es, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl <;> intro impossible <;> cases impossible
  have hThrottle' : HostChallengeThrottleOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig l' :=
    TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl
  -- `Kept`
  have hkept' : Kept (tcpHostForm config.receive_bytes key) tcpReading l' (h ++ [.below b]) := by
    obtain ⟨hal, hbe, hab, hu, hd⟩ := hrel.kept
    refine ⟨⟨⟨cs', hR'⟩, ⟨_, hQ'.owed_match.choose_spec.1⟩,
        ⟨_, hQ'.pending_reports_match.choose_spec.1⟩, hClk'.non_decreasing, hIcmp', hThrottle'⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append]; congr 1
      rw [hb_eq]
      have hbl := below_transport_exact h proto dg haddr hnet hbytes
      simp only [tookBelow, List.filterMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nil_append, List.map_cons, List.map_nil, hbl]
      simp only [es, tcpHostForm, HostCalls.form, CallsEv.below, hostBelowToCalls,
        HostEv.below, Tagged.below, x1, e1, TcpProtoSpec.Ev.below, Rx.input, hxb, hxarr, dgArrival, m,
        hrem_a, hloc_a, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
      have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src := by
        obtain ⟨_, _, _, readAddrs, readNet, _, _, family⟩ := dg_addresses_ok dg
        rw [haddr] at readAddrs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective readAddrs)
        rw [hnet] at readNet
        obtain rfl := Option.some.inj (Result.ok_injective readNet)
        rcases family with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
      rw [source, hrem_a]
    · rw [List.flatMap_append, hab, tookAbove_append]
      simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, x1, e1,
        TcpProtoSpec.Ev.above]
    · have hups : ups (h ++ [.below b]) = ups h := by simp [ups, Calls.Ev.asUp]
      have hmade : (tcpHostForm config.receive_bytes key).madeUp l' =
          (tcpHostForm config.receive_bytes key).madeUp l := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, x1, e1,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen]
      rw [hups, hmade]; exact hu
    · have hdowns : downs (h ++ [.below b]) = downs h := by simp [downs, Calls.Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes key).madeDown l' =
          (tcpHostForm config.receive_bytes key).madeDown l := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, x1, e1,
          TcpProtoSpec.Ev.down]
      rw [hdowns, hmade]; exact hd
  have hrel' : TcpTopRel mem laws config key s' l' (h ++ [.below b]) :=
    { kept := hkept'
      clock_inv := hClk'
      host_queue := hQ'
      witness := ⟨cs', hR', hRows', hNb', hDue'⟩
      no_wire_close := by
        rw [hhost_eq]
        exact (hrel.no_wire_close.append (NoWireClose.conn (by intro _ equal; cases equal))).append
          (NoWireClose.conn (by intro _ equal; cases equal))
      no_rtt_cleared := by
        rw [hhost_eq]
        exact (hrel.no_rtt_cleared.append (NoRttClearLog.conn (by intro _ equal; cases equal))).append
          (NoRttClearLog.conn (by intro _ equal; cases equal))
      open_first := by
        rw [hhost_eq]
        exact (hrel.open_first.append (NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal))).append
          (NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal)) }
  -- `OnTime`
  have honTime : OnTime (tcpHostForm config.receive_bytes key) l es
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← hnow1_clk]
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable hClk hR hRows hclk_le hrec
    have haf_inc2 := ack_and_fin_snoc_tw_reset (es := es)
      (hack_l nmId hrmi.in_names inc hinc_mem) (hlive_l i row inc hact) hrs hdone hxt
      (ended_snoc_tw_reset hact_rst)
    refine TcpLayerTopRecoverable.recoverable_of_rel_at hClk' hQ' hR' hRows' (le_refl _) ?_ ?_ ?_ hIcmp'
    · intro n hn c0 hc0
      by_cases hnn : n = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl
        · exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right
            (hack_l nmId hrmi.in_names c0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre))
        · rw [hinc2_proto]; exact haf_inc2.1
      · rw [hcs'_ne n hnn] at hc0
        exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right (hack_l n (hnames_sub n hn) c0 hc0)
    · intro n hn c0 hc0 hna'
      by_cases hnn : n = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl
        · have hc0_old : c0 ∈ cs nmId := by rw [hcs_eq]; exact List.mem_append_left _ hpre
          have hend0 : ended c0.proto = true :=
            (hRows'.closed_inc_ended nmId hn c0 (by rw [hcs'_nm]; exact List.mem_append_left _ hpre) hna').1
          have hna0 : ¬ ActiveRowOwns mem laws s l nmId c0 := by
            rintro ⟨_, _, _, _, _, hr0⟩; rw [hr0.not_ended] at hend0; cases hend0
          exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_l nmId hrmi.in_names c0 hc0_old hna0)
        · rw [hinc2_proto]; exact haf_inc2.2
      · have hc0_old : c0 ∈ cs n := by rw [hcs'_ne n hnn] at hc0; exact hc0
        have hend0 : ended c0.proto = true := (hRows'.closed_inc_ended n hn c0 hc0 hna').1
        have hna0 : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨_, _, _, _, _, hr0⟩; rw [hr0.not_ended] at hend0; cases hend0
        exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_l n (hnames_sub n hn) c0 hc0_old hna0)
    · intro j r' c0 hact' idx rx hri hna
      rcases hlive_l j r' c0 (hact_back j r' c0 hact').2.2 idx rx hri hna with
        ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
      · exact Or.inl ⟨k, tx, hik, hk, htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
      · exact Or.inr (Or.inl hlt_t)
      · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef))
  refine ⟨s', es, harr, hrel', ⟨cs', hR', hRows', hNb', hDue', fun hold =>
    TcpLayerTopRowsInvPlusClose.recordsInv_tw_reset hold hcnt_f hget_fne hslot hget_fi hrst hcs'_ne⟩,
    ?_, honTime⟩
  intro y hy t' ht'
  simp only [es, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · simp only [tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time, x1, e1,
      TcpProtoSpec.Ev.time, Entry.time, hxt, Option.some.injEq] at ht'
    show t' = (tcpHostForm config.receive_bytes key).clock l now
    rw [← hnow1_clk]; exact ht'.symm
  · simp only [tcpHostForm, HostCalls.form, CallsEv.time, Option.some.injEq] at ht'
    show t' = (tcpHostForm config.receive_bytes key).clock l now
    rw [← hnow1_clk]; exact ht'.symm

/-- The segment `decode_received` accepts: what `Tcp.take_general` decodes, read as the RFC
segment the octets are received as (`decode_received_rfc_with_options`), with the fields
`arrive.seg_of` copies. -/
private theorem decode_received_seg_facts {net : fictionet_proto_tcp.segment.Network}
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
theorem timeWait_controlOnly {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {pre : List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {segment : TcpProtoSpec.Segment}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (active : ActiveRowInc mem laws s cs l i row inc)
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
    (tcpHostForm config.receive_bytes key).controlOnly l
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

/-- A full reset queue leaves the segment offered. The observed TIME-WAIT
tick can promote a delayed acknowledgment while keeping the endpoint history. -/
theorem finish_timeWait_full_reset_queue {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row ticked : conn.Conn Bf Rn} {rows : Rw}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key s l h)
    (selected : SlotSome mem s i row) (state : row.state = .TimeWait)
    (same : SameRows mem rows s.rows)
    (mutate : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut rows i = ok (some row, back))
    (notDue : isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = false)
    (notIdle : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val))
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (tick : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) ticked)
    (keeps : TwPreserved row ticked (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock))
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (control : (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record b)))
    (arrive : (tcpTakes mem).arrive s now b =
      ok (.Done, { s with clock := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock, rows := back (some ticked) }))
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l) (hDue : DueInv mem laws s cs l)
    (unaMax : row.send.una = row.send.max) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now b := by
  let eff := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
  let started : Tcp M Bf Rn Rw Ow := { s with clock := eff, rows := rows }
  let event : CallsEv Msg := .clockTick ((tcpHostForm config.receive_bytes key).clock l now)
  have effVal : eff.val = max s.clock.val (callTime now) :=
    (TcpLayerStepClock.effNow_val s now).trans (Nat.max_comm _ _)
  obtain ⟨clockRel, atTime, onTime, reads1, rows1, nb1, due1⟩ :=
    TcpLayerTopHandshakeSpecs.step_noop_event_with
    (xs := [.offered b]) now eff event rel effVal rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ impossible => by simp [event] at impossible)
    (unmatchedIcmpOk_append rel.kept.allowed.2.2.2.2.1 (by simp [event]))
    (by simp [event, CallsEv.below, tookBelow]) (by simp [event, CallsEv.above, tookAbove])
    (by simp [event, CallsEv.up, ups]) (by simp [event, CallsEv.down, downs]) hR hRows hNb hDue
  have eqStart : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem started { s with clock := eff } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2⟩
  obtain ⟨startRel, startRows, startNb, startDue⟩ :=
    TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv_with eqStart clockRel rows1 nb1 due1
  have rowLe : row.now.val ≤ eff.val := by
    have before := rel.clock_inv.row_now_le i row selected
    rw [effVal]
    exact Nat.le_trans before (Nat.le_max_left _ _)
  obtain ⟨count, counted, index, read⟩ := selected
  have startSlot : SlotSome mem started i row :=
    ⟨count, same.1.trans counted, index, (same.2 i).trans read⟩
  have four : HasFourTuple row.state := by rw [state]; trivial
  have timeWaitNotDue : ¬ ((row.timers.time_wait.val ≤ eff.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
      (eff = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
    have n := notDue
    unfold isTimeWaitDue at n
    rw [state] at n
    simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at n
    rintro (before | atFar)
    · exact n.1.elim (fun notFinite => notFinite before.2) (fun notReached => notReached before.1)
    · exact n.2.elim (fun notFar => notFar atFar.1) (fun flag => by
        change row.incarnation.tw_at_far = false at flag
        rw [flag] at atFar
        cases atFar.2)
  have calm : TcpLayerTopTimersTickCalm.TickCalm
      { row with now := if eff > row.now then eff else row.now } eff := by
    refine ⟨fun due => timeWaitNotDue due.2, fun _ => ⟨?_, ?_, ?_⟩⟩
    · exact fun due => notIdle ⟨due.2, due.1⟩
    · intro due
      exact due.2.2.2.1 state
    · intro due
      have finite : row.incarnation.timers.retransmit.val < seq.FAR.val := due.2
      rw [farRto] at finite
      exact (Nat.lt_irrefl _ finite).elim
  have stepped :
      let X := TcpLayerTopTimersTickTake.raiseFlags ticked { started with rows := back (some ticked) }
      TcpTopRel mem laws config key X (l ++ [event]) (h ++ [.offered b]) ∧
        RowsInv mem laws config key X cs (l ++ [event]) ∧
        NotBeforeInv mem laws X cs (l ++ [event]) ∧ DueInv mem laws X cs (l ++ [event]) := by
    intro X
    change (if (row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val) ∨
        (eff = seq.FAR ∧ row.incarnation.tw_at_far = true) then
      output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := if eff > row.now then eff else row.now } eff = ok ticked
      else ticked = { row with now := if eff > row.now then eff else row.now }) at tick
    by_cases fires : (row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val) ∨
        (eff = seq.FAR ∧ row.incarnation.tw_at_far = true)
    · simp only [fires, ↓reduceIte] at tick
      exact TcpLayerTopTimersTickCalmRel.tick_row_calm_rel startRel reads1 startRows startNb startDue
        rfl startSlot mutate four calm tick
    · simp only [fires, ↓reduceIte] at tick
      subst tick
      exact TcpLayerTopTimersTickHost.tick_row_quiet_rel_with_records startRel reads1 startRows startNb
        startDue rfl startSlot mutate
  have reports : (ticked.reports.pending || s.reports_owed) = s.reports_owed := by
    rw [keeps.reports]
    cases flag : s.reports_owed
    · have absent := rel.host_queue.reports_owed_sound flag i row ⟨count, counted, index, read⟩
      simp [absent]
    · simp
  have advice : (ticked.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    rw [keeps.retrans]
    cases flag : s.advice_owed
    · have absent := rel.host_queue.advice_owed_sound flag i row ⟨count, counted, index, read⟩
      simp [absent]
    · simp
  have positive : 0 < s.owed_len.val := by
    rw [full, Slice.len_val]
    exact rel.clock_inv.owed_cap_pos
  have final : (TcpLayerTopTimersTickTake.raiseFlags (M := M) ticked
      { started with rows := back (some ticked) } : Tcp M Bf Rn Rw Ow) =
      { s with clock := eff, rows := back (some ticked) } := by
    simp only [TcpLayerTopTimersTickTake.raiseFlags, started, reports, advice]
  obtain ⟨steppedRel, steppedRows, steppedNb, steppedDue⟩ := stepped
  rw [final] at steppedRel steppedRows steppedNb steppedDue
  -- The records: the row is the TIME-WAIT row ticked with `TwPreserved`, the records `cs` unchanged.
  have write := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (s := started)
    (row1 := ticked) mutate
  have records : TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs
      { s with clock := eff, rows := back (some ticked) } (l ++ [event]) :=
    ⟨cs, reads1, steppedRows, steppedNb, steppedDue, fun hold =>
      TcpLayerTopRowsInvPlusClose.recordsInv_tw_preserved hold (write.count.trans same.1)
        (fun j ne => (write.other j ne).trans (same.2 j)) ⟨count, counted, index, read⟩
        write.at_row state keeps rowLe unaMax⟩
  exact ⟨.Done, { s with clock := eff, rows := back (some ticked) }, arrive, trivial,
    Or.inr ⟨rfl, prepare positive, control, [event], ⟨steppedRel, records⟩, atTime, onTime⟩⟩

/-- A fresh SYN with no send room is left offered while the reset queue is full. -/
theorem arrive_phase3_timeWait_reset_full {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (target : TargetsRow mem s b i row hasFin)
    (timeWait : row.state = .TimeWait)
    (notDue : isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = false)
    (notIdle : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val))
    (unicast : DestinationUnicast b)
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (noRoom : ∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
      canReopenTw row seg = true ∧ TcpLayerTopCloseArriveReopen.reopenSendRoom row decoded seg = 0)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l) (hDue : DueInv mem laws s cs l) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now b := by
  let eff := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
  have clockLe : s.clock.val ≤ eff.val := by
    dsimp only [eff]
    split
    · rename_i later
      exact Nat.le_of_lt later
    · exact Nat.le_refl _
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, transport, addresses, readNetwork, data,
    decode, readSyns, admitted, found, selected, fin⟩ := target
  obtain ⟨_, _, _, offset, _⟩ := decode_received_ok_hdr_facts decode
  obtain ⟨seg, readSeg, _, _, readFlags, _, _, _, _, _⟩ := seg_of_spec decoded bytes offset
  obtain ⟨fresh, zero⟩ := noRoom decoded seg
    ⟨proto, dg, src, dst, net, bytes, sy, transport, addresses, readNetwork, data, decode,
      readSeg, readSyns, admitted, found⟩
  have segAdmitted : syn_ignored seg.flags sy net = ok false := by rw [readFlags]; exact admitted
  have readCe : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit addresses readNetwork
  obtain ⟨segment, wire, _, _, _, flags, _, _, _, sourcePort, destinationPort⟩ :=
    decode_received_seg_facts decode readSeg
  have noRst : segment.header.flags.rst = false := by
    have scope := (Bool.and_eq_true_iff.mp fresh).1
    simp only [reopenTwScope, TcpLayerTier1.timeWaitSynScope, Bool.and_eq_true,
      Bool.not_eq_true'] at scope
    rw [flags]
    exact scope.2.1.2
  have reads := hR
  have invariants := hRows
  have notBefore := hNb
  have four : HasFourTuple row.state := by rw [timeWait]; trivial
  have readRow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) := by
    obtain ⟨_, _, _, read⟩ := selected
    exact read
  obtain ⟨inc, last, matched, _⟩ := ((invariants.slot_wf i row selected).connected four).matched
  have active : ActiveRowInc mem laws s cs l i row inc := by
    refine ⟨selected, ?_, last, matched⟩
    rw [timeWait]
    exact conn.State.noConfusion
  obtain ⟨unaMax, _, _, keepAlive, idle, _, _, _, _⟩ :=
    timeWait_send_facts reads invariants notBefore active timeWait
  have closing : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (by rw [timeWait]; trivial)
  obtain ⟨rows, same, take⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now decode found selected fin closing
  have reports : row.reports.pending = true → s.reports_owed = true := by
    cases flag : s.reports_owed
    · intro pending
      have absent := rel.host_queue.reports_owed_sound flag i row selected
      rw [pending] at absent
      cases absent
    · exact fun _ => rfl
  have advice : row.retrans.negative_advice_owed = true → s.advice_owed = true := by
    cases flag : s.advice_owed
    · intro pending
      have absent := rel.host_queue.advice_owed_sound flag i row selected
      rw [pending] at absent
      cases absent
    · exact fun _ => rfl
  obtain ⟨ticked, final, untaken, kept, _, _, _, back, mutate, finalRows, run⟩ :=
    TcpLayerTopCloseArriveReopen.take_general_reopen_reset_queue_full mem laws s rows net bytes sy
      (dgCeBit dg) eff same decode readSeg segAdmitted found readRow timeWait
      (Nat.le_trans (rel.clock_inv.row_now_le i row selected) clockLe) notDue notIdle keepAlive idle farRto
      zero reports advice full fresh
  have arrived : (tcpTakes mem).arrive s now b = ok (.Done, { s with clock := eff, rows := final }) := by
    rw [transport]
    exact takes_arrive_of_take_with_ce mem s { s with clock := eff, rows := final } now proto dg
      addresses readNetwork data readSyns readCe (take.trans untaken)
      (unicast _ _ _ _ _ transport addresses readNetwork)
  rw [finalRows] at arrived
  obtain ⟨localPort, remotePort, directions⟩ :=
    find_for_conn_ends mem s net decoded.fields.source_port decoded.fields.destination_port i row found selected four
  have reversed : NetMatches net row.ends.network := by
    cases hn : net <;> cases hr : row.ends.network <;> rw [hn, hr] at directions <;>
      unfold NetMatches at directions ⊢ <;> first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
  obtain ⟨_, _, _, readAddresses, readFamily, _, _, family⟩ := dg_addresses_ok dg
  rw [addresses] at readAddresses
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective readAddresses)
  rw [readNetwork] at readFamily
  obtain rfl := Option.some.inj (Result.ok_injective readFamily)
  obtain ⟨remote, local_, _⟩ := pair_addrs_and_network_of_match family reversed
  have pair := matched.pair_eq four
  have split : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] := by
    have nonempty : cs (slotRecordId i row) ≠ [] := by
      intro empty
      rw [empty] at last
      cases last
    rw [List.getLast?_eq_some_getLast nonempty] at last
    exact ⟨_, ((List.dropLast_append_getLast nonempty).symm.trans
      (congrArg (fun c => _ ++ [c]) (Option.some.inj last)))⟩
  obtain ⟨pre, split⟩ := split
  have control := timeWait_controlOnly (h := h) (proto := proto) reads active split timeWait
    addresses readNetwork data wire (pair ▸ local_) (pair ▸ remote)
    (by rw [← pair, destinationPort]; unfold endsToPair; rw [localPort])
    (by rw [← pair, sourcePort]; unfold endsToPair; rw [remotePort]) noRst
  rw [← transport] at control
  exact finish_timeWait_full_reset_queue now b rel selected timeWait same mutate notDue notIdle farRto
    run kept full prepare control arrived hR hRows hNb hDue unaMax

/-- A stale SYN leaves the old TIME-WAIT incarnation and its deadline in force. -/
theorem arrive_phase3_timeWait_stale_taken {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (htarg : TargetsRow mem s b i row hasFin)
    (htw : row.state = conn.State.TimeWait)
    (hnot_tw : isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = false)
    (hnot_ut : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val))
    (unicast : DestinationUnicast b)
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (staleInput : ∀ decoded seg,
      (∃ proto dg src dst net bytes sy,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i)) →
      reopenTwScope row seg = true ∧ TcpLayerTier1.timeWaitSynFresh row seg = false)
    (offerRead : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l) (hDue : DueInv mem laws s cs l) :
    TimeWaitTakenRecords mem laws config key s cs l h now b := by
  let now1 : U64 := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
  have hnot_tw1 : isTimeWaitDue row now1 = false := hnot_tw
  have hnot_ut1 : ¬ (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ now1.val) := hnot_ut
  have hnow1_eq : now1.val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_clk : now1.val = (tcpHostForm config.receive_bytes key).clock l now := by
    unfold Machines.Rfc.clock; rw [← hrel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy, hign, hfind, hslot, hfin_eq⟩ := htarg
  obtain ⟨_, hmax_len, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨seg, hseg, -, -, hseg_fl, -, -, -, htxt0, -⟩ := seg_of_spec decoded bytes h4do
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  obtain ⟨scope, stale⟩ := staleInput decoded seg ⟨proto, dg, src, dst, net, bytes, sy, hb_eq, haddr, hnet, hbytes, hdec, hseg, hsy, hign, hfind⟩
  obtain ⟨segSpec, hrec_net, hrep, htxt_s, hstmp_s, hfl_s, hseq_s, hack_s, hwin_s, hsrcp_s,
    hdstp_s⟩ := decode_received_seg_facts hdec hseg
  have htext_le : seg.text.val ≤ 65535 := by omega
  have hign_seg : syn_ignored seg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  obtain ⟨hdis_f, hloc_f⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  have hClk := hrel.clock_inv
  have hQ := hrel.host_queue
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hwf0 := hRows.slot_wf i row hslot
  have hiss_lo := (hwf0.connected h4t).iss_min
  have hmax_lim := (hwf0.connected h4t).max_lt_limit
  have := (hwf0.connected h4t).iss_le_una
  have := (hwf0.connected h4t).una_le_next
  have := (hwf0.connected h4t).next_le_max
  have := (hwf0.connected h4t).window_fits_shift
  have := (hwf0.connected h4t).una_since
  have maxWin := (hwf0.connected h4t).max_window_limit
  have hsh_snd := (hwf0.connected h4t).send_shift_le
  have hirs_lo := (hwf0.connected h4t).irs_min
  have hirs_nxt := (hwf0.connected h4t).irs_le_next
  have hnxt_edge := (hwf0.connected h4t).next_le_edge
  have hW_le := (hwf0.connected h4t).window_limit
  have hedge_lim := (hwf0.connected h4t).edge_lt_limit
  have fromTime := (hwf0.connected h4t).keep_alive_from
  have outTime := (hwf0.connected h4t).outstanding_since
  have heardTime := (hwf0.connected h4t).last_heard
  obtain ⟨inc, hinc_last, hrmi, _⟩ := (hwf0.connected h4t).matched
  have hact : ActiveRowInc mem laws s cs l i row inc :=
    ⟨hslot, (by rw [htw]; intro h0; cases h0), hinc_last, hrmi⟩
  obtain ⟨huna_max, -, -, hka_far, hidle_eq, hrecv_fin, -, hiss_lt_una, -⟩ :=
    timeWait_send_facts hR hRows hNb hact htw
  have hnss : row.state ≠ .SynSent := by rw [htw]; exact conn.State.noConfusion
  obtain ⟨rs, hrs, _, done, _⟩ := hrmi.rcv_sync h4t hnss
  have hdone : rs.finDone = true := done.trans hrecv_fin
  have hinc_mem := List.mem_of_getLast? hinc_last
  obtain ⟨recordNet, recordNetwork, _, het_inc⟩ :=
    (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hpeer : (peerSyn inc.proto).isSome = true := by
    have trace := receiveState_isSome_iff_peerSyn_of_valid
      het_inc.events_ok
    change (receiveState inc.agreed inc.proto).isSome = (peerSyn inc.proto).isSome at trace
    rw [hrs] at trace
    exact trace.symm
  have hiss_lt : row.send.iss.val < row.send.max.val := by rw [← huna_max]; exact hiss_lt_una
  have hack := (hrmi.snd_sync h4t hiss_lt).2.2.2.1
  have hest : established inc.agreed inc.proto = true := by
    simp [established, hpeer, hack, hiss_lt_una]
  have settled := (hrmi.agreed_sync h4t hnss).2.2.2.2.2 hest
  have hB : 4294967296 ≤ row.recv.next.val := by
    have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
    omega
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (by rw [htw]; trivial)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy (dgCeBit dg) now
    hdec hfind hslot hfin_eq hp3
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  have hends_ok : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok row.ends :=
    ends_of_eq_row_ends hnet_m_sym hsp_eq.symm hdp_eq.symm
  have hrow_get : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrep_sound_i : row.reports.pending = true → s.reports_owed = true := fun hp => by
    cases hro : s.reports_owed
    · have := hQ.reports_owed_sound hro i row hslot; rw [hp] at this; cases this
    · rfl
  have hadv_sound_i : row.retrans.negative_advice_owed = true → s.advice_owed = true := fun hp => by
    cases hao : s.advice_owed
    · have := hQ.advice_owed_sound hao i row hslot; rw [hp] at this; cases this
    · rfl
  obtain ⟨ticked, c', rows_final, step, quiet, _, htg, hcnt_f, hget_fi, hget_fne⟩ :=
    take_general_tw_no_reopen_spec mem laws s rows' net bytes sy (dgCeBit dg) now1 hsame hdec hseg hign_seg
      hfind hrow_get htw hrecv_fin hB (by omega) hW_le (by omega) hsh_snd htext_le
      (Nat.le_trans (hClk.row_now_le i row hslot) hclk_le) hnot_tw1 hnot_ut1 farRto hka_far hidle_eq
      (hNb.timers_wake_eq i row hslot) hrep_sound_i hadv_sound_i hends_ok (.inr ⟨scope, stale⟩)
  -- Connect addresses, ports, `network inc.pair`, `cs nmId = pre ++ [inc]`
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq := hrmi.pair_eq h4t
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq, hdstp_s]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq, hsrcp_s]; unfold endsToPair; rw [hsp_eq]
  obtain ⟨pre, hcs_eq⟩ : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] := by
    cases h0 : cs (slotRecordId i row) with
    | nil => rw [h0] at hinc_last; simp at hinc_last
    | cons a rest =>
      rw [h0] at hinc_last
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hinc_last
      obtain rfl := Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  have final : c' = ticked := quiet scope
  subst c'
  obtain ⟨x, hxt, hxb, hxs, hxarr, silent, offered, challenge, quietRead, hrecv_ok⟩ :=
    TcpLayerTopCloseArriveReopen.stale_reopen_observation
      (now := now1) hR hRows hNb hact htw hrec_net hrep hseq_s hfl_s hstmp_s hdis_f hloc_f scope stale
  have offer : x.d.timestampOffer = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened :=
    offered.trans (offerRead cs inc hact)
  have notProcess : x.d.action ≠ .process := by rw [silent]; decide
  have xNoAck : x.seg.header.flags.ack = false := by
    have flags := scope
    simp only [reopenTwScope, TcpLayerTier1.timeWaitSynScope, Bool.and_eq_true, Bool.not_eq_true'] at flags
    obtain ⟨⟨⟨_, ack⟩, _⟩, _⟩ := flags.2
    rwa [hxs, hfl_s]
  have noCross : crossingSynAck inc.proto x = false := by
    apply crossingSynAck_false_of_tests
    unfold crossingSynAckTests
    have noSynAck : x.seg.isSynAck = false := by simp [Segment.isSynAck, xNoAck]
    split <;> simp [noSynAck]
  rw [hnet_pair] at recordNetwork
  obtain rfl := Option.some.inj recordNetwork
  have valid := het_inc.2.2.2.2.1
  have nonempty : inc.proto ≠ [] := by
    intro empty
    have same := hpeer
    rw [empty] at same
    cases same
  have prior := TcpLayerTopDataGeneralEnvTraceSyn.agreedOk_of_valid valid nonempty
  have hag_ok : AgreedOk (netSwap (TcpSegmentRfc.netOf net)).version
      (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted (inc.proto ++ [.received x]) inc.agreed := by
    apply TcpLayerTopDataArriveRfcCore.agreedOk_snoc_nonProcess _ _ _ _ _ notProcess noCross
    exact prior
  have hq : x.d.queued = rs.queued :=
    quietRead.1.trans (receiveState_queued_empty_of_finDone valid.2.2.2.2.2.2.2.2.2.2 hrs hdone).symm
  have nativeTime : row.now.val ≤ now1.val := Nat.le_trans (hClk.row_now_le i row hslot) hclk_le
  have sp := hrmi.state_sync h4t
  rw [htw] at sp
  have state : timeWait inc.agreed inc.proto = true := sp.1
  have phase' : phase inc.agreed inc.proto = .synchronized := by
    have read := hrmi.phase_eq
    unfold rowPhase at read
    rwa [htw] at read
  have configuredUt : row.user_timeout_at = seq.FAR := by
    have witness := hNb.idle_deadlines_exact i row hslot
    cases idle : row.idle
    · exact (witness.2.2.1 idle).2.1
    · apply UScalar.eq_of_val_eq
      refine (witness.2.2.2.1 idle).2.trans ?_
      unfold userTimeoutDeadline
      simp [htw]
  obtain ⟨issued, una, next, _, window, _⟩ := hrmi.snd_sync h4t hiss_lt
  obtain ⟨waitEq, farEq⟩ := hNb.time_wait_exact i row inc hact htw
  have ece := (hrmi.ecn_sync h4t).2.2.2.1
  have headTs : row.agreed.stamps = .On →
      ∃ c, tsState inc.agreed inc.proto = some c ∧ c.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        c.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧ c.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (c.st.tsRecentValid = false → tsIdleLimitMs < row.now.val - row.recv_cold.ts_recent_at.val) := by
    intro enabled
    obtain ⟨someState, _, _, _, _, _, read⟩ := hrmi.ts_sync h4t enabled
    cases old : tsState inc.agreed inc.proto with
    | none => have observed := someState hnss; rw [old] at observed; cases observed
    | some c =>
      obtain ⟨recent, lastAck, lastRecord, age, _, _⟩ := read c old
      exact ⟨c, rfl, recent, lastAck, lastRecord, age⟩
  have stays : TwStayRel row ticked now1 inc x :=
    timeWait_silent_stay step silent quietRead.2.1 hxt (hRows.live_no_reset i row hslot hact.2.1)
      (hRows.cold_mask_sound i row hslot) (hidle_eq.trans configuredUt) hka_far configuredUt
      fromTime outTime heardTime nativeTime window.symm maxWin hwf0.challenge_le
      (by rw [issued]; rfl) (by rw [una, next, huna_max]) phase' state waitEq farEq ece.mp
      hrecv_ok.2.2.2.2.1 headTs
  have eceSame : eceOn (inc.proto ++ [.received x]) = eceOn inc.proto := by
    rw [TcpLayerTopCloseArriveTwRfc.eceOn_snoc_received, quietRead.2.1]
    simp [silent]
  have openFacts : TwStayOpen row ticked inc x := by
    refine ⟨fun process _ => (notProcess process).elim, ?_,
      fun process _ _ => (notProcess process).elim, fun process _ => (notProcess process).elim⟩
    intro _ _ observed
    rw [eceSame]
    exact ece.mpr (step.pres.ecn_ece ▸ observed)
  have hports : ∀ y ∈ inc.proto.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort) := by
    intro y hy
    obtain ⟨ev, hev, hmap⟩ := List.mem_filterMap.mp hy
    obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp hev
    have hends := TcpLayerTopCloseReopen.hostReads_entries_ends_match_pair hR hrmi.in_names inc hinc_mem en hen
    rw [hxs, hloc_port, hrem_port]
    cases en with
    | sent sx sm =>
      simp [Entry.event?] at hpr; subst hpr; simp at hmap; subst hmap
      have := hends.1 sx sm rfl
      exact Prod.ext this.1 this.2.1
    | received rx rm =>
      simp [Entry.event?] at hpr; subst hpr; simp at hmap; subst hmap
      have := hends.2 rx rm rfl
      exact Prod.ext this.1 this.2.1
    | wire w =>
      simp [Entry.event?] at hpr; subst hpr
      cases w with
      | sent sx => exfalso; exact het_inc.1 (.wire (.sent sx)) hen
      | received rx => exfalso; exact het_inc.1 (.wire (.received rx)) hen
      | _ => simp at hmap
    | user t c =>
      cases c <;> simp [Entry.event?] at hpr
      subst hpr; simp at hmap
    | _ => simp [Entry.event?] at hpr
  have htw_lt : x.t < twAnchor inc.agreed inc.proto + 2 * mslMs := by
    rw [hxt]
    obtain ⟨htw_ex, hfar_ex⟩ := hNb.time_wait_exact i row inc hact htw
    have hntw := hnot_tw1; unfold isTimeWaitDue at hntw; rw [htw] at hntw
    simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hntw
    have hnow_le : now1.val ≤ seq.FAR.val := by
      have hfar_v : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
      have hb := now1.hBounds; change now1.val < 2 ^ 64 at hb; omega
    by_cases hlt : twAnchor inc.agreed inc.proto + 2 * mslMs < seq.FAR.val
    · have h1 : row.timers.time_wait.val = twAnchor inc.agreed inc.proto + 2 * mslMs := by
        rw [htw_ex, Nat.min_eq_left (Nat.le_of_lt hlt)]
      rcases hntw.1 with hge | hgt
      · rw [h1] at hge; exact absurd hlt hge
      · rw [h1] at hgt; exact Nat.lt_of_not_ge hgt
    · by_cases heq : twAnchor inc.agreed inc.proto + 2 * mslMs = seq.FAR.val
      · have htf : row.tw_at_far = true := by rw [hfar_ex, heq]; simp
        rcases hntw.2 with hne | hff
        · exact heq ▸ Nat.lt_of_le_of_ne hnow_le (fun e => hne (UScalar.eq_of_val_eq e))
        · rw [htf] at hff; cases hff
      · exact Nat.lt_of_le_of_lt hnow_le (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
  -- The stale branch keeps the connection and its reports.
  have hrep_stay : (if ticked.reports.pending = true then true else s.reports_owed) = s.reports_owed := by
    rw [stays.reports]
    cases hp : row.reports.pending
    · rfl
    · exact (hrep_sound_i hp).symm
  have harr : (tcpTakes mem).arrive s now b = ok (.Done, { s with clock := now1, rows := rows_final }) := by
    rw [hb_eq]
    have htg' : Tcp.take_general mem { s with clock := now1, rows := rows' } net bytes sy (dgCeBit dg) now1 =
        ok (.Row i, { s with clock := now1, rows := rows_final }) := by
      simpa [hrep_stay] using htg
    exact takes_arrive_of_take_with_ce mem s { s with clock := now1, rows := rows_final } now proto dg
      haddr hnet hbytes hsy hce (htwc.trans htg') (unicast _ _ _ _ _ hb_eq haddr hnet)
  have ingress : Lookup.discardsIngress x.arrival = false := by
    rw [hxarr]
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  exact finish_tw_stay mem laws config key now b hrel hR hRows hNb hDue hact hcs_eq htw
    huna_max hiss_lt hclk_le hnow1_clk hb_eq haddr hnet hbytes hrem_a.symm hloc_a.symm
    hloc_port hrem_port hnet_pair harr hcnt_f hget_fi hget_fne hxt hxb hxarr (.inr notProcess)
    (.inl silent) hrecv_ok offer challenge hag_ok hrs hq hdone stays hports htw_lt settled openFacts ingress

theorem arrive_phase3_timeWait_stale {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (htarg : TargetsRow mem s b i row hasFin)
    (htw : row.state = conn.State.TimeWait)
    (hnot_tw : isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = false)
    (hnot_ut : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val))
    (unicast : DestinationUnicast b)
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (staleInput : ∀ decoded seg,
      (∃ proto dg src dst net bytes sy,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i)) →
      reopenTwScope row seg = true ∧ TcpLayerTier1.timeWaitSynFresh row seg = false)
    (offerRead : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened) :
    ArriveObl mem laws config key s l h now b :=
  by
    obtain ⟨cs, hR, hRows, hNb, hDue⟩ := hrel.witness
    exact (arrive_phase3_timeWait_stale_taken mem laws config key now b hrel htarg htw
      hnot_tw hnot_ut unicast farRto staleInput offerRead hR hRows hNb hDue).toTaken.toArriveObl

/-- **Phase 3 (`arrive_close_fin`), non-reopen `TIME-WAIT` case:**
When a decoded, non-ignored `Transport` segment targets a live `TimeWait` row
(`isTimeWaitDue = false`, `user_timeout_at` not due) and satisfies
`reopenTwScope row seg = false`, proves `ArriveObl` from the stay observer facts. -/
theorem arrive_phase3_timeWait_taken {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (htarg : TargetsRow mem s b i row hasFin)
    (htw : row.state = conn.State.TimeWait)
    (hnot_tw : isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = false)
    (hnot_ut : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val))
    (unicast : DestinationUnicast b)
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (offerRead : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l) (hDue : DueInv mem laws s cs l)
    (hchal_cs : ∀ inc, ActiveRowInc mem laws s cs l i row inc →
        row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
        row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
        row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
          (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
          row.incarnation.challenge.window_ms.val)
    (hno_reop_all : ∀ decoded seg,
      (∃ proto dg src dst net bytes sy,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i)) →
      reopenTwScope row seg = false)
    (hopen_all : ∀ cs inc (c' : conn.Conn Bf Rn) (x : Rx) (now1 : U64),
      ActiveRowInc mem laws s cs l i row inc → TwStayRel row c' now1 inc x → TwStayOpen row c' inc x) :
    TimeWaitTakenRecords mem laws config key s cs l h now b := by
  let now1 : U64 := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
  have hnot_tw1 : isTimeWaitDue row now1 = false := hnot_tw
  have hnot_ut1 : ¬ (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ now1.val) := hnot_ut
  have hnow1_eq : now1.val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_clk : now1.val = (tcpHostForm config.receive_bytes key).clock l now := by
    unfold Machines.Rfc.clock; rw [← hrel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy, hign, hfind, hslot, hfin_eq⟩ := htarg
  obtain ⟨_, hmax_len, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨seg, hseg, -, -, hseg_fl, -, -, -, htxt0, -⟩ := seg_of_spec decoded bytes h4do
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have hno_reop : reopenTwScope row seg = false :=
    hno_reop_all decoded seg ⟨proto, dg, src, dst, net, bytes, sy, hb_eq, haddr, hnet, hbytes, hdec, hseg, hsy, hign, hfind⟩
  obtain ⟨segSpec, hrec_net, hrep, htxt_s, hstmp_s, hfl_s, hseq_s, hack_s, hwin_s, hsrcp_s,
    hdstp_s⟩ := decode_received_seg_facts hdec hseg
  have htext_le : seg.text.val ≤ 65535 := by omega
  have hign_seg : syn_ignored seg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  obtain ⟨hdis_f, hloc_f⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  have hClk := hrel.clock_inv
  have hQ := hrel.host_queue
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hwf0 := hRows.slot_wf i row hslot
  have hiss_lo := (hwf0.connected h4t).iss_min
  have hiss_una := (hwf0.connected h4t).iss_le_una
  have huna_nxt := (hwf0.connected h4t).una_le_next
  have hnxt_max := (hwf0.connected h4t).next_le_max
  have hmax_lim := (hwf0.connected h4t).max_lt_limit
  have hsh_snd := (hwf0.connected h4t).send_shift_le
  have hirs_lo := (hwf0.connected h4t).irs_min
  have hirs_nxt := (hwf0.connected h4t).irs_le_next
  have hnxt_edge := (hwf0.connected h4t).next_le_edge
  have hW_le := (hwf0.connected h4t).window_limit
  have hshift_wnd := (hwf0.connected h4t).window_fits_shift
  have hedge_lim := (hwf0.connected h4t).edge_lt_limit
  obtain ⟨inc, hinc_last, hrmi, _⟩ := (hwf0.connected h4t).matched
  have hact : ActiveRowInc mem laws s cs l i row inc :=
    ⟨hslot, (by rw [htw]; intro h0; cases h0), hinc_last, hrmi⟩
  obtain ⟨huna_max, -, -, hka_far, hidle_eq, hrecv_fin, -, hiss_lt_una, -⟩ :=
    timeWait_send_facts hR hRows hNb hact htw
  have hnss : row.state ≠ .SynSent := by rw [htw]; exact conn.State.noConfusion
  obtain ⟨receive, hreceive, _, _, _, _, _, hsent, _⟩ := hrmi.rcv_sync h4t hnss
  have hinc_mem := List.mem_of_getLast? hinc_last
  obtain ⟨_, _, _, het_inc⟩ :=
    (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hpeer : (peerSyn inc.proto).isSome = true := by
    have trace := receiveState_isSome_iff_peerSyn_of_valid
      het_inc.events_ok
    change (receiveState inc.agreed inc.proto).isSome = (peerSyn inc.proto).isSome at trace
    rw [hreceive] at trace
    exact trace.symm
  have hiss_lt : row.send.iss.val < row.send.max.val := by rw [← huna_max]; exact hiss_lt_una
  have hack := (hrmi.snd_sync h4t hiss_lt).2.2.2.1
  have hest : established inc.agreed inc.proto = true := by
    simp [established, hpeer, hack, hiss_lt_una]
  have hagreed := hrmi.agreed_sync h4t hnss
  have hpow : 0 < 2 ^ row.agreed.receive_shift.val := Nat.pow_pos (by decide)
  have h2g : TwPre2GHyp row inc seg segSpec :=
    ⟨hsent, hagreed.2.2.2.2.2 hest, by omega, hagreed.2.2.2.2.1,
      fun on => (hrmi.ts_sync h4t on).1 hnss, fun h0 => (hrmi.ecn_sync h4t).2.2.1 h0 hpeer⟩
  have hB : 4294967296 ≤ row.recv.next.val := by
    have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
    omega
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (by rw [htw]; trivial)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy (dgCeBit dg) now
    hdec hfind hslot hfin_eq hp3
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  have hends_ok : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok row.ends :=
    ends_of_eq_row_ends hnet_m_sym hsp_eq.symm hdp_eq.symm
  have hrow_get : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrep_sound_i : row.reports.pending = true → s.reports_owed = true := fun hp => by
    cases hro : s.reports_owed
    · have := hQ.reports_owed_sound hro i row hslot; rw [hp] at this; cases this
    · rfl
  have hadv_sound_i : row.retrans.negative_advice_owed = true → s.advice_owed = true := fun hp => by
    cases hao : s.advice_owed
    · have := hQ.advice_owed_sound hao i row hslot; rw [hp] at this; cases this
    · rfl
  obtain ⟨row2, c', rows_final, hst02, haow, htg, hcnt_f, hget_fi, hget_fne⟩ :=
    take_general_tw_spec mem laws s rows' net bytes sy (dgCeBit dg) now1 hsame hdec hseg hign_seg
      hfind hrow_get htw hrecv_fin hB (by omega) hW_le (by omega) hsh_snd htext_le
      (Nat.le_trans (hClk.row_now_le i row hslot) hclk_le) hnot_tw1 hnot_ut1 farRto hka_far hidle_eq
      (hNb.timers_wake_eq i row hslot) hrep_sound_i hadv_sound_i hends_ok hno_reop
  -- Connect addresses, ports, `network inc.pair`, `cs nmId = pre ++ [inc]`
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq := hrmi.pair_eq h4t
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq, hdstp_s]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq, hsrcp_s]; unfold endsToPair; rw [hsp_eq]
  obtain ⟨pre, hcs_eq⟩ : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] := by
    cases h0 : cs (slotRecordId i row) with
    | nil => rw [h0] at hinc_last; simp at hinc_last
    | cons a rest =>
      rw [h0] at hinc_last
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hinc_last
      obtain rfl := Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  -- Run `tw_branch_classify`
  obtain ⟨x, hxt, hxb, hxarr, hnsyn, hrecv_ok, hag_ok, ⟨rs, hrs, hq, hdone⟩,
    ⟨observedOffer, hostThrottle, localThrottle⟩, hstay_or_rst⟩ :=
    tw_branch_classify mem laws config key hR hRows hNb hact htw huna_max hrecv_fin
      (Nat.le_trans (hClk.row_now_le i row hslot) hclk_le) hst02 hno_reop
      hrec_net hrep hfl_s hseq_s hack_s hwin_s htxt_s hstmp_s htext_le hdis_f hloc_f hnet_pair haow h2g
  -- Common `hports` and `htw_lt` for both Stay and Reset
  have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
  have offer := observedOffer.trans (offerRead cs inc hact)
  obtain ⟨limit, interval, priorCount⟩ := hchal_cs inc hact
  have history : row2.incarnation.challenge = row.incarnation.challenge := hst02.pres.challenge
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by
    apply TcpLayerTopCloseArriveSyncSpec.native_challenge_arrival_ok (c := row2)
    · exact hxt.trans (congrArg UScalar.val hst02.pres.now).symm
    · rw [hst02.pres.settings]; exact limit
    · rw [hst02.pres.settings]; exact interval
    · rw [history]; exact priorCount
    · exact hostThrottle
    · exact localThrottle
  have ingress : Lookup.discardsIngress x.arrival = false := by
    rw [hxarr]
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hports : ∀ y ∈ inc.proto.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort) := by
    intro y hy
    obtain ⟨ev, hev, hmap⟩ := List.mem_filterMap.mp hy
    obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp hev
    have hends := TcpLayerTopCloseReopen.hostReads_entries_ends_match_pair hR hrmi.in_names inc hinc_mem en hen
    rw [hxs, hloc_port, hrem_port]
    cases en with
    | sent sx sm =>
      simp [Entry.event?] at hpr; subst hpr; simp at hmap; subst hmap
      have := hends.1 sx sm rfl
      exact Prod.ext this.1 this.2.1
    | received rx rm =>
      simp [Entry.event?] at hpr; subst hpr; simp at hmap; subst hmap
      have := hends.2 rx rm rfl
      exact Prod.ext this.1 this.2.1
    | wire w =>
      simp [Entry.event?] at hpr; subst hpr
      cases w with
      | sent sx => exfalso; exact het_inc.1 (.wire (.sent sx)) hen
      | received rx => exfalso; exact het_inc.1 (.wire (.received rx)) hen
      | _ => simp at hmap
    | user t c =>
      cases c <;> simp [Entry.event?] at hpr
      subst hpr; simp at hmap
    | _ => simp [Entry.event?] at hpr
  have htw_lt : x.t < twAnchor inc.agreed inc.proto + 2 * mslMs := by
    rw [hxt]
    obtain ⟨htw_ex, hfar_ex⟩ := hNb.time_wait_exact i row inc hact htw
    have hntw := hnot_tw1; unfold isTimeWaitDue at hntw; rw [htw] at hntw
    simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hntw
    have hnow_le : now1.val ≤ seq.FAR.val := by
      have hfar_v : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
      have hb := now1.hBounds; change now1.val < 2 ^ 64 at hb; omega
    by_cases hlt : twAnchor inc.agreed inc.proto + 2 * mslMs < seq.FAR.val
    · have h1 : row.timers.time_wait.val = twAnchor inc.agreed inc.proto + 2 * mslMs := by
        rw [htw_ex, Nat.min_eq_left (Nat.le_of_lt hlt)]
      rcases hntw.1 with hge | hgt
      · rw [h1] at hge; exact absurd hlt hge
      · rw [h1] at hgt; exact Nat.lt_of_not_ge hgt
    · by_cases heq : twAnchor inc.agreed inc.proto + 2 * mslMs = seq.FAR.val
      · have htf : row.tw_at_far = true := by rw [hfar_ex, heq]; simp
        rcases hntw.2 with hne | hff
        · exact heq ▸ Nat.lt_of_le_of_ne hnow_le (fun e => hne (UScalar.eq_of_val_eq e))
        · rw [htf] at hff; cases hff
      · exact Nat.lt_of_le_of_lt hnow_le (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
  -- Dispatch to unified Stay or Reset finisher!
  rcases hstay_or_rst with ⟨hact_stay, hstay⟩ | ⟨hact_rst, hrst⟩
  · have hrep_stay : (if c'.reports.pending = true then true else s.reports_owed) = s.reports_owed := by
      rw [hstay.reports]
      cases hp : row.reports.pending
      · rfl
      · exact (hrep_sound_i hp).symm
    have harr : (tcpTakes mem).arrive s now b = ok (.Done, { s with clock := now1, rows := rows_final }) := by
      rw [hb_eq]
      have htg' : Tcp.take_general mem { s with clock := now1, rows := rows' } net bytes sy (dgCeBit dg) now1 =
          ok (.Row i, { s with clock := now1, rows := rows_final }) := by
        simpa [hrep_stay] using htg
      exact takes_arrive_of_take_with_ce mem s { s with clock := now1, rows := rows_final } now proto dg
        haddr hnet hbytes hsy hce (htwc.trans htg') (unicast _ _ _ _ _ hb_eq haddr hnet)
    exact finish_tw_stay mem laws config key now b hrel hR hRows hNb hDue hact hcs_eq htw
      huna_max hiss_lt hclk_le hnow1_clk hb_eq haddr hnet hbytes hrem_a.symm hloc_a.symm hloc_port hrem_port
      hnet_pair harr hcnt_f hget_fi hget_fne hxt hxb hxarr hnsyn hact_stay hrecv_ok offer challenge hag_ok hrs hq
      hdone hstay hports htw_lt h2g.crossing_settled (hopen_all cs inc c' x now1 hact hstay)
      ingress
  · have hrep_rst : (if c'.reports.pending = true then true else s.reports_owed) = true := by
      rw [hrst.reports]; rfl
    have harr : (tcpTakes mem).arrive s now b =
        ok (.Done, { s with clock := now1, rows := rows_final, reports_owed := true }) := by
      rw [hb_eq]
      have htg' : Tcp.take_general mem { s with clock := now1, rows := rows' } net bytes sy (dgCeBit dg) now1 =
          ok (.Row i, { s with clock := now1, rows := rows_final, reports_owed := true }) := by
        simpa [hrep_rst] using htg
      exact takes_arrive_of_take_with_ce mem s
        { s with clock := now1, rows := rows_final, reports_owed := true } now proto dg
        haddr hnet hbytes hsy hce (htwc.trans htg') (unicast _ _ _ _ _ hb_eq haddr hnet)
    exact finish_tw_reset mem laws config key now b hrel hR hRows hNb hDue hact hcs_eq htw
      huna_max hiss_lt hclk_le hnow1_clk hb_eq haddr hnet hbytes hrem_a.symm hloc_a.symm hloc_port hrem_port
      hnet_pair harr hcnt_f hget_fi hget_fne hxt hxb hxarr hact_rst hrecv_ok offer challenge hag_ok hrs hdone hrst
      hports htw_lt h2g.crossing_settled ingress

theorem arrive_phase3_timeWait {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (htarg : TargetsRow mem s b i row hasFin)
    (htw : row.state = conn.State.TimeWait)
    (hnot_tw : isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = false)
    (hnot_ut : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val))
    (unicast : DestinationUnicast b)
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (offerRead : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    (challengeRead : ∃ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
      RowsInv mem laws config key s cs l ∧
      NotBeforeInv mem laws s cs l ∧ DueInv mem laws s cs l ∧
      ∀ inc, ActiveRowInc mem laws s cs l i row inc →
        row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
        row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
        row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
          (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
          row.incarnation.challenge.window_ms.val)
    (hno_reop_all : ∀ decoded seg,
      (∃ proto dg src dst net bytes sy,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i)) →
      reopenTwScope row seg = false)
    (hopen_all : ∀ cs inc (c' : conn.Conn Bf Rn) (x : Rx) (now1 : U64),
      ActiveRowInc mem laws s cs l i row inc → TwStayRel row c' now1 inc x → TwStayOpen row c' inc x) :
    ArriveObl mem laws config key s l h now b :=
  by
    obtain ⟨cs, hR, hRows, hNb, hDue, hchal_cs⟩ := challengeRead
    exact (arrive_phase3_timeWait_taken mem laws config key now b hrel htarg htw hnot_tw
      hnot_ut unicast farRto offerRead hR hRows hNb hDue hchal_cs hno_reop_all
      hopen_all).toTaken.toArriveObl

/-- A live TIME-WAIT arrival takes the verified reopen path or the stay path,
using the guard computed from the received segment. -/
theorem arrive_phase3_timeWait_live {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (htarg : TargetsRow mem s b i row hasFin)
    (htw : row.state = conn.State.TimeWait)
    (hnot_tw : isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = false)
    (hnot_ut : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val))
    (unicast : DestinationUnicast b)
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (offerRead : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (noRoom : s.owed_len ≠ Slice.len ((owedLaw laws).view s.owed) →
      (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
        canReopenTw row seg = true ∧ TcpLayerTopCloseArriveReopen.reopenSendRoom row decoded seg = 0) →
      ArriveObl mem laws config key s l h now b)
    (ordinary : (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
        reopenTwScope row seg = false) → ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b := by
  refine TcpLayerTopCloseArriveReopen.arrive_phase3_reopen_or_stay now b hrel htarg htw hnot_tw
    hnot_ut farRto offerRead ?_ ?_ ?_
  · exact ordinary
  · intro stale
    exact arrive_phase3_timeWait_stale mem laws config key now b hrel htarg htw hnot_tw hnot_ut
      unicast farRto stale offerRead
  · intro zero
    by_cases full : s.owed_len = Slice.len ((owedLaw laws).view s.owed)
    · obtain ⟨cs, hR, hRows, hNb, hDue⟩ := hrel.witness
      exact (arrive_phase3_timeWait_reset_full mem laws config key now b hrel htarg htw
        hnot_tw hnot_ut unicast farRto zero full prepare hR hRows hNb hDue).toArriveObl
    · exact noRoom full zero

#print axioms TcpLayerTopCloseArriveTimeWait.arrive_phase3_timeWait
#print axioms TcpLayerTopCloseArriveTimeWait.arrive_phase3_timeWait_live

end TcpLayerTopCloseArriveTimeWait
