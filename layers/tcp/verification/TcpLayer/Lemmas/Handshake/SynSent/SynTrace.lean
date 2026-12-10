import FictionetLayerTcp
import TcpSegment
import RfcFormTcpReading
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import RttProofs
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.EndpointTraceUntimedPreEstRxStayLive
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common
import TcpLayer.Lemmas.Handshake.OpenedActively
import TcpLayer.Lemmas.TsSynAckPrefix

/-! # SYN-SENT: the endpoint log after a crossing `<SYN>` (simultaneous open)

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN>` without an ACK
moves the connection to SYN-RECEIVED ("simultaneous open"). The log gains the
processed `.received x m`, and the incarnation's `Agreed` becomes the value the
peer's SYN fixes (`a'`), which may differ from the one chosen at the active
OPEN (`a`).

`endpointTraceUntimed_crossingSyn`: from the log's `EndpointTraceUntimed` and
`NoPendingEndpointObligations` under `a` (no peer SYN processed yet), the
extended log satisfies both under `a'`, given the new event's `RecvOk` and
`AgreedOk` (the latter from
`TcpLayerTopHandshakeSynSentAgreedOk.agreedOk_snoc_peerSyn`).

Helpers: `sndState_snoc_initialSyn` (a processed initial SYN sets only the
send window), `established_snoc_initialSyn`, and
`lt32_una_false_of_outstanding`.
-/

open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerTopHandshakeSynSentAgreedEventCommon
open TcpLayerTopHandshakeSynSentAgreed
open TcpLayerTopHandshakePreEstRxTrace (validTraceUntimed_snoc_rx endpointTraceUntimed_preEst_rx_stayLive)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentSynTrace

/-- A processed initial `<SYN>` (no ACK) changes only the send window
(RFC 9293 section 3.10.7.3: SND.WND from the SYN; SND.UNA is untouched). -/
theorem sndState_snoc_initialSyn (a : Agreed) (p : List Event) (x : Rx)
    (hinit : x.seg.isInitialSyn = true) :
    (sndState a (p ++ [.received x])).una = (sndState a p).una ∧
    (sndState a (p ++ [.received x])).synAcked = (sndState a p).synAcked ∧
    (sndState a (p ++ [.received x])).iss = (sndState a p).iss ∧
    (sndState a (p ++ [.received x])).nxt = (sndState a p).nxt := by
  have hack : x.seg.header.flags.ack = false := by
    unfold Segment.isInitialSyn at hinit
    cases hf : x.seg.header.flags.ack <;> simp_all
  unfold sndState
  rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize (withPrefix p).foldl (sndStep a) SndState.init = st
  unfold sndStep
  dsimp only
  simp only [hack, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split <;> simp

theorem established_snoc_initialSyn (a : Agreed) {p : List Event} (hp : NoProc p) (x : Rx)
    (hinit : x.seg.isInitialSyn = true) :
    established a (p ++ [.received x]) = false := by
  have h0 : (sndState a p).synAcked = false := by
    induction p using List.reverseRecOn with
    | nil => rfl
    | append_singleton q e ih =>
      have hq := noProc_append_left hp
      have ih' := ih hq
      unfold sndState at ih' ⊢
      rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (withPrefix q).foldl (sndStep a) SndState.init = st at ih'
      cases e with
      | received r =>
        have hr := noProc_snoc_received hp
        have hb : (r.d.action == .process) = false := beq_false_of_ne hr
        simp [sndStep, hb, ih']
      | sent t =>
        simp only [sndStep]
        repeat' split
        all_goals exact ih'
      | _ => exact ih'
  unfold established
  rw [(sndState_snoc_initialSyn a p x hinit).2.1, h0]
  simp

/-- An outstanding sequence number is not before SND.UNA, while the flight
stays within half the sequence space. -/
theorem lt32_una_false_of_outstanding (st : SndState) (y : UInt32)
    (hflt : st.iss.isSome = true → (st.nxt - st.una).toNat ≤ 2147483648)
    (hout : outstanding st y = true) : lt32 y st.una = false := by
  cases hlt : lt32 y st.una with
  | false => rfl
  | true =>
    exfalso
    unfold outstanding inRange32 at hout
    simp only [Bool.and_eq_true, Option.any_eq_true] at hout
    have hf := hflt hout.1
    obtain ⟨d, hd, hdlt⟩ := hout.2
    have hy : y.toNat < 4294967296 := y.toBitVec.isLt
    have hu : st.una.toNat < 4294967296 := st.una.toBitVec.isLt
    simp only [SerialArithmetic.distance, SerialArithmetic.Valid, SerialArithmetic.modulus,
      SerialArithmetic.tcpBits, Nat.reducePow, hu, hy, show (0 : Nat) < 32 from by decide,
      and_self, ↓reduceIte, Option.some.injEq] at hd
    rw [TcpLayerArrive.lt32_nat] at hlt
    simp only [decide_eq_true_eq] at hdlt hlt
    omega

/-- Before a segment is processed, every SYN sent on a valid protocol log is an
initial `<SYN>`. -/
private theorem ourSyns_initial_of_noProc_aux (net : Network) (cfg : LocalConfig) (a : Agreed) :
    ∀ (p : List Event), (∀ pe ∈ withPrefix p, EventOk net cfg a pe) → NoProc p →
      ∀ s ∈ ourSyns p, s.isInitialSyn = true := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _ _ s hs; simp [ourSyns, txs] at hs
  | append_singleton q e ih =>
    intro hev hnp s hs
    rw [TcpProtoSpec.Progress.withPrefix_append] at hev
    have hnpq : NoProc q := noProc_append_left hnp
    unfold ourSyns txs at hs
    rw [List.filterMap_append, List.map_append, List.filter_append, List.mem_append] at hs
    rcases hs with hs | hs
    · exact ih (fun pe hpe => hev pe (List.mem_append_left _ hpe)) hnpq s hs
    · cases e with
      | sent tx =>
        simp only [List.filterMap_cons, List.filterMap_nil, Event.tx?, List.map_cons,
          List.map_nil, List.filter_cons, List.filter_nil] at hs
        split at hs
        · rename_i hsyn
          rw [List.mem_singleton] at hs
          subst hs
          have hok := hev (q, .sent tx) (List.mem_append_right _ (List.mem_singleton_self _))
          have hsend : SendOk net cfg a q tx := hok.2.2.2.2.2.2
          have hrule := hsend.2.1.2.2.2.2.2.1
          have hsyn' : tx.seg.header.flags.syn = true := hsyn
          unfold Segment.isInitialSyn
          cases hack : tx.seg.header.flags.ack
          · simp [hsyn']
          · have hps := (hrule hsyn' hack).1
            rw [peerSyn_none_of_noProc hnpq] at hps
            cases hps
        · simp at hs
      | _ => simp [Event.tx?] at hs

private theorem mem_prefixes_split_aux {α : Type} (l₁ : List α) (e : α) (l₂ : List α) :
    (l₁, e) ∈ prefixes (l₁ ++ e :: l₂) := by
  unfold prefixes
  suffices ∀ pre, (pre ++ l₁, e) ∈ prefixesAux pre (l₁ ++ e :: l₂) by
    simpa only [List.nil_append] using this []
  intro pre
  induction l₁ generalizing pre with
  | nil => simp [prefixesAux]
  | cons a rest ih =>
    simp only [List.cons_append, prefixesAux, List.mem_cons]
    right
    simpa only [List.append_assoc, List.singleton_append] using ih (pre ++ [a])

private theorem lastCall_some_aux {M α : Type} {tr : List (Entry M)} {f : UserCall → Option α}
    {v : α} (h : lastCall tr f = some v) :
    ∃ t c, Entry.user t c ∈ tr ∧ f c = some v := by
  obtain ⟨e, he_mem, he_f⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? h)
  rw [List.mem_reverse] at he_mem
  cases e with
  | user t c => exact ⟨t, c, he_mem, he_f⟩
  | _ => simp at he_f

private theorem ended_append_false_left {p q : List Event} (h : ended (p ++ q) = false) :
    ended p = false := by
  induction q using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton q' e ih =>
    rw [← List.append_assoc] at h
    apply ih
    unfold ended at h ⊢
    rw [TcpProtoSpec.Progress.withPrefix_append, List.any_append] at h
    exact (Bool.or_eq_false_iff.mp h).1

/-- Sending an initial SYN requires an active OPEN. A later passive OPEN cannot
replace it while this incarnation remains live. -/
theorem openedActively_of_sent_initialSyn {Secret M : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {cfg : EndpointConfig}
    {a : Agreed} {tr : List (Entry M)} {reopened : Bool} {s : Segment}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hended : ended (proj tr) = false) (hs : s ∈ ourSyns (proj tr))
    (hinit : s.isInitialSyn = true) : openedActively tr = true := by
  obtain ⟨before, after, s0, split, rfl⟩ := TcpLayerTopTsSynAckPrefix.sent_of_mem_ourSyns hs
  have hsent_mem : Event.sent s0 ∈ proj tr := by simp [split]
  obtain ⟨en0, hen0_mem, hen0_proj⟩ := List.mem_filterMap.mp hsent_mem
  obtain ⟨ms, rfl⟩ : ∃ ms, en0 = .sent s0 ms := by
    cases en0 <;> simp [Entry.event?] at hen0_proj
    case sent s' ms => exact ⟨ms, by rw [hen0_proj]⟩
    case user t c => cases c <;> simp [Entry.event?] at hen0_proj
    case wire ev =>
      have impossible := htr.1 (.wire ev) hen0_mem
      rw [hen0_proj] at impossible
      exact False.elim impossible
  obtain ⟨preS, mid, hsplitS⟩ := List.append_of_mem hen0_mem
  have hactS : openedActively preS = true :=
    htr.syn_requires_open (preS, .sent s0 ms) (by rw [hsplitS]; exact mem_prefixes_split_aux _ _ _) hinit
  have hopen_preS : preS.any Entry.openCall = true := by
    unfold openedActively at hactS
    rw [beq_iff_eq] at hactS
    obtain ⟨t0, c0, hm0, hf0⟩ := lastCall_some_aux hactS
    cases c0 <;> simp at hf0
    case openActive la br rt =>
      exact List.any_eq_true.mpr ⟨.user t0 (.openActive la br rt), hm0, rfl⟩
  rw [hsplitS]
  unfold openedActively at hactS ⊢
  rw [lastCall_append]
  cases hlc : lastCall (Entry.sent s0 ms :: mid) (fun c => match c with
    | .openActive .. => some true
    | .openPassive _ => some false
    | _ => none) with
  | none => exact hactS
  | some b =>
    cases b with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨t1, c1, hm1, hf1⟩ := lastCall_some_aux hlc
      cases c1 <;> simp at hf1
      case openPassive lp =>
        obtain ⟨mid1, mid2, hmid⟩ := List.append_of_mem hm1
        have htr_eq : tr = (preS ++ mid1) ++ Entry.user t1 (.openPassive lp) :: mid2 := by
          rw [hsplitS, hmid, ← List.append_assoc]
        have hnot_live : ¬ connectionLive a (preS ++ mid1) reopened = true :=
          htr.user_calls_state (preS ++ mid1, .user t1 (.openPassive lp))
            (by rw [htr_eq]; exact mem_prefixes_split_aux _ _ _)
        have hopen_mid : (preS ++ mid1).any Entry.openCall = true := by
          rw [List.any_append, hopen_preS]; rfl
        have hend_mid : ended (proj (preS ++ mid1)) = false := by
          have hp : proj tr = proj (preS ++ mid1) ++ proj (Entry.user t1 (.openPassive lp) :: mid2) := by
            rw [htr_eq, TcpLayerTopHandshakeSynSentAgreedUserCommon.proj_append]
          exact ended_append_false_left (hp ▸ hended)
        apply hnot_live
        unfold connectionLive
        simp [hopen_mid, hend_mid]

/-- A live endpoint log in `Phase.synSent` with `peerSyn = none` was opened actively
(`openedActively tr = true`): its sent initial `<SYN>` required `openedActively`
before it (`SynRequiresOpenOk`), and no `openPassive` can follow on a live log
(`UserCallsStateOk`). -/
theorem openedActively_of_phase_synSent {Secret M : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {cfg : EndpointConfig}
    {a : Agreed} {tr : List (Entry M)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hps : peerSyn (proj tr) = none)
    (hph : phase a (proj tr) = .synSent)
    (hended : ended (proj tr) = false) :
    openedActively tr = true := by
  have hev := htr.events_ok
  have hnp : NoProc (proj tr) := noProc_of_peerSyn_none hev hps
  have hne : ourSyns (proj tr) ≠ [] := by
    intro he
    unfold phase at hph
    simp [established, hps, he] at hph
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
  have hinit : s.isInitialSyn = true :=
    ourSyns_initial_of_noProc_aux net (cfgOf secret) a (proj tr) hev hnp s hs
  exact openedActively_of_sent_initialSyn htr hended hs hinit

/-- The endpoint log after a crossing `<SYN>` in SYN-SENT (sent or unsent),
under the `Agreed` the peer's SYN fixes. -/
theorem endpointTraceUntimed_crossingSyn {Secret M : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (cfg : EndpointConfig)
    (a a' : Agreed) (tr : List (Entry M)) (reopened : Bool) (x : Rx) (m : RecvMore)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hps : peerSyn (proj tr) = none)
    (hclk : a'.tsOk = true →
      (txs (proj tr)).any (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk (cfgOf secret).clock tolPpm (bytesSent (proj tr)) mslMs)
    (hph : phase a (proj tr) = .synSent ∨ activeOpening tr = true)
    (hended : ended (proj tr) = false)
    (hawait : awaitingRstClose (proj tr) = false)
    (hpab : pendingAbort a (proj tr) = false)
    (hnab : tr.any Entry.abortCall = false)
    (hflt : (sndState a (proj tr)).iss.isSome = true →
      ((sndState a (proj tr)).nxt - (sndState a (proj tr)).una).toNat ≤ 2147483648)
    (ht : ∀ e ∈ tr, e.time ≤ x.t)
    (hact : x.d.action = .process)
    (hact_open : x.d.activeOpen = true)
    (hreopen : x.d.reopen = false)
    (hchallenge : ChallengeArrivalOk (cfgOf secret) cfg a' tr x)
    (hinit : x.seg.isInitialSyn = true)
    (hloc : m.localAddress = net.localAddress)
    (hrr : x.arrival.returnRoute = none)
    (hports : ConnectionPortsOk (proj tr ++ [.received x]))
    (hcap : ∀ cap, (cfgOf secret).maxSndWndCap = some cap →
      (sndState a' (proj tr ++ [.received x])).maxWnd ≤ cap)
    (hag : AgreedOk net.version (cfgOf secret).rcvShiftWanted (proj tr ++ [.received x]) a')
    (hrecv : RecvOk net (cfgOf secret) a' (proj tr) x) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a' (tr ++ [.received x m]) reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a' (tr ++ [.received x m]) reopened (cookie := cookie) := by
  have hnp : NoProc (proj tr) := noProc_of_peerSyn_none htr.events_ok hps
  obtain ⟨htr', hno'⟩ :=
    endpointTraceUntimed_agreed_of_peerSyn_none cfgOf secret net tolPpm cfg a a' reopened htr hno hps hclk
  have hsnd : sndState a' (proj tr) = sndState a (proj tr) := sndState_agreed_noProc a' a _ hnp
  have hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a' (proj tr ++ [.received x]) :=
    validTraceUntimed_snoc_rx cfgOf secret net tolPpm a' (proj tr) x htr'.2.2.2.2.1
      (TcpLayerTopHandshakeReclaim.entry_time_le_of_proj ht)
      hended hawait (by rw [pendingAbort_agreed a' a hnp]; exact hpab) (lastAck_false a' hnp)
      (timeWait_false a' hnp) hports hcap hag hrecv
  have hsi := sndState_snoc_initialSyn a' (proj tr) x hinit
  have hsyn_req :
      (phase a' (proj tr) = .start → x.d.action = .process →
        listening tr = true ∨ (reopened = true ∧ tr.all Entry.setting = true) ∨
        activeOpening tr = true) ∧
      ((peerSyn (proj tr)).isNone = true → x.seg.isSyn = true → x.d.action = .process →
        x.d.activeOpen = openedActively tr ∧ x.d.reopen = (reopened && tr.all Entry.setting)) := by
    rcases hph with hss | hao
    · have hop := openedActively_of_phase_synSent htr hps hss hended
      exact ⟨fun hstart _ => (by rw [phase_agreed a' a hnp, hss] at hstart; cases hstart),
        fun _ _ _ => ⟨hact_open.trans hop.symm, by
          rw [hreopen, TcpLayerTopCloseArriveReopenRfc.not_all_settings_of_openedActively hop,
            Bool.and_false]⟩⟩
    · have hop : openedActively tr = true := by
        unfold activeOpening at hao
        simp only [Bool.and_eq_true] at hao
        exact hao.1.1.1
      exact ⟨fun _ _ => Or.inr (Or.inr hao), fun _ _ _ => ⟨hact_open.trans hop.symm, by
        rw [hreopen, TcpLayerTopCloseArriveReopenRfc.not_all_settings_of_openedActively hop,
          Bool.and_false]⟩⟩
  exact endpointTraceUntimed_preEst_rx_stayLive cfgOf secret net tolPpm cfg a' tr reopened x m
    htr' hno' hchallenge ht (established_false a' hnp) (timeWait_false a' hnp)
    (established_snoc_initialSyn a' hnp x hinit)
    (TcpProtoSpec.SendStream.ourFinSeq_none_of_peerSyn_none htr'.events_ok
      (by rw [hps]; rfl))
    hsyn_req (fun _ _ hr => by rw [hact] at hr; cases hr) hnab hsi.1
    (fun y hy => by
      rw [hsi.1]
      exact lt32_una_false_of_outstanding _ y (by rw [hsnd]; exact hflt) hy)
    hloc hrr (by rw [hact]; decide) hvalid'

end TcpLayerTopHandshakeSynSentSynTrace
