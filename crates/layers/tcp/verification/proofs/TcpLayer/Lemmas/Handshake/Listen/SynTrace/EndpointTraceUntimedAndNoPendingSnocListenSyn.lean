import TcpSegment
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.Trace.CopyIntoFreePreservesLive
import TcpLayer.Lemmas.Log.ProbeTimedOut

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeListenSynTrace

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! # Phase 1 (`Handshake`): `Listen + SYN → SynReceived` trace, `HostReads`, and `accept_syn_full_spec`

Pure RFC & Aeneas building blocks for `arrive_transport_listen_syn`:
* `ListenClean`: cleanliness of a `.Listen` incarnation (`inc.proto = []`, only passive-open /
  status / setting / non-open refused entries, `x.pair = none` on current incarnation's own events).
* `hostReads_snoc_listen_syn`: updates `cs nm = init ++ [inc]` to
  `init ++ [{ inc with pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] }]`
  preserving `HostReads`.
* `endpointTraceUntimed_and_noPending_snoc_listen_syn`: proves `EndpointTraceUntimed` and
  `NoPendingEndpointObligations` on `entries inc.log ++ [.received rx more]`.
* `accept_syn_full_spec`: exact post-state of `user.Conn.accept_syn` on a `.Listen` row
  (`ColdMaskSound`, `RttProofs`, `CongestionWf`, `agreed`, `ts_recent`, `last_ack_sent`, `recv.edge`,
  `timers`, `idle`, and preserved settings).
-/

/-! ## `ListenClean` (aligned with `RowMatchesInc.listen_sync`) -/

def ListenEntryOk {M : Type} (bound : conn.Bound) : Entry M → Prop
  | .user _ c =>
    match c with
    | .openPassive la => la = boundToAddr bound
    | .receive [] => True
    | .status => True
    | call => call.isSetting = true
  | .refused _ c _ =>
    match c with
    | .openActive .. => False
    | _ => True
  | _ => False

def ListenClean (l : List (CallsEv Msg)) (nm : Nat) (bound : conn.Bound) (inc : Inc Msg) : Prop :=
  inc.proto = [] ∧
  (∀ e ∈ inc.own, e.addressed = false ∧ e.ends = none) ∧
  (∀ e ∈ entries inc.log, ListenEntryOk bound e) ∧
  (∀ x ∈ (subLog nm (toHostLog l)).drop ((subLog nm (toHostLog l)).length - inc.own.length),
    x.pair = none)

private theorem r2Ok_of_noSend_noExpiry {Message : Type} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} (noSend : ∀ (i : Nat) (x : Tx) (m : SendMore), tr[i]? ≠ some (Entry.sent x m))
    (noTimer : ∀ (i t : Nat), tr[i]? ≠ some (Entry.timerExpired t))
    (noProbe : ∀ (i t : Nat), tr[i]? ≠ some (Entry.probeExpired t)) : R2Ok cfg a tr := by
  refine ⟨fun i x m present => absurd present (noSend i x m),
    fun i t present => absurd present (noTimer i t), ?_,
    fun j z n present => absurd present (noSend j z n),
    fun i t timeout => timeout.expired.elim (absurd · (noTimer i t)) (absurd · (noProbe i t))⟩
  rintro ⟨p, e⟩ member
  obtain ⟨i, _, _, present⟩ := prefixes_take_sub member
  cases e with
  | sent x m => exact (noSend i x m present).elim
  | _ => trivial

/-- Listener reads return no octets, including successful empty reads. -/
theorem receivedStream_nil_of_listenClean {M : Type} {bound : conn.Bound}
    {tr : List (Entry M)} (clean : ∀ e ∈ tr, ListenEntryOk bound e) :
    receivedStream tr = [] := by
  induction tr with
  | nil => rfl
  | cons e rest ih =>
    have allowed := clean e List.mem_cons_self
    have tail := ih (fun x hx => clean x (List.mem_cons_of_mem _ hx))
    cases e with
    | user t call =>
      cases call with
      | receive data =>
        cases data with
        | nil => simpa [receivedStream] using tail
        | cons _ _ => simp [ListenEntryOk, UserCall.isSetting] at allowed
      | _ => simpa only [receivedStream, List.filterMap_cons] using tail
    | _ => simpa only [receivedStream, List.filterMap_cons] using tail

theorem openedActively_false_of_listenClean {M : Type} {bound : conn.Bound} {tr : List (Entry M)}
    (h : ∀ e ∈ tr, ListenEntryOk bound e) :
    openedActively tr = false := by
  unfold openedActively
  apply beq_false_of_ne
  intro htrue
  unfold lastCall at htrue
  have hmem : true ∈ (tr).reverse.filterMap (fun e => match e with
      | .user _ c => match c with
          | .openActive .. => some true
          | .openPassive _ => some false
          | _ => none
      | _ => none) := List.mem_of_head? htrue
  obtain ⟨e, he_rev, he_eq⟩ := List.mem_filterMap.mp hmem
  have hok := h e (List.mem_reverse.mp he_rev)
  cases e with
  | user _ uc => cases uc <;> simp [ListenEntryOk, UserCall.isSetting] at hok he_eq
  | _ => simp at he_eq

/-- A checked listener prefix can be interpreted with a different local
configuration, network and agreement when its empty protocol trace is
valid there and the endpoint timestamp policy still matches. -/
theorem endpointTraceUntimed_and_noPending_of_listen_prefix     {OldSecret Secret M : Type}
    (oldCfgOf : OldSecret → LocalConfig) (oldSecret : OldSecret)
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (oldNet net : TcpProtoSpec.Network) (oldAgreed a : Agreed)
    (cfg : EndpointConfig) (bound : conn.Bound) (tr : List (Entry M))
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie₀ cookie : Bool}
    (checked : EndpointTraceUntimed oldCfgOf oldSecret oldNet 0 cfg oldAgreed tr false staleOffer handedOff cookie₀)
    (emptyProto : proj tr = [])
    (clean : ∀ e ∈ tr, ListenEntryOk bound e)
    (valid : ValidTraceUntimed cfgOf secret net 0 a [])
    (timestamps : (cfgOf secret).timestampsForNew = cfg.timestampsForNew)
    (localBound : ∀ address, boundToAddr bound = some address → net.localAddress = address) :
    EndpointTraceUntimed cfgOf secret net 0 cfg a tr false (cookie := cookie) ∧
    NoPendingEndpointObligations cfg a tr false (cookie := cookie) := by
  have allowedAt : ∀ (i : Nat) (e : Entry M), tr[i]? = some e → ListenEntryOk bound e :=
    fun _ e present => clean e (List.mem_of_getElem? present)
  have allowedPrefix : ∀ pe ∈ prefixes tr, ListenEntryOk bound pe.2 := by
    intro pe member
    obtain ⟨_, _, _, present⟩ := prefixes_take_sub member
    exact allowedAt _ _ present
  have emptyPrefix : ∀ pe ∈ prefixes tr, proj pe.1 = [] := by
    intro pe member
    obtain ⟨k, _, prefixEq, _⟩ := prefixes_take_sub member
    rw [prefixEq]
    exact proj_take_nil emptyProto k
  have readPrefix : ∀ pe ∈ prefixes tr, receivedStream pe.1 = [] := by
    intro pe member
    obtain ⟨_, _, prefixEq, _⟩ := prefixes_take_sub member
    apply receivedStream_nil_of_listenClean
    rw [prefixEq]
    exact fun e present => clean e (List.mem_of_mem_take present)
  have noReceived : ∀ (i : Nat) (x : Rx) (m : RecvMore),
      tr[i]? ≠ some (Entry.received x m : Entry M) := by
    intro i x m present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noSent : ∀ (i : Nat) (x : Tx) (m : SendMore),
      tr[i]? ≠ some (Entry.sent x m : Entry M) := by
    intro i x m present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noRtt : ∀ (i : Nat) t r, tr[i]? ≠ some (Entry.rtt t r : Entry M) := by
    intro i t r present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noTimer : ∀ (i : Nat) t, tr[i]? ≠ some (Entry.timerExpired t : Entry M) := by
    intro i t present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noProbe : ∀ (i : Nat) t, tr[i]? ≠ some (Entry.probeExpired t : Entry M) := by
    intro i t present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noWire : ∀ (i : Nat) w, tr[i]? ≠ some (Entry.wire w : Entry M) := by
    intro i w present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noReport : ∀ (i : Nat) t r, tr[i]? ≠ some (Entry.report t r : Entry M) := by
    intro i t r present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noIcmp : ∀ (i : Nat) t problem, tr[i]? ≠ some (Entry.icmp t problem : Entry M) := by
    intro i t problem present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noLoss : ∀ (i : Nat) t y, tr[i]? ≠ some (Entry.lossDetected t y : Entry M) := by
    intro i t y present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noCongestion : ∀ (i : Nat) t c, tr[i]? ≠ some (Entry.congestion t c : Entry M) := by
    intro i t c present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noClose : ∀ (i : Nat) t, tr[i]? ≠ some (Entry.user t .close : Entry M) := by
    intro i t present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noRefusedActive : ∀ (i : Nat) t l b r why,
      tr[i]? ≠ some (Entry.refused t (.openActive l b r) why : Entry M) := by
    intro i t l b r why present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have oldCalls := checked.user_calls_state
  have oldRefusals := checked.refused
  constructor
  · refine ⟨checked.1, checked.2.1, checked.2.2.1, timestamps,
      by rw [emptyProto]; exact valid,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · constructor <;>
      · rintro ⟨p, e⟩ member
        have allowed := allowedPrefix (p, e) member
        cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · intro i j t _ present; exact absurd present (noTimer i t)
    · intro i t r present; exact absurd present (noRtt i t r)
    · intro i j s n x m _ _ present; exact absurd present (noSent i s n)
    · exact ⟨fun i j x m z n y _ present => absurd present (noSent i x m),
        fun i j x m z n _ present => absurd present (noSent i x m)⟩
    · exact r2Ok_of_noSend_noExpiry noSent noTimer noProbe
    · intro i t c _ present; exact absurd present (noWire i (.closed t c))
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · refine ⟨?_, fun i t present => absurd present (noTimer i t),
        fun i x m _ _ _ _ _ _ j s n _ present => absurd present (noSent j s n),
        fun i t n present => absurd present (noWire i (.pathMtuReduced t n))⟩
      rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · intro i j s n x m _ present; exact absurd present (noSent i s n)
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · exact ⟨fun i x m present => absurd present (noReceived i x m),
        fun i x m present => absurd present (noReceived i x m)⟩
    · intro i x m pc present; exact absurd present (noReceived i x m)
    · exact ⟨fun i t c pc present => absurd present (noCongestion i t c),
        fun i t present => absurd present (noTimer i t),
        fun i x m pc present => absurd present (noReceived i x m),
        fun i t present => absurd present (noWire i (.cwndReduced t))⟩
    · intro i _
      exact ⟨fun x m present => absurd present (noReceived i x m),
        fun t c present => absurd present (noWire i (.closed t c))⟩
    · intro i x m present; exact absurd present (noReceived i x m)
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · intro i x m present; exact absurd present (noSent i x m)
    · intro pe member
      have previous := oldCalls pe member
      have allowed := allowedPrefix pe member
      have empty := emptyPrefix pe member
      have live : connectionLive a pe.1 false = connectionLive oldAgreed pe.1 false := by
        simp [connectionLive, empty]
      cases entryEq : pe.2 with
      | user t call =>
        rw [entryEq] at previous allowed
        dsimp only at previous ⊢
        rw [live]
        simp only [empty, peerFinSeq, receiveState, withPrefix, withPrefixAux] at previous ⊢
        cases call <;> simp [ListenEntryOk, UserCall.isSetting] at allowed <;> exact previous
      | _ => trivial
    · refine ⟨?_, fun i t c why present l b r callEq =>
        absurd (callEq ▸ present) (noRefusedActive i t l b r why)⟩
      intro i t call present
      have allowed := allowedAt i _ present
      refine ⟨?_, ?_, ?_⟩
      · intro address addressEq
        rcases addressEq with ⟨_, _, activeEq⟩ | passiveEq
        · rw [activeEq] at allowed; simp [ListenEntryOk, UserCall.isSetting] at allowed
        · rw [passiveEq] at allowed
          simp only [ListenEntryOk, UserCall.isSetting] at allowed
          refine ⟨localBound address allowed.symm, ?_, ?_⟩
          · intro x m member
            have bad := clean _ member
            simp [ListenEntryOk, UserCall.isSetting] at bad
          · intro x m member
            have bad := clean _ member
            simp [ListenEntryOk, UserCall.isSetting] at bad
      · intro b r activeEq; rw [activeEq] at allowed; simp [ListenEntryOk, UserCall.isSetting] at allowed
      · intro address b r activeEq; rw [activeEq] at allowed; simp [ListenEntryOk, UserCall.isSetting] at allowed
    · rintro _ ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · exact ⟨⟨fun i t c present => absurd present (noReport i t (.icmp false 4 c)),
        fun i t problem present => absurd present (noIcmp i t problem)⟩,
        fun i t problem present => absurd present (noIcmp i t problem),
        fun i _ _ present => absurd present (noWire i _)⟩
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · exact ⟨fun i t y present => absurd present (noLoss i t y),
        recoveryRoundOk_of_noSend a tr cfg.rto noSent,
        fun i x m present => absurd present (noReceived i x m),
        fun i x m present => absurd present (noReceived i x m),
        fun i j s n x m _ _ i' _ _ present => absurd present (noSent i' s n),
        fun i t y present => absurd present (noLoss i t y),
        fun i s n e r present => absurd present (noSent i s n)⟩
    · intro i j x m _ present; exact absurd present (noSent j x m)
    · intro x m member
      have bad := clean _ member
      simp [ListenEntryOk, UserCall.isSetting] at bad
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e with
      | user _ call => cases call <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
      | _ => simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · intro pe member abort
      obtain ⟨e, inPrefix, calledAbort⟩ := List.any_eq_true.mp abort
      obtain ⟨_, _, prefixEq, _⟩ := prefixes_take_sub member
      rw [prefixEq] at inPrefix
      have allowed := clean e (List.mem_of_mem_take inPrefix)
      cases e with
      | user _ call => cases call <;> simp [Entry.abortCall, ListenEntryOk, UserCall.isSetting] at calledAbort allowed
      | _ => simp [Entry.abortCall, ListenEntryOk, UserCall.isSetting] at calledAbort allowed
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      have unread := readPrefix (p, e) member
      cases e with
      | user _ call =>
        cases call with
        | receive data =>
          cases data with
          | nil => simp [unread]
          | cons _ _ => simp [ListenEntryOk, UserCall.isSetting] at allowed
        | _ => trivial
      | _ => trivial
    · intro i t present; exact absurd present (noWire i (.closed t .abort))
    · intro pe member
      have previous := oldRefusals pe member
      have allowed := allowedPrefix pe member
      have empty := emptyPrefix pe member
      have live : connectionLive a pe.1 false = connectionLive oldAgreed pe.1 false := by
        simp [connectionLive, empty]
      have notHeld : heldAfterEnd pe.1 = false := by simp [heldAfterEnd, empty, ended, withPrefix, withPrefixAux]
      cases entryEq : pe.2 with
      | refused t call reason =>
        rw [entryEq] at previous allowed
        dsimp only at previous ⊢
        rw [live]
        rw [empty] at previous ⊢
        cases reason <;> cases call <;> simp [ListenEntryOk, UserCall.isSetting] at allowed <;>
          (simp [NothingLeft, EndReportOk, notHeld, allReceived, empty, peerFinSeq, receiveState, rcvdData, withPrefix, withPrefixAux] at previous ⊢;
            try exact previous)
      | _ => trivial
    · exact ⟨fun i t present => absurd present (noWire i (.closed t .userClose)),
        fun i t present => absurd present (noClose i t)⟩
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · exact ⟨fun i t present => present.elim (absurd · (noTimer i t)) (absurd · (noProbe i t)),
        fun i t present => absurd present (noWire i (.closed t .timeout))⟩
    · intro i t r present; exact absurd present (noReport i t r)
    · exact ⟨fun i x m present => absurd present (noSent i x m),
        fun i x m present => absurd present (noReceived i x m)⟩
    · intro i x m present; exact absurd present (noReceived i x m)
    · refine ⟨?_, fun i t present => absurd present (noWire i (.closed t .orphanExpired))⟩
      intro _ _ _ pe member
      have allowed := allowedPrefix pe member
      cases event : pe.2 <;> simp [event, ListenEntryOk] at allowed ⊢
  · exact ⟨fun i x m present => absurd present (noReceived i x m),
      fun i t c present => absurd present (noWire i (.closed t c)),
      fun i x m present => absurd present (noReceived i x m),
      fun i t problem present => absurd present (noIcmp i t problem),
      fun i t present => absurd present (noClose i t),
      fun i t present => absurd present (noTimer i t),
      fun i t timeout => timeout.expired.elim (absurd · (noTimer i t)) (absurd · (noProbe i t)),
      fun i t y present => absurd present (noLoss i t y),
      fun i x m present => absurd present (noReceived i x m),
      fun i t y present => absurd present (noLoss i t y),
      fun i j s n x m _ present => absurd present (noSent i s n),
      fun i t present => present.elim (absurd · (noTimer i t)) (absurd · (noProbe i t)),
      fun i t present => absurd present (noWire i (.closed t .timeout))⟩

#print axioms endpointTraceUntimed_and_noPending_of_listen_prefix

theorem endpointTraceUntimed_and_noPending_snoc_listen_syn     (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (net_old net' : TcpProtoSpec.Network) (a_old a' : Agreed)
    (bound : conn.Bound) (tr : List (Entry Msg)) (rx : Rx) (more : RecvMore)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr_old : EndpointTraceUntimed (tcpLocalConfigOf receiveBytes deviceMtu) key net_old 0 tcpEndpointConfig a_old tr false
      staleOffer handedOff cookie)
    (hproj : proj tr = [])
    (hlisten : listening tr = true)
    (hent_ok : ∀ e ∈ tr, ListenEntryOk bound e)
    (ht_le : ∀ e ∈ tr, e.time ≤ rx.t)
    (hloc_bound : ∀ l, boundToAddr bound = some l → net'.localAddress = l)
    (hmore_loc : more.localAddress = net'.localAddress)
    (hret_route : rx.arrival.returnRoute = none)
    (hact : rx.d.action = .process) (hq : rx.d.queued = [])
    (hver : rx.d.verdict = .accept) (hinv : rx.d.invalidate = false)
    (hiw : rx.d.inWindow = true) (hrtt : rx.d.rttSampleTicks = none)
    (hre : rx.d.rstEcho = none) (hce : rx.d.ceHonored = false)
    (hpassive : rx.d.activeOpen = false) (hnoReopen : rx.d.reopen = false)
    (hsyn : rx.seg.header.flags.syn = true) (hrst : rx.seg.header.flags.rst = false)
    (hack : rx.seg.header.flags.ack = false)
    (hrec : Received net' rx.bytes (.accept rx.seg))
    (hdisc : discardsSyn rx.arrival = false)
    (hloc_grp : net'.localGroup = false)
    (hmss : SendMss net'.version rx.seg a'.sendMss)
    (hts_opt : OptionChoice (rx.seg.tsValues.map Prod.fst) rx.d.tsVal)
    (challenge : ChallengeArrivalOk (tcpLocalConfigOf receiveBytes deviceMtu key) tcpEndpointConfig a' tr rx) :
    EndpointTraceUntimed (tcpLocalConfigOf receiveBytes deviceMtu) key net' 0 tcpEndpointConfig a'
      (tr ++ [.received rx more]) false (cookie := cookie) ∧
    NoPendingEndpointObligations tcpEndpointConfig a' (tr ++ [.received rx more]) false (cookie := cookie) := by
  let tr' : List (Entry Msg) := tr ++ [.received rx more]
  have hproj' : proj tr' = [.received rx] := by
    dsimp only [tr']; rw [proj_append_entry, hproj, List.nil_append]; rfl
  have hvt' := validTraceUntimed_listen_syn (deviceMtu := deviceMtu) receiveBytes key net' a' rx
    hact hq hver hinv hiw hrtt hre hce hsyn hrst hack hrec hdisc hloc_grp hmss hts_opt
  -- Listener entries exclude protocol activity and nonempty user reads.
  have hno_in_tr : ∀ e ∈ tr, ListenEntryOk bound e := hent_ok
  have hget_tr' : ∀ i e, tr'[i]? = some e → (i < tr.length ∧ tr[i]? = some e ∧ ListenEntryOk bound e) ∨ (i = tr.length ∧ e = .received rx more) := by
    intro i e hi
    by_cases hlt : i < tr.length
    · rw [List.getElem?_append_left hlt] at hi
      exact Or.inl ⟨hlt, hi, hno_in_tr e (List.mem_of_getElem? hi)⟩
    · have heq : i = tr.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [tr', List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
      exact Or.inr ⟨rfl, hi.symm⟩
  have hno_sent : ∀ i (x : Tx) (m : SendMore), tr'[i]? ≠ some (Entry.sent x m) := fun i x m hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_sent_mem : ∀ (x : Tx) (m : SendMore), Entry.sent x m ∉ tr' := fun x m hm => by
    obtain ⟨i, hi_lt, hi⟩ := List.getElem_of_mem hm
    exact hno_sent i x m (by rw [List.getElem?_eq_getElem hi_lt]; exact congrArg some hi)
  have hno_rtt : ∀ i t r, tr'[i]? ≠ some (Entry.rtt t r) := fun i t r hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_cong : ∀ i t c, tr'[i]? ≠ some (Entry.congestion t c) := fun i t c hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_rep : ∀ i t r, tr'[i]? ≠ some (Entry.report t r) := fun i t r hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_tmr : ∀ i t, tr'[i]? ≠ some (Entry.timerExpired t) := fun i t hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_probe : ∀ i t, tr'[i]? ≠ some (Entry.probeExpired t) := fun i t hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_loss : ∀ i t y, tr'[i]? ≠ some (Entry.lossDetected t y) := fun i t y hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_icmp : ∀ i t e, tr'[i]? ≠ some (Entry.icmp t e) := fun i t e hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_wire : ∀ i w, tr'[i]? ≠ some (Entry.wire w) := fun i w hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_close : ∀ i t, tr'[i]? ≠ some (Entry.user t .close) := fun i t hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_abort : ∀ i t, tr'[i]? ≠ some (Entry.user t .abort) := fun i t hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_openAct : ∀ i t l b r, tr'[i]? ≠ some (Entry.user t (.openActive l b r)) := fun i t l b r hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_refOpenAct : ∀ i t l b r e, tr'[i]? ≠ some (Entry.refused t (.openActive l b r) e) := fun i t l b r e hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hrx_only : ∀ i x m, tr'[i]? = some (Entry.received x m) → i = tr.length ∧ x = rx ∧ m = more := by
    intro i x m hi
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨hi_eq, heq⟩
    · simp [ListenEntryOk, UserCall.isSetting] at h
    · cases heq; exact ⟨hi_eq, rfl, rfl⟩
  have hest_f : established a' [.received rx] = false := by
    simp [established, sndState, withPrefix, withPrefixAux, sndStep, SndState.init]
  have hloss_ep_none : ∀ k, k ≤ tr.length → (lossEpisode a' (tr.take k)).1 = none := by
    intro k _
    have hps_ok : ∀ pe ∈ prefixes (tr.take k), ListenEntryOk bound pe.2 := by
      intro pe hpe
      obtain ⟨j, _, -, hgj⟩ := prefixes_take_sub hpe
      exact hent_ok pe.2 (List.mem_of_mem_take (List.mem_of_getElem? hgj))
    unfold lossEpisode
    generalize prefixes (tr.take k) = ps at hps_ok ⊢
    induction ps with
    | nil => rfl
    | cons pe rest ih =>
      have hpe := hps_ok pe (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, ListenEntryOk bound q.2 := fun q hq => hps_ok q (List.mem_cons_of_mem _ hq)
      simp only [List.foldl_cons]
      cases hpe2 : pe.2 with
      | user _ _ => exact ih hrest
      | refused _ _ _ => exact ih hrest
      | _ => rw [hpe2] at hpe; simp [ListenEntryOk, UserCall.isSetting] at hpe
  -- Helper: any prefix `pe ∈ prefixes tr'` has `pe.2` in `tr` (satisfying `ListenEntryOk`) or `pe = (tr, .received rx more)`!
  have hpe_cases : ∀ pe ∈ prefixes tr', (pe ∈ prefixes tr ∧ ListenEntryOk bound pe.2) ∨ pe = (tr, .received rx more) := by
    intro pe hpe
    rcases mem_prefixes_snoc hpe with h1 | h2
    · obtain ⟨k, _, -, hgk⟩ := prefixes_take_sub h1
      exact Or.inl ⟨h1, hent_ok pe.2 (List.mem_of_getElem? hgk)⟩
    · exact Or.inr h2
  -- Extract `UserCallsStateOk` and `RefusedOk` from `htr_old` (unchanged when `proj pe.1 = []` and `reopened = false`!)
  have huc_old := htr_old.user_calls_state
  have href_old := htr_old.refused
  constructor
  -- Part 1: `EndpointTraceUntimed`
  · refine ⟨?_, ?_, tcpEndpointConfig_valid, rfl, by rw [hproj']; exact hvt',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    -- ShapeOk
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact htr_old.1 e h1
      · rw [List.mem_singleton] at h2; subst h2; trivial
    -- EntryTimesOk
    · intro i j hij x y hx hy
      rcases hget_tr' i x hx with ⟨hi_lt, hx', _⟩ | ⟨hi_eq, rfl⟩
      · rcases hget_tr' j y hy with ⟨hj_lt, hy', _⟩ | ⟨_, rfl⟩
        · exact htr_old.2.1 i j hij x y hx' hy'
        · exact ht_le x (List.mem_of_getElem? hx')
      · rcases hget_tr' j y hy with ⟨hj_lt, _, _⟩ | ⟨hj_eq, _⟩ <;> omega
    -- 1. RttClearOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 2. RetransmitTimingOk and TimerExpiryOk
    · constructor <;>
      · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
        · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
        · cases h; trivial
    -- 3. TimeoutResendOk
    · intro i j t0 _ hi; exact absurd hi (hno_tmr i t0)
    -- 4. RttSamplesOk
    · intro k t0 r hk; exact absurd hk (hno_rtt k t0 r)
    -- 5. RttPerRttOk
    · intro i j s n x m _ _ hi; exact absurd hi (hno_sent i s n)
    -- 6. R1Ok
    · exact ⟨fun i j x m z n y _ hi => absurd hi (hno_sent i x m),
        fun i j x m z n _ hi => absurd hi (hno_sent i x m)⟩
    -- 7. R2Ok
    · exact r2Ok_of_noSend_noExpiry hno_sent hno_tmr hno_probe
    -- 8. TimeoutCloseOk
    · intro i t0 c _ hi; exact absurd hi (hno_wire i (.closed t0 c))
    -- 9. KeepAliveOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 10. CongestionRecordsOk
    · refine ⟨fun pe hpe => by
          rcases pe with ⟨p, e⟩
          rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
          · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
          · cases h; trivial,
        fun i t0 hi => absurd hi (hno_tmr i t0),
        fun i x m _ _ _ _ _ _ j s n _ hj => absurd hj (hno_sent j s n),
        fun i t n present => absurd present (hno_wire i (.pathMtuReduced t n))⟩
    -- 11. CaPerRttOk
    · intro i j s n x m _ hi; exact absurd hi (hno_sent i s n)
    -- 12. CwndBoundOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 13. EceTimerOk
    · refine ⟨fun i x m _ _ _ _ _ _ _ _ j s n _ hj => absurd hj (hno_sent j s n),
        fun _ _ _ _ _ _ _ _ _ _ _ k t0 _ hk => ?_⟩
      obtain ⟨e, he, expiry⟩ := Option.bind_eq_some_iff.mp hk
      rcases hget_tr' k e he with ⟨_, _, allowed⟩ | ⟨_, rfl⟩
      · cases e <;> simp [Entry.ecnHoldExpiry?, ListenEntryOk, UserCall.isSetting] at expiry allowed
      · cases expiry
    -- 14. EcnResponseOk
    · intro i x m pc _ _ _ _ _ _ _ j s n _ hj; exact absurd hj (hno_sent j s n)
    -- 15. CwndReducedOk
    · refine ⟨fun i t0 c pc hi => absurd hi (hno_cong i t0 c),
        fun i t0 hi => absurd hi (hno_tmr i t0),
        fun i x m pc _ _ _ _ _ _ _ _ _ j s n _ hj => absurd hj (hno_sent j s n),
        fun i t0 hi => absurd hi (hno_wire i (.cwndReduced t0))⟩
    -- 16. CloseReportOk
    · intro i hi
      refine ⟨fun x m hx => ?_, fun t0 c hc => absurd hc (hno_wire i (.closed t0 c))⟩
      obtain ⟨_, rfl, _⟩ := hrx_only i x m hx
      intro hreset; rw [hact] at hreset; cases hreset
    -- 17. UrgentReportOk
    · intro i x m hx _ _ p hest
      obtain ⟨hi_eq, rfl, rfl⟩ := hrx_only i x m hx
      subst hi_eq
      simp only [p, List.take_append_of_le_length (Nat.le_refl _), List.take_length, hproj,
        List.nil_append] at hest
      exact (phase_ne_synchronized_of_no_fin hest_f rfl hest).elim
    -- 18. SendUrgentOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 19. WindowUpdateBackedOk
    · intro i x m hi; exact absurd hi (hno_sent i x m)
    -- 20. UserCallsStateOk
    · intro pe hpe
      rcases hpe_cases pe hpe with ⟨h1, hok⟩ | h2
      · have h0 := huc_old pe h1
        obtain ⟨k, _, hp_eq, _⟩ := prefixes_take_sub h1
        have hp_nil : proj pe.1 = [] := by rw [hp_eq]; exact proj_take_nil hproj k
        have hcl_eq : connectionLive a' pe.1 false = connectionLive a_old pe.1 false := by
          simp [connectionLive, hp_nil]
        cases hpe2 : pe.2 with
        | user t0 uc =>
          rw [hpe2] at h0 hok
          dsimp only at h0 ⊢
          rw [hcl_eq]
          simp only [hp_nil, peerFinSeq, receiveState, withPrefix, withPrefixAux] at h0 ⊢
          cases uc <;> simp [ListenEntryOk, UserCall.isSetting] at hok <;> exact h0
        | _ => trivial
      · rw [h2]; trivial
    -- 21. OpenOk
    · refine ⟨fun i t0 c hi => ?_, fun i t0 c e hi l b r hca => absurd (hca ▸ hi) (hno_refOpenAct i t0 l b r e)⟩
      rcases hget_tr' i _ hi with ⟨_, _, hok⟩ | ⟨_, h⟩
      · refine ⟨fun l hl => ?_, fun b r hca => by rw [hca] at hok; simp [ListenEntryOk, UserCall.isSetting] at hok,
          fun l b r hca => by rw [hca] at hok; simp [ListenEntryOk, UserCall.isSetting] at hok⟩
        rcases hl with ⟨_, _, hca⟩ | hcp
        · rw [hca] at hok; simp [ListenEntryOk, UserCall.isSetting] at hok
        · rw [hcp] at hok; simp only [ListenEntryOk, UserCall.isSetting] at hok
          refine ⟨hloc_bound l hok.symm, fun x m hm => absurd hm (hno_sent_mem x m), fun x m hm => ?_⟩
          rcases List.mem_append.mp hm with h1 | h2
          · exact False.elim (by have := hent_ok _ h1; simp [ListenEntryOk, UserCall.isSetting] at this)
          · rw [List.mem_singleton] at h2; cases h2; rw [hmore_loc, hloc_bound l hok.symm]
      · cases h
    -- 22. PushOk
    · rintro _ ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 23. IcmpOk
    · exact ⟨⟨fun i t0 c hi => absurd hi (hno_rep i t0 (.icmp false 4 c)),
        fun i t0 e hi => absurd hi (hno_icmp i t0 e)⟩,
        fun i t0 e hi => absurd hi (hno_icmp i t0 e),
        fun i _ _ hi => absurd hi (hno_wire i _)⟩
    -- 24. IpFieldsOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 25. LossRecoveryOk
    · refine ⟨fun i t0 y hi => absurd hi (hno_loss i t0 y),
        recoveryRoundOk_of_noSend a' tr' tcpEndpointConfig.rto hno_sent,
        fun i x m hi hrep => ?_,
        fun i x m hi hrep => ?_,
        fun i j s n x m _ _ i' _ _ hi' => absurd hi' (hno_sent i' s n),
        fun i t0 y hi => absurd hi (hno_loss i t0 y),
        fun i s n e r hi => absurd hi (hno_sent i s n)⟩
      · obtain ⟨hi_eq, rfl, rfl⟩ := hrx_only i x m hi
        rw [hi_eq, List.take_append_of_le_length (Nat.le_refl _)] at hrep
        unfold repairs at hrep
        rw [show (lossEpisode a' (tr.take tr.length)).1 = none from hloss_ep_none tr.length (Nat.le_refl _)] at hrep
        cases hrep
      · obtain ⟨hi_eq, rfl, rfl⟩ := hrx_only i x m hi
        rw [hi_eq, List.take_append_of_le_length (Nat.le_refl _)] at hrep
        unfold repairs at hrep
        rw [show (lossEpisode a' (tr.take tr.length)).1 = none from hloss_ep_none tr.length (Nat.le_refl _)] at hrep
        cases hrep
    -- 26. LocalAddressOk
    · intro i j x m _ hj; exact absurd hj (hno_sent j x m)
    -- 27. ReturnRouteFromOptionOk
    · intro x m hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact False.elim (by have := hent_ok _ h1; simp [ListenEntryOk, UserCall.isSetting] at this)
      · rw [List.mem_singleton] at h2; cases h2; simp [hret_route]
    -- 28. SendDataOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 29. SendAfterCloseOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e with
        | user _ uc => cases uc <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
        | _ => simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 30. FinAfterCloseOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 31. AbortCallOk
    · intro pe hpe hab
      obtain ⟨e, he_mem, he_ab⟩ := List.any_eq_true.mp hab
      have he_in_tr : e ∈ tr := by
        rcases hpe_cases pe hpe with ⟨h1, _⟩ | h2
        · obtain ⟨k, _, hp_eq, _⟩ := prefixes_take_sub h1
          rw [hp_eq] at he_mem; exact List.mem_of_mem_take he_mem
        · rw [h2] at he_mem; exact he_mem
      have hok := hent_ok e he_in_tr
      cases e with
      | user _ uc => cases uc <;> simp [Entry.abortCall, ListenEntryOk, UserCall.isSetting] at he_ab hok
      | _ => simp [Entry.abortCall, ListenEntryOk, UserCall.isSetting] at he_ab hok
    -- 32. ReceiveDataOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨oldPrefix, h⟩ | h
      · cases e with
        | user t uc =>
          cases uc with
          | receive data =>
            cases data with
            | nil =>
              obtain ⟨k, _, prefixEq, _⟩ := prefixes_take_sub oldPrefix
              have cleanPrefix : ∀ x ∈ p, ListenEntryOk bound x := by
                rw [prefixEq]
                intro x member
                exact hent_ok x (List.mem_of_mem_take member)
              have noRead := receivedStream_nil_of_listenClean cleanPrefix
              simp [noRead]
            | cons _ _ => simp [ListenEntryOk, UserCall.isSetting] at h
          | _ => trivial
        | _ => simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 33. AbortCloseOk
    · intro i t0 hi; exact absurd hi (hno_wire i (.closed t0 .abort))
    -- 34. RefusedOk
    · intro pe hpe
      rcases hpe_cases pe hpe with ⟨h1, hok⟩ | h2
      · have h0 := href_old pe h1
        obtain ⟨k, _, hp_eq, _⟩ := prefixes_take_sub h1
        have hp_nil : proj pe.1 = [] := by rw [hp_eq]; exact proj_take_nil hproj k
        have hcl_eq : connectionLive a' pe.1 false = connectionLive a_old pe.1 false := by
          simp [connectionLive, hp_nil]
        have notHeld : heldAfterEnd pe.1 = false := by simp [heldAfterEnd, hp_nil, ended, withPrefix, withPrefixAux]
        cases hpe2 : pe.2 with
        | refused t0 uc ec =>
          rw [hpe2] at h0 hok
          dsimp only at h0 ⊢
          rw [hcl_eq]
          rw [hp_nil] at h0 ⊢
          cases ec <;> cases uc <;> simp [ListenEntryOk, UserCall.isSetting] at hok <;>
            (simp [NothingLeft, EndReportOk, notHeld, allReceived, hp_nil, peerFinSeq, receiveState, rcvdData, withPrefix, withPrefixAux] at h0 ⊢; try exact h0)
        | _ => trivial
      · rw [h2]; trivial
    -- 35. CloseCallOk
    · refine ⟨fun i t0 hi => absurd hi (hno_wire i (.closed t0 .userClose)),
        fun i t0 hi => absurd hi (hno_close i t0)⟩
    -- 36. LossDetectedOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 37. SynRequiresOpenOk
    · rintro ⟨p, e⟩ hpe
      rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h
        refine ⟨fun _ _ => Or.inl hlisten, ?_⟩
        intro _ _ _
        rw [hpassive, openedActively_false_of_listenClean hent_ok, hnoReopen, Bool.false_and]
        exact ⟨rfl, rfl⟩
    -- 38. UserTimeoutOk
    · refine ⟨fun i t0 hi => hi.elim (absurd · (hno_tmr i t0)) (absurd · (hno_probe i t0)),
        fun i t0 hi => absurd hi (hno_wire i (.closed t0 .timeout))⟩
    -- 39. ReportSoundOk
    · intro i t0 r hi; exact absurd hi (hno_rep i t0 r)
    · refine ⟨fun i x m present => absurd present (hno_sent i x m), ?_⟩
      intro i x m present inTimeWait
      obtain ⟨rfl, rfl, rfl⟩ := hrx_only i x m present
      simp [tr', List.take_append_of_le_length, hproj, timeWait, ourFinSeq, peerFinSeq,
        receiveState, withPrefix, withPrefixAux, rxs, txs, hact] at inTimeWait
    · apply ChallengeThrottleOk.snoc
      · intro i x m present
        have allowed := hent_ok _ (List.mem_of_getElem? present)
        simp [ListenEntryOk] at allowed
      · intro x m same
        obtain ⟨rfl, rfl⟩ := Entry.received.inj same
        exact challenge
    · refine ⟨?_, fun i t present => absurd present (hno_wire i (.closed t .orphanExpired))⟩
      intro _ _ _ pe member
      rcases hpe_cases pe member with ⟨_, allowed⟩ | rfl
      · cases event : pe.2 <;> simp [event, ListenEntryOk] at allowed ⊢
      · trivial
  -- Part 2: `NoPendingEndpointObligations`
  · refine ⟨?_, fun i t0 c hi => absurd hi (hno_wire i (.closed t0 c)), ?_,
      fun i t0 e hi => absurd hi (hno_icmp i t0 e),
      fun i t0 hi => absurd hi (hno_close i t0),
      fun i t0 hi => absurd hi (hno_tmr i t0),
      fun i t0 hi => hi.expired.elim (absurd · (hno_tmr i t0)) (absurd · (hno_probe i t0)),
      fun i t0 y hi => absurd hi (hno_loss i t0 y),
      ?_,
      fun i t0 y hi => absurd hi (hno_loss i t0 y),
      fun i j s n x m _ hi => absurd hi (hno_sent i s n),
      fun i t0 hi => hi.elim (absurd · (hno_tmr i t0)) (absurd · (hno_probe i t0)),
      fun i t0 hi => absurd hi (hno_wire i (.closed t0 .timeout))⟩
    · intro i x m hx hreset
      obtain ⟨_, rfl, _⟩ := hrx_only i x m hx
      rw [hact] at hreset; cases hreset
    · intro i x m hx _ p hest
      obtain ⟨hi_eq, rfl, rfl⟩ := hrx_only i x m hx
      subst hi_eq
      simp only [p, List.take_append_of_le_length (Nat.le_refl _), List.take_length, hproj,
        List.nil_append] at hest
      exact (phase_ne_synchronized_of_no_fin hest_f rfl hest).elim
    · intro i x m hx hrep
      obtain ⟨hi_eq, rfl, rfl⟩ := hrx_only i x m hx
      rw [hi_eq, List.take_append_of_le_length (Nat.le_refl _)] at hrep
      unfold repairs at hrep
      rw [show (lossEpisode a' (tr.take tr.length)).1 = none from hloss_ep_none tr.length (Nat.le_refl _)] at hrep
      cases hrep

end TcpLayerTopHandshakeListenSynTrace
