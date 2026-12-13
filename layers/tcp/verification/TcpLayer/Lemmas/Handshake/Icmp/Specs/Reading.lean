import CodecMeaning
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
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Errored
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.PathMtuSpec
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Handshake.Icmp.Trace.EndpointTraceUntimedSnocIcmpClosedAbort
import TcpLayer.Lemmas.Handshake.Icmp.Trace.ValidTraceUntimedSnocClosedAbort
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Icmp.Reading

/-! # TcpLayerTopHandshakeIcmpSpecs: icmp_reading_spec, the Path MTU feedback and icmp_error_spec -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeIcmpTrace
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpSpecs

theorem icmp_reading_spec (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) :
    ∃ said, icmp.reading msg v6 = ok said ∧
      (said ≠ .Quench → !( !v6 && msg.kind.val == 4 ) = true) ∧
      (said = .Hard →
        (v6 = false ∧ msg.kind.val = 3 ∧ (msg.code.val = 2 ∨ msg.code.val = 3)) ∨
        (v6 = true ∧ msg.kind.val = 1 ∧ (msg.code.val = 1 ∨ msg.code.val = 4))) ∧
      (∀ mtu, said = .TooBig mtu →
        (v6 = true ∧ msg.kind.val = 2) ∨
        (v6 = false ∧ msg.kind.val = 3 ∧ msg.code.val = 4)) := by
  obtain ⟨said, run⟩ := TcpEffect.reading_answers msg v6
  refine ⟨said, (TcpEffect.reading_effect msg v6 said).mpr run, ?_, ?_, ?_⟩
  · intro notQuench
    match run with
    | .quench .. => exact False.elim (notQuench rfl)
    | .tooBigV4 (kind := kind) .. | .hardV4 (kind := kind) .. => simp [kind]
    | .softV4 (notQuench := kind) .. =>
      have notFour : msg.kind.val ≠ 4 := fun four => kind (UScalar.eq_of_val_eq four)
      simp [notFour]
    | .tooBigV6 .. | .hardV6 .. | .softV6 .. => rfl
  · intro hard
    subst said
    match run with
    | .hardV4 (kind := kind) (code := code) =>
      refine .inl ⟨rfl, by simp [kind], ?_⟩
      rcases code with two | three
      · exact .inl (by simp [two])
      · exact .inr (by simp [three])
    | .hardV6 (kind := kind) (code := code) =>
      refine .inr ⟨rfl, by simp [kind], ?_⟩
      rcases code with one | four
      · exact .inl (by simp [one])
      · exact .inr (by simp [four])
  · intro mtu tooBig
    subst said
    match run with
    | .tooBigV4 (kind := kind) (code := code) => exact .inr ⟨rfl, by simp [kind], by simp [code]⟩
    | .tooBigV6 (kind := kind) .. => exact .inl ⟨rfl, by simp [kind]⟩

/-- The MTU in the native reading equals the MTU in the received message. -/
theorem icmp_reading_mtu_wire
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (mtu : U32)
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu)) :
    mtu.val = if v6 then be32At (tcpErroredOf e).control.bytes 4
      else be16At (tcpErroredOf e).control.bytes 6 := by
  have octet (i : Nat) (bound : i < 4) :
      TcpEffect.restAt msg i = byteAt (tcpErroredOf e).control.bytes (4 + i) :=
    errored_message_rest_spec e msg message bounds i bound
  match (TcpEffect.reading_effect msg v6 (.TooBig mtu)).mp reading with
  | .tooBigV4 .. =>
    simp only [Bool.false_eq_true, ↓reduceIte, TcpEffect.mtuV4_val, octet 2 (by decide),
      octet 3 (by decide), be16At, Nat.reduceAdd, Nat.reducePow]
  | .tooBigV6 .. =>
    simp only [↓reduceIte, TcpEffect.mtuV6_val, octet 0 (by decide), octet 1 (by decide),
      octet 2 (by decide), octet 3 (by decide), be32At, be16At, Nat.reduceAdd]
    omega

/-- Match an explicit native MTU reading to the RFC transport limit. -/
theorem icmp_reading_explicit_path_feedback
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (mtu : U32)
    (a : Agreed) (pre : List Event) (current : Nat)
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu))
    (version : v6 = (tcpErroredOf e).ipv6)
    (protocol : (tcpErroredOf e).protocol = 6)
    (flight : (tcpErroredOf e).seqInFlight a pre = true)
    (nonzero : v6 = false → mtu.val ≠ 0) :
    (tcpErroredOf e).pathMtuFeedback a pre current =
      if (if v6 then 1280 else 68) ≤ mtu.val ∧ flooredLimit (mtu.val - (if v6 then 40 else 20)) < current then
        some (.explicit (flooredLimit (mtu.val - (if v6 then 40 else 20))))
      else none := by
  have length : 8 ≤ (tcpErroredOf e).control.bytes.length := by
    obtain ⟨header, packet⟩ := bounds
    have valid : e.start.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.length :=
      ⟨by omega, by simpa [Slice.length] using packet⟩
    unfold tcpErroredOf
    dsimp only
    rw [ite_eq_left valid]
    simp only [tcpOcts, List.length_map, List.slice, List.length_take, List.length_drop]
    exact Nat.le_min.mpr ⟨by omega, by omega⟩
  have wire := icmp_reading_mtu_wire e msg v6 mtu message bounds reading
  obtain ⟨checked, checkedRun, checkedTags⟩ := errored_message_spec e
  have checkedEq : checked = msg := TcpLayerScoreboard.ok_inj (checkedRun.symm.trans message)
  subst checked
  obtain ⟨nativeType, nativeCode⟩ := checkedTags ⟨by have := bounds.1; omega, bounds.2⟩
  obtain ⟨said, native, _, _, isMtu⟩ := icmp_reading_spec msg v6
  have kind := isMtu mtu (TcpLayerScoreboard.ok_inj (native.symm.trans reading))
  rcases kind with ⟨rfl, kind⟩ | ⟨rfl, kind, code⟩
  · have kindEq : (tcpErroredOf e).type = 2 := nativeType.symm.trans kind
    have versionEq := version.symm
    have wireEq : be32At (tcpErroredOf e).control.bytes 4 = mtu.val := wire.symm
    by_cases supported : 1280 ≤ mtu.val <;> by_cases lowers : flooredLimit (mtu.val - 40) < current <;>
      simp [IcmpError.pathMtuFeedback, protocol, length, flight, versionEq, kindEq, wireEq,
        guard, Option.bind, supported, lowers]
  · have kindEq : (tcpErroredOf e).type = 3 := nativeType.symm.trans kind
    have codeEq : (tcpErroredOf e).code = 4 := nativeCode.symm.trans code
    have versionEq := version.symm
    have wireEq : be16At (tcpErroredOf e).control.bytes 6 = mtu.val := wire.symm
    have positive := nonzero rfl
    by_cases supported : 68 ≤ mtu.val <;> by_cases lowers : flooredLimit (mtu.val - 20) < current <;>
      simp [IcmpError.pathMtuFeedback, protocol, length, flight, versionEq, kindEq, codeEq,
        wireEq, guard, Option.bind, positive, supported, lowers]

/-- A supported explicit reduction follows its quoted ICMP immediately. -/
theorem icmpPathMtuOk_append_explicit_reading {cfg : LocalConfig} {a : Agreed}
    {tr : List (Entry Msg)} (old : IcmpPathMtuOk cfg a tr) (t : Nat)
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (mtu : U32)
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu))
    (version : v6 = (tcpErroredOf e).ipv6)
    (protocol : (tcpErroredOf e).protocol = 6)
    (flight : (tcpErroredOf e).seqInFlight a (proj tr) = true)
    (floor : (if v6 then 1280 else 68) ≤ mtu.val)
    (decrease : flooredLimit (mtu.val - (if v6 then 40 else 20)) <
      pathLimit (cfg.pathVersion (if v6 then .v6 else .v4)) (proj tr)) :
    IcmpPathMtuOk cfg a
      (tr ++ [.icmp t (tcpErroredOf e), .wire (.pathMtuReduced t (flooredLimit (mtu.val - (if v6 then 40 else 20))))]) := by
  have nonzero : v6 = false → mtu.val ≠ 0 := by
    intro ipv4
    simp [ipv4] at floor
    omega
  apply icmpPathMtuOk_append_icmp old
  · intro i t' error entry
    cases i <;> cases entry
  · dsimp only
    rw [← version, icmp_reading_explicit_path_feedback e msg v6 mtu a (proj tr) _
      message bounds reading version protocol flight nonzero, ite_eq_left ⟨floor, decrease⟩]
    rfl

/-- A path reduction respects the connection's negotiated fields and its mandatory close rules. -/
theorem pathMtuReduced_eventOk (net : Network) (cfg : LocalConfig) (a : Agreed)
    (p : List Event) (t limit : Nat)
    (agreed : AgreedOk net.version cfg.rcvShiftWanted p a)
    (live : ended p = false)
    (reset : awaitingRstClose p = false)
    (abort : pendingAbort a p = false)
    (lastAck : lastAck a p = true → ourFinAcked a p = false)
    (timeWait : timeWait a p = true → t < twAnchor a p + 2 * mslMs)
    (bound : fixedHeaderLen ≤ limit ∧ limit ≤ maxSegmentLen net) :
    EventOk net cfg a (p, .pathMtuReduced t limit) := by
  let reduction : Event := .pathMtuReduced t limit
  have rx : rxs (p ++ [reduction]) = rxs p := by
    simp [rxs, List.filterMap_append, reduction, Event.rx?]
  have tx : txs (p ++ [reduction]) = txs p := by
    simp [txs, List.filterMap_append, reduction, Event.tx?]
  have ours : ourSyns (p ++ [reduction]) = ourSyns p := by
    simp [ourSyns, tx]
  have peer : peerSyn (p ++ [reduction]) = peerSyn p := by
    simp [peerSyn, rx]
  have peers : peerSyns (p ++ [reduction]) = peerSyns p := by
    simp [peerSyns, rx, TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.findSome?_append, reduction]
  have handshake : handshakeSeen (p ++ [reduction]) = handshakeSeen p := by
    simp [handshakeSeen, peer, ours]
  have crossed : crossingSyns (p ++ [reduction]) = crossingSyns p := by
    simp [crossingSyns, ours, rx]
  have scale : windowScaleSeen (p ++ [reduction]) = windowScaleSeen p := by
    simp [windowScaleSeen, ours, peers]
  have settled : crossingOptionsSettled (p ++ [reduction]) = crossingOptionsSettled p := by
    simp [crossingOptionsSettled, TcpProtoSpec.Progress.crossingAckSeen_snoc_other p reduction rfl rfl,
      ours, peers]
  have agreedAfter : AgreedOk net.version cfg.rcvShiftWanted (p ++ [reduction]) a := by
    unfold AgreedOk at agreed ⊢
    rw [peer, handshake, peers, ours, crossed, scale, settled]
    exact agreed
  refine ⟨agreedAfter, live, fun h => by simp [reset] at h, fun h => by simp [abort] at h,
    fun active acked => by simp [lastAck active] at acked, ?_, bound⟩
  intro active due
  exact (Nat.not_le_of_gt (timeWait active) due).elim

/-- A path reduction leaves the prior packets, clocks and ACK count intact. -/
theorem validTraceUntimed_append_icmp_path_reduction {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {tr : List (Entry M)} (t limit : Nat) (ie : IcmpError M)
    (before : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr))
    (time : ∀ ev ∈ proj tr, ev.time ≤ t)
    (next : EventOk net (cfgOf secret) a (proj tr, .pathMtuReduced t limit)) :
    ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)])) := by
  let p := proj tr
  let reduction : Event := .pathMtuReduced t limit
  change ValidTraceUntimed cfgOf secret net tolPpm a p at before
  have projection : proj (tr ++ [.icmp t ie, .wire reduction]) = p ++ [reduction] := by
    unfold proj p
    rw [List.filterMap_append]
    rfl
  change ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [.icmp t ie, .wire reduction]))
  rw [projection]
  have rx : rxs (p ++ [reduction]) = rxs p := by
    simp [rxs, List.filterMap_append, reduction, Event.rx?]
  have tx : txs (p ++ [reduction]) = txs p := by
    simp [txs, List.filterMap_append, reduction, Event.tx?]
  have send : sndState a (p ++ [reduction]) = sndState a p := by
    unfold sndState
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
    rfl
  have acks : acksSpent a (p ++ [reduction]) = acksSpent a p := by
    unfold acksSpent
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.filter_append]
    simp [reduction]
  obtain ⟨ports, minMms, maxMms, window, minPath, maxPath, times, stamps, isn, ackCount, events⟩ := before
  refine ⟨?_, minMms, maxMms, ?_, minPath, maxPath, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ConnectionPortsOk at ports ⊢
    rw [List.filterMap_append]
    simpa [reduction] using ports
  · rw [send]
    exact window
  · exact TcpLayerTopHandshakeReclaim.timesOk_snoc p reduction times time
  · rw [tx, show bytesSent (p ++ [reduction]) = bytesSent p by unfold bytesSent; rw [tx]]
    exact stamps
  · unfold ourSyns at isn ⊢
    rwa [tx]
  · refine ⟨fun n => ?_, fun pe member => ?_⟩
    · by_cases earlier : n ≤ p.length
      · rw [List.take_append_of_le_length earlier]
        exact ackCount.1 n
      · have through : (p ++ [reduction]).length ≤ n := by
          simp only [List.length_append, List.length_singleton]
          omega
        rw [List.take_of_length_le through, acks, rx]
        simpa only [List.take_length] using ackCount.1 p.length
    · rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.mem_append, List.mem_singleton] at member
      rcases member with member | rfl
      · exact ackCount.2 pe member
      · trivial
  · intro pe member
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact events pe member
    · exact next

private theorem pathLimit_le_initial (cfg : LocalConfig) (p : List Event) :
    pathLimit cfg p ≤ cfg.initialPathLimit := by
  unfold pathLimit
  generalize cfg.initialPathLimit = initial
  suffices bound : ∀ (xs : List Event) (acc : Nat), acc ≤ initial →
      List.foldl (fun limit e => match e with
        | .pathMtuReduced _ n => min limit n
        | .pathMtuConfirmed _ n => min initial n
        | _ => limit) acc xs ≤ initial from bound p initial (le_refl _)
  intro xs
  induction xs with
  | nil => exact fun _ h => h
  | cons e tail ih =>
    intro acc h
    rw [List.foldl_cons]
    apply ih
    cases e <;> dsimp only
    all_goals first | exact h | exact (Nat.min_le_left _ _).trans h | exact Nat.min_le_left _ _

/-- An explicit native MTU reduction extends the full endpoint trace. -/
theorem icmp_reading_explicit_reduction_trace {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Msg)}
    {reopened : Bool} (t : Nat) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (mtu : U32)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (before : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (pending : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (time : ∀ entry ∈ tr, entry.time ≤ t)
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu))
    (version : v6 = (tcpErroredOf e).ipv6)
    (network : net.version = if v6 then .v6 else .v4)
    (protocol : (tcpErroredOf e).protocol = 6)
    (flight : (tcpErroredOf e).seqInFlight a (proj tr) = true)
    (floor : (if v6 then 1280 else 68) ≤ mtu.val)
    (decrease : flooredLimit (mtu.val - (if v6 then 40 else 20)) <
      pathLimit ((cfgOf secret).pathVersion net.version) (proj tr))
    (live : ended (proj tr) = false)
    (reset : awaitingRstClose (proj tr) = false)
    (abort : pendingAbort a (proj tr) = false)
    (fin : lastAck a (proj tr) = true → ourFinAcked a (proj tr) = false)
    (tw : timeWait a (proj tr) = true → t < twAnchor a (proj tr) + 2 * mslMs) :
    let limit := flooredLimit (mtu.val - (if v6 then 40 else 20))
    let after := tr ++ [.icmp t (tcpErroredOf e), .wire (.pathMtuReduced t limit)]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a after reopened staleOffer handedOff cookie ∧
      NoPendingEndpointObligations cfg a after reopened (cookie := cookie) := by
  dsimp only
  have valid := before.2.2.2.2.1
  have maxLimit := (pathLimit_le_initial ((cfgOf secret).pathVersion net.version) (proj tr)).trans
    valid.2.2.2.2.2.1
  have minLimit : fixedHeaderLen ≤ flooredLimit (mtu.val - (if v6 then 40 else 20)) := by
    unfold flooredLimit minPathMtu4
    cases v6 <;> simp only [Bool.false_eq_true, ↓reduceIte, fixedHeaderLen] at floor ⊢ <;> omega
  have next := pathMtuReduced_eventOk net (cfgOf secret) a (proj tr) t
    (flooredLimit (mtu.val - (if v6 then 40 else 20)))
    (TcpLayerTopHandshakeReclaim.agreedOk_of_validTraceUntimed valid) live reset abort fin tw
    ⟨minLimit, (Nat.le_of_lt decrease).trans maxLimit⟩
  have wire := validTraceUntimed_append_icmp_path_reduction t
    (flooredLimit (mtu.val - (if v6 then 40 else 20))) (tcpErroredOf e) valid
    (TcpLayerTopHandshakeReclaim.entry_time_le_of_proj time) next
  have path := icmpPathMtuOk_append_explicit_reading before.icmp_path_mtu
    t e msg v6 mtu message bounds reading version protocol flight floor (by rwa [← network])
  have soft : (tcpErroredOf e).soft = false := by
    obtain ⟨checked, checkedRun, checkedTags⟩ := errored_message_spec e
    have checkedEq : checked = msg := TcpLayerScoreboard.ok_inj (checkedRun.symm.trans message)
    subst checked
    obtain ⟨nativeType, nativeCode⟩ := checkedTags ⟨by have := bounds.1; omega, bounds.2⟩
    obtain ⟨said, native, _, _, isMtu⟩ := icmp_reading_spec msg v6
    have kind := isMtu mtu (TcpLayerScoreboard.ok_inj (native.symm.trans reading))
    unfold IcmpError.soft
    rw [← version, ← nativeType, ← nativeCode]
    rcases kind with ⟨rfl, kind⟩ | ⟨rfl, kind, code⟩
    · simp [kind]
    · simp [kind, code]
  exact endpointTraceUntimed_and_noPending_snoc_icmp_path_reduction cfgOf secret net tolPpm cfg a tr
    reopened t _ (tcpErroredOf e) before pending time soft wire path

/-- The native reading separates MTU feedback from other ICMP errors. -/
theorem icmp_reading_not_mtu (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    {said : icmp.Reading} (reading : icmp.reading msg v6 = ok said)
    (other : ∀ mtu, said ≠ .TooBig mtu) :
    (v6 = true → msg.kind.val ≠ 2) ∧
      (v6 = false → ¬ (msg.kind.val = 3 ∧ msg.code.val = 4)) := by
  constructor
  · rintro rfl kind
    have tag : msg.kind = 2#u8 := UScalar.eq_of_val_eq kind
    have run := (TcpEffect.reading_effect msg true _).mpr (.tooBigV6 (kind := tag))
    exact other _ (Library.ok_inj (reading.symm.trans run))
  · rintro rfl ⟨kind, code⟩
    have tag : msg.kind = 3#u8 := UScalar.eq_of_val_eq kind
    have code' : msg.code = 4#u8 := UScalar.eq_of_val_eq code
    have run := (TcpEffect.reading_effect msg false _).mpr
      (.tooBigV4 (kind := tag) (code := code'))
    exact other _ (Library.ok_inj (reading.symm.trans run))

/-- An explicit IPv6 report below the floor or at or above the learned limit gives no feedback. -/
theorem icmpPathMtuFeedback_ipv6_none {M : Type} (ie : IcmpError M)
    (a : Agreed) (pre : List Event) (limit : Nat)
    (ipv6 : ie.ipv6 = true)
    (reject : be32At ie.control.bytes 4 < 1280 ∨ limit ≤ flooredLimit (be32At ie.control.bytes 4 - 40)) :
    ie.pathMtuFeedback a pre limit = none := by
  rcases reject with small | unchanged
  · simp [IcmpError.pathMtuFeedback, ipv6, Nat.not_le.mpr small, guard, Option.bind]
    repeat' (first | rfl | split)
  · simp [IcmpError.pathMtuFeedback, ipv6, Nat.not_lt.mpr unchanged, guard, Option.bind]
    repeat' (first | rfl | split)

/-- An explicit IPv4 report below the floor or at or above the learned limit gives no feedback. -/
theorem icmpPathMtuFeedback_ipv4_explicit_none {M : Type} (ie : IcmpError M)
    (a : Agreed) (pre : List Event) (limit : Nat)
    (ipv4 : ie.ipv6 = false) (nonzero : be16At ie.control.bytes 6 ≠ 0)
    (reject : be16At ie.control.bytes 6 < 68 ∨ limit ≤ flooredLimit (be16At ie.control.bytes 6 - 20)) :
    ie.pathMtuFeedback a pre limit = none := by
  rcases reject with small | unchanged
  · simp [IcmpError.pathMtuFeedback, ipv4, nonzero, Nat.not_le.mpr small, guard, Option.bind]
    repeat' (first | rfl | split)
  · simp [IcmpError.pathMtuFeedback, ipv4, nonzero, Nat.not_lt.mpr unchanged, guard, Option.bind]
    repeat' (first | rfl | split)

/-- An IPv4 zero report needs a useful quote and a path above the transport floor. -/
theorem icmpPathMtuFeedback_ipv4_legacy_none {M : Type} (ie : IcmpError M)
    (a : Agreed) (pre : List Event) (limit : Nat)
    (ipv4 : ie.ipv6 = false) (zero : be16At ie.control.bytes 6 = 0)
    (reject : ie.originalHeader.length < 4 ∨ be16At ie.originalHeader 2 = 0 ∨
      limit ≤ minPathMtu4 - 20) :
    ie.pathMtuFeedback a pre limit = none := by
  rcases reject with short | empty | floor
  · simp [IcmpError.pathMtuFeedback, ipv4, zero, Nat.not_le.mpr short, guard, Option.bind]
    repeat' (first | rfl | split)
  · simp [IcmpError.pathMtuFeedback, ipv4, zero, empty, guard, Option.bind]
    repeat' (first | rfl | split)
  · simp [IcmpError.pathMtuFeedback, ipv4, zero, Nat.not_lt.mpr floor, guard, Option.bind]
    repeat' (first | rfl | split)

theorem icmpPathMtuFeedback_none_of_non_mtu {M : Type} (ie : IcmpError M)
    (a : Agreed) (pre : List Event) (limit : Nat)
    (ipv6 : ie.ipv6 = true → ie.type ≠ 2)
    (ipv4 : ie.ipv6 = false → ¬ (ie.type = 3 ∧ ie.code = 4)) :
    ie.pathMtuFeedback a pre limit = none := by
  unfold IcmpError.pathMtuFeedback
  cases version : ie.ipv6
  · have notMtu : (ie.type == 3 && ie.code == 4) = false := by
      apply Bool.eq_false_iff.mpr
      intro test
      obtain ⟨kind, code⟩ := (Bool.and_eq_true _ _).mp test
      exact ipv4 version ⟨beq_iff_eq.mp kind, beq_iff_eq.mp code⟩
    simp [version, notMtu, guard, Option.bind]
    split <;> rfl
  · simp [version, ipv6 version, guard, Option.bind]
    split <;> rfl

/-- A hard native reading denotes a hard quote and carries no path MTU feedback. -/
theorem hard_icmp_quote_facts {M : Type} (ie : IcmpError M)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (reading : icmp.reading msg v6 = ok .Hard)
    (version : ie.ipv6 = v6) (kind : ie.type = msg.kind.val) (code : ie.code = msg.code.val) :
    ie.hard = true ∧ (ie.ipv6 = true ∨ ie.code ≠ 4) ∧
      ∀ a pre limit, ie.pathMtuFeedback a pre limit = none := by
  obtain ⟨said, hreading, _, hard, _⟩ := icmp_reading_spec msg v6
  have identifies : said = .Hard := TcpLayerArrive.ok_inj (hreading.symm.trans reading)
  rcases hard identifies with ⟨v, k, c | c⟩ | ⟨v, k, c | c⟩ <;>
    refine ⟨by simp [IcmpError.hard, version, kind, code, v, k, c], ?_, ?_⟩
  all_goals first
    | simp [version, code, v, c]
    | intro a pre limit
      apply icmpPathMtuFeedback_none_of_non_mtu <;> simp [version, kind, code, v, k, c]

/-- Appending the typed hard close preserves the current path MTU limits. -/
theorem hard_icmp_close_preserves_path_limits {M : Type} {cfg : LocalConfig} {a : Agreed}
    {pre : List (Entry M)} (t : Nat) (ie : IcmpError M) (passive : Bool)
    (before : IcmpPathMtuOk cfg a pre)
    (feedback : ∀ limit, ie.pathMtuFeedback a (proj pre) limit = none) :
    IcmpPathMtuOk cfg a (pre ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive))]) := by
  apply icmpPathMtuOk_append_icmp before t ie [.wire (.closed t (.hardIcmp passive))]
  · intro i ti err; cases i <;> simp
  · dsimp only
    rw [feedback]
    intro ti limit
    simp

/-- An ordinary native ICMP reading adds no path-MTU reaction. -/
theorem icmpPathMtuOk_append_from_non_mtu_reading {M : Type} {cfg : LocalConfig}
    {a : Agreed} {tr : List (Entry M)} (old : IcmpPathMtuOk cfg a tr)
    (t : Nat) (ie : IcmpError M) (tail : List (Entry M))
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    {said : icmp.Reading} (reading : icmp.reading msg v6 = ok said)
    (other : ∀ mtu, said ≠ .TooBig mtu)
    (version : v6 = ie.ipv6) (kind : msg.kind.val = ie.type) (code : msg.code.val = ie.code)
    (notIcmp : ∀ (i ti : Nat) (e : IcmpError M), tail[i]? ≠ some (.icmp ti e))
    (notReduction : ∀ ti limit, tail[0]? ≠ some (.wire (.pathMtuReduced ti limit))) :
    IcmpPathMtuOk cfg a (tr ++ .icmp t ie :: tail) := by
  obtain ⟨ipv6, ipv4⟩ := icmp_reading_not_mtu msg v6 reading other
  have noFeedback : ∀ limit, ie.pathMtuFeedback a (proj tr) limit = none := by
    intro limit
    apply icmpPathMtuFeedback_none_of_non_mtu ie a (proj tr) limit
    · simpa only [← version, ← kind] using ipv6
    · simpa only [← version, ← kind, ← code] using ipv4
  apply icmpPathMtuOk_append_icmp old t ie tail notIcmp
  dsimp only
  rw [noFeedback]
  exact notReduction

theorem icmp_error_with_quote_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {law : PoolProofs.Lawful eR eM} {textBound : Nat}
    (row : conn.Conn B E) (msg : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (quotedSeq : U32) (total ihl : U16)
    (huna : row.send.una.val < 2 ^ 62)
    (flightWf : TcpLayerTopInv.FlightWf law row.flight
      row.send.iss.val row.send.una.val row.send.max.val textBound)
    (maxInRange : row.send.max.val < seq.LIMIT.val) :
    ∃ said eff after,
      icmp.reading msg v6 = ok said ∧
      icmp.Conn.icmp_error_with_quote bR bM eR eM row msg v6 quotedSeq total ihl = ok (eff, after) ∧
      ((eff = .Kept ∧ after = row ∧
          (said = .Quench ∨ ∃ pos, seq.lift_seq row.send.una quotedSeq = ok pos ∧
            (pos < row.send.una ∨ row.send.max ≤ pos))) ∨
       ∃ pos, seq.lift_seq row.send.una quotedSeq = ok pos ∧
         row.send.una ≤ pos ∧ pos < row.send.max ∧
         match said with
         | .Quench .. => False
         | .Hard .. | .Soft .. => (eff, after) = TcpEffect.icmpDisposition row msg v6 said
         | .TooBig mtu =>
           eff = .Kept ∧
           ∃ reduced,
             icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced ∧
             (reduced = row ∨
              ∃ pmss smss cmss cwnd : U64, ∃ owes : Bool,
                smss.val ≤ row.agreed.send_mss.val ∧
                cmss.val ≤ row.congestion.mss.val ∧
                (row.agreed.send_mss.val ≤ row.congestion.mss.val → smss.val ≤ cmss.val) ∧
                (row.agreed.send_mss = row.congestion.mss → smss = cmss) ∧
                (row.owes = true → owes = true) ∧
                reduced = { row with
                  owes := owes,
                  incarnation.agreed := { row.agreed with send_mss := smss },
                  incarnation.congestion := { row.congestion with mss := cmss, cwnd := cwnd },
                  incarnation.send_cold := { row.send_cold with path_mss := pmss } }) ∧
             TcpEffect.IcmpErrorWithQuoteRun bR bM eR eM row msg v6 quotedSeq total ihl (.Kept, after) ∧
             IcmpPathRowFrame row reduced after ∧
             TcpLayerTopInv.FlightWf law after.flight
               after.send.iss.val after.send.una.val after.send.max.val textBound) := by
  obtain ⟨said, kind, _, _, _⟩ := icmp_reading_spec msg v6
  by_cases quench : said = .Quench
  · exact ⟨said, .Kept, row, kind,
      icmp_quote_ignored_by_connection bR bM eR eM row msg v6 quotedSeq total ihl said kind (Or.inl quench),
      Or.inl ⟨rfl, rfl, Or.inl quench⟩⟩
  obtain ⟨pos, position, _⟩ := ok_of_spec (lift_seq_spec row.send.una quotedSeq huna)
  by_cases flight : row.send.una ≤ pos ∧ pos < row.send.max
  · rcases said with _ | mtu | _ | _
    · exact False.elim (quench rfl)
    · obtain ⟨reduced, path, reducedFields⟩ := path_mtu_spec bR bM eR eM row mtu total ihl
      have reducedFrame : reduced.send = row.send ∧ reduced.flight = row.flight := by
        rcases reducedFields with rfl | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
        all_goals exact ⟨rfl, rfl⟩
      obtain ⟨sameSend, sameFlight⟩ := reducedFrame
      obtain ⟨after, retryRun, frame, flightAfter⟩ := icmp_quote_keeps_path_update bR bM eR eM row reduced msg v6
        quotedSeq total ihl mtu pos kind position flight path
        (by rw [sameSend, sameFlight]; exact flightWf) (by rw [sameSend]; exact maxInRange)
      have step := (TcpEffect.icmp_error_with_quote_effect bR bM eR eM row msg v6
        quotedSeq total ihl (.Kept, after)).mpr retryRun
      exact ⟨.TooBig mtu, .Kept, after, kind, step,
        Or.inr ⟨pos, position, flight.1, flight.2, rfl, reduced, path, reducedFields,
          retryRun, frame, flightAfter⟩⟩
    · exact ⟨.Hard, _, _, kind,
        icmp_quote_handled_without_path_reduction bR bM eR eM row msg v6 quotedSeq total ihl
          .Hard pos kind (Or.inl rfl) position flight,
        Or.inr ⟨pos, position, flight.1, flight.2, rfl⟩⟩
    · exact ⟨.Soft, _, _, kind,
        icmp_quote_handled_without_path_reduction bR bM eR eM row msg v6 quotedSeq total ihl
          .Soft pos kind (Or.inr rfl) position flight,
        Or.inr ⟨pos, position, flight.1, flight.2, rfl⟩⟩
  · have outside : pos < row.send.una ∨ row.send.max ≤ pos := by
      by_cases below : pos < row.send.una
      · exact Or.inl below
      · exact Or.inr (le_of_not_gt (fun above => flight ⟨le_of_not_gt below, above⟩))
    exact ⟨said, .Kept, row, kind,
      icmp_quote_ignored_by_connection bR bM eR eM row msg v6 quotedSeq total ihl said kind
        (Or.inr ⟨pos, position, outside⟩),
      Or.inl ⟨rfl, rfl, Or.inr ⟨pos, position, outside⟩⟩⟩

end TcpLayerTopHandshakeIcmpSpecs

#print axioms TcpLayerTopHandshakeIcmpSpecs.icmpPathMtuFeedback_ipv6_none

#print axioms TcpLayerTopHandshakeIcmpSpecs.icmpPathMtuFeedback_ipv4_explicit_none

#print axioms TcpLayerTopHandshakeIcmpSpecs.icmpPathMtuFeedback_ipv4_legacy_none
