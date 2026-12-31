import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenRowSettings
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Rx.Action
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Cookie.Tag

/-! # The receive observation of a SYN the TIME-WAIT donor discards

`arrive_open_with` discards a bare SYN on a reusable TIME-WAIT row when the SYN is
stale under the offer the host read (RFC 6191 section 2), or when the connection
negotiated Timestamps and the SYN carries none (RFC 7323 section 3.2). The row is
left untouched and nothing is sent. `time_wait_discard_observation` gives the
arrival's record: a silent drop that reads the host's offer, with `RecvOk`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveReopen
open TcpLayerTopHandshakeArriveBase (netSwap)
open TcpLayerTopCloseArriveTwSpec

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveTimeWait

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- A SYN the TIME-WAIT donor discards is a silent drop that reads the offer the
host supplied. A stale SYN is dropped by RFC 6191 section 2; a fresh SYN without
Timestamps on a connection that negotiated them is dropped by RFC 7323 section 3.2. -/
theorem time_wait_discard_observation
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {segSpec : TcpProtoSpec.Segment} {now : U64} {offers : Bool}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (inTimeWait : row.state = .TimeWait)
    (wire : Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec))
    (options : TcpSegmentRfc.Rep decoded.options segSpec.options)
    (sequence : segSpec.header.seq = UInt32.ofNat seg.seq.val)
    (flags : segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val)
    (timestamps : seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)))
    (admitted : discardsSyn (dgArrival dg net segSpec) = false)
    (localHost : (segSpec.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (discards : TcpLayerTier1.timeWaitDonorDiscards row seg offers = true) :
    ∃ x : Rx,
      x.t = now.val ∧ x.bytes = tcpOcts bytes.val ∧ x.seg = segSpec ∧
      x.arrival = dgArrival dg net segSpec ∧ x.d.action = .dropSilent ∧
      x.d.timestampOffer = offers ∧
      ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key) tcpEndpointConfig
        inc.agreed (entries inc.log) x ∧
      (x.d.queued = [] ∧ x.d.ceHonored = false ∧ x.d.throttled = false ∧ x.d.hostThrottled = false) ∧
      (segSpec.header.flags.syn = true ∧ segSpec.header.flags.ack = false ∧
        segSpec.header.flags.rst = false ∧ segSpec.isInitialSyn = true) ∧
      (∀ (rb : Usize) (k : Std.Array U8 32#usize),
        TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto x = false) ∧
      RecvOk (netSwap (TcpSegmentRfc.netOf net))
        (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key) inc.agreed inc.proto x := by
  have matched := active.2.2.2
  have four : HasFourTuple row.state := by rw [inTimeWait]; trivial
  have noSynSent : row.state ≠ .SynSent := by rw [inTimeWait]; exact conn.State.noConfusion
  have ⟨unaMax, _, _, _, _, _, _, issUna, _⟩ := timeWait_send_facts reads rows notBefore active inTimeWait
  have issMax : row.send.iss.val < row.send.max.val := by rwa [← unaMax]
  have synAcked := (matched.snd_sync four issMax).2.2.2.1
  obtain ⟨rs, hrs, hrs_nxt, _⟩ := matched.rcv_sync four noSynSent
  have member := List.mem_of_getLast? active.2.2.1
  obtain ⟨_, _, _, endpoint⟩ :=
    (reads.1 (slotRecordId i row) matched.in_names).2.2.2.2.2.2.2.2 inc member
  have valid := endpoint.2.2.2.2.1
  have state := matched.state_sync four
  rw [inTimeWait] at state
  have ourSyn : ourSyns inc.proto ≠ [] := ourFinAcked_implies_ourSyns_ne_nil valid state.2.2.2
  have peer : (peerSyn inc.proto).isSome = true := by
    have readPeer := receiveState_isSome_iff_peerSyn_of_valid valid.2.2.2.2.2.2.2.2.2.2
    change (receiveState inc.agreed inc.proto).isSome = (peerSyn inc.proto).isSome at readPeer
    rw [hrs] at readPeer
    exact readPeer.symm
  have ready : established inc.agreed inc.proto = true := by
    simp [established, peer, synAcked, issUna]
  have seen : handshakeSeen inc.proto = true := by
    unfold handshakeSeen
    cases known : ourSyns inc.proto with
    | nil => exact False.elim (ourSyn known)
    | cons a l => simp [peer]
  obtain ⟨_, _, _, agreedTs, _, settled⟩ := matched.agreed_sync four noSynSent
  have nonempty : inc.proto ≠ [] := by
    intro empty
    rw [empty] at ourSyn
    exact ourSyn rfl
  have agreement := TcpLayerTopDataGeneralEnvTraceSyn.agreedOk_of_valid valid nonempty
  have hTs := (TcpLayerTopDataGeneralEnvTraceSyn.agreed_shifts_and_tsOk_of_settled
    agreement seen (settled ready)).2.2
  have timestampAgreement : tsOkNow inc.agreed inc.proto =
      (match row.agreed.stamps with | .On => true | .Off => false) :=
    hTs.trans agreedTs
  obtain ⟨htw_proto, hpf_eq, hOld⟩ := time_wait_freshness_history reads active inTimeWait
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    have := matched.phase_eq; unfold rowPhase at this; rw [inTimeWait] at this; exact this
  have hsy_t : synced inc.agreed inc.proto = true := by
    unfold synced; rw [hph_sync]
  -- the two ways the donor discards
  let missing : Bool :=
    (match row.incarnation.agreed.stamps with | .Off => false | .On => true) && seg.stamps.isNone
  have eligible : reopenTwScope row seg = true := by
    by_cases scope : TcpLayerTier1.timeWaitSynScope row seg = true
    · exact scope
    · simp [TcpLayerTier1.timeWaitDonorDiscards, scope, TcpEffect.timeWaitSynDiscard] at discards
  have outcome : TcpLayerTier1.timeWaitSynFresh row seg offers = false ∨ missing = true := by
    have scope : TcpLayerTier1.timeWaitSynScope row seg = true := eligible
    simp only [TcpLayerTier1.timeWaitDonorDiscards, scope, ↓reduceIte, TcpEffect.timeWaitSynDiscard,
      Bool.or_eq_true, Bool.not_eq_true'] at discards
    exact discards
  obtain ⟨hsyn, hack, hrst, _, _, hisInit⟩ := reopenTwScope_flags_facts eligible flags
  have hIncoming : segSpec.tsValues.head? = seg.stamps.map fun pair =>
      (UInt32.ofNat pair.1.val, UInt32.ofNat pair.2.val) := by
    rw [tsValues_eq_filterMap, ← options.ts, timestamps]
    cases decoded.options.timestamps <;> rfl
  have hEmpty : segSpec.tsValues.isEmpty = seg.stamps.isNone := by
    rw [← Option.isNone_map (f := fun pair : U32 × U32 =>
      (UInt32.ofNat pair.1.val, UInt32.ofNat pair.2.val)), ← hIncoming]
    cases segSpec.tsValues <;> rfl
  have honor : TcpLayerTier1.timeWaitSynFresh row seg offers =
      rfc6191Honor offers inc.agreed inc.proto segSpec :=
    TcpLayerTier1.timeWaitSynFresh_eq_honor row seg offers inc.agreed inc.proto segSpec
      (offer := offers) rfl sequence hpf_eq hIncoming timestampAgreement
      (fun enabled => (hOld enabled).2)
  let rcvNxt : UInt32 := UInt32.ofNat row.recv.next.val
  classical
  let inWin : Bool := decide (acceptableWith true true rcvNxt 0 segSpec = true ∨
    ∃ p ∈ sentAcks inc.agreed inc.proto, ∃ w, remainingWindow rcvNxt p = some w ∧
      acceptableWith true true w.1 w.2 segSpec = true)
  let tsVal : Option UInt32 :=
    if tsOkNow inc.agreed inc.proto then (segSpec.tsValues.map (·.1)).head? else none
  let invalidate : Bool :=
    match tsState inc.agreed inc.proto with
    | none => false
    | some state =>
      inc.agreed.pawsEnabled && tsOkNow inc.agreed inc.proto &&
        decide (tsIdleLimitMs < now.val - state.lastSegmentMs)
  let dPre : RxDecision :=
    { rcvNxt := rcvNxt, rcvWnd := 0, inWindow := inWin, tsVal := tsVal, invalidate := invalidate,
      rstEcho := none, verdict := .accept, action := .dropSilent, queued := [],
      rttSampleTicks := none, ceHonored := false, timestampOffer := offers }
  let xPre : Rx :=
    { t := now.val, bytes := tcpOcts bytes.val,
      arrival := dgArrival dg net segSpec, d := dPre }
  let verd : PawsVerdict :=
    if missing then .dropMissingTs
    else (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto xPre).1
  let d : RxDecision := { dPre with verdict := verd }
  let x : Rx :=
    { t := now.val, bytes := tcpOcts bytes.val,
      arrival := dgArrival dg net segSpec, d := d }
  -- `rxEffect` does not read the recorded verdict
  have hrxEff_eq : (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto x).1 =
      (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto xPre).1 := by
    unfold rxEffect
    cases tsState inc.agreed inc.proto
    · dsimp only; split <;> [split <;> rfl; rfl]
    · dsimp only; split <;> [split <;> rfl; (split <;> rfl)]
  have hnot_hs : isHandshakeSyn inc.proto x = false := by
    unfold isHandshakeSyn crossingSynAck crossingSynAckTests
    simp only [x, Rx.seg, dgArrival, d, dPre, Segment.isSynAck, hack, Bool.and_false,
      Bool.false_and, Bool.or_false, show (RxAction.dropSilent == RxAction.process) = false from rfl]
    split <;> simp
  have stale : missing = false → rfc6191Honor offers inc.agreed inc.proto segSpec = false := by
    intro present
    rcases outcome with old | absent
    · rw [← honor]; exact old
    · rw [present] at absent; cases absent
  have hverd_missing : missing = true → verd = .dropMissingTs := fun absent => by
    simp only [verd, absent, ↓reduceIte]
  have hverd_present : missing = false →
      verd = (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto xPre).1 := fun present => by
    simp only [verd, present, Bool.false_eq_true, ↓reduceIte]
  have hmissingTs : missing = true → missingTs inc.agreed inc.proto x = true := by
    intro absent
    have parts : (match row.incarnation.agreed.stamps with | .Off => false | .On => true) = true ∧
        seg.stamps.isNone = true := by
      simpa only [missing, Bool.and_eq_true] using absent
    have tsOn : tsOkNow inc.agreed inc.proto = true := by
      rw [timestampAgreement]
      have on := parts.1
      change (match row.agreed.stamps with | .Off => false | .On => true) = true at on
      cases stamps : row.agreed.stamps <;> simp_all
    change (synced inc.agreed inc.proto && tsOkNow inc.agreed inc.proto &&
      !segSpec.header.flags.rst && segSpec.tsValues.isEmpty) = true
    rw [hsy_t, tsOn, hrst, hEmpty, parts.2]
    rfl
  refine ⟨x, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ⟨rfl, rfl, rfl, rfl⟩, ⟨hsyn, hack, hrst, hisInit⟩, ?_, ?_⟩
  · simp [ChallengeArrivalOk, x, d, dPre]
  · intro rb k
    unfold TcpProtoSpec.invalidAckPaceEligible
    dsimp only
    change (if !(phase inc.agreed inc.proto == Phase.synReceived || phase inc.agreed inc.proto == Phase.synchronized) then false
      else if RxAction.dropSilent == .process || RxAction.dropSilent == .reopen || RxAction.dropSilent == .replyRst then false
      else if segSpec.header.flags.rst then _
      else if verd == .dropMissingTs then false
      else if passiveSynRetry inc.agreed inc.proto _ then _
      else if timeWait inc.agreed inc.proto && segSpec.isInitialSyn && (tcpLocalConfigOf rb deviceMtu k).rfc6191 &&
          !rfc6191Honor offers inc.agreed inc.proto segSpec &&
          RxAction.dropSilent == .dropSilent && !false then false
      else _) = false
    rw [hph_sync, hrst, TcpLayerTopDataGeneralRxAction.passiveSynRetry_of_synchronized _ _ _ hph_sync]
    cases absent : missing
    · rw [hverd_present absent, stale absent, htw_proto, hisInit]
      cases (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto xPre).1 <;>
        simp [tcpLocalConfigOf]
    · rw [hverd_missing absent]
      simp
  refine ⟨wire, by simp [x, Rx.seg, dgArrival, d, dPre, hrst], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnot_hs]; simp only [Bool.false_eq_true, ↓reduceIte]
    unfold PawsTsInput
    change if tsOkNow inc.agreed inc.proto = true then OptionChoice (segSpec.tsValues.map (·.1)) tsVal else tsVal = none
    dsimp only [tsVal]
    by_cases hts : tsOkNow inc.agreed inc.proto = true
    · simp only [hts, ↓reduceIte]; exact optionChoice_head_map _
    · simp only [hts, Bool.false_eq_true, ↓reduceIte]
  · cases absent : missing
    · left
      rw [hrxEff_eq]
      exact hverd_present absent
    · exact Or.inr ⟨hverd_missing absent, hmissingTs absent⟩
  · unfold InvalidateOk
    cases hState : tsState inc.agreed inc.proto with
    | none => simp [x, d, dPre, invalidate, hState]
    | some state =>
      have hTimes := endpoint.2.2.2.2.1.2.2.2.2.2.2.1
      have hOrder := (tsState_lastRecord_le_lastSegment _ _ hTimes state hState).1
      simp only [x, d, dPre, invalidate, hState, Rx.seg, dgArrival, hrst,
        Bool.not_false, Bool.and_true]
      by_cases hPaws : (inc.agreed.pawsEnabled && tsOkNow inc.agreed inc.proto) = true
      · simp only [hPaws, Bool.true_and, ↓reduceIte, decide_eq_true_eq]
        exact ⟨fun h => h.1, fun h => by omega⟩
      · simp [hPaws]
  · unfold ReceiveQueueOk; cases receiveArrival inc.agreed inc.proto (receiveState inc.agreed inc.proto) x <;> simp [x, d, dPre]
  · unfold RttmOk; trivial
  · have hguard_f : (discardsSyn x.arrival || (x.seg.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
      change (discardsSyn (dgArrival dg net segSpec) || (segSpec.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false
      rw [admitted, localHost]; rfl
    rw [hguard_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    unfold ActionOk
    change (if (phase inc.agreed inc.proto != .start) && segSpec.header.flags.rst && !rstEchoAccepted _ _ _ _ then _ else _)
    rw [hph_sync, hrst]
    simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases absent : missing
    · left
      refine ⟨htw_proto, hisInit, hrst, Or.inr ⟨rfl, ?_⟩⟩
      change if rfc6191Honor offers inc.agreed inc.proto segSpec then twReopenOk x else _
      rw [stale absent]
      rfl
    · right
      have recorded : x.d.verdict = .dropMissingTs := hverd_missing absent
      simp only [recorded, reduceCtorEq, ↓reduceIte]
      rfl
  · intro h; cases h
  · intro h; rw [hsy_t] at h; cases h
  · intro _
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold InWindowOkWith InWindowOkFlags
      change inWin = true ↔ _
      exact decide_eq_true_iff
    · unfold RcvNxtOk; rw [hrs]; exact hrs_nxt.symm
    · dsimp only [x, d, dPre]; exact Nat.zero_le _
    · intro _ _ hproc; cases hproc

#print axioms time_wait_discard_observation

end TcpLayerTopCloseArriveTimeWait
