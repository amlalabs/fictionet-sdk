import StackProofs.Top.Glue.PollNetworkMost4
import StackProofs.Top.Glue.PollScheduledTransportRetry
import StackProofs.Top.Glue.PollConfiguredBareIpHooks
import StackProofs.Top.Glue.PollPublicPollJoinTurn
import StackProofs.Top.Glue.PollReportMarksEgress
import StackProofs.Top.Glue.PollPublicPollJoinTurnUnit
import StackProofs.Top.Glue.PollNetTraceWriteProducerTurnUnit
import StackProofs.Top.Glue.PollPublicPollJoinUdpKept
import StackProofs.Top.Glue.PollPublicPollJoinSent
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderCall
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderRead

/-! # The law of a transport turn, with the unit it gave to IP

The step of the model, the raw entries of that same run on a recording device, and the one
unit IP was given if the turn sent. The laws of IP and UDP are the two premises. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes networkTakes transportsTakes)
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

section Histories

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}
variable {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
variable {api₁ : Api L Q A} {api₂ : Api U Q' A'} {b₁ b₂ : Nat}
variable {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop} {backUp : Ur' → Ab' → Prop}
variable {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
variable {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
variable {sizedUp : Rq' → Nat → Prop} {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
variable {okT : U64 → Prop} {insideLower : L → U64 → Prop} {insideUpper : U → U64 → Prop}
variable {arrivalLower : Bl → Prop} {arrivalUpper : Ab → Prop}
variable {s after : layer.Chain L U Rq' Rq N} {tick : U64}

private theorem units_none {P : Prop} {now : Nat} {h h' : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)}
    (grew : GrownOnly P now h h') :
    writtenUnitsDown h' = writtenUnitsDown h ∧ came h' = came h ∧ downs h' = downs h ∧
      arrivals h' = arrivals h ∧ ups h' = ups h := by
  refine ⟨?_, grew.grown.came_eq, grew.grown.downs_eq, grew.grown.arrivals_eq, grew.grown.ups_eq⟩
  unfold writtenUnitsDown
  rw [grew.grown.downs_eq]

/-- An output refused or put off: no unit passes, and nothing goes down. -/
private theorem retry_passed
    (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower)
    (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper)
    (res : JoinResolution lo up lowerInv upperInv okT) (timeOk : okT tick)
    (lowerLive : lowerInv s.lower []) (upperLive : upperInv s.upper [])
    (retry : scheduledUpperRetry lo.LayerInst up.LayerInst s tick = ok (some after)) :
    ∃ L' U', lowerInv after.lower L' ∧ upperInv after.upper U' ∧ LinkedRecords L' U' ∧ came L' = [] ∧
      downs L' = [] ∧ writtenUnitsDown U' = [] ∧ arrivals U' = [] ∧ ups U' = [] ∧ (downs U').length ≤ 1 ∧
      ∀ why, .unsent why ∈ U' → ∃ rq next, .down (.request rq) ∈ U' ∧
        lo.LayerInst.header s.lower rq = ok (.Never why, next) := by
  obtain ⟨answer, upper, h, prepared, grew, keptUpper, outputs⟩ := upperLaws.prepare tick timeOk upperLive
  obtain ⟨units, cameNone, downNone, arrivedNone, upNone⟩ := units_none grew
  have units : writtenUnitsDown h = [] := units
  have cameNone : came h = [] := cameNone
  have downNone : downs h = [] := downNone
  have arrivedNone : arrivals h = [] := arrivedNone
  have upNone : ups h = [] := upNone
  have quiet {why} (here : .unsent why ∈ h) : False := by
    have := mem_came_never.mpr here
    rw [cameNone] at this
    exact List.not_mem_nil this
  cases answer with
  | none => simp [scheduledUpperRetry, prepared] at retry
  | some unit =>
    obtain ⟨_, _, _, refuseUpper, deferUpper⟩ := outputs unit rfl
    obtain ⟨resolved, lower, header, keptLower, _, _, refuseLower⟩ := lowerLaws.header unit.requested lowerLive
    cases resolved with
    | Now _ => simp [scheduledUpperRetry, prepared, header] at retry
    | Never why =>
      obtain ⟨written, unsent, keptUpper⟩ := refuseUpper why
      have eq := Option.some.inj (Library.ok_inj
        ((scheduledUpperRetry.of_refusal prepared header unsent).symm.trans retry))
      subst after
      refine ⟨_, _, refuseLower why rfl tick timeOk, keptUpper, ⟨?_, ?_⟩, rfl, rfl, ?_, by simp [arrivedNone],
        by simp [upNone], by simp [downNone], fun f here => ?_⟩
      · simp [cameNone]
      · simp [downNone, Item.asked]
      · unfold writtenUnitsDown; rw [downs_append, downNone]; rfl
      · obtain rfl : f = why := by simpa using (List.mem_append.mp here).resolve_left quiet
        exact ⟨_, _, by simp, header⟩
    | Later =>
      obtain ⟨wanted, want, keptWanted⟩ := lowerLaws.want tick timeOk unit.requested keptLower
      obtain ⟨token, lowerWritten, resolving, keptResolved⟩ := res.resolving unit.requested keptWanted
      obtain ⟨defaultWritten, defaultDeferred, defaultKept⟩ := deferUpper
      obtain ⟨waiting, written, wait, deferred, keptDeferred⟩ : ∃ waiting written,
          (match token with
            | none => ok upper
            | some t => up.LayerInst.waiting_for_v6 upper t) = ok waiting ∧
          up.LayerInst.deferred waiting tick = ok written ∧
          upperInv written ((h ++ token.toList.map fun t => Ev.waiting t.val) ++ [Ev.deferred (callTime tick)]) := by
        cases token with
        | none => exact ⟨upper, defaultWritten, rfl, defaultDeferred, by simpa using defaultKept⟩
        | some t =>
          obtain ⟨waiting, written, wait, deferred, kept⟩ :=
            res.waiting t keptWanted resolving timeOk defaultDeferred defaultKept upperLive prepared keptUpper
          exact ⟨waiting, written, wait, deferred, by simpa using kept⟩
      have eq := Option.some.inj (Library.ok_inj
        ((scheduledUpperRetry.of_deferral prepared header want resolving wait deferred).symm.trans retry))
      subst after
      refine ⟨_, _, keptResolved, keptDeferred, ?_⟩
      cases token <;>
        exact ⟨⟨by simp [cameNone], by simp [downNone]⟩, by simp, by simp, by simp [writtenUnitsDown, downNone],
          by simp [arrivedNone], by simp [upNone], by simp [downNone],
          fun _ here => (quiet (by simpa using here)).elim⟩

/-- An output put off for want of room: no unit passes. -/
private theorem reserve_passed
    (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower)
    (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper)
    (timeOk : okT tick) (lowerLive : lowerInv s.lower []) (upperLive : upperInv s.upper []) {room : Usize}
    (reserve : scheduledUpperReserve lo.LayerInst up.LayerInst s tick = ok (some (after, room))) :
    ∃ U', lowerInv after.lower [] ∧ upperInv after.upper U' ∧ came U' = [] ∧ downs U' = [] ∧
      writtenUnitsDown U' = [] ∧ arrivals U' = [] ∧ ups U' = [] := by
  obtain ⟨answer, upper, h, prepared, grew, keptUpper, _⟩ := upperLaws.prepare tick timeOk upperLive
  obtain ⟨units, cameNone, downNone, arrivedNone, upNone⟩ := units_none grew
  unfold scheduledUpperReserve at reserve
  rw [prepared, Std.bind_ok, uncurry_apply_pair] at reserve
  cases answer with
  | none => cases Library.ok_inj reserve
  | some unit =>
    obtain ⟨resolved, lower, header, keptLower, _⟩ := lowerLaws.header unit.requested lowerLive
    dsimp only at reserve
    rw [header, Std.bind_ok, uncurry_apply_pair] at reserve
    cases resolved with
    | Later | Never _ => cases Library.ok_inj reserve
    | Now _ =>
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (Library.ok_inj reserve))
      exact ⟨h, keptLower, keptUpper, cameNone, downNone, units, arrivedNone, upNone⟩

/-- An output that went: one unit above the lower layer, and the bytes it became. -/
private theorem send_passed
    (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower)
    (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper)
    (timeOk : okT tick) (lowerLive : lowerInv s.lower []) (upperLive : upperInv s.upper [])
    {room assembled : Slice U8} {bytes : List U8}
    (send : scheduledUpperSend lo.LayerInst up.LayerInst s tick room assembled = ok (some (after, bytes))) :
    ∃ (unit : layer.Header Rq) (upper : U) (payload : Slice U8) (device : Rd) (front : List U8) (padding : Nat),
      up.LayerInst.prepare s.upper tick = ok (some unit, upper) ∧ room.length = unit.len.val ∧
      up.LayerInst.emit upper tick room = ok (after.upper, payload) ∧
      lowerInv after.lower [.above (.unit unit.requested payload.val), .down (.unit device bytes)] ∧
      (∀ {outer resolved}, lo.LayerInst.header s.lower unit.requested = ok (.Now outer, resolved) →
        front.length = outer.len.val) ∧
      bytes = front ++ payload.val ++ List.replicate padding 0#u8 := by
  unfold scheduledUpperSend at send
  obtain ⟨⟨answer, upper⟩, prepared, send⟩ := Library.bind_ok_inv send
  simp only [uncurry_apply_pair] at send
  cases answer with
  | none => cases Library.ok_inj send
  | some unit =>
    obtain ⟨⟨resolved, lower⟩, header, send⟩ := Library.bind_ok_inv send
    simp only [uncurry_apply_pair] at send
    cases resolved with
    | Later | Never => cases Library.ok_inj send
    | Now outer =>
      dsimp only at send
      by_cases fits : room.length = unit.len.val ∧ outer.len.val ≤ assembled.length
      · rw [ite_eq_left fits] at send
        obtain ⟨⟨upperWritten, payload⟩, emitted, send⟩ := Library.bind_ok_inv send
        simp only [uncurry_apply_pair] at send
        by_cases same : assembled.val.drop outer.len.val = payload.val
        · rw [ite_eq_left same] at send
          obtain ⟨⟨lowerWritten, frame⟩, wrapped, send⟩ := Library.bind_ok_inv send
          simp only [uncurry_apply_pair] at send
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Library.ok_inj send))
          obtain ⟨_, _, _, ranPrepare, _, _, outputs⟩ := upperLaws.prepare tick timeOk upperLive
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ranPrepare.symm.trans prepared)
          obtain ⟨_, sized, canEmit, _⟩ := outputs unit rfl
          obtain ⟨_, payload, ranEmit, payloadLen, _⟩ := canEmit room fits.1
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ranEmit.symm.trans emitted)
          obtain ⟨_, _, ranHeader, _, _, output, _⟩ := lowerLaws.header unit.requested lowerLive
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ranHeader.symm.trans header)
          obtain ⟨_, _, canWrap, _⟩ := output outer rfl
          have rest : assembled.length - outer.len.val = unit.len.val := by
            have count := congrArg List.length same
            rw [List.length_drop] at count
            exact count.trans payloadLen
          obtain ⟨_, frame, ranWrap, wrapLen, suffix, _, kept⟩ :=
            canWrap tick timeOk assembled fits.2 (rest.symm ▸ sized)
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ranWrap.symm.trans wrapped)
          rw [same] at kept suffix
          refine ⟨unit, _, payload, outer.requested, frame.val.take outer.len.val, outer.least.val - frame.val.length,
            prepared, fits.1, emitted, kept, fun again => ?_, ?_⟩
          · obtain ⟨same, _⟩ := Library.ok_pair_inj (header.symm.trans again)
            cases same
            have long : outer.len.val ≤ frame.val.length := by
              change _ ≤ frame.length; rw [wrapLen]; exact fits.2
            rw [List.length_take]; omega
          · rw [← suffix, List.take_append_drop]; rfl
        · rw [ite_eq_right same] at send
          cases Library.ok_inj send
      · rw [ite_eq_right fits] at send
        cases Library.ok_inj send

end Histories

section Passed

local notation "PTcp" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => p.udp.fictionet_layer_udpmemoryMemoryInst

/-- What the four layers passed in one step, from nothing: `L` between IP and the
transports as IP has it, `U` as the transports have it. They took nothing and handed nothing up,
and the transports handed IP at most one SEND. -/
private def StepPassed (m : PublicModel p) (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) (T : U64) (turn : layer.Turn) (unit : Option PublicTransportUnit)
    (frames : List LinkDeviceFrame) (lower : Network p.R p.MB)
    (first : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O)
    (second : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr)
    (keep : List PublicUdpOrdinalEntry → List (Nat × UdpOutcome) → Prop := fun _ _ => True) : Prop :=
  ∃ L U tcp udp, Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (ipStill p.R p.MB) (PublicLinkSince m T) (PublicIpTurn m T)) lower L ∧
    PublicTcpSince m host T first tcp ∧ UdpKept m second udp keep ∧
    Merge (Bl := PollIpUp) ipUpRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL U tcp udp ∧
    LinkedRecords L U ∧ came L = [] ∧ framesOf L = frames ∧ writtenUnitsDown U = unit.toList ∧
    (writtenUnitsDown tcp = match turn with | .First => unit.toList | .Second => []) ∧
    (writtenUnitsDown udp = match turn with | .First => [] | .Second => unit.toList) ∧
    (turn = .First → ∀ handed, unit = some handed → tcp = [.down (.unit handed.1 handed.2)]) ∧
    arrivals U = [] ∧ ups U = [] ∧ OneSend m.base.ipCfg.mtu.val U

/-- The step of the model, with the unit. -/
private theorem passed_ran {before after : p.State} {m : PublicModel p} {T : U64} {turn : layer.Turn}
    {unit : Option PublicTransportUnit} {frames : List LinkDeviceFrame} {control : Control}
    {keep : List PublicUdpOrdinalEntry → List (Nat × UdpOutcome) → Prop} (at_ : PublicPollAt p before m)
    (passed : StepPassed m (tcpAtMtu before.sockets.tcp.host m.base.mtu) T turn unit frames
      (publicView after control).lower after.sockets.tcp.host
      after.sockets.udp.udp keep)
    (frame : PublicStepFrame before after m) (kept : SocketsKept before.sockets after.sockets)
    (time : before.ifaceState.stack.last_now = T)
    (sameClock : after.ifaceState.stack.last_now = before.ifaceState.stack.last_now)
    {went : iface.Went} {calls : List (PublicDeviceCall p.D)}
    (writes : List (DeviceTransmitFrame p.D)) {device : List (PublicDeviceEvent p.D) → Prop}
    (native : device (writes.map .transmitted))
    (written : frames = writes.map fun write => .transmitted write.operation.emitted.val)
    (bypass : ∀ op, .fromIp op ∈ writes → m.base.medium = .Ip) (sent : unit.isSome = true ↔ went = .Sent)
    (octets : ∀ handed, unit = some handed → ∃ now write front padding, calls = [.wrote now write] ∧
      write.operation.emitted.val = front ++ handed.2 ++ List.replicate padding 0#u8)
    (linked : (calls.filterMap fun | .wrote _ write => some (.transmitted write.operation.emitted.val) | _ => none) =
      frames) :
    PublicPollRan p before after m device fun next => PublicSynced p after next ∧
      ColdWildcardIngressLower next.base.link next.base.ipCfg [] [] [] publicInitialSix next.base.ipStart
        (unlimitedStack after.ifaceState.stack) next.linkLog next.linkEvents next.ipLog next.ipEvents ∧
      PublicTurnUnit turn went calls m next unit ∧ PublicSentStill m next ∧
      ∃ ends, next.ended = m.ended ++ ends ∧ keep next.accepted ends := by
  obtain ⟨_, pairCrossed, tcp, udp, ⟨netCrossed, ⟨link, ip, ⟨linkLog, ⟨linkRel, arp⟩, linkStamped⟩,
    ⟨⟨ipLog, ⟨ipRel, sentNone⟩, ipStamped⟩, _⟩, inner, _, cameLink, downLink, upIp, aboveIp, held, _⟩, rfl⟩,
    ⟨⟨tcpLog, ⟨tcpRel, texts⟩, tcpStamped⟩, noCall⟩, udpSince, merged, outer, cameNet, framesNet, units, tcpUnits, udpUnits,
    alone, arrivedNone, upNone, most⟩ := passed
  obtain ⟨next, log, accepted, ends, owing, q, tagged, ⟨⟨ordinary, nextRun, _⟩, nextLog, quiet, crossing, ledger, owes, read_,
    logged, st, aligned, ledgerKept, noUdpCall⟩, holds⟩ := udpSince
  have settled : losts netCrossed = [] := by
    rcases held with none_ | ⟨⟨t, n, b, t', run⟩, -⟩
    · exact none_
    · exact absurd run (StackHeadlineJoin.link_arrive_ne_held StackHeadlineJoin.arrayLinkMem t n b t')
  have linkFrames : linkDeviceFrames link = frames := by
    rw [came_unlesson] at cameNet
    rw [← framesNet, ← framesOf_link, framesOf_wrote (by rw [← cameLink, cameNet]; rfl),
      framesOf_wrote (by rw [came_unlesson, cameNet]; rfl), downs_unlesson, downLink]
  have passed : LinkedRecords (unlesson ipLessonCall ipLessonAnswer ip) pairCrossed := by
    constructor
    · rw [← outer.up, ups_unlesson, ups_unlesson, ← upIp, outs_of_losts _ settled]
    · rw [← outer.down, aboves_unlesson, aboves_unlesson, aboveIp]
  obtain ⟨tcpReports, udpErrors⟩ := EntriesTold.merged (mtu := m.base.mtu.val)
    (before := before.sockets) (after := after.sockets) (by rw [upNone]; exact .none kept) merged
  have linkKept := m.base.link.m₁.kept linkRel.1.1
  obtain ⟨crossedBefore, Hbefore, wasCrossing, wasRead, wasLinked, wasMerged⟩ := at_.crossed.upper
  have placed := at_.crossed.segments_placed linkKept ipRel.1.kept tcpRel.1.1 inner.records passed merged noCall.2 (.inr most)
  let shown : List (PublicObservation p) := writes.map .transmitted
  have dev : ∀ o ∈ shown, o.ofDevice := by
    intro o here; obtain ⟨_, _, rfl⟩ := List.mem_map.mp here; trivial
  refine ⟨{ m with
      linkLog := m.linkLog ++ linkLog, linkEvents := m.linkEvents ++ link, ipLog := m.ipLog ++ ipLog
      ipEvents := m.ipEvents ++ ip, tcpLog := m.tcpLog ++ tcpLog, tcpEvents := m.tcpEvents ++ tcp, udp := next
      accepted, ended := m.ended ++ ends, owed := ⟨after.ifaceState.stack.ip⟩ },
    publicStepSeen shown linkLog link ipLog ip tcpLog tcp ordinary log ends,
    publicStepSeen_follows dev nextRun nextLog ledgerKept, ?_, ?_, ?_, ?_, ?_, frame.limit,
    ⟨.of_normal frame.changed (congrArg (·.addressing) frame.context)
      (by rw [publicStepSeen_ipSteps dev]; exact ipRel.2.extract)
      (by rw [publicStepSeen_linkSteps dev]; exact linkRel.1.2.extract)
      (by rw [publicStepSeen_udps dev]; exact ⟨_, crossing⟩)
      (by rw [publicStepSeen_tcps dev]; exact noCall.noUser) (by rw [publicStepSeen_udps dev]; exact quiet)
      (by rw [publicStepSeen_udps dev]; exact noUdpCall)
      ((unheard_of_calls dev merged crossing (by simp [arrivedNone]) upNone).marked kept.toSocketMarksKept),
      by rwa [publicStepSeen_tcps dev], ⟨_, by rwa [publicStepSeen_udps dev], udpErrors⟩,
      by rwa [publicStepSeen_tcpSteps dev, publicStepSeen_tcps dev, publicStepSeen_ipSteps dev,
        publicStepSeen_linkSteps dev],
      by rw [publicStepSeen_tcpSteps dev, PublicTextStood, frame.synced.tcp_at_mtu]; exact texts⟩,
    ⟨sameClock, time ▸ linkStamped, time ▸ ipStamped, time ▸ tcpStamped⟩, ?_, frame.synced, ?_, ?_, sentNone, ends, rfl, holds⟩
  · rw [publicStepSeen_device]
    simpa [shown, PublicObservation.device, List.filterMap_map] using native
  · rw [publicStepSeen_links dev, publicStepSeen_deviceLink, linkFrames, written]
    simp [shown, PublicObservation.deviceLinkFrames, List.filterMap_map]
  · intro op here
    have here : PublicObservation.transmitted (.fromIp op) ∈ shown := by simpa [publicStepSeen] using here
    obtain ⟨write, there, same⟩ := List.mem_map.mp here
    cases PublicObservation.transmitted.inj same
    exact bypass op there
  · rw [publicStepSeen_read]; intro taken here; simp [shown, PublicObservation.framesRead, List.filterMap_map] at here
  · rw [publicStepSeen_over]; intro taken here
    simp [shown, PublicObservation.framesOverLimit, List.filterMap_map] at here
  · have ipNow : after.ifaceState.stack.ip.host.now.val ≤ callTime after.ifaceState.stack.last_now := by
      rw [(callTime_eq_val_of_le_max_instant frame.maxTime).2.2]; exact frame.ready.ipClock
    constructor
    · exact frame.lower at_.lower ⟨linkRel.1.1, ipRel.1, ipNow⟩ linkRel.1.2.extract inner.records ipRel.2.extract arp
    · unfold PublicTcpReached; rw [frame.synced.tcp_at_mtu]; exact tcpRel
    · exact ⟨PublicSourceHistory.OnRows.carrier ⟨logged, q, tagged, st⟩ frame.table aligned.source_positions,
        ⟨q, tagged, st, aligned⟩, ⟨owing, ledger, owes⟩, frame.rooms, ledgerKept.order at_.udp.order⟩
    · exact ⟨⟨linkKept, ipRel.1.kept, LinkedRecords.append at_.crossed.lower.linked inner.records⟩, ipRel.1.kept,
        tcpRel.1.1, st.kept.toKept,
        _, _, by rw [nextLog]; exact wasCrossing.append crossing, at_.endsRead nextLog aligned wasRead read_,
        by rw [unlesson_append]; exact LinkedRecords.append wasLinked passed, Merge.append wasMerged merged⟩
    · exact .inl frame.synced
    · exact linkRel.2
  · exact ⟨linkRel.1.1, ipRel.1, by rw [(callTime_eq_val_of_le_max_instant frame.maxTime).2.2]; exact frame.ready.ipClock⟩
  · refine ⟨sent, octets, ?_, ?_, ?_, fun first handed is => by rw [alone first handed is],
      fun {crossed pair} was => ⟨udp, pairCrossed, ⟨?_, ?_, ?_, ?_⟩, by cases turn <;> exact udpUnits⟩⟩
    · rw [← units, ← passed.written_units]
      simp [PublicModel.transportUnits, writtenUnitsAbove]
    · refine (linkDeviceFrames_append _ _).trans ?_
      rw [linkFrames]; exact congrArg (linkDeviceFrames m.linkEvents ++ ·) linked.symm
    · refine Eq.trans ?_ (congrArg (writtenUnitsDown m.tcpEvents ++ ·) tcpUnits)
      simp [writtenUnitsDown]
    · change PublicUdpCrossing [] next.log _
      rw [nextLog]; exact was.crossing.append crossing
    · exact at_.endsRead nextLog aligned was.read read_
    · change LinkedRecords (unlesson ipLessonCall ipLessonAnswer (m.ipEvents ++ ip)) _
      rw [unlesson_append]; exact LinkedRecords.append was.linked passed
    · exact Merge.append was.merged merged

/-- The four layers before a step, with nothing passed. -/
private theorem step_start {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    (synced : PublicSynced p state m) (ready : PublicTurnReady p state m) {T : U64}
    (clock : IpEgressClockReadyAt T state.ifaceState.stack.ip) (control : Control) :
    Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (ipStill p.R p.MB) (PublicLinkSince m T) (PublicIpTurn m T))
      (publicView state control).lower [] ∧
    PublicTcpSince m (tcpAtMtu state.sockets.tcp.host m.base.mtu) T state.sockets.tcp.host [] ∧
      PublicUdpOn m state.sockets.udp.udp [] := by
  exact ⟨⟨[], ⟨[], [], LayerTimed.start ⟨⟨⟨ready.2.link, .refl⟩, at_.linkLeft⟩,
    at_.link_arp_at (.inl rfl) ready.2.link⟩,
    ⟨LayerTimed.start ⟨⟨ready.2.ip, .refl⟩, rfl⟩, clock⟩, Linked.nil, rfl,
    rfl, rfl, rfl, rfl, .inl rfl, KeepsDeferrals.nil⟩, rfl⟩, at_.tcp.since synced.1 T, ⟨_, _, _, _, at_.udpSince⟩⟩

/-- The pair's write is that of the transport whose turn it is. -/
private theorem pair_wrote {s s' : TransportPair p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr} {tick : U64}
    {room bytes : Slice U8}
    (run : (transportsTakes PTcp PUdp).LayerInst.emit s tick room = ok (s', bytes)) :
    (s.turn = .First → (tcpTakes PTcp).LayerInst.emit s.first tick room = ok (s'.first, bytes) ∧
      s'.second = s.second) ∧
    (s.turn = .Second → (udpTakes PUdp).LayerInst.emit s.second tick room = ok (s'.second, bytes) ∧
      s'.first = s.first) := by
  unfold transportsTakes at run
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable] at run
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.emit at run
  cases turn : s.turn
  · simp only [turn, Std.bind_ok, ↓reduceIte] at run
    obtain ⟨⟨written, wire⟩, emit, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨fun _ => ⟨emit, rfl⟩, nofun⟩
  · simp only [turn, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨written, wire⟩, emit, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨nofun, fun _ => ⟨emit, rfl⟩⟩

/-- A step that did not send wrote nothing. -/
private theorem unsent_trace {D : Type} {driver : device.Device D} {now : time.Instant} {isIp : Bool} {dev dev' : D}
    {went : iface.Went} {entries : List (PublicDeviceEntry D)} {calls : List (PublicDeviceCall D)}
    (order : PublicStepOrder driver now isIp dev went entries calls dev') (unsent : went ≠ .Sent) :
    TxGrantTrace driver now dev [] dev' ∧ calls.filterMap PublicDeviceCall.written = [] := by
  cases order with
  | idle => exact ⟨.nil _, rfl⟩
  | full transmit unavailable => exact ⟨.denied transmit unavailable (.nil _), rfl⟩
  | sent => exact absurd rfl unsent

/-- The one write in the recorded list has the octets of the write the joined layers made. -/
private theorem recorded_write {D : Type} {driver : device.Device D} {now : time.Instant} {isIp : Bool} {dev dev' : D}
    {entries : List (PublicDeviceEntry D)} {calls : List (PublicDeviceCall D)}
    {op : FrameOp (D × List (PublicDeviceEntry D))}
    (order : PublicStepOrder driver now isIp dev .Sent entries calls dev')
    (trace : TxDeviceTrace (trimmedDriver (recordingDevice driver)) now (dev, []) [op] (dev', entries))
    (length : op.bytes.len = op.len) :
    ∃ write : GrantFrameOp D, calls = [.wrote now (publicWriteOf isIp write)] ∧ write.emitted.val = op.bytes.val ∧
      TxGrantTrace driver now dev [write] dev' := by
  obtain ⟨ops, granted, same⟩ := txGrantTrace_of_trimmed_txDeviceTrace trace
    (by intro o here; rcases List.mem_singleton.mp here with rfl; exact length)
  obtain ⟨seen, rfl⟩ : ∃ seen, ops = [seen] := by
    have one := congrArg List.length same
    simp only [List.length_map, List.length_singleton] at one
    exact List.length_eq_one_iff.mp one
  have octets : seen.emitted = op.bytes := by simpa using same
  obtain ⟨_, entries', calls', list, again, shown, _⟩ := TxGrantTrace.entries (writes := [.throughLink seen]) granted
  rw [List.nil_append] at list
  change entries = entries' at list
  subst list
  cases order with
  | idle none_ => rcases none_ with no | no <;> cases no
  | @sent _ len buffer emitted written back transmit enough length' filled send =>
    refine ⟨⟨dev, len, buffer, emitted, written, dev'⟩, rfl, ?_, .sent transmit enough length' filled send (.nil _)⟩
    change PublicDeviceOrder driver dev _ calls' dev' at again
    generalize list : ([.asked now dev len (some buffer) (some written) (back (some written)),
      .sent (back (some written)) dev'] : List (PublicDeviceEntry D)) = whole at again
    cases again with
    | done | nothing | received => cases list
    | noRoom _ _ rest =>
      obtain ⟨_, rfl⟩ := List.cons.inj list
      cases rest
    | @wrote _ _ _ _ len' buffer' emitted' written' _ write _ _ _ enough' lengthTwo filled' _ operation rest =>
      obtain ⟨first, others⟩ := List.cons.inj list
      obtain ⟨_, _, rfl, sameBuffer, sameWritten, _⟩ := PublicDeviceEntry.asked.inj first
      obtain rfl := Option.some.inj sameBuffer
      obtain rfl := Option.some.inj sameWritten
      obtain ⟨_, rfl⟩ := List.cons.inj others
      cases rest
      have plain : write = DeviceTransmitFrame.plain (.throughLink seen) := by
        simpa [PublicDeviceCall.frame] using shown
      have one : write.operation.emitted = seen.emitted := by rw [plain]; rfl
      rw [← octets, ← one, operation]
      change emitted.val = emitted'.val
      have fits : emitted.length ≤ buffer.length := by
        change emitted.len.val ≤ _; rw [length']; exact enough
      have fits' : emitted'.length ≤ buffer.length := by
        change emitted'.len.val ≤ _; rw [lengthTwo]; exact enough
      have equal := congrArg (fun l => l.val.take len.val) (filled.symm.trans filled')
      rw [← length'] at equal
      change (grantWriteback buffer emitted).val.take emitted.length = _ at equal
      rw [grantWriteback_take fits, length', ← lengthTwo] at equal
      exact equal.trans (grantWriteback_take fits')

/-- A pair of transports that gave no unit: neither did. -/
private theorem none_passed {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {turn : layer.Turn} {lower : Network p.R p.MB}
    {upper : TransportPair p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr} {L U}
    (numbers : upper.first_number = fictionet_layer_tcp.PROTOCOL ∧ upper.second_number = fictionet_layer_udp.PROTOCOL)
    (below : Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (ipStill p.R p.MB) (PublicLinkSince m T) (PublicIpTurn m T)) lower L)
    (above : PairInv ipUpRouted (PublicTcpSince m host T) (PublicUdpOn m) upper U) (linked : LinkedRecords L U)
    (cameNone : came L = []) (downNone : downs L = []) (units : writtenUnitsDown U = [])
    (silent : arrivals U = [] ∧ ups U = [] ∧ OneSend m.base.ipCfg.mtu.val U) :
    StepPassed m host T turn none [] lower upper.first upper.second := by
  obtain ⟨tcp, udp, tcpLive, udpLive, merged⟩ := above
  rw [numbers.1, numbers.2] at merged
  have split := merged.written_units_interleave
  rw [units] at split
  obtain ⟨one, two⟩ : writtenUnitsDown tcp = [] ∧ writtenUnitsDown udp = [] := by
    generalize writtenUnitsDown tcp = a, writtenUnitsDown udp = b at split
    cases split; exact ⟨rfl, rfl⟩
  refine ⟨L, U, tcp, udp, below, tcpLive, kept_of_on udpLive, merged, linked, cameNone, ?_, units, ?_, ?_, nofun,
    silent⟩
  · rw [framesOf_wrote (by rw [cameNone]; rfl), downNone]; rfl
  · rw [one]; cases turn <;> rfl
  · rw [two]; cases turn <;> rfl

/-- The unit of the transport that sent, with nothing of the other. -/
private theorem unit_passed {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {turn : layer.Turn} {lower : Network p.R p.MB}
    {first : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {second : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr}
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {octets bytes : List U8}
    {device : fictionet_interface_frames.Device}
    (below : Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (ipStill p.R p.MB) (PublicLinkSince m T) (PublicIpTurn m T)) lower
      [.above (.unit request octets), .down (.unit device bytes)])
    (tcpLive : PublicTcpSince m host T first (match turn with | .First => [.down (.unit request octets)] | .Second => []))
    {keep : List PublicUdpOrdinalEntry → List (Nat × UdpOutcome) → Prop}
    (udpLive : UdpKept m second (match turn with | .First => [] | .Second => [.down (.unit request octets)]) keep) :
    StepPassed m host T turn (some (request, octets)) [.transmitted bytes] lower first second keep := by
  cases turn with
  | First =>
    exact ⟨_, _, _, _, below, tcpLive, udpLive, Merge.first [.down (.unit request octets)] .nil
      (fun _ no => nomatch no), ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, fun _ _ is => by cases is; rfl, rfl, rfl, Nat.le_refl _,
      fun _ here => nomatch List.mem_singleton.mp here⟩
  | Second =>
    exact ⟨_, _, _, _, below, tcpLive, udpLive, Merge.second [.down (.unit request octets)] .nil
      (fun _ no => nomatch no), ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, nofun, rfl, rfl, Nat.le_refl _,
      fun _ here => nomatch List.mem_singleton.mp here⟩

end Passed

local notation "PTcp" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => p.udp.fictionet_layer_udpmemoryMemoryInst

/-- One step of either transport, from any reached state: the step of the model, the raw
entries of this run on a recording device, and the unit IP was given. -/
theorem PublicPollAt.transport_turn_placed (spec : PublicIpSpec p) (udpLaws : PublicUdpLawfulSince p) {before after : p.State} {m : PublicModel p} {turn : layer.Turn} {isIp : Bool}
    {now : time.Instant} {went : iface.Went} (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (step : PublicTurnStep turn isIp p.driver now before after went) (at_ : PublicPollAt p before m)
    (synced : PublicSynced p before m) (ready : PublicTurnReady p before m) :
    ∃ entries calls unit, PublicStepOrder p.driver now isIp before.dev went entries calls after.dev ∧
      (∀ recorded, PublicTurnStep (p := p.recording) turn isIp (recordingDevice p.driver) now
        (PublicProfile.withEntries before recorded) (PublicProfile.withEntries after (recorded ++ entries)) went) ∧
      PublicPollRan p before after m
        (fun events => PublicDeviceSent p now before after events ∧ events = calls.filterMap PublicDeviceCall.written)
        (fun next => PublicSynced p after next ∧ PublicTurnReady p after next ∧
          PublicTurnUnit turn went calls m next unit ∧ PublicSentStill m next ∧
          PublicTurnNative p turn isIp now before after m next unit) := by
  have linkMtu := m.base.linkMtu
  let tick := before.ifaceState.stack.last_now
  let u := publicUnlimited before
  let v := publicUnlimited after
  let control : Control := ⟨.First, .Nothing, .Nothing⟩
  obtain ⟨entries, calls, order, all⟩ : ∃ entries calls,
      PublicStepOrder p.driver now isIp before.dev went entries calls after.dev ∧
      ∀ recorded, PublicTurnStep (p := p.recording) turn isIp (recordingDevice p.driver) now
        (PublicProfile.withEntries before recorded) (PublicProfile.withEntries after (recorded ++ entries)) went := by
    cases turn with
    | First => exact tcp_step_recorded step
    | Second => exact udp_step_recorded step
  have cap : tick.val < U64.max := Nat.lt_of_le_of_lt at_.lower.maxTime max_instant_lt_u64_max
  have clock : IpEgressClockReadyAt tick before.ifaceState.stack.ip :=
    IpPollClockReady.toIpEgressClockReadyAt ⟨at_.lower.ready, cap, ready.1⟩
  obtain ⟨lowerLive, tcpLive, udpLive⟩ := step_start at_ synced ready clock control
  -- the step, and what it leaves of the interface and the tables
  obtain ⟨_, _, _, joinedAfter, _⟩ := at_.turn_wrote spec udpLaws linkMtu medium step synced ready
  obtain ⟨frame, sameClock⟩ := at_.turn_frame spec step synced joinedAfter
  have fresh : IpLast6FreshAtPollClock after.ifaceState.stack := by
    obtain ⟨_, _, ⟨_, ⟨_, _, _, ⟨_, clock⟩, _⟩, _⟩, _⟩ := joinedAfter
    exact ⟨fun live => by rw [sameClock]; exact clock.settled live, clock.fresh⟩
  have kept : SocketsKept before.sockets after.sockets := by
    cases turn with
    | First => exact tcp_step_kept step
    | Second => exact udp_step_kept step
  have finish {unit : Option PublicTransportUnit} {control : Control} (writes : List (GrantFrameOp p.D))
      {keep : List PublicUdpOrdinalEntry → List (Nat × UdpOutcome) → Prop}
      (passed : StepPassed m (tcpAtMtu before.sockets.tcp.host m.base.mtu) tick turn unit (writes.map fun write => .transmitted write.emitted.val)
        (publicView after control).lower after.sockets.tcp.host after.sockets.udp.udp keep)
      (trace : TxGrantTrace p.driver now before.dev writes after.dev)
      (written : calls.filterMap PublicDeviceCall.written = writes.map fun op => .transmitted (publicWriteOf isIp op))
      (sent : unit.isSome = true ↔ went = .Sent)
      (octets : ∀ handed, unit = some handed → ∃ now write front padding, calls = [.wrote now write] ∧
        write.operation.emitted.val = front ++ handed.2 ++ List.replicate padding 0#u8)
      (listed : ∀ calls, turnStepCalls p turn isIp now before = ok calls → unit.toList = ipCallsUnits calls)
      (permitted : ∀ next : PublicModel p, (∃ ends, next.ended = m.ended ++ ends ∧ keep next.accepted ends) →
        turn = .Second → PublicUdpPermitted p before after m next unit) :
      ∃ entries calls unit, PublicStepOrder p.driver now isIp before.dev went entries calls after.dev ∧
        (∀ recorded, PublicTurnStep (p := p.recording) turn isIp (recordingDevice p.driver) now
          (PublicProfile.withEntries before recorded) (PublicProfile.withEntries after (recorded ++ entries)) went) ∧
        PublicPollRan p before after m
          (fun events => PublicDeviceSent p now before after events ∧ events = calls.filterMap PublicDeviceCall.written)
          (fun next => PublicSynced p after next ∧ PublicTurnReady p after next ∧
            PublicTurnUnit turn went calls m next unit ∧ PublicSentStill m next ∧
          PublicTurnNative p turn isIp now before after m next unit) := by
    refine ⟨entries, calls, unit, order, all, ?_⟩
    have ran := passed_ran at_ passed frame kept rfl sameClock (writes.map (publicWriteOf isIp))
      (device := fun events => PublicDeviceSent p now before after events ∧
        events = calls.filterMap PublicDeviceCall.written)
      ⟨⟨_, by simpa [List.map_map, Function.comp_def] using trace, rfl⟩, by rw [written]; simp [List.map_map]⟩
      (by simp [List.map_map, Function.comp_def])
      (by
        intro op here
        obtain ⟨_, _, same⟩ := List.mem_map.mp here
        cases isIp with
        | false => cases same
        | true =>
          rw [← at_.lower.medium]
          revert medium
          cases before.ifaceState.stack.link.medium <;> simp [isIpMediumBool])
      sent octets
      (by
        have linked : (calls.filterMap fun
              | .wrote _ write => some (.transmitted write.operation.emitted.val) | _ => none) =
            (calls.filterMap PublicDeviceCall.written).filterMap fun
              | .transmitted write => some (LinkDeviceFrame.transmitted write.operation.emitted.val) | _ => none := by
          rw [List.filterMap_filterMap]
          exact List.filterMap_congr fun call _ => by cases call <;> rfl
        rw [linked, written]
        simp [List.filterMap_map])
    exact ran.weaken (fun _ h => h) fun next _ _ h => ⟨h.1, ⟨fresh, h.2.1⟩, h.2.2.1, h.2.2.2.1, listed,
      permitted next h.2.2.2.2⟩
  have small : m.base.mtu.val ≤ 65535 := by
    obtain ⟨_, _, ⟨_, ⟨_, _, _, ip, _⟩, _⟩, _⟩ := joinedAfter
    exact publicIp_mtu ip.1
  have net := (turnNet_lawful (T := tick) spec linkMtu cap small).unlessoned (ci := ipLessonCall) (ai := ipLessonAnswer)
  have transports := publicTransports_lawful (m := m) (host := tcpAtMtu before.sockets.tcp.host m.base.mtu) (T := tick) (heard := False) udpLaws
  let chosen := joinedView (u.chooseTransport turn).ifaceState u.sockets control
  have upperLive : PairInv ipUpRouted (PublicTcpSince m (tcpAtMtu before.sockets.tcp.host m.base.mtu) tick) (PublicUdpOn m) chosen.upper [] :=
    ⟨[], [], tcpLive, udpLive, .nil⟩
  have configured : m.base.link.Rel₁ u.ifaceState.stack.link m.linkLog m.linkEvents := ready.2.link
  rw [m.base.linkRel] at configured
  have media : u.ifaceState.stack.link.medium = if isIp then .Ip else .Ethernet := by
    change before.ifaceState.stack.link.medium = _
    rw [medium]
    cases before.ifaceState.stack.link.medium <;> rfl
  have ipMtu := ready.2.ip.egressMtu
  have own (bare : isIp = true) : StackDriven.Own
      (⟨u.ifaceState.stack, ⟨u.sockets.tcp.host, u.sockets.udp.udp⟩⟩ :
        StackDriven.State p.R p.MB p.TM p.B p.G p.C p.O p.UM p.U p.P p.Rows p.Addr) := by
    have isBare : u.ifaceState.stack.link.medium = .Ip := by rw [media, bare]; rfl
    refine ⟨at_.lower.ready.linkDue, ?_, fun _ => ?_, at_.lower.ready.ipClock⟩
    · change before.ifaceState.stack.link.now.val ≤ _
      rw [callTime_eq_val_of_lt_max cap]
      exact at_.lower.ready.linkClock
    · have baseBare := (configuredLinkRelForMedium_media configured).1.symm.trans isBare
      rw [baseBare] at configured
      obtain ⟨_, device, nd⟩ := BareIpConfigRel.configured_link_mtus linkMtu configured.1
      have ipDevice : before.ifaceState.stack.ip.host.config.mtu.val = m.base.mtu.val := by
        rw [ipMtu.device, m.base.ipMtu]
      exact ⟨by rw [device]; exact ipDevice.symm, by rw [nd]; exact ipDevice.symm⟩
  obtain ⟨ran, -⟩ := PublicTurnStep.unlimited step
  have unsentUnits (unsent : went ≠ .Sent) : ∀ calls, turnStepCalls p turn isIp now before = ok calls →
      (none : Option PublicTransportUnit).toList = ipCallsUnits calls := fun _ made =>
    (turn_unsent_units medium step made unsent).symm
  cases went with
  | Nothing =>
    have passed : StepPassed m (tcpAtMtu before.sockets.tcp.host m.base.mtu) tick turn none [] (publicView after control).lower after.sockets.tcp.host
        after.sockets.udp.udp := by
      cases turn with
      | First =>
        obtain ⟨sameIface, _, idle, prepared, sockets⟩ := tcp_step_nothing_inv step
        obtain ⟨_, _, _, again, grew, kept, _⟩ := publicTcp_lawful.prepare tick rfl tcpLive
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans prepared)
        obtain rfl := grew.eq_of_not id
        unfold publicView
        rw [sameIface, sockets]
        exact ⟨[], [], [], [], lowerLive, kept, kept_of_on udpLive, .nil, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, nofun,
          rfl, rfl, Nat.zero_le _, nofun⟩
      | Second =>
        obtain ⟨sameIface, _, idle, prepared, sockets⟩ := udp_step_nothing_inv step
        obtain ⟨_, _, _, again, grew, kept, _⟩ := (udpLaws m).1.prepare tick trivial udpLive
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans prepared)
        obtain rfl := grew.eq_of_not id
        unfold publicView
        rw [sameIface, sockets]
        exact ⟨[], [], [], [], lowerLive, tcpLive, kept_of_on kept, .nil, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, nofun,
          rfl, rfl, Nat.zero_le _, nofun⟩
    exact finish [] passed (unsent_trace order nofun).1 (unsent_trace order nofun).2 (by simp) (by simp)
      (unsentUnits nofun) fun _ _ _ _ no => nomatch no
  | Retry =>
    obtain ⟨-, retried⟩ := scheduled_upper_retry_of_native_step (turn := turn) (before := u) (after := v)
      control ran fun _ request header run => at_.header_bound spec request header run
    obtain ⟨L, U, below, above, linked, cameNone, downNone, units, arrivedNone, upNone, one, named⟩ :=
      retry_passed (s := chosen) net transports
      ((turnOuter_lookups (T := tick) spec udpLaws).unlessoned ipLessonCall ipLessonAnswer) rfl lowerLive ⟨upperLive,
        fromBelow_nil⟩
      retried
    exact finish (control := { control with transportPending := .Nothing }) []
      (none_passed ⟨rfl, rfl⟩ below above.1 linked cameNone downNone units ⟨arrivedNone, upNone, one, fun _ here =>
        let ⟨rq, _, there, header⟩ := named _ here
        ⟨rq, there, at_.network_most4 rfl rfl header⟩⟩) (unsent_trace order nofun).1
      (unsent_trace order nofun).2 (by simp) (by simp) (unsentUnits nofun)
      fun _ _ _ _ no => nomatch no
  | Full =>
    obtain ⟨offset, request, total, joinedOut, room, reserved, related, -⟩ :=
      native_transport_full_exact (point := ⟨u, control, joinedView u.ifaceState u.sockets control⟩) (after := v)
        rfl media (fun bare {request header} run => by
          refine bare_ip_offer_fits_link_of_payload_bounds (own bare) (by rw [media, bare]; rfl) ipMtu.payload run) ran
    obtain rfl : joinedOut = _ := related
    obtain ⟨U, below, above, cameNone, downNone, units, arrivedNone, upNone⟩ :=
      reserve_passed (s := chosen) net transports rfl lowerLive ⟨upperLive, fromBelow_nil⟩ reserved
    exact finish (control := { control with transportPending := .Upper offset request total }) []
      (none_passed ⟨rfl, rfl⟩ below above.1 ⟨by simp [cameNone], by simp [downNone]⟩ rfl rfl units
        ⟨arrivedNone, upNone, by simp [downNone], fun _ here => by
          have := mem_came_never.mpr here
          rw [cameNone] at this
          exact (List.not_mem_nil this).elim⟩)
      (unsent_trace order nofun).1 (unsent_trace order nofun).2 (by simp) (by simp) (unsentUnits nofun)
      fun _ _ _ _ no => nomatch no
  | Sent =>
    obtain ⟨recorded, -⟩ := PublicTurnStep.unlimited (p := p.recording) (all [])
    obtain ⟨op, wire, emission, trace, bytes, length⟩ :=
      native_transport_sent_exact (start := publicUnlimited (PublicProfile.withEntries before []))
        (after := publicUnlimited (PublicProfile.withEntries after ([] ++ entries))) control media own
        (fun _ => ipMtu.payload)
        (fun eth => (configuredLinkRelForMedium_media configured).2 (by rw [media, eth]; rfl))
        (deviceTransmitExact_of_exactTxGrant _ (trimmedDriver_exactTxGrant (recordingDevice p.driver) now)) recorded
    obtain ⟨write, one, octets, granted⟩ := recorded_write order trace length
    obtain ⟨_, _, _, outer, total, input, prepared, header, totalLen, inputLen, emitted, settled⟩ := emission
    obtain ⟨emitLength, wrapLength⟩ := scheduledUpperSend.write_lengths (s := chosen) net transports rfl
      (history := []) ⟨[], [], lowerLive, ⟨upperLive, fromBelow_nil⟩, Linked.nil, rfl, rfl, rfl, rfl, rfl, .inl rfl,
        KeepsDeferrals.nil⟩
      prepared header totalLen
    obtain ⟨room, assembled, sent⟩ := scheduled_upper_send_of_iface_emit prepared header totalLen inputLen
      emitLength wrapLength emitted
    obtain ⟨unit, upper, payload, device, front, padding, picked, roomLen, wrote, below, extent, whole⟩ :=
      send_passed (s := chosen) (bytes := wire.val) net transports rfl lowerLive ⟨upperLive, fromBelow_nil⟩ sent
    -- what UDP keeps of a datagram from 0.0.0.0
    let keep : List PublicUdpOrdinalEntry → List (Nat × UdpOutcome) → Prop := fun accepted ends => turn = .Second →
      ∃ id, ends = [(id, .sent payload.val)] ∧ (unit.requested.initializing = true →
        PublicPermittedSend p before.sockets.udp.udp after.sockets.udp.udp m tick accepted unit payload.val id)
    obtain ⟨asks, sizes, passed⟩ : TurnAsks p turn before unit ∧ unit.len.val = unit.requested.payload.val ∧
        StepPassed m (tcpAtMtu before.sockets.tcp.host m.base.mtu) tick turn (some (unit.requested, payload.val)) [.transmitted wire.val]
          (publicView after control).lower after.sockets.tcp.host after.sockets.udp.udp keep := by
      cases turn with
      | First =>
        obtain ⟨own_, written, ready_⟩ : ∃ unit written,
            (StackGlue.tcpLayer PTcp).prepare before.sockets.tcp.host tick = ok (some unit, written) := by
          cases isIp with
          | true =>
            obtain ⟨unit, _, _, written, _, _, _, prepared, _⟩ := tcp_ip_step_sent_operations p.driver p.tcp p.udp step
            exact ⟨unit, written, prepared⟩
          | false =>
            obtain ⟨unit, _, _, _, _, _, written, _, _, _, prepared, _⟩ :=
              tcp_eth_step_sent_operations p.driver p.tcp p.udp step
            exact ⟨unit, written, prepared⟩
        have same := pair_prepare_tcp_ready PTcp PUdp before.sockets.tcp.host written before.sockets.udp.udp
          before.sockets.udp.udp .First control.holder tick own_ ready_ (by intro no; cases no)
        obtain ⟨one, rfl⟩ := Library.ok_pair_inj (same.symm.trans picked)
        obtain rfl := Option.some.inj one
        obtain ⟨wroteTcp, other⟩ := (pair_wrote wrote).1 rfl
        obtain ⟨_, _, _, again, grew, _, outputs⟩ := publicTcp_lawful.prepare tick rfl tcpLive
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans ready_)
        obtain rfl := grew.eq_of_not id
        obtain ⟨_, sized, canEmit, _⟩ := outputs _ rfl
        obtain ⟨_, _, ranEmit, _, kept⟩ := canEmit room roomLen
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ranEmit.symm.trans wroteTcp)
        have still : after.sockets.udp.udp = before.sockets.udp.udp := other
        exact ⟨⟨_, ready_⟩, sized, unit_passed below kept
          ((kept_of_on (show PublicUdpOn m after.sockets.udp.udp [] by rw [still]; exact udpLive)).imp
            fun _ _ _ no => nomatch no)⟩
      | Second =>
        obtain ⟨own_, written, ready_⟩ : ∃ unit written,
            (StackGlue.udpLayer PUdp).prepare before.sockets.udp.udp tick = ok (some unit, written) := by
          cases isIp with
          | true =>
            obtain ⟨unit, _, _, written, _, _, _, prepared, _⟩ := udp_ip_step_sent_operations p.driver p.tcp p.udp step
            exact ⟨unit, written, prepared⟩
          | false =>
            obtain ⟨unit, _, _, _, _, _, written, _, _, _, prepared, _⟩ :=
              udp_eth_step_sent_operations p.driver p.tcp p.udp step
            exact ⟨unit, written, prepared⟩
        have same := pair_prepare_udp_ready PTcp PUdp before.sockets.tcp.host before.sockets.tcp.host
          before.sockets.udp.udp written .Second control.holder tick own_ ready_ (by intro no; cases no)
        obtain ⟨one, rfl⟩ := Library.ok_pair_inj (same.symm.trans picked)
        obtain rfl := Option.some.inj one
        obtain ⟨wroteUdp, other⟩ := (pair_wrote wrote).2 rfl
        obtain ⟨_, _, _, again, grew, _, outputs⟩ := (udpLaws m).1.prepare tick trivial udpLive
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans ready_)
        obtain rfl := grew.eq_of_not id
        obtain ⟨_, sized, canEmit, _⟩ := outputs _ rfl
        obtain ⟨_, _, ranEmit, _, kept⟩ := canEmit room roomLen
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ranEmit.symm.trans wroteUdp)
        have still : after.sockets.tcp.host = before.sockets.tcp.host := other
        exact ⟨⟨_, ready_⟩, sized, unit_passed below
          (show PublicTcpSince m (tcpAtMtu before.sockets.tcp.host m.base.mtu) tick after.sockets.tcp.host [] by rw [still]; exact tcpLive)
          ((permitted_kept at_ ready_ sized roomLen wroteUdp kept).imp fun _ _ holds _ => holds)⟩
    have same : write.emitted.val = wire.val := by rw [octets, bytes]
    -- the two headers before the unit, and the listed `wrap`
    obtain ⟨one_, rfl⟩ := Library.ok_pair_inj (picked.symm.trans prepared)
    obtain rfl := Option.some.inj one_
    obtain ⟨head, ipHeader, long⟩ := network_header_length header
    have kind : linkRoom isIp = linkRoom (isIpMediumBool before.ifaceState.stack.link.medium) := by rw [medium]
    have length := extent header
    have octetsLen : payload.val.length = unit.len.val := (emitLength roomLen wrote).trans roomLen
    refine finish [write] (keep := keep) (by simpa [same] using passed) granted (by rw [one]; rfl) (by simp)
      (fun handed is => ?_) (fun made listed => ?_) fun next ⟨ends, ended, holds⟩ second handed is => ?_
    · obtain rfl := Option.some.inj is
      exact ⟨now, _, front, padding, one, by rw [publicWriteOf_operation, same]; exact whole⟩
    · rw [one] at order
      exact (turn_unit_native medium step (all []) order listed asks ipHeader
        (at_.wrap_behind ipHeader sizes) (length.trans (long.trans (by rw [kind]; rfl))) octetsLen
        (by rw [publicWriteOf_operation, same]; exact whole)).symm
    · obtain rfl := Option.some.inj is
      obtain ⟨id, only_, sent_⟩ := holds second
      exact ⟨id, by rw [ended, only_], fun acquires => ⟨unit, rfl, sent_ acquires⟩⟩

theorem public_transport_step (spec : PublicIpSpec p) (udpLaws : PublicUdpLawfulSince p) {before after : p.State}
    {turn : layer.Turn} {isIp : Bool} {now : time.Instant} {went : iface.Went}
    (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (step : PublicTurnStep turn isIp p.driver now before after went) :
    PublicTransportStep p turn isIp now went before after := fun m at_ synced ready => by
  obtain ⟨entries, calls, unit, order, _, ran⟩ := at_.transport_turn_placed spec udpLaws medium step synced ready
  exact ran.weaken (fun _ h => h.1) fun _ _ _ ⟨same, ready, placed, sent, native⟩ =>
    ⟨⟨same, ready⟩, sent, entries, calls, unit, order, placed, native⟩

theorem public_tcp_step_law (spec : PublicIpSpec p) (udpLaws : PublicUdpLawfulSince p) :
    PublicTcpStepLaw p :=
  fun medium step => public_transport_step (turn := .First) spec udpLaws medium step

theorem public_udp_step_law (spec : PublicIpSpec p) (udpLaws : PublicUdpLawfulSince p) :
    PublicUdpStepLaw p :=
  fun medium step => public_transport_step (turn := .Second) spec udpLaws medium step

#print axioms PublicPollAt.transport_turn_placed
#print axioms public_tcp_step_law
#print axioms public_udp_step_law

end StackGlue.Poll
