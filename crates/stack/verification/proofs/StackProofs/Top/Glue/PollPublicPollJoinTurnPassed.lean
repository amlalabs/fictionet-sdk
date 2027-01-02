import LinkLayer.Top.LimitKept
import StackProofs.Top.Glue.PollNetTraceIpWrote
import StackProofs.Top.Glue.PollNetworkMost
import StackProofs.Top.Glue.PollPublicPollJoinSent
import StackProofs.Top.Glue.PollPublicPollJoinTurnDone
import StackProofs.Top.Glue.PollPublicPollJoinTurnLayers
import StackProofs.Top.Glue.PollPublicPollJoinUdpKept
import StackProofs.Top.Glue.PollScheduledTransportRetry

/-! # What the layers passed in a transport's turn that stays with no packet inside the host

The joined layers from the state before the turn: the unit that left, or nothing. -/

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
theorem retry_passed
    {fillsLo : Option (Rq → Nat)} (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower (fills := fillsLo))
    {fillsUp : Option (Rq' → Nat)} (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper (fills := fillsUp))
    (res : JoinResolution lo up lowerInv upperInv okT) (timeOk : okT tick)
    (lowerLive : lowerInv s.lower []) (upperLive : upperInv s.upper [])
    {goes : Rq → Prop} (retry : UpperRetry lo.LayerInst up.LayerInst goes s tick after) :
    ∃ L' U', lowerInv after.lower L' ∧ upperInv after.upper U' ∧ LinkedRecords L' U' ∧ came L' = [] ∧
      downs L' = [] ∧ writtenUnitsDown U' = [] ∧ arrivals U' = [] ∧ ups U' = [] ∧ (downs U').length ≤ 1 ∧
      (∀ why, .unsent why ∈ U' → ∃ rq next, .down (.request rq) ∈ U' ∧
        lo.LayerInst.header s.lower rq = ok (.Never why, next)) ∧ StackAccept.Answered U' ∧ ∀ rq, RequestIn L' rq → goes rq := by
  obtain ⟨h, grew, ended⟩ := retry.histories lowerLaws upperLaws res timeOk lowerLive upperLive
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
  rcases ended with ⟨rq, why, _, goes, header, keptLower, keptUpper⟩ | ⟨token, keptLower, keptUpper⟩
  · refine ⟨_, _, keptLower, keptUpper, ⟨?_, ?_⟩, rfl, rfl, ?_, by simp [arrivedNone], by simp [upNone],
      by simp [downNone], fun f here => ?_,
      .append (.of_silent cameNone downNone) trivial, fun _ here => ?_⟩
    · simp [cameNone]
    · simp [downNone, Item.asked]
    · unfold writtenUnitsDown; rw [downs_append, downNone]; rfl
    · obtain rfl : f = why := by simpa using (List.mem_append.mp here).resolve_left quiet
      exact ⟨_, _, by simp, header⟩
    · obtain rfl : _ = rq := by simpa [RequestIn] using here
      exact goes
  · refine ⟨_, _, keptLower, keptUpper, ?_⟩
    cases token <;>
      exact ⟨⟨by simp [cameNone], by simp [downNone]⟩, by simp, by simp, by simp [writtenUnitsDown, downNone],
        by simp [arrivedNone], by simp [upNone], by simp [downNone],
        fun _ here => (quiet (by simpa using here)).elim,
        .of_silent (by simp [cameNone]) (by simp [downNone]), by simp [RequestIn]⟩

/-- An output put off for want of room: no unit passes. -/
theorem reserve_passed
    {fillsLo : Option (Rq → Nat)} (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower (fills := fillsLo))
    {fillsUp : Option (Rq' → Nat)} (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper (fills := fillsUp))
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

/-- An output that went: one unit above the lower layer, and the bytes the lower layer made of it. The lower layer writes a header and may complete the
first `fillsLo` octets of the unit; the rest stands in the bytes as it was handed over. -/
theorem send_passed
    {fillsLo : Option (Rq → Nat)} (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower (fills := fillsLo))
    {fillsUp : Option (Rq' → Nat)} (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper (fills := fillsUp))
    (timeOk : okT tick) (lowerLive : lowerInv s.lower []) (upperLive : upperInv s.upper [])
    {room assembled : Slice U8} {bytes : List U8}
    (send : scheduledUpperSend lo.LayerInst up.LayerInst s tick room assembled = ok (some (after, bytes))) :
    ∃ (unit : layer.Header Rq) (upper : U) (payload frame : Slice U8) (outer : layer.Header Rd) (lower : L) (front body : List U8)
        (padding : Nat),
      up.LayerInst.prepare s.upper tick = ok (some unit, upper) ∧ room.length = unit.len.val ∧
      up.LayerInst.emit upper tick room = ok (after.upper, payload) ∧
      lo.LayerInst.header s.lower unit.requested = ok (.Now outer, lower) ∧ assembled.length = outer.len.val + unit.len.val ∧
      assembled.val.drop outer.len.val = payload.val ∧
      lo.LayerInst.wrap lower tick unit.requested assembled = ok (after.lower, frame) ∧ bytes = pad outer.least.val frame.val ∧
      front.length = outer.len.val ∧ body.length = payload.val.length ∧
      body.drop (fillsLo.elim 0 (· unit.requested)) = payload.val.drop (fillsLo.elim 0 (· unit.requested)) ∧
      bytes = front ++ body ++ List.replicate padding 0#u8 := by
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
          obtain ⟨_, frame, ranWrap, wrapLen, suffix, _⟩ :=
            canWrap tick timeOk assembled fits.2 (rest.symm ▸ sized)
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ranWrap.symm.trans wrapped)
          refine ⟨unit, _, payload, frame, outer, _, frame.val.take outer.len.val, frame.val.drop outer.len.val,
            outer.least.val - frame.val.length, prepared, fits.1, emitted, header, by omega, same, ranWrap, rfl,
            ?_, ?_, ?_, ?_⟩
          · have long : outer.len.val ≤ frame.val.length := by
              change _ ≤ frame.length; rw [wrapLen]; exact fits.2
            rw [List.length_take]; omega
          · rw [← same, List.length_drop, List.length_drop]; exact congrArg (· - _) wrapLen
          · rw [← same, List.drop_drop, List.drop_drop]; exact suffix
          · rw [List.take_append_drop]; rfl
        · rw [ite_eq_right same] at send
          cases Library.ok_inj send
      · rw [ite_eq_right fits] at send
        cases Library.ok_inj send

end Histories

section Passed

local notation "PTcp" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => p.udp.fictionet_layer_udpmemoryMemoryInst

/-- What a step tells of the events it logged at IP and at TCP, and of the datagrams of UDP that ended in it. -/
structure StepTells where
  ip : List IpLayerTop.IpNativeRoutedEv → Prop := fun _ => True
  tcp : List TcpLayerTopJoin.TcpSettleEv → Prop := fun _ => True
  ended : List (Nat × UdpOutcome) → Prop := fun _ => True

/-- IP went on from the model at the time `T`, and has its clock and route cache there. `tells` holds of what it logged. -/
def PublicIpPassed (m : PublicModel p) (T : U64) (tells : List IpLayerTop.IpNativeRoutedEv → Prop) (ip : StackDriven.IpState p.ip)
    (h : List PollIpEv) : Prop :=
  (∃ es, PublicIpStayed m ip (m.ipLog ++ es) (m.ipEvents ++ h) ∧ PublicIpAt m T (m.ipLog ++ es) ∧
    (m.Inside m.ipLog → m.Inside (m.ipLog ++ es)) ∧ tells es) ∧ IpEgressClockReadyAt T ip

/-- TCP went on from `host` at the log and history of `m`, and `tells` holds of what it logged. No socket called it. -/
def PublicTcpPassed (m : PublicModel p) (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) (T : U64)
    (tells : List TcpLayerTopJoin.TcpSettleEv → Prop) (t : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O)
    (h : List TcpLayerTopJoin.LayerEvSettle) : Prop :=
  (∃ es, TcpSinceRel PTcp p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu host m.tcpLog t
    (m.tcpLog ++ es) (m.tcpEvents ++ h) ∧ Stamped m.tcpRules m.tcpLog T (m.tcpLog ++ es) ∧ tells es) ∧ NoCallAbove h

theorem PublicTcpSince.passed {m : PublicModel p} {host t : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {h}
    (since : PublicTcpSince m host T t h) : PublicTcpPassed m host T (fun _ => True) t h :=
  ⟨since.1.imp fun _ kept => ⟨kept.1, kept.2, trivial⟩, since.2⟩

/-- A turn that refused nothing inside the host. The transports asked only for what leaves the host. -/
theorem PublicIpStepped.went {before : p.State} {m : PublicModel p} (at_ : PublicPollAt p before m) {T : U64}
    (settled : HasRoutes before.ifaceState.stack.ip → before.ifaceState.stack.ip.host.now.val = callTime T)
        {tells} {lower : Network p.link p.ip} {L}
    (below : Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv (sending p.link.takes) (ipStill p.ip) (PublicLinkTurn m T) (PublicIpStepped m T tells)) lower L)
    (asks : ∀ rq, RequestIn L rq → ForLink before.ifaceState.stack rq) :
    Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv (sending p.link.takes) (ipStill p.ip) (PublicLinkTurn m T) (PublicIpPassed m T tells)) lower L := by
  obtain ⟨crossed, ⟨link, ip, since, ⟨⟨es, kept, stamped, said⟩, clock⟩, inner, eb, ev, ed, eu, ea, rest⟩, rfl⟩ := below
  have timed : PublicIpAt m T (m.ipLog ++ es) := .of_clock stamped kept.1.2.extract (kept.1.1.clock clock.ceiling)
  refine ⟨crossed, ⟨link, ip, since, ⟨⟨es, kept.stayed, timed, fun was => was.turn at_.ip_at kept.stayed timed
    (fun e here => (kept.1.2.extract e here).2.2) fun rq asked => ⟨fun record here => ?_, at_.lower.medium, settled, asks rq ?_⟩,
        said⟩, clock⟩,
    inner, eb, ev, ed, eu, ea, rest⟩, rfl⟩
  · have there : Told.record record ∈ ups link := inner.up ▸ List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨_, here, rfl⟩, rfl⟩
    obtain ⟨ev, listed, is⟩ := List.mem_filterMap.mp there
    cases ev <;> cases is
    exact since.2 _ listed
  · have through {x} (here : .above x ∈ ip) (packet : notLessonCall ipLessonCall x = true) : .above x ∈ unlesson ipLessonCall
        ipLessonAnswer crossed := by
      refine mem_aboves.mp ?_
      rw [aboves_unlesson, ea]
      exact List.mem_filter.mpr ⟨mem_aboves.mpr here, packet⟩
    exact asked.imp (fun ⟨octets, here⟩ => ⟨octets, through here rfl⟩) (through · rfl)

/-- What the four layers passed in one step, from nothing: `L` between IP and the
transports as IP has it, `U` as the transports have it. They took nothing and handed nothing up,
and the transports handed IP at most one SEND. `tells` holds of what they logged. -/
def StepPassed (m : PublicModel p) (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) (T : U64) (turn : layer.Turn)
    (unit : Option PublicTransportUnit)
    (frames : List LinkDeviceFrame) (lower : Network p.link p.ip)
    (first : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O)
    (second : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr)
    (tells : StepTells := {}) : Prop :=
  ∃ L U tcp udp, Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv (sending p.link.takes) (ipStill p.ip) (PublicLinkTurn m T) (PublicIpPassed m T tells.ip)) lower L ∧
    PublicTcpPassed m host T tells.tcp first tcp ∧ UdpKept m second udp tells.ended ∧
    Merge (Bl := PollIpUp) ipUpRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL U tcp udp ∧
    LinkedRecords L U ∧ came L = [] ∧ framesOf L = frames ∧ writtenUnitsDown U = unit.toList ∧
    (writtenUnitsDown tcp = match turn with | .First => unit.toList | .Second => []) ∧
    (writtenUnitsDown udp = match turn with | .First => [] | .Second => unit.toList) ∧
    (turn = .First → ∀ handed, unit = some handed → tcp = [.down (.unit handed.1 handed.2)]) ∧
    arrivals U = [] ∧ ups U = [] ∧ OneSend m.base.ipCfg.mtu.val U ∧
    StackAccept.Answered U ∧ StackAccept.Answered udp

/-- What passed, read as a step of the model. -/
theorem StepPassed.done {after : p.State} {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64}
    {turn : layer.Turn} {unit : Option PublicTransportUnit} {frames : List LinkDeviceFrame} {control : Control}
    {tells : StepTells}
    (passed : StepPassed m host T turn unit frames (publicView after control).lower after.sockets.tcp.host after.sockets.udp.udp
        tells)
    (calls : List (PublicDeviceCall p.D)) :
    ∃ done : PublicStepDone p, done.Stands m host T after ∧ IpEgressClockReadyAt T after.ifaceState.stack.ip ∧
      m.base.link.Rel₁ (unlimitedStack after.ifaceState.stack).link (m.linkLog ++ done.linkLog) (m.linkEvents ++ done.link) ∧
      done.Gives turn calls unit ∧ linkDeviceFrames done.link = frames ∧ arrivals done.pair = [] ∧ ups done.pair = [] ∧
      (tells.ip done.ipLog ∧ tells.tcp done.tcpLog ∧ tells.ended done.ends) ∧
          (m.Inside m.ipLog → m.Inside (m.ipLog ++ done.ipLog)) := by
  obtain ⟨_, pair, tcp, items,
      ⟨netCrossed, ⟨link, ip, since, ⟨⟨ipLog, ipKept, ipAt, inside, ipSaid⟩, clock⟩, inner, _, cameLink, downLink,
      upIp,
      aboveIp, held, _⟩, rfl⟩, ⟨⟨tcpLog, tcpRel, tcpStamped, tcpSaid⟩, noCall⟩, udpSince, merged, outer, cameNet, framesNet, units,
    tcpUnits, udpUnits,
    alone, arrivedNone, upNone, most, answered, udpAnswered⟩ := passed
  obtain ⟨linkLog, left, linkRel, -⟩ := since.1.left
  obtain ⟨udp, log, accepted, ends, owing, q, tagged, at_, holds⟩ := udpSince
  obtain ⟨ordinary, ran⟩ := id at_.run
  have settled : losts netCrossed = [] := by
    rcases held with none_ | ⟨⟨t, n, b, t', run⟩, -⟩
    · exact none_
    · exact absurd run (LinkLayerTop.arrive_ne_held (s := t) (s' := t') (now := n) b)
  refine ⟨⟨linkLog, link, ipLog, ip, tcpLog, tcp, udp, ordinary, log, accepted, ends, items, pair⟩,
    ⟨left, ipKept, ipAt, tcpRel, tcpStamped, noCall, ⟨owing, q, tagged, at_⟩, ran, udpAnswered, merged, inner.records, ⟨?_, ?_⟩,
      answered, .inr most⟩, clock, linkRel,
    ⟨units, tcpUnits, udpUnits, fun first handed is => ⟨[], alone first handed is, fun _ => rfl⟩⟩, ?_, arrivedNone, upNone,
    ⟨ipSaid, tcpSaid, holds⟩, inside⟩
  · rw [← outer.up, ups_unlesson, ups_unlesson, ← upIp, outs_of_losts _ settled]
  · rw [← outer.down, aboves_unlesson, aboves_unlesson, aboveIp]
  · rw [came_unlesson] at cameNet
    rw [← framesNet, ← framesOf_link, framesOf_wrote (by rw [← cameLink, cameNet]; rfl),
      framesOf_wrote (by rw [came_unlesson, cameNet]; rfl), downs_unlesson, downLink]

/-- Link before a step, with nothing passed. -/
theorem link_start {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m) {finds : Prop}
    (ready : PublicTurnReady p state m finds) {T : U64} : PublicLinkTurn m T (unlimitedStack state.ifaceState.stack).link [] :=
  ⟨LayerTimed.start ⟨⟨⟨ready.lower.link, .refl⟩, at_.linkLeft⟩, at_.link_arp_at (.inl rfl) ready.lower.link, False.elim⟩, nofun⟩

/-- The four layers before a step, with nothing passed. -/
theorem step_start {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    (synced : PublicSynced p state m) {finds : Prop} (ready : PublicTurnReady p state m finds) {T : U64}
    (clock : IpEgressClockReadyAt T state.ifaceState.stack.ip) (control : Control) :
    Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv (sending p.link.takes) (ipStill p.ip) (PublicLinkTurn m T) (PublicIpTurn m T))
      (publicView state control).lower [] ∧
    PublicTcpSince m (tcpAtMtu state.sockets.tcp.host m.base.mtu) T state.sockets.tcp.host [] ∧
      PublicUdpSince m state.sockets.udp.udp [] := by
  exact ⟨⟨[], ⟨[], [], link_start at_ ready,
    ⟨LayerTimed.start ⟨⟨ready.lower.ip, .refl⟩, rfl⟩, clock⟩, Linked.nil, rfl,
    rfl, rfl, rfl, rfl, .inl rfl, KeepsDeferrals.nil⟩, rfl⟩, at_.tcp.since synced T,
    ⟨⟨_, _, _, _, at_.udpSince⟩, .nil⟩⟩

/-- A pair of transports that gave no unit: neither did. -/
theorem none_passed {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {turn : layer.Turn}
    {lower : Network p.link p.ip}
    {upper : TransportPair p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr} {L U}
    (numbers : upper.first_number = fictionet_layer_tcp.PROTOCOL ∧ upper.second_number = fictionet_layer_udp.PROTOCOL)
    (below : Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv (sending p.link.takes) (ipStill p.ip) (PublicLinkTurn m T) (PublicIpPassed m T fun _ => True)) lower L)
    (above : PairInv ipUpRouted (PublicTcpSince m host T) (PublicUdpSince m) upper U) (linked : LinkedRecords L U)
    (cameNone : came L = []) (downNone : downs L = []) (units : writtenUnitsDown U = [])
    (silent : arrivals U = [] ∧ ups U = [] ∧ OneSend m.base.ipCfg.mtu.val U) (answered : StackAccept.Answered U) :
    StepPassed m host T turn none [] lower upper.first upper.second := by
  obtain ⟨tcp, udp, tcpLive, udpLive, merged⟩ := above
  rw [numbers.1, numbers.2] at merged
  have split := merged.written_units_interleave
  rw [units] at split
  obtain ⟨one, two⟩ : writtenUnitsDown tcp = [] ∧ writtenUnitsDown udp = [] := by
    generalize writtenUnitsDown tcp = a, writtenUnitsDown udp = b at split
    cases split; exact ⟨rfl, rfl⟩
  refine ⟨L, U, tcp, udp, below, tcpLive.passed, kept_of_on udpLive.1, merged, linked, cameNone, ?_, units, ?_, ?_, nofun,
    silent.1, silent.2.1, silent.2.2, answered, udpLive.2.2⟩
  · rw [framesOf_wrote (by rw [cameNone]; rfl), downNone]; rfl
  · rw [one]; cases turn <;> rfl
  · rw [two]; cases turn <;> rfl

/-- The unit of the transport that sent, with nothing of the other. -/
theorem unit_passed {before : p.State} {m : PublicModel p} (at_ : PublicPollAt p before m)
    {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {turn : layer.Turn} {lower : Network p.link p.ip}
    {first : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {second : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr}
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {octets bytes : List U8}
    {device : fictionet_interface_frames.Device}
    (settled : HasRoutes before.ifaceState.stack.ip → before.ifaceState.stack.ip.host.now.val = callTime T)
    (away : ForLink before.ifaceState.stack request)
    {tells : StepTells}
    (below : Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv (sending p.link.takes) (ipStill p.ip) (PublicLinkTurn m T) (PublicIpStepped m T tells.ip)) lower
      [.above (.unit request octets), .down (.unit device bytes)])
    (tcpLive : PublicTcpPassed m host T tells.tcp first
      (match turn with | .First => [.down (.unit request octets)] | .Second => []))
    (udpLive : UdpKept m second (match turn with | .First => [] | .Second => [.down (.unit request octets)]) tells.ended) :
    StepPassed m host T turn (some (request, octets)) [.transmitted bytes] lower first second tells := by
  have below := PublicIpStepped.went at_ settled below fun rq asked => by
    obtain rfl : rq = request := by simpa [RequestIn] using asked
    exact away
  cases turn with
  | First =>
    exact ⟨_, _, _, _, below, tcpLive, udpLive, Merge.first [.down (.unit request octets)] .nil
      (fun _ no => nomatch no), ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, fun _ _ is => by cases is; rfl, rfl, rfl,
      ⟨Nat.le_refl _, fun _ here => nomatch List.mem_singleton.mp here⟩, trivial, trivial⟩
  | Second =>
    exact ⟨_, _, _, _, below, tcpLive, udpLive, Merge.second [.down (.unit request octets)] .nil
      (fun _ no => nomatch no), ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, nofun, rfl, rfl,
      ⟨Nat.le_refl _, fun _ here => nomatch List.mem_singleton.mp here⟩, trivial, trivial⟩

/-- The transport whose turn it is only looked at what it has to send, and IP and Link did nothing. -/
theorem prepared_passed (udpLaws : PublicUdpLawfulSince p) {before after : p.State} {m : PublicModel p}
    (at_ : PublicPollAt p before m)
    {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {turn : layer.Turn} {control : Control}
    (settled : HasRoutes before.ifaceState.stack.ip → before.ifaceState.stack.ip.host.now.val = callTime T)
    (lower : Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv (sending p.link.takes) (ipStill p.ip) (PublicLinkTurn m T) (PublicIpTurn m T)) (publicView before control).lower [])
    (tcpLive : PublicTcpSince m host T before.sockets.tcp.host []) (udpLive : PublicUdpSince m before.sockets.udp.udp [])
    (still : (publicView after control).lower = (publicView before control).lower)
    (looked : match turn with
      | .First => (∃ unit, (tcpTakes PTcp).LayerInst.prepare before.sockets.tcp.host T = ok (unit, after.sockets.tcp.host)) ∧
          after.sockets.udp.udp = before.sockets.udp.udp
      | .Second => (∃ unit, (udpTakes PUdp).LayerInst.prepare before.sockets.udp.udp T = ok (unit, after.sockets.udp.udp)) ∧
          after.sockets.tcp.host = before.sockets.tcp.host) :
    StepPassed m host T turn none [] (publicView after control).lower after.sockets.tcp.host after.sockets.udp.udp := by
  rw [still]
  have lower := PublicIpStepped.went at_ settled (network_unwritten lower) fun _ asked => (NoUnitAbove.nil.not_asked asked).elim
  cases turn with
  | First =>
    obtain ⟨⟨_, prepared⟩, other⟩ := looked
    obtain ⟨_, _, _, ran, grew, kept, _⟩ := publicTcp_lawful.prepare T rfl tcpLive
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (ran.symm.trans prepared)
    obtain rfl := grew.eq_of_not id
    rw [other]
    exact ⟨[], [], [], [], lower, kept.passed, kept_of_on udpLive.1, .nil, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, nofun,
      rfl, rfl, ⟨Nat.zero_le _, nofun⟩, trivial, trivial⟩
  | Second =>
    obtain ⟨⟨_, prepared⟩, other⟩ := looked
    obtain ⟨_, _, _, ran, grew, kept, _⟩ := (udpLaws m).1.prepare T trivial udpLive
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (ran.symm.trans prepared)
    obtain rfl := grew.eq_of_not id
    rw [other]
    exact ⟨[], [], [], [], lower, tcpLive.passed, kept_of_on kept.1, .nil, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, nofun,
      rfl, rfl, ⟨Nat.zero_le _, nofun⟩, trivial, trivial⟩

end Passed

#print axioms StepPassed.done

end StackGlue.Poll
