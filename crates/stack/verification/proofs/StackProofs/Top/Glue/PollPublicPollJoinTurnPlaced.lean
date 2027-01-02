import StackProofs.Top.Glue.LowerAt
import StackProofs.Top.Glue.PollConfiguredBareIpHooks
import StackProofs.Top.Glue.PollNetTraceWriteProducerTurnUnit
import StackProofs.Top.Glue.PollNetworkHeaderLength
import StackProofs.Top.Glue.PollNetworkMost
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderCall
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderRead
import StackProofs.Top.Glue.PollPublicPollJoinSettled
import StackProofs.Top.Glue.PollPublicPollJoinTurnFull
import StackProofs.Top.Glue.PollPublicPollJoinTurnInside
import StackProofs.Top.Glue.PollPublicPollJoinTurnPassed
import StackProofs.Top.Glue.PollPublicPollJoinTurnRefused
import StackProofs.Top.Glue.PollPublicPollJoinTurnSentBoth
import StackProofs.Top.Glue.PollReportMarksEgress
import StackProofs.Top.Glue.PollNetTraceTcpEmits
import StackProofs.Top.Glue.PollScheduledTransportRetry
import StackProofs.Top.Glue.TcpUnitRequest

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

local notation "PTcp" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => p.udp.fictionet_layer_udpmemoryMemoryInst

/-- The pair writes what the transport it chose prepared. -/
private theorem pair_wrote {s s' : TransportPair p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr} {tick : U64}
    {room bytes : Slice U8}
    (run : (transportsTakes PTcp PUdp).LayerInst.emit s tick room = ok (s', bytes)) :
    (s.chosen = .First → (tcpTakes PTcp).LayerInst.emit s.first tick room = ok (s'.first, bytes) ∧
      s'.second = s.second) ∧
    (s.chosen = .Second → (udpTakes PUdp).LayerInst.emit s.second tick room = ok (s'.second, bytes) ∧
      s'.first = s.first) := by
  unfold transportsTakes at run
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable] at run
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.emit at run
  cases chosen : s.chosen
  · simp only [chosen, Std.bind_ok, uncurry_apply_pair, ↓reduceIte] at run
    obtain ⟨⟨written, wire⟩, emit, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨fun _ => ⟨emit, rfl⟩, nofun⟩
  · simp only [chosen, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨written, wire⟩, emit, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨nofun, fun _ => ⟨emit, rfl⟩⟩

/-- A step that did not send wrote nothing. -/
private theorem unsent_trace {D : Type} {driver : device.Device D} {now : fictionet_core.Time} {isIp : Bool} {dev dev' : D}
    {went : iface.Went} {entries : List (PublicDeviceEntry D)} {calls : List (PublicDeviceCall D)}
    (order : PublicStepOrder driver now isIp dev went entries calls dev') (unsent : went ≠ .Sent) :
    TxGrantTrace driver now dev [] dev' ∧ calls.filterMap PublicDeviceCall.written = [] := by
  cases order with
  | idle | later => exact ⟨.nil _, rfl⟩
  | full transmit unavailable => exact ⟨.denied transmit unavailable (.nil _), rfl⟩
  | inside | sent => exact absurd rfl unsent

/-- The one write in the recorded list has the octets of the write the joined layers made. -/
private theorem recorded_write {D : Type} {driver : device.Device D} {now : fictionet_core.Time} {isIp : Bool} {dev dev' : D}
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
  | inside => cases again; cases shown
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


/-- One step of either transport, from any reached state: the step of the model, the raw
entries of this run on a recording device, and the unit IP was given. -/
theorem PublicPollAt.transport_turn_placed (spec : PublicIpSpec p) (udpLaws : PublicUdpLawfulSince p) {before after : p.State}
    {m : PublicModel p} {turn : layer.Turn} {isIp : Bool}
    {now : fictionet_core.Time} {went : iface.Went} (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (step : PublicTurnStep turn isIp p.driver now before after went) (at_ : PublicPollAt p before m)
    (synced : PublicSynced p before m) {finds : Prop} (ready : PublicTurnReady p before m finds) (may : went = .Sent → finds) :
    ∃ entries calls unit, PublicStepOrder p.driver now isIp before.dev went entries calls after.dev ∧
      (∀ recorded, PublicTurnStep (p := p.recording) turn isIp (recordingDevice p.driver) now
        (PublicProfile.withEntries before recorded) (PublicProfile.withEntries after (recorded ++ entries)) went) ∧
      PublicPollRan p before after m
        (fun events => PublicDeviceSent p now before after events ∧ events = calls.filterMap PublicDeviceCall.written)
        (fun next => PublicSynced p after next ∧ PublicTurnReady p after next finds ∧
          PublicTurnUnit turn went calls m next unit ∧ PublicSentStill m next ∧
          PublicTurnNative p turn isIp now calls before after m next unit) := by
  have linkMtu := m.base.linkMtu
  let tick := before.ifaceState.stack.last_now
  let u := publicUnlimited before
  let v := publicUnlimited after
  let control := initControl
  obtain ⟨entries, calls, order, stays, all⟩ : ∃ entries calls,
      PublicStepOrder p.driver now isIp before.dev went entries calls after.dev ∧
      (calls = [] → went = .Nothing ∨ went = .Retry ∨ match (generalizing := false) turn with
        | .First => TcpTurned isIp p.tcp p.udp before.ifaceState before.sockets went after.ifaceState after.sockets
        | .Second => UdpTurned isIp p.tcp p.udp before.ifaceState before.sockets went after.ifaceState after.sockets) ∧
      ∀ recorded, PublicTurnStep (p := p.recording) turn isIp (recordingDevice p.driver) now
        (PublicProfile.withEntries before recorded) (PublicProfile.withEntries after (recorded ++ entries)) went := by
    cases turn with
    | First => exact tcp_step_recorded step
    | Second => exact udp_step_recorded step
  by_cases inside : went = .Sent ∧ calls = []
  · obtain ⟨rfl, rfl⟩ := inside
    obtain ⟨dev, rfl⟩ : after.dev = before.dev ∧ entries = [] := by
      generalize after.dev = next at order
      cases order with
      | idle none_ => exact ⟨rfl, rfl⟩
      | inside => exact ⟨rfl, rfl⟩
    have head := may rfl
    obtain ⟨unit, ran⟩ := at_.turn_inside udpLaws synced { ready with head := fun _ => ready.head head } medium step dev
        (((stays rfl).resolve_left nofun).resolve_left nofun)
    exact ⟨[], [], unit, order, all, ran.weaken (fun _ => id) fun _ _ _ done =>
      ⟨done.1, { done.2.1 with head := fun _ => done.2.1.head trivial }, done.2.2⟩⟩
  have cap : tick.val < U64.max := Nat.lt_of_le_of_lt at_.lower.maxTime max_instant_lt_u64_max
  have clock : IpEgressClockReadyAt tick before.ifaceState.stack.ip := ready.ip
  have settled : HasRoutes before.ifaceState.stack.ip → before.ifaceState.stack.ip.host.now.val = callTime tick := clock.settled
  obtain ⟨lowerLive, tcpLive, udpLive⟩ := step_start at_ synced ready clock control
  have finish {unit : Option PublicTransportUnit} {control : Control} (writes : List (GrantFrameOp p.D))
      {tells : StepTells}
      (passed : StepPassed m (tcpAtMtu before.sockets.tcp.host m.base.mtu) tick turn unit
        (writes.map fun write => .transmitted write.emitted.val)
        (publicView after control).lower after.sockets.tcp.host after.sockets.udp.udp tells)
      (trace : TxGrantTrace p.driver now before.dev writes after.dev)
      (written : calls.filterMap PublicDeviceCall.written = writes.map fun op => .transmitted (publicWriteOf isIp op))
      (sent : unit.isSome = true ↔ went = .Sent)
      (octets : ∀ handed, unit = some handed → calls ≠ [] → ∃ now write front padding, calls = [.wrote now write] ∧
        write.operation.emitted.val = front ++ handed.2.drop handed.1.options.len.val ++ List.replicate padding 0#u8)
      (gave : ∀ handed, unit = some handed → calls ≠ [] ∧
        (∀ es, tells.ip es → PublicIpSends m before.ifaceState.stack handed es) ∧ ∀ es, turn = .First → tells.tcp es →
          TcpTop.SynsPass PTcp (tcpAtMtu before.sockets.tcp.host m.base.mtu) m.tcpLog es)
      (listed : ∀ made, turnStepCalls p turn isIp now before = ok made → unit.toList = ipCallsUnits made ∧
        (∀ call ∈ ipCallsWriting made, call.op.frames = true) ∧ (ipCallsWriting made ≠ [] → calls ≠ []))
      (kept : SocketsKept before.sockets after.sockets)
      (permitted : ∀ next : PublicModel p, (∃ ends, next.ended = m.ended ++ ends ∧ tells.ended ends) →
        turn = .Second → PublicUdpPermitted p before m next unit) :
      ∃ entries calls unit, PublicStepOrder p.driver now isIp before.dev went entries calls after.dev ∧
        (∀ recorded, PublicTurnStep (p := p.recording) turn isIp (recordingDevice p.driver) now
          (PublicProfile.withEntries before recorded) (PublicProfile.withEntries after (recorded ++ entries)) went) ∧
        PublicPollRan p before after m
          (fun events => PublicDeviceSent p now before after events ∧ events = calls.filterMap PublicDeviceCall.written)
          (fun next => PublicSynced p after next ∧ PublicTurnReady p after next finds ∧
            PublicTurnUnit turn went calls m next unit ∧ PublicSentStill m next ∧
          PublicTurnNative p turn isIp now calls before after m next unit) := by
    obtain ⟨done, stands, clock, link, gives, frames, arrived, silent, ⟨ipSaid, tcpSaid, holds⟩, inside⟩ := passed.done calls
    obtain ⟨_, _, _, since⟩ := id stands.udp
    obtain ⟨_, _, _, _, _, _, live⟩ := id ready.lower.ip
    obtain ⟨frame, sameClock⟩ := at_.turn_frame medium step stands.synced
    have dev : ∀ o ∈ writes.map fun op => (.transmitted (publicWriteOf isIp op) : PublicObservation p), o.ofDevice := by
      intro o here; obtain ⟨_, _, rfl⟩ := List.mem_map.mp here; trivial
    have away made is_ := (listed made is_).2.1
    obtain ⟨routed, owes, paths, later⟩ := turn_asks_kept step away
    refine ⟨entries, calls, unit, order, all, stands.turn medium step at_ inside
      clock (ready.settled.turn at_ stands.ip.1.1 step sameClock frame.medium away)
      (fun finds => (ready.head finds).kept paths later clock.ceiling live.inv.owed (owes ▸ live.inv.owed) (by rw [owes]))
          link gives sent octets trace written frames
      (fun was => kept.marked (was.resolve_right fun loud => loud (unheard_of_calls dev stands.merged since.crossing
        (by simp [arrived]) silent))) (silent ▸ .none kept) ⟨fun made is_ => ?_, permitted _ ⟨_, rfl, holds⟩,
        ⟨_, owes ▸ live.inv.owed, fun _ => live.inv.owed⟩, routed,
        fun second => ⟨_, by subst second; exact udp_turn_beside_tcp step away, .same⟩,
        fun first _ is => ⟨_, rfl, (gave _ is).2.2 _ first tcpSaid⟩,
        fun _ is => .inr ⟨(gave _ is).1, _, rfl, (gave _ is).2.1 _ ipSaid⟩⟩⟩
    obtain ⟨units, framed, wrote⟩ := listed made is_
    exact ⟨units, fun some_ => wrote fun none_ => some_ (by rw [ipCallsFraming, none_]; rfl), .of_frames framed⟩
  have small : m.base.mtu.val ≤ 65535 := publicIp_mtu (m := m) (T := tick) (h := [])
      (LayerTimed.start ⟨⟨ready.lower.ip, .refl⟩, rfl⟩)
  have net := (turnNet_lawful (T := tick) spec cap small).unlessoned (ci := ipLessonCall) (ai := ipLessonAnswer)
  have transports := publicTransports_lawful (m := m) (host := tcpAtMtu before.sockets.tcp.host m.base.mtu) (T := tick)
    (heard := False) udpLaws
  let chosen := joinedView u.ifaceState u.sockets (control.choose turn)
  have upperLive : PairInv ipUpRouted (PublicTcpSince m (tcpAtMtu before.sockets.tcp.host m.base.mtu) tick)
      (PublicUdpSince m) chosen.upper [] :=
    ⟨[], [], tcpLive, udpLive, .nil⟩
  have configured : m.base.link.Rel₁ u.ifaceState.stack.link m.linkLog m.linkEvents := ready.lower.link
  rw [m.base.linkRel] at configured
  have media : u.ifaceState.stack.link.medium = if isIp then .Ip else .Ethernet := by
    rw [show u.ifaceState.stack.link.medium = before.ifaceState.stack.link.medium from LinkLayerTop.limited_medium .., medium]
    cases before.ifaceState.stack.link.medium <;> rfl
  have ipMtu := ready.lower.ip.egressMtu
  have own (bare : isIp = true) : StackDriven.Own
      (⟨u.ifaceState.stack, ⟨u.sockets.tcp.host, u.sockets.udp.udp⟩⟩ :
        StackDriven.State p.link p.ip p.TM p.B p.G p.C p.O p.UM p.U p.P p.Rows p.Addr) := by
    have isBare : u.ifaceState.stack.link.medium = .Ip := by rw [media, bare]; rfl
    have own_ : LowerStackReady u.ifaceState.stack := at_.lower.ready.any_limit
    refine ⟨own_.linkDue, own_.linkClock.trans_eq (callTime_eq_val_of_lt_max cap).symm, fun _ => ?_, own_.ipClock⟩
    · have baseBare := (configuredLinkRelForMedium_media configured).1.symm.trans isBare
      rw [baseBare] at configured
      obtain ⟨_, device, nd⟩ := BareIpConfigRel.configured_link_mtus linkMtu configured.1
      have ipDevice : before.ifaceState.stack.ip.host.config.mtu.val = m.base.mtu.val := by
        rw [ipMtu.device, m.base.ipMtu]
      exact ⟨by rw [device]; exact ipDevice.symm, by rw [nd]; exact ipDevice.symm⟩
  obtain ⟨ran, -⟩ := PublicTurnStep.unlimited step
  have unsentUnits (unsent : went ≠ .Sent) : ∀ made, turnStepCalls p turn isIp now before = ok made →
      (none : Option PublicTransportUnit).toList = ipCallsUnits made ∧ (∀ call ∈ ipCallsWriting made, call.op.frames = true) ∧
        (ipCallsWriting made ≠ [] → calls ≠ []) := fun _ made => by
    have quiet := turn_unsent_writes medium step made unsent
    rw [← ipCallsUnits_writing, quiet]
    exact ⟨rfl, by simp, fun no => (no rfl).elim⟩
  have still (unsent : went ≠ .Sent) : SocketsKept before.sockets after.sockets := by
    cases turn with
    | First => exact (tcp_step_kept step).resolve_right fun sent => unsent sent.1
    | Second => exact (udp_step_kept step).resolve_right fun sent => unsent sent.1
  cases went with
  | Nothing =>
    have passed : StepPassed m (tcpAtMtu before.sockets.tcp.host m.base.mtu) tick turn none [] (publicView after control).lower
        after.sockets.tcp.host after.sockets.udp.udp := by
      refine prepared_passed udpLaws at_ settled lowerLive tcpLive udpLive ?_ ?_ <;> cases turn
      · rw [publicView, (tcp_step_nothing_inv step).1]; rfl
      · rw [publicView, (udp_step_nothing_inv step).1]; rfl
      · obtain ⟨-, -, idle, prepared, sockets⟩ := tcp_step_nothing_inv step
        rw [sockets]; exact ⟨⟨_, prepared⟩, rfl⟩
      · obtain ⟨-, -, _, _, prepared, sockets, -⟩ := udp_step_nothing_inv step
        rw [sockets]; exact ⟨⟨_, prepared⟩, rfl⟩
    exact finish [] passed (unsent_trace order nofun).1 (unsent_trace order nofun).2 (by simp) (by simp) nofun
      (unsentUnits nofun) (still nofun) fun _ _ _ _ no => nomatch no
  | Retry =>
    obtain ⟨-, refused | ⟨next, retried⟩⟩ := scheduled_upper_retry_of_native_step (turn := turn) (before := u) (after := v)
      control ran (fun _ request header run => at_.header_bound spec request header run)
      ready.lowerAt.header_of_inside
    · exact finish (control := control) [] (at_.refused_passed udpLaws synced ready clock refused) (unsent_trace order nofun).1
        (unsent_trace order nofun).2 (by simp) (by simp) nofun (unsentUnits nofun) (still nofun) fun _ _ _ _ no => nomatch no
    obtain ⟨L, U, below, above, linked, cameNone, downNone, units, arrivedNone, upNone, one, named, answered, goes⟩ :=
      retry_passed (s := chosen) net transports
      ((turnOuter_lookups (T := tick) spec udpLaws).unlessoned ipLessonCall ipLessonAnswer) rfl lowerLive
      ⟨upperLive, fromBelow_nil⟩ retried.still
    exact finish (control := { control with turn := next, chosen := turn, transportPending := .Nothing }) []
      (none_passed ⟨rfl, rfl⟩ (PublicIpStepped.went at_ settled (network_unwritten below) fun rq asked =>
        (turns_back_at_any_limit ..).symm.trans (goes rq asked)) above.1 linked cameNone downNone
          units
        ⟨arrivedNone, upNone, List.countP_le_length.trans one, fun _ here =>
        let ⟨rq, _, there, header⟩ := named _ here
        ⟨rq, there, at_.network_most rfl (funext fun _ => LinkLayerTop.supports_family_any_limit ..)
          (funext fun _ => LinkLayerTop.mtu_for_any_limit ..) header⟩⟩ answered) (unsent_trace order nofun).1
      (unsent_trace order nofun).2 (by simp) (by simp) nofun (unsentUnits nofun)
      (still nofun) fun _ _ _ _ no => nomatch no
  | Full =>
    obtain ⟨stayed, -⟩ | ⟨offset, request, total, joinedOut, room, reserved, related, -⟩ :=
      native_transport_full_exact (point := ⟨u, control, joinedView u.ifaceState u.sockets control⟩) (after := v)
        rfl media (fun bare {request header} run => by
          refine bare_ip_offer_fits_link_of_payload_bounds (own bare) (by rw [media, bare]; rfl) ipMtu.payload run) ran
    · refine finish [] (prepared_passed udpLaws at_ (control := control) settled lowerLive tcpLive udpLive ?_ ?_)
        (unsent_trace order nofun).1 (unsent_trace order nofun).2 (by simp) (by simp) nofun (unsentUnits nofun)
        (still nofun) (fun _ _ _ _ no => nomatch no) <;> cases turn
      all_goals
        obtain ⟨offered, -, -, -, back⟩ := stayed
        generalize iface_ : v.ifaceState = i at back
        generalize v.sockets = set at back
        cases back
      · rw [show publicView after control = joinedView v.ifaceState v.sockets control from rfl, iface_]; rfl
      · rw [show publicView after control = joinedView v.ifaceState v.sockets control from rfl, iface_]; rfl
      · exact ⟨⟨_, offered⟩, rfl⟩
      · exact ⟨⟨_, offered⟩, rfl⟩
    obtain rfl : joinedOut = _ := related
    obtain ⟨U, below, above, cameNone, downNone, units, arrivedNone, upNone⟩ :=
      reserve_passed (s := chosen) net transports rfl lowerLive ⟨upperLive, fromBelow_nil⟩ reserved
    exact finish (control := { control.choose turn with transportPending := .Upper offset request total }) []
      (none_passed ⟨rfl, rfl⟩
          (PublicIpStepped.went at_ settled (network_unwritten below) fun _ asked => (NoUnitAbove.nil.not_asked asked).elim) above.1
        ⟨by simp [cameNone], by simp [downNone]⟩ rfl rfl units
        ⟨arrivedNone, upNone, by simp [downNone], fun _ here => by
          have := mem_came_never.mpr here
          rw [cameNone] at this
          exact (List.not_mem_nil this).elim⟩ (.of_silent cameNone downNone))
      (unsent_trace order nofun).1 (unsent_trace order nofun).2 (by simp) (by simp) nofun (unsentUnits nofun)
      (still nofun) fun _ _ _ _ no => nomatch no
  | Sent =>
    obtain ⟨recorded, -⟩ := PublicTurnStep.unlimited (p := p.recording) (all [])
    have asked : ([] ++ entries : List (PublicDeviceEntry p.D)) ≠ [] := by
      generalize after.dev = next at order
      cases order with
      | idle none_ => exact none_.elim nofun nofun
      | inside => exact (inside ⟨rfl, rfl⟩).elim
      | sent => nofun
    obtain ⟨_, op, wire, emission, trace, bytes, length⟩ :=
      (native_transport_sent_exact (start := publicUnlimited (PublicProfile.withEntries before []))
        (after := publicUnlimited (PublicProfile.withEntries after ([] ++ entries))) control media own
        (fun _ => ipMtu.payload)
        (fun eth => (configuredLinkRelForMedium_media configured).2 (by rw [media, eth]; rfl))
        (deviceTransmitExact_of_exactTxGrant _ (trimmedDriver_exactTxGrant (recordingDevice p.driver) now)) recorded).resolve_left
        fun stayed => asked (Prod.mk.inj stayed.2).2
    obtain ⟨write, one, octets, granted⟩ := recorded_write order trace length
    obtain ⟨_, _, _, outer, total, input, prepared, header, totalLen, inputLen, emitted, pending⟩ := emission
    obtain ⟨emitLength, wrapLength⟩ := scheduledUpperSend.write_lengths (s := chosen) net transports rfl
      (history := []) ⟨[], [], lowerLive, ⟨upperLive, fromBelow_nil⟩, Linked.nil, rfl, rfl, rfl, rfl, rfl, .inl rfl,
        KeepsDeferrals.nil⟩
      prepared header totalLen
    obtain ⟨room, assembled, sent⟩ := scheduled_upper_send_of_iface_emit prepared header totalLen inputLen
      emitLength wrapLength emitted
    obtain ⟨unit, upper, payload, _, _, _, front, body, padding, picked, roomLen, wrote, header', extent, input', wrapped,
        padded, frontLen, bodyLen, behind, whole⟩ :=
      send_passed (s := chosen) (bytes := wire.val) net transports rfl lowerLive ⟨upperLive, fromBelow_nil⟩ sent
    change body.drop unit.requested.options.len.val = payload.val.drop unit.requested.options.len.val at behind
    -- `ended` is what UDP keeps of a datagram from 0.0.0.0
    let tells : StepTells := {
      ip := PublicIpSends m before.ifaceState.stack (unit.requested, payload.val)
      tcp := fun es => turn = .First → TcpTop.SynsPass PTcp (tcpAtMtu before.sockets.tcp.host m.base.mtu) m.tcpLog es
      ended := fun ends => turn = .Second → ∃ id, ends = [(id, .sent payload.val)] ∧
        (unit.requested.initializing = true → UdpGoes p before.sockets m.accepted id) }
    have below (sized : unit.len.val = unit.requested.payload.val) := input' ▸ padded ▸ network_wrote cap (link_start at_ ready)
      ⟨ready.lower.ip, .refl⟩ clock header' (by omega) wrapped
    obtain ⟨asks, kept, passed⟩ : TurnAsks p turn before unit payload.val ∧
        SocketsKept before.sockets after.sockets ∧ (ForLink before.ifaceState.stack unit.requested →
        StepPassed m (tcpAtMtu before.sockets.tcp.host m.base.mtu) tick turn (some (unit.requested, payload.val))
          [.transmitted wire.val]
          (publicView after control).lower after.sockets.tcp.host after.sockets.udp.udp tells) := by
      cases turn with
      | First =>
        obtain ⟨own_, written, ready_, kept⟩ : ∃ unit written,
            (StackGlue.tcpLayer PTcp).prepare before.sockets.tcp.host tick = ok (some unit, written) ∧
              SocketsKept before.sockets after.sockets := by
          cases isIp with
          | true =>
            obtain ⟨unit, _, _, written, _, _, _, prepared, _, _, _, _, _, _, sockets⟩ :=
              (tcp_ip_step_sent_operations _ p.tcp p.udp (all [])).resolve_left fun stayed => asked (Prod.mk.inj stayed.2).2
            exact ⟨unit, written, prepared, by rw [show after.sockets = _ from sockets]; exact ⟨⟨id, id, id⟩, rfl, rfl⟩⟩
          | false =>
            obtain ⟨unit, _, _, _, _, _, written, _, _, _, prepared, _, _, _, _, _, _, _, _, sockets⟩ :=
              (tcp_eth_step_sent_operations _ p.tcp p.udp (all [])).resolve_left fun stayed => asked (Prod.mk.inj stayed.2).2
            exact ⟨unit, written, prepared, by rw [show after.sockets = _ from sockets]; exact ⟨⟨id, id, id⟩, rfl, rfl⟩⟩
        have same := pair_prepare_tcp_ready PTcp PUdp before.sockets.tcp.host written before.sockets.udp.udp
          before.sockets.udp.udp .First .First control.holder tick own_ ready_ (by intro no; cases no)
        obtain ⟨one, rfl⟩ := Library.ok_pair_inj (same.symm.trans picked)
        obtain rfl := Option.some.inj one
        obtain ⟨wroteTcp, other⟩ := (pair_wrote wrote).1 rfl
        obtain ⟨_, _, _, again, grew, _, outputs⟩ := publicTcp_lawful.prepare tick rfl tcpLive
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans ready_)
        obtain rfl := grew.eq_of_not id
        obtain ⟨_, sized, canEmit, _⟩ := outputs _ rfl
        obtain ⟨_, _, ranEmit, _, -, calls_⟩ := canEmit room roomLen
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ranEmit.symm.trans wroteTcp)
        have still : after.sockets.udp.udp = before.sockets.udp.udp := other
        have same : tcpAtMtu before.sockets.tcp.host m.base.mtu = before.sockets.tcp.host := by rw [← synced]
        obtain ⟨es, rel, stamped, syns⟩ := TcpLeftRel.emits (show PublicTcpReached p before.sockets.tcp m from at_.tcp)
          (by rw [same]; exact ready_) roomLen wroteTcp
        exact ⟨⟨_, ready_, (tcp_unit_request ready_).2.2⟩, kept,
          fun away => unit_passed at_ settled away (tells := tells) (below sized)
          ⟨⟨es, rel, stamped, fun _ => syns⟩, calls_⟩
          ((kept_of_on (show PublicUdpOn m after.sockets.udp.udp [] by rw [still]; exact udpLive.1)).imp
            fun _ _ no => nomatch no)⟩
      | Second =>
        obtain ⟨own_, written, ready_, kept⟩ : ∃ unit written,
            (StackGlue.udpLayer PUdp).prepare before.sockets.udp.udp tick = ok (some unit, written) ∧
              SocketsKept before.sockets after.sockets := by
          cases isIp with
          | true =>
            obtain ⟨unit, _, _, written, _, _, _, prepared, _, _, _, _, _, _, sockets⟩ :=
              (udp_ip_step_sent_operations _ p.tcp p.udp (all [])).resolve_left fun stayed => asked (Prod.mk.inj stayed.2).2
            exact ⟨unit, written, prepared, by rw [show after.sockets = _ from sockets]; exact ⟨⟨id, id, id⟩, rfl, rfl⟩⟩
          | false =>
            obtain ⟨unit, _, _, _, _, _, written, _, _, _, prepared, _, _, _, _, _, _, _, _, sockets⟩ :=
              (udp_eth_step_sent_operations _ p.tcp p.udp (all [])).resolve_left fun stayed => asked (Prod.mk.inj stayed.2).2
            exact ⟨unit, written, prepared, by rw [show after.sockets = _ from sockets]; exact ⟨⟨id, id, id⟩, rfl, rfl⟩⟩
        have same := pair_prepare_udp_ready PTcp PUdp before.sockets.tcp.host before.sockets.tcp.host
          before.sockets.udp.udp written .Second .Second control.holder tick own_ ready_ (by intro no; cases no)
        obtain ⟨one, rfl⟩ := Library.ok_pair_inj (same.symm.trans picked)
        obtain rfl := Option.some.inj one
        obtain ⟨wroteUdp, other⟩ := (pair_wrote wrote).2 rfl
        have still : after.sockets.tcp.host = before.sockets.tcp.host := other
        obtain ⟨_, _, _, again, _, _, outputs⟩ := (udpLaws m).1.prepare tick trivial udpLive
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans ready_)
        obtain ⟨_, sized, _⟩ := outputs _ rfl
        exact ⟨⟨_, ready_, fun length wrote => at_.udp_emits_alike ready_ length roomLen wrote wroteUdp⟩, kept,
          fun away => unit_passed at_ settled away (tells := tells) (below sized)
          (by rw [still]; exact ⟨tcpLive.passed.1.imp fun _ kept => ⟨kept.1, kept.2.1, nofun⟩, tcpLive.2⟩)
          ((permitted_kept at_ ready_ roomLen wroteUdp).imp fun _ holds _ => holds)⟩
    have same : write.emitted.val = wire.val := by rw [octets, bytes]
    -- the two headers before the unit, and the listed `wrap`
    obtain ⟨one_, rfl⟩ := Library.ok_pair_inj (picked.symm.trans prepared)
    obtain rfl := Option.some.inj one_
    obtain ⟨head, ipHeader, long, -⟩ := network_header_length header
    have kind : linkRoom isIp = linkRoom (isIpMediumBool before.ifaceState.stack.link.medium) := by rw [medium]
    cases (Library.ok_pair_inj (header'.symm.trans header)).1
    have size : body.length = unit.len.val := bodyLen.trans ((emitLength roomLen wrote).trans roomLen)
    have native := fun made listed => turn_unit_native medium step (all []) (one ▸ order) (made := made) listed asks ipHeader
      (frontLen.trans (long.trans (by
        rw [kind]; exact congrArg (fun medium => linkRoom (isIpMediumBool medium) + head.len.val)
          (LinkLayerTop.limited_medium ..)))) size behind
      (by rw [publicWriteOf_operation, same]; exact whole)
    obtain ⟨_, listed⟩ : ∃ made, turnStepCalls p turn isIp now before = ok made := by
      cases turn with
      | First => exact (tcpStepCalls_ran step).imp fun _ ran => ran.1
      | Second => exact (udpStepCalls_ran step).imp fun _ ran => ran.1
    refine finish [write] (tells := tells) (by simpa [same] using passed (native _ listed).2) granted (by rw [one]; rfl) (by simp)
      (fun handed is _ => ?_) (fun _ is => by cases is; rw [one]; exact ⟨nofun, fun _ => id, fun _ first said => said first⟩)
      (fun made listed => ?_) kept fun next ⟨ends, ended, holds⟩ second handed is => ?_
    · obtain rfl := Option.some.inj is
      exact ⟨now, _, front ++ body.take unit.requested.options.len.val, padding, one, by
        rw [publicWriteOf_operation, same, ← behind, List.append_assoc front, List.take_append_drop]; exact whole⟩
    · obtain ⟨⟨_, only_, framed, gave⟩, -⟩ := native made listed
      rw [← ipCallsUnits_writing, only_, ipCallsUnits, List.filterMap_cons, gave, one]
      exact ⟨rfl, fun _ among => List.mem_singleton.mp among ▸ framed, fun _ => nofun⟩
    · obtain rfl := Option.some.inj is
      obtain ⟨id, only_, sent_⟩ := holds second
      exact ⟨id, by rw [ended, only_], sent_⟩

theorem public_transport_step (spec : PublicIpSpec p) (udpLaws : PublicUdpLawfulSince p) {before after : p.State}
    {turn : layer.Turn} {isIp : Bool} {now : fictionet_core.Time} {went : iface.Went}
    (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (step : PublicTurnStep turn isIp p.driver now before after went) :
    PublicTransportStep p turn isIp now went before after := fun m at_ synced _ ready may => by
  obtain ⟨entries, calls, unit, order, _, ran⟩ := at_.transport_turn_placed spec udpLaws medium step synced ready may
  exact ran.weaken (fun _ h => h.1) fun _ _ _ ⟨same, ready, placed, sent, native⟩ =>
    ⟨⟨same, ready⟩, sent, entries, calls, unit, order, placed, native⟩

theorem public_tcp_step_law (spec : PublicIpSpec p) (udpLaws : PublicUdpLawfulSince p) :
    PublicTcpStepLaw p :=
  fun medium step m at_ synced _ ready may => public_transport_step (turn := .First) spec udpLaws medium step m at_ synced
      ready may

theorem public_udp_step_law (spec : PublicIpSpec p) (udpLaws : PublicUdpLawfulSince p) :
    PublicUdpStepLaw p :=
  fun medium step m at_ synced _ ready may => public_transport_step (turn := .Second) spec udpLaws medium step m at_ synced
      ready may

#print axioms PublicPollAt.transport_turn_placed
#print axioms public_tcp_step_law
#print axioms public_udp_step_law

end StackGlue.Poll
