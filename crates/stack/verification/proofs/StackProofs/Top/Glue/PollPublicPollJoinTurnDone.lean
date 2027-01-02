import StackProofs.Top.Glue.PollPublicPollJoinTurn
import StackProofs.Top.Glue.PollPublicPollJoinTurnUnit
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderCall
import StackProofs.Top.Glue.PollPublicPollJoinSent

/-! # A transport's turn as a step of the model

What the four layers did in the turn, read as one step of the model with the unit that IP was given. It is the same for a packet
that leaves in a frame, for one that stays inside the host, and for a turn that sends nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The transport `turn` gave IP `unit` in the step, or none gave it any. With the device calls `calls`, TCP passed its unit alone.
-/
structure PublicStepDone.Gives (done : PublicStepDone p) (turn : layer.Turn) (calls : List (PublicDeviceCall p.D))
    (unit : Option PublicTransportUnit) : Prop where
  pair : writtenUnitsDown done.pair = unit.toList
  tcp : writtenUnitsDown done.tcp = match (generalizing := false) turn with | .First => unit.toList | .Second => []
  udp : writtenUnitsDown done.items = match (generalizing := false) turn with | .First => [] | .Second => unit.toList
  alone : turn = .First → ∀ handed, unit = some handed → ∃ heard,
    done.tcp = .down (.unit handed.1 handed.2) :: heard ∧ (calls ≠ [] → heard = [])

/-- **A transport's turn is a step of the model.** `writes` are the frames the device got. IP and Link are ready for the step after
it (`clock`, `link`), nothing that IP owes is for the host itself (`settled`), and a report `finds` its place (`head`). -/
theorem PublicStepDone.Stands.turn {done : PublicStepDone p} {before after : p.State} {m : PublicModel p} {turn : layer.Turn}
    {isIp : Bool} {now : fictionet_core.Time} {went : iface.Went} {calls : List (PublicDeviceCall p.D)} {unit : Option PublicTransportUnit}
    (stands : done.Stands m (tcpAtMtu before.sockets.tcp.host m.base.mtu) before.ifaceState.stack.last_now after)
    (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (step : PublicTurnStep turn isIp p.driver now before after went) (at_ : PublicPollAt p before m)
        (inside : m.Inside m.ipLog → m.Inside (m.ipLog ++ done.ipLog))
    (clock : IpEgressClockReadyAt before.ifaceState.stack.last_now after.ifaceState.stack.ip)
    (settled : InsideSettled after.ifaceState.stack) {finds : Prop}
    (head : finds → HeadReady (StackEffect.Tx.ipMem p.ip) (callTime before.ifaceState.stack.last_now)
        after.ifaceState.stack.ip.host)
    (link : m.base.link.Rel₁ (unlimitedStack after.ifaceState.stack).link (m.linkLog ++ done.linkLog) (m.linkEvents ++ done.link))
    (gives : done.Gives turn calls unit) (sent : unit.isSome = true ↔ went = .Sent)
    (octets : ∀ handed, unit = some handed → calls ≠ [] → ∃ now write front padding, calls = [.wrote now write] ∧
      write.operation.emitted.val = front ++ handed.2.drop handed.1.options.len.val ++ List.replicate padding 0#u8)
    {writes : List (GrantFrameOp p.D)} (trace : TxGrantTrace p.driver now before.dev writes after.dev)
    (written : calls.filterMap PublicDeviceCall.written = writes.map fun op => .transmitted (publicWriteOf isIp op))
    (frames : linkDeviceFrames done.link = writes.map fun write => .transmitted write.emitted.val)
    (told : SocketsMarked before.sockets ∨ ¬ PublicUnheard (done.seen (writes.map fun op => .transmitted (publicWriteOf isIp op))) →
      SocketsMarked after.sockets)
    (entries : EntriesTold before.sockets after.sockets (ups done.pair))
    (native : PublicTurnNative p turn isIp now calls before after m (done.next m after.ifaceState.stack.ip) unit) :
    PublicPollRan p before after m
      (fun events => PublicDeviceSent p now before after events ∧ events = calls.filterMap PublicDeviceCall.written)
      (fun next => PublicSynced p after next ∧ PublicTurnReady p after next finds ∧ PublicTurnUnit turn went calls m next unit ∧
        PublicSentStill m next ∧ PublicTurnNative p turn isIp now calls before after m next unit) := by
  obtain ⟨frame, sameClock⟩ := at_.turn_frame medium step stands.synced
  have dev : ∀ o ∈ writes.map fun op => (.transmitted (publicWriteOf isIp op) : PublicObservation p), o.ofDevice := by
    intro o here; obtain ⟨_, _, rfl⟩ := List.mem_map.mp here; trivial
  refine (stands.ran at_ inside frame sameClock dev told entries
    (device := fun events => PublicDeviceSent p now before after events ∧ events = calls.filterMap PublicDeviceCall.written)
    ⟨⟨writes.map (publicWriteOf isIp), by simpa [List.map_map, Function.comp_def, publicWriteOf_operation] using trace, ?_⟩, ?_⟩
    ?_ ?_ ?_ ?_).weaken (fun _ h => h) ?_
  · simp [PublicObservation.device, List.filterMap_map, List.map_map, Function.comp_def]
  · rw [written]; simp [PublicObservation.device, List.filterMap_map]
  · rw [frames]; simp [PublicObservation.deviceLinkFrames, List.filterMap_map, publicWriteOf_operation]
  · intro op here
    obtain ⟨_, _, same⟩ := List.mem_map.mp here
    rw [← at_.lower.medium]
    cases isIp with
    | false => cases same
    | true =>
      revert medium
      cases before.ifaceState.stack.link.medium <;> simp [isIpMediumBool]
  · intro taken here; simp [PublicObservation.framesRead, List.filterMap_map] at here
  · intro taken here; simp [PublicObservation.framesOverLimit, List.filterMap_map] at here
  rintro _ - - rfl
  have gone : (calls.filterMap fun | .wrote _ write => some (.transmitted write.operation.emitted.val) | _ => none) =
      linkDeviceFrames done.link := by
    have read : (calls.filterMap fun | .wrote _ write => some (LinkDeviceFrame.transmitted write.operation.emitted.val) | _ => none)
        =
        (calls.filterMap PublicDeviceCall.written).filterMap fun
          | .transmitted write => some (LinkDeviceFrame.transmitted write.operation.emitted.val) | _ => none := by
      rw [List.filterMap_filterMap]
      exact List.filterMap_congr fun call _ => by cases call <;> rfl
    rw [read, written, frames]
    simp [List.filterMap_map, publicWriteOf_operation]
  obtain ⟨_, _, _, since⟩ := stands.udp
  refine ⟨frame.synced, ⟨sameClock.symm ▸ clock, ⟨link, stands.ip.1.1, sameClock ▸ clock.ceiling⟩, settled, sameClock.symm ▸ head⟩,
      ⟨sent, octets, ?_, ?_, ?_, fun first handed is => ?_, fun was => ⟨done.items, done.pair,
      ⟨?_, at_.endsRead since.logged since.aligned was.read since.read, ?_, Merge.append was.merged stands.merged⟩, gives.udp⟩⟩,
    ipOwedOutputs_congr stands.ip.2, native⟩
  · rw [← gives.pair, ← stands.upper.written_units]
    simp [PublicStepDone.next, PublicModel.transportUnits, writtenUnitsAbove]
  · exact (linkDeviceFrames_append _ _).trans (congrArg _ gone.symm)
  · exact (show writtenUnitsDown (m.tcpEvents ++ done.tcp) = _ by simp [writtenUnitsDown]).trans (congrArg _ gives.tcp)
  · obtain ⟨heard, alone, apart⟩ := gives.alone first handed is
    exact ⟨heard, congrArg (m.tcpEvents ++ ·) alone, apart⟩
  · change PublicUdpCrossing [] done.udp.log _
    rw [since.logged]; exact was.crossing.append since.crossing
  · change LinkedRecords (unlesson _ _ (m.ipEvents ++ done.ip)) _
    rw [unlesson_append]; exact LinkedRecords.append was.linked stands.upper

#print axioms PublicStepDone.Stands.turn

end StackGlue.Poll
