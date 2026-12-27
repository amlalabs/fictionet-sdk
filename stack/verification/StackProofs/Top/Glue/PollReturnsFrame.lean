import IpLayer.Top.Join.Retries
import StackProofs.Top.Glue.PollPublicPollJoinRxFrame
import StackProofs.Top.Glue.PollReturnsDeliver
import StackProofs.Top.Glue.PollReturnsSteps

/-! # One frame is delivered from every reached state

Within the receive limit it goes the way of the joined layers. Past it, Link drops it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackDriven.Prepare (linkTakes ipTakes)
open LinkReceiveLimit (public_receive_fitting_of_run)

set_option autoImplicit false

namespace StackGlue.Poll

section Back

variable {R MB : Usize} {U V : Type} {above : Upper U} {hosts : Upper V} {f : U → V} {now : U64}

/-- What returns below `f` returned above it. -/
private structure UpperBack (above : Upper U) (hosts : Upper V) (f : U → V) (now : U64) : Prop where
  arrive : ∀ {u v record refusal}, hosts.arrive (f u) now record = ok (refusal, v) →
    ∃ u', above.arrive u now record = ok (refusal, u') ∧ f u' = v
  unblocked : ∀ {u v}, hosts.unblocked (f u) = ok v → ∃ u', above.unblocked u = ok u' ∧ f u' = v
  taken : ∀ {u v lesson}, hosts.too_big_taken (f u) = ok (lesson, v) →
    ∃ u', above.too_big_taken u = ok (lesson, u') ∧ f u' = v

private theorem UpperBack.error_taken (back : UpperBack above hosts f now) {ip ip' : StackDriven.IpState R MB} {u : U} {v : V}
    (run : error_taken hosts ip (f u) now = ok (ip', v)) : ∃ u', error_taken above ip u now = ok (ip', u') ∧ f u' = v := by
  unfold fictionet_stack.error_taken at run ⊢
  obtain ⟨⟨lesson, _⟩, taken, run⟩ := Library.bind_ok_inv run
  obtain ⟨u', own, rfl⟩ := back.taken taken
  rw [own, Std.bind_ok]
  cases lesson with
  | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact ⟨u', rfl, rfl⟩
  | some report =>
    obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨u', by simp only [Std.uncurry_apply_pair, told, Std.bind_ok], rfl⟩

private theorem UpperBack.deliver_ip_held (back : UpperBack above hosts f now) {ip ip' : StackDriven.IpState R MB} {u : U} {v : V}
    (run : deliver_ip_held hosts ip (f u) now = ok (ip', v)) :
    ∃ u', deliver_ip_held above ip u now = ok (ip', u') ∧ f u' = v := by
  unfold fictionet_stack.deliver_ip_held at run ⊢
  obtain ⟨held, heldRun, run⟩ := Library.bind_ok_inv run
  rw [heldRun, Std.bind_ok]
  obtain ⟨⟨next, refused⟩, handed, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨ip₁, last⟩, taught, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, released, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  cases held with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj handed
    obtain ⟨u', taught, same⟩ := back.error_taken taught
    exact ⟨u', by simp only [Std.bind_ok, Std.uncurry_apply_pair, taught, released], same⟩
  | some record =>
    obtain ⟨⟨refusal, _⟩, arrived, handed⟩ := Library.bind_ok_inv handed
    obtain ⟨mid, own, rfl⟩ := back.arrive arrived
    obtain ⟨answer, answered, handed⟩ := Library.bind_ok_inv handed
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj handed
    obtain ⟨u', taught, same⟩ := back.error_taken taught
    cases refusal with
    | none =>
      obtain rfl := Library.ok_inj answered
      exact ⟨u', by simp only [own, Std.bind_ok, Std.uncurry_apply_pair, taught, released], same⟩
    | some why =>
      obtain ⟨_, given, same_⟩ := Library.bind_ok_inv answered
      obtain rfl := Library.ok_inj same_
      exact ⟨u', by simp only [own, given, Std.bind_ok, Std.uncurry_apply_pair, taught, released], same⟩

private theorem UpperBack.deliver_ip_packet (back : UpperBack above hosts f now) {ip ip' : StackDriven.IpState R MB} {u : U}
    {v : V} {packet refusal} (run : deliver_ip_packet hosts ip (f u) now packet = ok (refusal, ip', v)) :
    ∃ u', deliver_ip_packet above ip u now packet = ok (refusal, ip', u') ∧ f u' = v := by
  unfold fictionet_stack.deliver_ip_packet at run ⊢
  obtain ⟨_, ⟨ends, read, told⟩, run⟩ := StackEffect.RouteTold.of_run run
  obtain ⟨u, first, rfl⟩ : ∃ next, StackEffect.RouteTold above ip now u next ∧ f next = _ := by
    cases ends with
    | true => obtain ⟨_, told, same⟩ := back.unblocked told; exact ⟨_, ⟨true, read, told⟩, same⟩
    | false => exact ⟨u, ⟨false, read, rfl⟩, Library.ok_inj told⟩
  rw [first.goes_on]
  obtain ⟨⟨answer, ip₁⟩, arrived, run⟩ := Library.bind_ok_inv run
  rw [arrived, Std.bind_ok]
  cases answer with
  | Done =>
    obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨u', told, same⟩ := back.unblocked told
    exact ⟨u', by simp only [Std.uncurry_apply_pair, told, Std.bind_ok], same⟩
  | Refused why => cases Library.ok_inj run; exact ⟨u, rfl, rfl⟩
  | Held =>
    obtain ⟨⟨_, _⟩, held, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨u', held, same⟩ := back.deliver_ip_held held
    exact ⟨u', by simp only [Std.uncurry_apply_pair, held, Std.bind_ok], same⟩
  | Up record =>
    obtain ⟨isError, kind, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨why, _⟩, handed, run⟩ := Library.bind_ok_inv run
    obtain ⟨mid, own, rfl⟩ := back.arrive handed
    obtain ⟨ip₂, answered, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run ⊢
    cases isError with
    | false =>
      cases Library.ok_inj run
      exact ⟨mid, by simp only [kind, own, answered, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte], rfl⟩
    | true =>
      obtain ⟨⟨_, _⟩, taught, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      obtain ⟨u', taught, same⟩ := back.error_taken taught
      exact ⟨u', by simp only [kind, own, answered, ↓reduceIte, taught, Std.bind_ok, Std.uncurry_apply_pair], same⟩

private theorem UpperBack.deliver_frame {s s' : Stack R MB} (back : UpperBack above hosts f s.last_now) {u : U} {v : V}
    {frame : Slice U8} (run : Stack.deliver_frame hosts s (f u) frame = ok (s', v)) :
    ∃ u', Stack.deliver_frame above s u frame = ok (s', u') := by
  unfold Stack.deliver_frame at run ⊢
  obtain ⟨⟨answer, link⟩, arrived, run⟩ := Library.bind_ok_inv run
  rw [arrived, Std.bind_ok]
  obtain ⟨⟨mid, next⟩, went, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, due, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  simp only [Std.uncurry_apply_pair] at went ⊢
  suffices returned : ∃ u', _ = ok (mid, u') by
    obtain ⟨u', same⟩ := returned
    exact ⟨u', (congrArg (Std.bind · _) same).trans (by simp only [Std.bind_ok, Std.uncurry_apply_pair, due])⟩
  cases answer with
  | Done =>
    unfold Stack.link_took at went ⊢
    obtain ⟨_, ipRun, went⟩ := Library.bind_ok_inv went
    obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
    cases Library.ok_inj went
    obtain ⟨u', told, _⟩ := back.unblocked told
    exact ⟨u', by simp only [ipRun, told, Std.bind_ok]⟩
  | Refused why => cases Library.ok_inj went; exact ⟨u, rfl⟩
  | Held =>
    obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
    cases Library.ok_inj went
    obtain ⟨u', told, _⟩ := back.unblocked told
    exact ⟨u', by simp only [told, Std.bind_ok]⟩
  | Up packet =>
    obtain ⟨⟨refusal, _, _⟩, handed, went⟩ := Library.bind_ok_inv went
    obtain ⟨u', own, rfl⟩ := back.deliver_ip_packet handed
    simp only [own, Std.bind_ok, Std.uncurry_apply_pair] at went ⊢
    cases refusal with
    | none => cases Library.ok_inj went; exact ⟨u', rfl⟩
    | some why =>
      unfold Stack.ip_refused at went ⊢
      obtain ⟨_, linkRun, went⟩ := Library.bind_ok_inv went
      obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
      cases Library.ok_inj went
      obtain ⟨u'', told, _⟩ := back.unblocked told
      exact ⟨u'', by simp only [linkRun, told, Std.bind_ok]⟩

end Back

variable {p : PublicProfile}

/-- The socket set hears what its two hosts hear, and returns when they do. -/
private theorem sockets_back (s : p.Iface) (control : Control) :
    UpperBack (socketUpper p.tcp p.udp) (upper.Transports.Insts.Fictionet_stackUpper
      p.tcp.fictionet_layer_tcpmemoryMemoryInst p.udp.fictionet_layer_udpmemoryMemoryInst)
      (socketTransports : p.Sockets → _) s.stack.last_now where
  arrive := by
    intro u v record refusal run
    have pair := (socket_dispatch_of_entries p.tcp p.udp (s := s) (ss := u) (control := control) p.storage.udpEntries).arriveEq record
    have hosts := (StackGlue.transport_arrive_eq _ _ (socketTransports u) s.stack.turn control.holder s.stack.last_now
      record).symm.trans run
    obtain ⟨⟨refusal', u'⟩, own, rest⟩ := Library.bind_ok_inv (pair.trans hosts)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj rest
    exact ⟨u', own, rfl⟩
  unblocked := by
    intro u v run
    have pair := (socket_dispatch_of_entries p.tcp p.udp (s := s) (ss := u) (control := control) p.storage.udpEntries).unblockedEq
    have hosts := (StackGlue.transport_unblocked_eq _ _ (socketTransports u) s.stack.turn control.holder).symm.trans run
    obtain ⟨u', own, rest⟩ := Library.bind_ok_inv (pair.trans hosts)
    exact ⟨u', own, Library.ok_inj rest⟩
  taken := by
    intro u v lesson run
    have pair := (socket_dispatch_of_entries p.tcp p.udp (s := s) (ss := u) (control := control) p.storage.udpEntries).tooBigEq u
      control.holder
    have hosts := (StackGlue.transport_too_big_taken_eq _ _ (socketTransports u) s.stack.turn control.holder).symm.trans run
    obtain ⟨⟨lesson', u'⟩, own, rest⟩ := Library.bind_ok_inv (pair.trans hosts)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj rest
    exact ⟨u', own, rfl⟩

/-- Past the limit Link drops the frame, on Ethernet after its clock has moved. -/
private theorem long_frame_dropped {link : StackDriven.LinkState} {now : U64} {frame : Slice U8}
    (long : link.receive_limit.val < frame.length) : ∃ out, linkTakes.arrive link now { bytes := frame } = ok (.Done, out) := by
  have over : Slice.len frame > link.receive_limit := long
  have time := Machines.call_time_eq now
  cases medium : link.medium with
  | Ip => exact ⟨_, (LinkEffect.arrive_effect StackEffect.Tx.linkMem link now { bytes := frame } _).mpr (.overLimitIp time medium over)⟩
  | Ethernet =>
    exact ⟨_, (LinkEffect.arrive_effect StackEffect.Tx.linkMem link now { bytes := frame } _).mpr
      (.overLimitEth time medium (LinkEffect.advance_eq ..) over)⟩

private theorem due_again (s : Stack p.R p.MB) : ∃ s', Stack.sync_link_due s = ok s' := by
  rw [StackEffect.sync_link_due_eq]; split <;> exact ⟨_, rfl⟩

/-- A delivery without a limit is one within the limit. -/
private theorem deliver_within_limit {U : Type} {above : Upper U} {s next : Stack p.R p.MB} {u u' : U} {frame : Slice U8}
    (fits : frame.length ≤ s.link.receive_limit.val) (fitting : FittingArrivalReturns)
    (free : Stack.deliver_frame above (unlimitedStack s) u frame = ok (next, u')) :
    ∃ out, Stack.deliver_frame above s u frame = ok (out, u') := by
  unfold Stack.deliver_frame at free ⊢
  obtain ⟨⟨answer, link⟩, arrived, free⟩ := Library.bind_ok_inv free
  obtain ⟨own, ownRan⟩ := fitting fits arrived
  obtain ⟨again, _⟩ := public_receive_fitting_of_run fits ownRan
  obtain ⟨_, same⟩ := Library.ok_pair_inj (again.symm.trans arrived)
  subst same
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
    s.link s.last_now { bytes := frame } = _ at ownRan
  rw [ownRan, Std.bind_ok]
  obtain ⟨⟨mid, last⟩, went, free⟩ := Library.bind_ok_inv free
  obtain ⟨_, _, free⟩ := Library.bind_ok_inv free
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj free
  simp only [Std.uncurry_apply_pair] at went ⊢
  suffices returned : ∃ mid', _ = ok (mid', last) by
    obtain ⟨mid', same⟩ := returned
    obtain ⟨out, due⟩ := due_again mid'
    exact ⟨out, (congrArg (Std.bind · _) same).trans (by simp only [Std.bind_ok, Std.uncurry_apply_pair, due])⟩
  cases answer with
  | Done =>
    unfold Stack.link_took at went ⊢
    obtain ⟨_, ipRun, went⟩ := Library.bind_ok_inv went
    obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
    cases Library.ok_inj went
    exact ⟨_, by
      dsimp only [unlimitedStack] at ipRun
      simp only [ipRun, told, Std.bind_ok]; rfl⟩
  | Refused why => cases Library.ok_inj went; exact ⟨_, rfl⟩
  | Held =>
    obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
    cases Library.ok_inj went
    exact ⟨_, by simp only [told, Std.bind_ok]; rfl⟩
  | Up packet =>
    obtain ⟨⟨refusal, _, _⟩, handed, went⟩ := Library.bind_ok_inv went
    simp only [Std.uncurry_apply_pair] at went
    simp only [handed, Std.bind_ok, Std.uncurry_apply_pair]
    cases refusal with
    | none => cases Library.ok_inj went; exact ⟨_, rfl⟩
    | some why =>
      unfold Stack.ip_refused at went ⊢
      obtain ⟨_, refused, went⟩ := Library.bind_ok_inv went
      obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
      cases Library.ok_inj went
      have back : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused
          fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          own s.last_now why = _ := (LinkReceiveLimit.refused_kept StackEffect.Tx.linkMem _ _ refused).1 own.receive_limit
      simp only [back, told, Std.bind_ok]
      exact ⟨_, rfl⟩

variable {before : p.State} {m : PublicModel p}

/-- **A frame is delivered from every reached state inside a poll.** -/
theorem PublicReached.deliver_frame_returns (reached : PublicReached p before m) (synced : PublicSynced p before m)
    (fitting : FittingArrivalReturns) (frame : Slice U8) : ∃ stack set,
      Stack.deliver_frame (socketUpper p.tcp p.udp) before.ifaceState.stack before.sockets frame = ok (stack, set) := by
  by_cases fits : frame.length ≤ before.ifaceState.stack.link.receive_limit.val
  · obtain ⟨cap, _, callTime_⟩ := callTime_eq_val_of_le_max_instant reached.lower.maxTime
    have ceiling : PublicAtMost p before.ifaceState.stack.last_now before.ifaceState.stack.ip [] := by
      refine ⟨?_, .nil⟩; rw [callTime_]; exact reached.lower.ready.ipClock
    obtain ⟨link, from_, _, joined⟩ := PublicPollAt.joined reached synced
      (clock := PublicAtMost p before.ifaceState.stack.last_now) ceiling initControl (heard := True) (takes := True)
    let start : p.Iface := { before.ifaceState with stack := { unlimitedStack before.ifaceState.stack with link } }
    obtain ⟨_, _, rel⟩ : ∃ log events, m.base.link.Rel₁ link log events := by
      obtain ⟨_, _, ⟨_, ⟨_, _, ⟨es, rel, _⟩, _⟩, _⟩, _⟩ := joined
      exact ⟨_, _, rel.1.1.1⟩
    obtain ⟨a, linkNext, linkRan, _⟩ := m.base.link.m₁.arrive before.ifaceState.stack.last_now { bytes := frame } rel
    obtain ⟨heard, unblocked, _⟩ := reached.pollTables.unblocked
    obtain ⟨told, first⟩ := FrameTold.of_returns (above := socketUpper p.tcp p.udp) (s := start.stack) linkRan ⟨heard, unblocked⟩
    replace joined := first.keeps joined (publicJoined_told (public_udp_lawful_since p) joined)
    have spec := public_ip_law p
    obtain ⟨_, _, native, _⟩ :=
      chain_arrive (publicOuter_lessons spec cap (public_udp_lawful_since p)).toHeldLessons
        (publicNet_lawful spec m.base.linkMtu cap).unlessoned (publicNet_answers spec m.base.linkMtu cap).unlessoned
        (publicTransports_lawful (public_udp_lawful_since p))
        (fun _ _ _ inv here => ⟨(publicNet_hands reached.crossed.lower.linked).unlessoned _ _ _ inv here,
          fun _ => trivial⟩)
        before.ifaceState.stack.last_now rfl { bytes := frame } trivial joined
    obtain ⟨_, _, hosts⟩ := hosts_deliver_returns p.tcp.fictionet_layer_tcpmemoryMemoryInst
      p.udp.fictionet_layer_udpmemoryMemoryInst start.stack (socketTransports before.sockets) _ _ _ _ _ frame
      (first.read (socket_hosts_read p.storage.udpEntries start initControl).unblocked) native
    obtain ⟨set, whole⟩ := (sockets_back start initControl).deliver_frame hosts
    have free : ∃ next, Stack.deliver_frame (socketUpper p.tcp p.udp) (unlimitedStack before.ifaceState.stack) before.sockets
        frame = ok (next, set) := by
      rcases from_ with rfl | ⟨target, staged, reach, rfl⟩
      · exact ⟨_, whole⟩
      · exact ⟨_, (deliver_frame_eq_of_link_arrive_eq (stack := unlimitedStack before.ifaceState.stack)
          (m.base.linkClock.arrive_bridge _ staged reach)).trans whole⟩
    obtain ⟨_, free⟩ := free
    obtain ⟨stack, run⟩ := deliver_within_limit fits fitting free
    exact ⟨stack, set, run⟩
  · obtain ⟨link, dropped⟩ := long_frame_dropped (now := before.ifaceState.stack.last_now) (Nat.lt_of_not_le fits)
    obtain ⟨set, told, _⟩ := reached.pollTables.unblocked
    obtain ⟨ip, ipRun⟩ :=
      IpLayerTop.unblocked_returns (StackEffect.Tx.ipMem p.R p.MB) before.ifaceState.stack.ip
    obtain ⟨stack, due⟩ := due_again { before.ifaceState.stack with link, ip }
    refine ⟨stack, set, ?_⟩
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      before.ifaceState.stack.link before.ifaceState.stack.last_now { bytes := frame } = _ at dropped
    unfold Stack.deliver_frame Stack.link_took
    simp only [dropped, Std.bind_ok, Std.uncurry_apply_pair]
    erw [ipRun]
    rw [Std.bind_ok]
    have heard : sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked p.tcp p.udp before.sockets = ok set := told
    simp only [heard, Std.bind_ok, Std.uncurry_apply_pair]
    erw [due]
    rw [Std.bind_ok]

#print axioms PublicReached.deliver_frame_returns

end StackGlue.Poll
