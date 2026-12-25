import StackProofs.Effect.Stack.LearnNeighbour4
import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedPoll
import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedDuration
import IpLayer.Effect.New
import IpLayer.Top.Multicast.JoinGroup6
import IpLayer.Effect.HostNew
import StackProofs.Effect.SetLoopback
import StackProofs.Effect.Time.TotalMicros

/-! # The reassembly timeout over a whole history

From `InterfaceOf.new`, through the setter at any time and every other call that Net makes on the
stack: each slot in use has the timeout that was set when it was opened, sixty seconds for IPv6,
and each counter of IPv4 Identifications is held to the end of one drawn from it: 120 seconds, or
the setting it was drawn under if that is longer. The stored setting is the last one made. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {R MB : Usize}

/-- A stage that leaves the stack's clock alone is a whole call too. -/
theorem StackTimed.call {before after : Stack R MB} (start : StackClockOk before)
    (timed : StackTimed before after) : PublicTimed before after :=
  StackTimed.public start rfl (Nat.le_refl _) start.bound timed

/-- Public `configure`, accepted or refused. -/
theorem interface_configure_timed {before after : iface.InterfaceOf R MB} {addressing : iface.Addressing}
    {accepted : Bool} (ran : iface.InterfaceOf.configure before addressing = ok (accepted, after)) :
    StackTimed before.stack after.stack := by
  unfold iface.InterfaceOf.configure at ran
  obtain ⟨⟨b, _⟩, configure, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  cases b <;> (
    simp only [↓reduceIte, Bool.false_eq_true] at ran
    cases (Library.ok_pair_inj ran).2
    exact stack_configure_timed configure)

theorem stack_set_any_ip_timed {before after : Stack R MB} {any_ip : Bool}
    (ran : Stack.set_any_ip before any_ip = ok after) : StackTimed before after := by
  unfold Stack.set_any_ip fictionet_layer_ip.Ip.set_any_ip at ran
  obtain ⟨_, passes, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨h1, first, passes⟩ := Library.bind_ok_inv passes
  obtain ⟨h2, next, passes⟩ := Library.bind_ok_inv passes
  obtain rfl := Library.ok_inj passes
  have same := copied_preserves_layers ran
  have kept : HostKept before.ip.host h2 := by
    have first := host_revalidate_owed_kept first
    have both := first.trans (host_revalidate_owed_kept next)
    exact both
  exact .to (b := { before with ip := { before.ip with host := h2 } }) ⟨rfl, .of_host kept.timed rfl⟩
    ⟨same.2.1, same.2.2.2.1⟩

theorem emit_igmp_report_kept {h h' : StackIpHost R MB} {group : U32} {b : Bool}
    (ran : Host.emit_igmp_report (ipMem R MB) h group = ok (b, h')) : HostKept h h' := by
  unfold Host.emit_igmp_report at ran
  pop ran
  obtain ⟨⟨o, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  cases o with
  | none => cases (Library.ok_pair_inj ran).2; exact HostKept.refl _
  | some _ =>
    obtain ⟨⟨o, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases o with
    | none => cases (Library.ok_pair_inj ran).2; exact HostKept.refl _
    | some _ => pop ran; pop ran; cases (Library.ok_pair_inj ran).2; exact HostKept.refl _

theorem emit_igmp_leave_kept {h h' : StackIpHost R MB} {group : U32} {b : Bool}
    (ran : Host.emit_igmp_leave (ipMem R MB) h group = ok (b, h')) : HostKept h h' := by
  unfold Host.emit_igmp_leave at ran
  pop ran
  obtain ⟨⟨o, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  cases o with
  | none => cases (Library.ok_pair_inj ran).2; exact HostKept.refl _
  | some _ =>
    obtain ⟨⟨o, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases o with
    | none => cases (Library.ok_pair_inj ran).2; exact HostKept.refl _
    | some _ => pop ran; pop ran; cases (Library.ok_pair_inj ran).2; exact HostKept.refl _

theorem emit_mld_report_kept {h h' : StackIpHost R MB} {group : U128} {join b : Bool}
    (ran : Host.emit_mld_report (ipMem R MB) h group join = ok (b, h')) : HostKept h h' := by
  unfold Host.emit_mld_report at ran
  pop ran; pop ran
  obtain ⟨⟨o, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  cases o with
  | none => cases (Library.ok_pair_inj ran).2; exact HostKept.refl _
  | some _ =>
    obtain ⟨⟨o, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases o with
    | none => cases (Library.ok_pair_inj ran).2; exact HostKept.refl _
    | some _ => pop ran; pop ran; cases (Library.ok_pair_inj ran).2; exact HostKept.refl _

/-- The four group calls: the group list, then one message owed. -/
theorem stack_group_call_timed {before after : Stack R MB} {answer : Bool}
    (ran : (∃ group, Stack.join_group4 before group = ok (answer, after)) ∨
      (∃ group, Stack.leave_group4 before group = ok (answer, after)) ∨
      (∃ group, Stack.join_group6 before group = ok (answer, after)) ∨
      ∃ group, Stack.leave_group6 before group = ok (answer, after)) : StackTimed before after := by
  rcases ran with ⟨_, ran⟩ | ⟨_, ran⟩ | ⟨_, ran⟩ | ⟨_, ran⟩
  · unfold Stack.join_group4 at ran
    obtain ⟨⟨b, _⟩, list, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    unfold Host.join_group4 at list
    simp only [lift, Std.bind_ok] at list
    obtain ⟨⟨_, _, _⟩, _, list⟩ := Library.bind_ok_inv list
    cases (Library.ok_pair_inj list).2
    split at ran
    · obtain ⟨⟨_, _⟩, emit, ran⟩ := Library.bind_ok_inv ran
      cases (Library.ok_pair_inj ran).2
      have kept := emit_igmp_report_kept emit
      exact ⟨rfl, .of_host (HostKept.timed kept) rfl⟩
    · cases (Library.ok_pair_inj ran).2; exact ⟨rfl, .of_host (HostTimed.refl _) rfl⟩
  · unfold Stack.leave_group4 at ran
    obtain ⟨⟨b, _⟩, list, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    unfold Host.leave_group4 at list
    simp only [lift, Std.bind_ok] at list
    obtain ⟨⟨_, _, _⟩, _, list⟩ := Library.bind_ok_inv list
    cases (Library.ok_pair_inj list).2
    split at ran
    · obtain ⟨⟨_, _⟩, emit, ran⟩ := Library.bind_ok_inv ran
      cases (Library.ok_pair_inj ran).2
      have kept := emit_igmp_leave_kept emit
      exact ⟨rfl, .of_host (HostKept.timed kept) rfl⟩
    · cases (Library.ok_pair_inj ran).2; exact ⟨rfl, .of_host (HostTimed.refl _) rfl⟩
  · unfold Stack.join_group6 at ran
    obtain ⟨⟨b, _⟩, list, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨_, _, rfl⟩ := (IpLayerMulticast.host_join_group6_run list).others
    split at ran
    · obtain ⟨⟨_, _⟩, emit, ran⟩ := Library.bind_ok_inv ran
      cases (Library.ok_pair_inj ran).2
      have kept := emit_mld_report_kept emit
      exact ⟨rfl, .of_host (HostKept.timed kept) rfl⟩
    · cases (Library.ok_pair_inj ran).2; exact ⟨rfl, .of_host (HostTimed.refl _) rfl⟩
  · unfold Stack.leave_group6 at ran
    obtain ⟨⟨b, _⟩, list, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    unfold Host.leave_group6 at list
    simp only [lift, Std.bind_ok] at list
    obtain ⟨⟨_, _, _⟩, _, list⟩ := Library.bind_ok_inv list
    cases (Library.ok_pair_inj list).2
    split at ran
    · obtain ⟨⟨_, _⟩, emit, ran⟩ := Library.bind_ok_inv ran
      cases (Library.ok_pair_inj ran).2
      have kept := emit_mld_report_kept emit
      exact ⟨rfl, .of_host (HostKept.timed kept) rfl⟩
    · cases (Library.ok_pair_inj ran).2; exact ⟨rfl, .of_host (HostTimed.refl _) rfl⟩

/-- The setters that write the link. The neighbour call also tells IP that it may send. -/
theorem stack_link_call_timed {U : Type} {above : Upper U} {u u' : U} {before after : Stack R MB}
    (ran : (∃ limit, Stack.set_receive_limit before limit = ok after) ∨
      (∃ (address : Option (Std.Array U8 6#usize)) (answer : Bool),
        Stack.set_hardware_addr before address = ok (answer, after)) ∨
      ∃ address link, Stack.learn_neighbour4 above before u address link = ok (after, u')) :
    StackTimed before after := by
  rcases ran with ⟨_, ran⟩ | ⟨_, _, ran⟩ | ⟨_, _, ran⟩
  · unfold Stack.set_receive_limit at ran
    pop ran; cases Library.ok_inj ran; exact .refl _
  · unfold Stack.set_hardware_addr at ran
    pop2 ran
    cases (Library.ok_pair_inj ran).2; exact .refl _
  · obtain ⟨_, _, _, -, told, -, rfl⟩ := StackEffect.learn_neighbour4_ran ran
    exact ⟨rfl, ip_unblocked_timed told⟩

/-- A reached stack: its timed state after `changes`, and its clocks. -/
structure StackTimeoutReached (changes : List ReassemblyTimeoutChange) (s : Stack R MB) : Prop where
  times : ReassemblyTimeoutReached changes s.ip
  clock : StackClockOk s

theorem StackTimeoutReached.call {changes : List ReassemblyTimeoutChange} {before after : Stack R MB}
    (reached : StackTimeoutReached changes before) (timed : PublicTimed before after) :
    StackTimeoutReached changes after := ⟨reached.times.step timed.run, timed.clock⟩

theorem StackTimeoutReached.set {changes : List ReassemblyTimeoutChange} {before after : Stack R MB}
    {timeout : time.Duration} {answer : Bool} (reached : StackTimeoutReached changes before)
    (ran : Stack.set_reassembly_timeout before timeout = ok (answer, after)) :
    StackTimeoutReached
      (changes ++ if answer then [⟨before.ip.host.now, StackEffect.millis timeout⟩] else []) after := by
  rcases StackEffect.set_reassembly_timeout_cases ran with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
  · exact ⟨reached.times.set (StackEffect.millis timeout), ⟨reached.clock.ip, reached.clock.bound⟩⟩
  · simpa using reached

/-- A history: the setter with a duration, or any call that is `PublicTimed`. The list is the
settings made, each the duration's whole milliseconds with IP's clock; a refused setting is not
one. -/
inductive TimeoutHistory (start : Stack R MB) : List ReassemblyTimeoutChange → Stack R MB → Prop
  | nil : TimeoutHistory start [] start
  | set {made : List ReassemblyTimeoutChange} {before after : Stack R MB} {answer : Bool}
      (rest : TimeoutHistory start made before) (timeout : time.Duration)
      (ran : Stack.set_reassembly_timeout before timeout = ok (answer, after)) :
      TimeoutHistory start
        (made ++ if answer then [⟨before.ip.host.now, StackEffect.millis timeout⟩] else []) after
  | call {made : List ReassemblyTimeoutChange} {before after : Stack R MB}
      (rest : TimeoutHistory start made before)
      (timed : StackClockOk before → PublicTimed before after) : TimeoutHistory start made after

theorem TimeoutHistory.reached {start last : Stack R MB} {changes made : List ReassemblyTimeoutChange}
    (history : TimeoutHistory start made last) (from_ : StackTimeoutReached changes start) :
    StackTimeoutReached (changes ++ made) last := by
  induction history with
  | nil => simpa using from_
  | set _ _ ran ih => rw [← List.append_assoc]; exact ih.set ran
  | call _ timed ih => exact ih.call (timed ih.clock)

theorem TimeoutHistory.fits {start last : Stack R MB} {made : List ReassemblyTimeoutChange}
    (history : TimeoutHistory start made last) : ∀ change ∈ made, TimeoutFits change.ms := by
  induction history with
  | nil => simp
  | set _ timeout _ ih =>
    intro change member
    rcases List.mem_append.mp member with old | new
    · exact ih change old
    · split at new
      · rw [List.mem_singleton.mp new]; exact timeoutFits_of_duration (StackEffect.millis_val timeout)
      · cases new
  | call _ _ ih => exact ih

/-- A new IP: every slot free, no Identification drawn, sixty seconds, clock zero. -/
theorem ip_new_timeout_start {config : Config} {limits : memory.Limits} {ip : StackEffect.StackIp R MB}
    {arenas} (ran : Ip.new (ipMem R MB) config limits arenas = ok (some ip)) :
    ReassemblyTimeoutReached [⟨0#u64, config.reassembly_timeout_ms⟩] ip ∧ ip.host.now = 0#u64 := by
  cases (IpEffect.ip_new_effect (ipMem R MB) _ _ _ _).mp ran with
  | created _ _ _ _ hostNew reasmNew hostEq reasmEq =>
    obtain ⟨_, host⟩ := (IpEffect.host_new_effect (ipMem R MB) _ _ _ _ _ _ _ _).mp hostNew
    have now : ip.host.now = 0#u64 := by rw [hostEq, host.outEq]; rfl
    have setting : ip.host.config.reassembly_timeout_ms = config.reassembly_timeout_ms := by
      rw [hostEq, host.outEq]; rfl
    have start := reassemblyTimeoutReached_start (ip := ip) (by rw [now]; scalar_tac) ?_ ?_
    · rw [now, setting] at start; exact ⟨start, now⟩
    · rw [reasmEq]
      unfold reasm.Reassembly.new at reasmNew
      obtain ⟨⟨_, _⟩, taken, reasmNew⟩ := Library.bind_ok_inv reasmNew
      simp only [Std.uncurry_apply_pair] at reasmNew
      obtain ⟨filled, fill, reasmNew⟩ := Library.bind_ok_inv reasmNew
      pop reasmNew
      cases Library.ok_inj reasmNew
      change Array.Insts.CoreConvertAsMutSlice.as_mut _ = _ at taken
      rw [LinkLayerState.array_as_mut_eq] at taken
      cases Library.ok_inj taken
      obtain ⟨_, run, length, value⟩ := IpLayerReassemble.slice_fill_slot_ok _ reasm.FREE
      cases Library.ok_inj (run.symm.trans fill)
      intro slot member
      rw [LinkLayerState.arrayMutBack_val _ _ (by
        rw [show filled.val.length = _ from length]; simp [Array.to_slice])] at member
      rw [value] at member
      rw [List.eq_of_mem_replicate member]; unfold reasm.FREE; rfl
    · rw [hostEq, host.outEq]
      exact fun b => IpLayerId4.counters_new _ b

/-- The constructor, at any timestamp, on either medium. -/
theorem interface_new_timeout_reached {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB}
    (ran : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev')) :
    StackTimeoutReached [⟨0#u64, 60000#u64⟩] s.stack := by
  unfold iface.InterfaceOf.new at ran
  pop ran
  obtain ⟨⟨_, _, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  pop ran; pop ran
  obtain ⟨ms, instant, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨o, stackNew, ran⟩ := Library.bind_ok_inv ran
  cases o with
  | none => cases (Library.ok_pair_inj ran).1
  | some stack =>
    obtain ⟨_, loopback, ran⟩ := Library.bind_ok_inv ran
    pop ran; pop ran
    cases Option.some.inj (Library.ok_pair_inj ran).1
    rw [StackEffect.set_loopback_eq] at loopback
    cases Library.ok_inj loopback
    have bound : ms ≤ facade.MAX_INSTANT_MS := by
      unfold iface.instant_to_ms at instant
      simp only [StackTime.total_micros_eq] at instant
      simp only [Std.bind_ok] at instant
      obtain ⟨_, exact_, _, most⟩ := micros_to_ms_spec now.micros
      cases Library.ok_inj (exact_.symm.trans instant); exact most
    have made : StackTimeoutReached [⟨0#u64, 60000#u64⟩] stack := by
      rw [StackEffect.new_eq] at stackNew
      pop stackNew; pop stackNew
      split at stackNew
      · cases Library.ok_inj stackNew
      · pop stackNew
        obtain ⟨link, _, stackNew⟩ := Library.bind_ok_inv stackNew
        cases link with
        | none => cases Library.ok_inj stackNew
        | some link =>
          obtain ⟨ip, ipNew, stackNew⟩ := Library.bind_ok_inv stackNew
          cases ip with
          | none => cases Library.ok_inj stackNew
          | some ip =>
            dsimp only at stackNew
            pop stackNew
            obtain ⟨⟨_, _⟩, configure, stackNew⟩ := Library.bind_ok_inv stackNew
            cases Option.some.inj (Library.ok_inj stackNew)
            unfold ip_layer at ipNew
            pop ipNew; pop ipNew; pop ipNew
            obtain ⟨config, configNew, ipNew⟩ := Library.bind_ok_inv ipNew
            have sixty : config.reassembly_timeout_ms = 60000#u64 := by
              unfold Config.new at configNew
              cases Library.ok_inj configNew; rfl
            obtain ⟨first, now⟩ := ip_new_timeout_start ipNew
            replace first : ReassemblyTimeoutReached [⟨0#u64, config.reassembly_timeout_ms⟩] ip := first
            rw [sixty] at first
            have zero : ip.host.now.val ≤ ms.val := by rw [now]; exact Nat.zero_le _
            refine StackTimeoutReached.call ⟨?_, ?_⟩ ((stack_configure_timed configure).call ?_)
            · exact first
            · exact ⟨zero, bound⟩
            · exact ⟨zero, bound⟩
    exact ⟨⟨made.times.below, made.times.current, made.times.slots, made.times.counters⟩,
      ⟨made.clock.ip, made.clock.bound⟩⟩

/-- From the constructor on, after any history: the times, the clocks, and the observer returning
the last setting. -/
theorem interface_history_timeout {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s last : iface.InterfaceOf R MB} {made : List ReassemblyTimeoutChange}
    (constructed : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (history : TimeoutHistory s.stack made last.stack) :
    StackTimeoutReached (⟨0#u64, 60000#u64⟩ :: made) last.stack ∧
      ∃ read : time.Duration,
        read.micros.val = last.stack.ip.host.config.reassembly_timeout_ms.val * 1000 ∧
        Stack.reassembly_timeout last.stack = ok read := by
  have reached := history.reached (interface_new_timeout_reached constructed)
  refine ⟨reached, reached.times.read_returns ?_⟩
  intro change member
  rcases List.mem_cons.mp member with rfl | later
  · exact timeoutFits_constructor
  · exact history.fits change later

end StackGlue.Poll
