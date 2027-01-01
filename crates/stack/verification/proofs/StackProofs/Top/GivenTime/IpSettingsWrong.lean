import IpLayer.Top.Configure6.Answers
import StackProofs.Top.GivenTime.IpOwing
import StackProofs.Effect.Stack.FreshIp
import StackProofs.Effect.Stack.InstallRoutes
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollReturnsConfigure
import StackProofs.Top.Glue.PollReturnsCopied

/-! # Two stacks whose settings hand IP the time zero

IP owes a message that goes by a static route which ends at 3 seconds. At 5 seconds the program
changes a setting, and IP looks at the message again. At the stack's clock the route has ended and the
message goes no more. A stack that hands IP zero leaves the message to go by the ended route. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerQueue IpLayerSix IpLayerTop StackGlue.Poll
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable (lm : _root_.Link.Calls.LinkMemory)

namespace StackAccept

/-- The setters that ship, but `set_any_ip` hands IP zero for the stack's clock. -/
def anyIpAtZero : Setters lm :=
  { shippedSetters lm with
    setAnyIp := fun {im} s on => do
      let ip ← Ip.set_any_ip (ipMem im) s.ip 0#u64 on
      Stack.copied lm.mem im.mem { s with ip := ip } }

/-- The setters that ship, but `configure` hands IP zero for the stack's clock. -/
def configureAtZero : Setters lm :=
  { shippedSetters lm with
    configure := fun {im} s v4 n4 v6 n6 routing => do
      let (accepted, ip) ← configureAt 0#u64 s.ip v4 n4 v6 n6 routing
      let s ← Stack.copied lm.mem im.mem { s with ip := ip }
      ok (accepted, s) }

private theorem ring_half (ip : IpHeld IpMemory.owned) :
    (owing ip.host).icmp.count.val + (owing ip.host).icmp.count.val ≤ Usize.max := two_fit

/-- `any_ip` is turned off at `now`. -/
private theorem any_ip_off_at (ip : IpHeld IpMemory.owned) (now : U64) :
    ∃ after, Ip.set_any_ip (ipMem IpMemory.owned) { ip with host := owing ip.host } now false = ok after ∧
      after.host.icmp.len.val = if now.val < 3000 then 1 else 0 := by
  let host := owing ip.host
  obtain ⟨four, run4, frame4, count4, -, owes4⟩ := four_looks host now (Nat.zero_le _) ring_owes (ring_half ip)
  obtain ⟨six, run6, left⟩ := six_looks four now (by rw [frame4]; rfl) (by rw [frame4]; rfl)
    (by rw [frame4]; exact (by decide : 1 ≤ 4))
    (by rw [frame4]; rfl) (by rw [frame4]; rfl) (by rw [frame4]; rfl) (by rw [frame4]; exact Nat.zero_le _) owes4
    (by rw [count4]; exact ring_half ip)
  refine ⟨{ ip with host := six, deferred_at := core.num.U64.MAX, retry := none }, ?_, left⟩
  unfold Ip.set_any_ip
  change (do
    let h ← Host.revalidate_owed (ipMem IpMemory.owned) host now .V4
    let h1 ← Host.revalidate_owed (ipMem IpMemory.owned) h now .V6
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unblocked (ipMem IpMemory.owned) { ip with host := h1 }) = _
  rw [run4, bind_tc_ok, run6, bind_tc_ok, IpEffect.ip_unblocked_effect]

/-- **Refused**: at 5 seconds the message must go no more, and that stack leaves it. -/
theorem anyIpAtZero_refused (s : stackOn! lm IpMemory.owned) : ¬ PassesClock (anyIpAtZero lm) := by
  intro passes
  let before : stackOn! lm IpMemory.owned := { s with last_now := 5000#u64, ip := { s.ip with host := owing s.ip.host } }
  obtain ⟨wrong, gave, left⟩ := any_ip_off_at s.ip 0#u64
  obtain ⟨right, due, none_⟩ := any_ip_off_at s.ip 5000#u64
  obtain ⟨after, copied⟩ := stack_copied_returns { before with ip := wrong }
  have ran : (anyIpAtZero lm).setAnyIp before false = ok after := by
    change (do let ip ← Ip.set_any_ip (ipMem IpMemory.owned) before.ip 0#u64 false; Stack.copied lm.mem IpMemory.owned.mem { before with ip := ip }) = _
    rw [gave, bind_tc_ok]
    exact copied
  have same := passes.anyIp ran
  rw [(copied_preserves_layers copied).2.1] at same
  obtain rfl := Library.ok_inj (due.symm.trans same)
  rw [none_] at left
  exact absurd left (by decide)

/-- The same address and route again, and no IPv4 address. -/
private def again : given.Routing where
  gateway4 := 0#u32
  gateway6 := 0#u128
  routes4 := Array.repeat 8#usize ⟨0#u32, 0#u8, 0#u32, 0#u64⟩
  routes4_len := 0#usize
  routes6 := Array.repeat 8#usize route
  routes6_len := 1#usize

private def noFour : Array Cidr4 8#usize := Array.repeat 8#usize ⟨0#u32, 0#u8⟩
private def oneSix : Array Cidr6 8#usize := Array.repeat 8#usize ⟨own, 128#u8⟩

private theorem part_of {α : Type} {n : Usize} (table : Std.Array α n) {limit : Usize} (fits : limit.val ≤ n.val) :
    ∃ part, core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice α)) table
      { «end» := limit } = ok part ∧ part.val = table.val.take limit.val := by
  change ∃ part, core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := limit } table.to_slice = ok part ∧ _
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
  split
  · exact ⟨_, rfl, by simp [Std.Array.to_slice]⟩
  · rename_i long
    exact absurd (by simpa [Std.Array.to_slice, Slice.length] using fits) long

private theorem owing_ready (ip : IpHeld IpMemory.owned) (ready : IpConfigReady ip) :
    IpConfigReady { ip with host := owing ip.host } :=
  ⟨⟨ready.bounds.memLaws, Nat.zero_le 4, (by decide : 1 ≤ 4), ready.bounds.routes4Len, (by decide : 1 ≤ 8),
    (by decide : 1 ≤ 8), ready.bounds.mtuGe, ready.bounds.mtuLe, ready.bounds.mtu6Ge, ready.bounds.mtu6Le,
    two_fit⟩, _, ring_owes⟩

/-- What the clock step, the routes, the sizes and the IPv4 router leave: the host as it was, with the route and the
message, and its clock not past `now`. -/
private structure Kept (host : IpHost IpMemory.owned) (now : U64) : Prop where
  routed : host.routes6.val.take host.routes6_len.val = [route]
  six : host.six.addresses = Array.repeat 8#usize ⟨own, 128#u8⟩ ∧ host.six.assigned = Array.repeat 8#usize true ∧
    host.six.deprecated = Array.repeat 8#usize false ∧ host.six.duplicate = Array.repeat 8#usize false ∧
    host.six.len = 1#usize ∧ host.six.router = 0#u128
  off : host.config.any_ip = false
  limit : host.address_limits.2 = 4#usize
  begun : host.now.val ≤ now.val
  owes : Owes (ipMem IpMemory.owned) host.icmp [owed]
  half : host.icmp.count.val + host.icmp.count.val ≤ Usize.max

private theorem kept_by (ip : IpHeld IpMemory.owned) {start host : IpHost IpMemory.owned} {sized gw : IpHeld IpMemory.owned} {now : U64}
    (moved : Host.set_now (ipMem IpMemory.owned) (owing ip.host) now = ok start)
    (routes : install_routes IpMemory.owned.mem start now again = ok host)
    (sizes : Ip.configured (ipMem IpMemory.owned) { ip with host := host } = ok sized)
    (sets : Ip.set_gateway4 (ipMem IpMemory.owned) sized now again.gateway4 none = ok gw) : Kept gw.host now := by
  obtain ⟨clock, table4, count4, table6, count6, reads, time, _, size6, _, prefix6⟩ :=
    StackEffect.install_routes_readback start now again
  have called : (Machines.callNow now).val ≤ now.val := Machines.callNow_val now ▸ Nat.min_le_left _ _
  have started : start.now.val ≤ now.val :=
    IpLayerHost.set_now_now_val _ _ _ _ moved ▸ max_le (Nat.zero_le _) called
  have begun : clock.val ≤ now.val := by
    rw [time]
    split_ifs
    · exact max_le started called
    · exact started
  obtain rfl := Library.ok_inj ((IpLayerHost.set_now_route_cache_eq _ _ _).symm.trans moved)
  obtain rfl := Library.ok_inj (routes.symm.trans reads)
  obtain ⟨_, sizedRun⟩ := IpEffect.configured_to_run _ _ _ sizes
  have shape := sizedRun.outEq
  obtain ⟨left, answers, frame4, ringCount, -, owes4⟩ := set_gateway4_keeps6 (ipMem IpMemory.owned) StackDriven.ipMem_laws sized
    rfl (by rw [shape]; exact Nat.zero_le _) rfl (by rw [shape]; rfl) now again.gateway4
    (by rw [shape]; exact ring_owes) (by decide) (by rw [shape]; exact two_fit)
  subst shape
  obtain rfl := Library.ok_inj (sets.symm.trans answers)
  have one : count6.val = 1 := size6
  rw [frame4]
  exact ⟨by
    change table6.val.take count6.val = _
    rw [prefix6, one]; rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
    begun, owes4, by rw [ringCount]; exact two_fit⟩

private theorem then_ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β} (first : x = ok a)
    (rest : f a = r) : (do let y ← x; f y) = r := by
  rw [first, Std.bind_ok]
  exact rest

/-- The same address and route are given again at `now`. -/
private theorem configured_at (ip : IpHeld IpMemory.owned) (ready : IpConfigReady ip) (now : U64) :
    ∃ after, configureAt now { ip with host := owing ip.host } noFour 0#usize oneSix 1#usize again =
        ok (true, after) ∧
      after.host.icmp.len.val = if now.val < 3000 then 1 else 0 := by
  obtain ⟨s4, reads4, value4⟩ := part_of noFour (limit := 0#usize) (by decide)
  obtain ⟨s6, reads6, value6⟩ := part_of oneSix (limit := 1#usize) (by decide)
  replace value4 : s4.val = [] := value4
  replace value6 : s6.val = [⟨own, 128#u8⟩] := value6
  have may : ∀ cidr ∈ s6.val, cidr.«prefix».val ≤ 128 ∧ FictionetSpec.Ip.Host.Assignable
      (IpLayerHost.hostOf ip.host.config [] ⟨[⟨own, 128#u8⟩], [], []⟩ [] []) true
      (FictionetSpec.Ip.natBytes 16 cidr.address.val) := by
    rw [value6]
    intro cidr inside
    obtain rfl := List.mem_singleton.mp inside
    exact ⟨by decide, by decide, by rw [IpLayerHost.hostOf_own6]; decide, by decide, by decide, by decide⟩
  obtain ⟨valid, validates, means⟩ := Library.ok_of_spec (IpLayerHost.addrs_valid_spec (ipMem IpMemory.owned) s4 s6)
  obtain rfl : valid = true := means.mpr ⟨by rw [value4]; exact fun _ h => absurd h List.not_mem_nil,
    fun cidr inside => IpLayerHost.addr6Ok_of_assignable (may cidr inside).1 (may cidr inside).2⟩
  have moved := IpLayerHost.set_now_route_cache_eq (ipMem IpMemory.owned) (owing ip.host) now
  obtain ⟨host, sized, gw, next, routes, sizes, sets, configures⟩ :=
    ((owing_ready ip ready).set_now moved).rest again now none s6
  have kept := kept_by ip moved routes sizes sets
  refine ⟨next, ?_, ?_⟩
  · unfold configureAt
    rw [show (if (0#usize).val < 8 then 0#usize else 8#usize) = 0#usize from rfl,
      show (if (1#usize).val < 8 then 1#usize else 8#usize) = 1#usize from rfl]
    refine then_ reads4 (then_ reads6 (then_ validates ?_))
    rw [ite_eq_left rfl]
    refine then_ moved (then_ (take_redirect4_unset { ip with host := _ } now rfl) ?_)
    rw [value4]
    exact then_ rfl (then_ routes (then_ sizes (then_ sets (then_ configures rfl))))
  · obtain ⟨table, sixAssigned, sixDeprecated, sixDuplicate, sixLen, sixRouter⟩ := kept.six
    obtain ⟨after, post⟩ := configure6_answers (ipMem IpMemory.owned) StackDriven.ipMem_laws gw now s6 again.gateway6
      (by rw [sixLen]; decide) (places := gw.host.v6.to_slice) (routes := gw.host.routes6.to_slice) rfl rfl [owed]
      kept.owes kept.half
    obtain rfl := Library.ok_inj (configures.symm.trans post.run)
    obtain ⟨⟨held, read, value⟩, gateway⟩ := post.holds may
    obtain rfl := Library.ok_inj read
    rw [Slice.from_val] at value
    have fits : next.host.v6_len.val ≤ 4 := by
      have room := post.room
      rw [kept.limit] at room
      exact room.trans (Nat.min_le_right ..)
    let last : IpHost IpMemory.owned := { next.host with icmp := gw.host.icmp }
    have holds : last.v6.val.take last.v6_len.val = [⟨own, 128#u8⟩] := by
      refine Eq.trans value ?_
      rw [value6, kept.limit]
      simp only [heldSix, reportedSix, IpLayerSend.placesOf, Array.length_to_slice, table, sixAssigned, sixDeprecated, sixDuplicate, sixLen]
      rfl
    have frame := post.frame
    have framed {α : Type} (field : IpHeld IpMemory.owned → α) : field next = _ := congrArg field frame
    obtain ⟨looked, run6, left⟩ := six_looks last now holds
      (post.table.addresses.trans (by rw [post.kept, show s6.length = 1 from congrArg List.length value6, value6]; rfl)) fits
      (by change next.host.routes6.val.take next.host.routes6_len.val = _
          rw [framed (·.host.routes6), framed (·.host.routes6_len)]; exact kept.routed)
      (by change next.host.config.any_ip = _; rw [framed (·.host.config.any_ip)]; exact kept.off)
      (by change next.host.config.gateway6 = _
          rw [gateway, sixRouter]; rfl)
      (by change next.host.now.val ≤ _; rw [framed (·.host.now)]; exact kept.begun) kept.owes kept.half
    rw [← left, post.owed_as_rechecked StackDriven.ipMem_laws (table := next.host.routes6.to_slice) rfl
      (by simpa [Array.to_slice, Slice.length] using fits) rfl kept.owes kept.half run6]

/-- **Refused**, for the same reason, when the addresses and routes are set. -/
theorem configureAtZero_refused (s : stackOn! lm IpMemory.owned) (ready : IpConfigReady s.ip) :
    ¬ PassesClock (configureAtZero lm) := by
  intro passes
  let before : stackOn! lm IpMemory.owned := { s with last_now := 5000#u64, ip := { s.ip with host := owing s.ip.host } }
  obtain ⟨wrong, gave, left⟩ := configured_at s.ip ready 0#u64
  obtain ⟨right, due, none_⟩ := configured_at s.ip ready 5000#u64
  obtain ⟨after, copied⟩ := stack_copied_returns { before with ip := wrong }
  have ran : (configureAtZero lm).configure before noFour 0#usize oneSix 1#usize again = ok (true, after) := by
    change (do
      let (accepted, ip) ← configureAt 0#u64 before.ip noFour 0#usize oneSix 1#usize again
      let s ← Stack.copied lm.mem IpMemory.owned.mem { before with ip := ip }
      ok (accepted, s)) = _
    rw [gave, bind_tc_ok]
    change (do let s ← Stack.copied lm.mem IpMemory.owned.mem { before with ip := wrong }; ok (true, s)) = _
    rw [copied, bind_tc_ok]
  have same := passes.configure ran
  rw [(copied_preserves_layers copied).2.1] at same
  obtain rfl := (Prod.mk.inj (Library.ok_inj (due.symm.trans same))).2
  rw [none_] at left
  exact absurd left (by decide)

end StackAccept
