import IpLayer.Lemmas.NativeOwedReturn
import FictionetLayerIp.Groups.Ip_configure6_loop

/-! The literal IPv6 configuration tail revalidates the queue from the
actual address-table result and leaves the prior queue intact until then. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "IpState" => Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

private theorem add6_address_frame (mem : Mem) {host after : HostState}
    {cidr : Cidr6} {added : Bool} (run : Host.add6 mem host cidr = ok (added, after)) :
    after = { host with v6 := after.v6, v6_len := after.v6_len } := by
  unfold Host.add6 at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨⟨places, write⟩, _, run⟩ := Library.bind_ok_inv run
    cases limits : host.address_limits
    simp [limits] at run
    split at run
    · cases (Library.ok_pair_inj run).2
      rfl
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      rfl
  · cases (Library.ok_pair_inj run).2
    rfl

private def hold6Fields (host : HostState) :=
  (host.config, host.v4, host.v4_len, host.v6, host.v6_len, host.last4,
    host.last6, host.limit, host.limit4, host.icmp, host.payload_max,
    host.routes4_len, host.routes6_len, host.now, host.last4_until,
    host.last6_until, host.routes4, host.routes6, host.want_wake,
    host.redirect4_src, host.redirect4_dst, host.redirect4_tos,
    host.redirect4_set, host.redirect4_gw, host.groups4_len,
    host.groups6_len, host.groups4, host.groups6, host.pmtu6,
    host.path_mtu_entries, host.has_pmtu4, host.has_pmtu6, host.ident4,
    host.ident4_wake, host.link_mtu6, host.six.addresses, host.six.len,
    host.six.assigned, host.six.deprecated, host.six.gateway,
    host.six.router, host.six.changes, host.acquiring4, host.pmtu4,
    host.address_limits, host.route_limits)

private theorem cursor_succ_bound {cursor stop : Usize} (active : cursor < stop) :
    cursor.val + (1#usize).val ≤ Usize.max := by
  scalar_tac

private theorem hold6_loop_address_frame (mem : Mem) (deprecated : Bool) :
    ∀ (fuel : Nat) (host : HostState) (cursor : Usize) {out : _},
      host.six.len.val - cursor.val ≤ fuel →
      Host.hold6_loop mem host deprecated cursor = ok out →
      out = hold6Fields { host with v6 := out.2.2.2.1, v6_len := out.2.2.2.2.1 } := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro host cursor out enough run
    rw [Host.hold6_loop] at run
    split at run
    · rename_i active
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, selected, run⟩ := Library.bind_ok_inv run
      obtain ⟨nextCursor, stepped, run⟩ := Library.bind_ok_inv run
      have preserved : next = { host with v6 := next.v6, v6_len := next.v6_len } := by
        split at selected
        · obtain ⟨_, _, selected⟩ := Library.bind_ok_inv selected
          obtain ⟨⟨_, _⟩, add, selected⟩ := Library.bind_ok_inv selected
          obtain rfl := Library.ok_inj selected
          exact add6_address_frame mem add
        · obtain rfl := Library.ok_inj selected
          rfl
      have nextValue : nextCursor.val = cursor.val + 1 := by
        have activeVal : cursor.val < host.six.len.val := active
        obtain ⟨result, added, value⟩ := ok_of_spec
          (Usize.add_spec (x := cursor) (y := 1#usize) (cursor_succ_bound active))
        have resultEq := Library.ok_inj (stepped.symm.trans added)
        exact resultEq ▸ value
      have fuelLess : next.six.len.val - nextCursor.val < fuel := by
        have activeVal : cursor.val < host.six.len.val := active
        have sameSix := congrArg (fun h : HostState => h.six) preserved
        change next.six = host.six at sameSix
        rw [sameSix, nextValue]
        omega
      have nextFields := ih _ fuelLess next nextCursor (Nat.le_refl _) run
      have same := congrArg (fun h : HostState => hold6Fields {
        h with v6 := out.2.2.2.1, v6_len := out.2.2.2.2.1 }) preserved
      exact nextFields.trans same
    · cases Library.ok_inj run
      rfl

theorem native_hold6_address_frame (mem : Mem) {host after : HostState} {deprecated : Bool}
    (run : Host.hold6 mem host deprecated = ok after) :
    after = { host with v6 := after.v6, v6_len := after.v6_len } := by
  unfold Host.hold6 at run
  obtain ⟨out, loop, run⟩ := Library.bind_ok_inv run
  have frame := hold6_loop_address_frame mem deprecated host.six.len.val host 0#usize (by simp) loop
  rw [frame] at run
  have afterEq := (Library.ok_inj run).symm
  rw [afterEq]

theorem native_hold6_keeps_owed (mem : Mem) {host after : HostState} {deprecated : Bool}
    (run : Host.hold6 mem host deprecated = ok after) :
    after.icmp = host.icmp := by
  have frame := native_hold6_address_frame mem run
  rw [frame]

/-- The actual IPv6 route input follows both holds and the native gateway
choice. The original ICMP queue is still present at that boundary. -/
theorem native_apply6_owed_stages (mem : Mem) {before after : IpState} (now : U64)
    (run : Ip.apply6 mem before now = ok after) :
    ∃ preferred installed : HostState,
      Host.hold6 mem { before.host with v6_len := 0#usize } false = ok preferred ∧
      Host.hold6 mem preferred true = ok installed ∧
      installed.icmp = before.host.icmp ∧
      let routed : HostState :=
        { installed with
          config := { installed.config with
            gateway6 := if installed.six.gateway != 0#u128 then installed.six.gateway
              else installed.six.router }
          last6 := (0#u128, 0#u128, none)
          last6_until := core.num.U64.MAX }
      (routed.icmp.len = 0#usize ∧ after.host.icmp = routed.icmp) ∨
      (routed.icmp.len ≠ 0#usize ∧
        ∃ rechecked, Host.revalidate_owed mem routed now .V6 = ok rechecked ∧
          after.host.icmp = rechecked.icmp) := by
  unfold Ip.apply6 at run
  obtain ⟨preferred, prefers, run⟩ := Library.bind_ok_inv run
  obtain ⟨installed, installs, run⟩ := Library.bind_ok_inv run
  have queueEq : installed.icmp = before.host.icmp :=
    (native_hold6_keeps_owed mem installs).trans
      (native_hold6_keeps_owed mem (host := { before.host with v6_len := 0#usize }) prefers)
  refine ⟨preferred, installed, prefers, installs, queueEq, ?_⟩
  obtain ⟨chosen, choice, run⟩ := Library.bind_ok_inv run
  let gateway := if installed.six.gateway != 0#u128 then installed.six.gateway else installed.six.router
  have expected : (if installed.six.gateway != 0#u128 then ok installed.six.gateway
      else ok installed.six.router) = ok gateway := by
    unfold gateway
    split <;> rfl
  have sameGateway := Library.ok_inj (choice.symm.trans expected)
  subst chosen
  obtain ⟨rechecked, recheck, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  by_cases empty : installed.icmp.len = 0#usize
  · have noRecheck : (installed.icmp.len != 0#usize) ≠ true := by simp [empty]
    rw [ite_eq_right noRecheck] at recheck
    cases Library.ok_inj recheck
    exact .inl ⟨empty, rfl⟩
  · have doesRecheck : (installed.icmp.len != 0#usize) = true := by simp [empty]
    rw [ite_eq_left doesRecheck] at recheck
    exact .inr ⟨empty, rechecked, recheck, rfl⟩

private theorem revalidate_owed_only_queue (mem : Mem) (host after : HostState)
    (now : U64) (family : reasm.Version)
    (run : Host.revalidate_owed mem host now family = ok after) :
    after = { host with icmp := after.icmp } := by
  unfold Host.revalidate_owed at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
  have afterEq := (Library.ok_inj run).symm
  rw [afterEq]

/-- Native apply6 changes the assigned IPv6 slots, gateway, IPv6 lookup
cache, owed ring, and change counter. Learned PMTU/Redirect, saved clocks,
and the outer IP state are preserved by the full returned record. -/
theorem native_apply6_field_frame (mem : Mem) {before after : IpState} (now : U64)
    (run : Ip.apply6 mem before now = ok after) :
    after = { before with host :=
      { before.host with
        v6 := after.host.v6, v6_len := after.host.v6_len,
        config := { before.host.config with gateway6 := after.host.config.gateway6 },
        last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX,
        icmp := after.host.icmp,
        six := { before.host.six with changes := after.host.six.changes } } } := by
  unfold Ip.apply6 at run
  obtain ⟨preferred, prefers, run⟩ := Library.bind_ok_inv run
  obtain ⟨installed, installs, run⟩ := Library.bind_ok_inv run
  have preferredFrame := native_hold6_address_frame mem
    (host := { before.host with v6_len := 0#usize }) prefers
  have installedFrame := native_hold6_address_frame mem installs
  obtain ⟨gateway, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨rechecked, recheck, run⟩ := Library.bind_ok_inv run
  let routeInput : HostState := { installed with
    config := { installed.config with gateway6 := gateway },
    last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX }
  have hostFrame : rechecked = { routeInput with icmp := rechecked.icmp } := by
    split at recheck
    · exact revalidate_owed_only_queue mem routeInput rechecked now .V6 recheck
    · have unchanged := (Library.ok_inj recheck).symm
      rw [unchanged]
  obtain ⟨_, _, returned⟩ := Library.bind_ok_inv run
  have afterEq := (Library.ok_inj returned).symm
  rw [afterEq, hostFrame]
  unfold routeInput
  rw [installedFrame, preferredFrame]

/-- The earlier configured-slot copy changes only six; apply6 then changes
only the fields in its returned frame. -/
theorem native_configure6_field_frame (mem : Mem) {before after : IpState}
    (now : U64) (addresses : Slice Cidr6) (gateway : U128)
    (run : Ip.configure6 mem before now addresses gateway = ok after) :
    after = { before with host :=
      { before.host with
        v6 := after.host.v6, v6_len := after.host.v6_len,
        config := { before.host.config with gateway6 := after.host.config.gateway6 },
        last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX,
        icmp := after.host.icmp, six := after.host.six } } := by
  unfold Ip.configure6 at run
  obtain ⟨⟨six, length⟩, _, applied⟩ := Library.bind_ok_inv run
  have frame := native_apply6_field_frame mem now applied
  rw [frame]

/-- The queue at the end of literal configure6 contains either the unchanged
empty queue or the survivors obtained from the reached IPv6 route state. -/
theorem native_configure6_owed_occurrences {Id : Type} (mem : Mem) (laws : MemLaws mem)
    {before after : IpState} (now : U64) (addresses : Slice Cidr6) (gateway : U128)
    (pending : List (Id × StackBoundary.Frame))
    (owed : IpLayerQueue.Owes mem before.host.icmp (pending.map Prod.snd))
    (countBound : before.host.icmp.count.val + before.host.icmp.count.val ≤ Usize.max)
    (run : Ip.configure6 mem before now addresses gateway = ok after) :
    ∃ survivors, IpLayerQueue.Owes mem after.host.icmp (survivors.map Prod.snd) ∧
      ((before.host.icmp.len = 0#usize ∧ survivors = pending) ∨
        ∃ routed rechecked : HostState,
          routed.icmp = before.host.icmp ∧ routed.icmp.len ≠ 0#usize ∧
          Host.revalidate_owed mem routed now .V6 = ok rechecked ∧ after.host.icmp = rechecked.icmp ∧
          survivors = nativeOwedSurvivors
            (nativeObservedHop mem routed .V6 (core.cmp.impls.OrdU64.max now routed.now)) pending) := by
  unfold Ip.configure6 at run
  obtain ⟨⟨six, length⟩, _, applied⟩ := Library.bind_ok_inv run
  obtain ⟨preferred, installed, _, _, queueEq, settled⟩ :=
    native_apply6_owed_stages mem now applied
  let routed : HostState :=
    { installed with
      config := { installed.config with gateway6 :=
        if installed.six.gateway != 0#u128 then installed.six.gateway else installed.six.router }
      last6 := (0#u128, 0#u128, none)
      last6_until := core.num.U64.MAX }
  have sameQueue : routed.icmp = before.host.icmp := queueEq
  rcases settled with ⟨empty, same⟩ | ⟨nonempty, rechecked, recheck, same⟩
  · have emptyBefore : before.host.icmp.len = 0#usize := by
      rw [← sameQueue]
      exact empty
    exact ⟨pending, by rw [same, sameQueue]; exact owed, .inl ⟨emptyBefore, rfl⟩⟩
  · have survives := native_revalidate_owed_occurrences_of_run mem laws now .V6 pending
      (by rw [sameQueue]; exact owed) (by rw [sameQueue]; exact countBound) recheck
    exact ⟨_, by rw [same]; exact survives, .inr ⟨routed, rechecked, sameQueue,
      nonempty, recheck, same, rfl⟩⟩

end IpLayerDropTo
