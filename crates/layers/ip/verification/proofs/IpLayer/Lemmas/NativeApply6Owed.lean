import IpLayer.Effect.Apply6Stages
import IpLayer.Lemmas.Arrive.IpMoves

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
    host.routes4_len, host.routes6_len, host.default4, host.default6, host.now, host.last4_until,
    host.last6_until, host.routes4, host.routes6, host.want_wake,
    host.redirect4_src, host.redirect4_dst, host.redirect4_tos,
    host.redirect4_set, host.redirect4_gw, host.redirect4_router, host.groups4_len,
    host.groups6_len, host.groups4, host.groups6, host.reports, host.pmtu6,
    host.path_mtu_entries, host.has_pmtu4, host.has_pmtu6, host.ident4,
    host.ident6,
    host.link_mtu6, host.six.addresses, host.six.len,
    host.six.assigned, host.six.deprecated, host.six.refused, host.six.duplicate, host.six.gateway,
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

theorem revalidate_owed_only_queue (mem : Mem) (host after : HostState)
    (now : U64) (family : reasm.Version)
    (run : Host.revalidate_owed mem host now family = ok after) :
    after = { host with icmp := after.icmp } := by
  unfold Host.revalidate_owed at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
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
  obtain ⟨preferred, installed, rechecked, prefers, installs, recheck, afterEq⟩ :=
    (IpLayerSix.apply6_stages mem).mp run
  have preferredFrame := native_hold6_address_frame mem
    (host := { before.host with v6_len := 0#usize }) prefers
  have installedFrame := native_hold6_address_frame mem installs
  have hostFrame : rechecked = { IpLayerSix.routedSix installed with icmp := rechecked.icmp } := by
    split at recheck
    · rw [recheck]
    · exact revalidate_owed_only_queue mem _ rechecked now .V6 recheck
  rw [afterEq, hostFrame]
  unfold IpLayerSix.routedSix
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
  obtain ⟨six, length, _, applied⟩ := (IpLayerSix.configure6_stages mem).mp run
  have frame := native_apply6_field_frame mem now applied
  rw [frame]

end IpLayerDropTo

/-! ### What these calls may do to IP -/

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem ip_apply6_moves (ran : Ip.apply6 mem ip now = ok ip') : LinkMoves mem now ip ip' := by
  have frame := IpLayerDropTo.native_apply6_field_frame mem now ran
  rw [frame]
  exact ⟨.of_host ⟨rfl, Nat.le_refl _, Nat.le_max_left _ _, .inr ⟨rfl, rfl⟩, rfl, rfl, .inl rfl, .inl rfl⟩ rfl, rfl, rfl⟩

end IpLayerMoves
