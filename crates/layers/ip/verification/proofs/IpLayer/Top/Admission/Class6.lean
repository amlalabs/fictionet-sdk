import Ipv6InterfaceLocal
import IpLayer.Top.Admission.Takes
import IpLayer.Top.Admission.Reads

/-! Whether an IPv6 packet is for a host with `any_ip` on or off: one of its addresses, one
of its groups, or an address it takes in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The settings, put together again from their fields as the translated loop passes them. -/
private theorem config_of_fields (config : Config) :
    Config.mk config.gateway4 config.gateway6 config.hop_limit config.mtu config.path_mtu_expiry_ms
      config.reassembly_timeout_ms config.any_ip config.loopback config.ipv4_id_key = config := rfl

/-- The walk over the addresses with `any_ip` at its own setting, from the one with it off. -/
private theorem for_us6_loop_any_ip {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {taken : Bool} {destination : U128}
    (ours : v6.Host.any_ip_ours6 mem host destination = ok taken)
    (setting : host.config.any_ip = false → taken = false) (addresses : Slice Cidr6) :
    ∀ (n : Nat) (at_ : Usize) (known : Bool), host.v6_len.val - at_.val ≤ n →
      v6.Host.for_us6_loop mem host.config.gateway4 host.config.gateway6 host.config.hop_limit
        host.config.mtu host.config.path_mtu_expiry_ms host.config.reassembly_timeout_ms
        false host.config.loopback host.config.ipv4_id_key host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.limit host.limit4 host.icmp host.payload_max host.routes4_len
        host.routes6_len host.default4 host.default6 host.now host.last4_until host.last6_until host.routes4 host.routes6 host.want_wake
        host.redirect4_src host.redirect4_dst host.redirect4_tos host.redirect4_set host.redirect4_gw host.redirect4_router
        host.groups4_len host.groups6_len host.groups4 host.groups6 host.reports host.pmtu6 host.path_mtu_entries
        host.has_pmtu4 host.has_pmtu6 host.ident4 host.ident6 host.link_mtu6 host.six host.acquiring4
        host.pmtu4 host.address_limits host.route_limits destination addresses at_ = ok known →
      v6.Host.for_us6_loop mem host.config.gateway4 host.config.gateway6 host.config.hop_limit
        host.config.mtu host.config.path_mtu_expiry_ms host.config.reassembly_timeout_ms
        host.config.any_ip host.config.loopback host.config.ipv4_id_key host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.limit host.limit4 host.icmp host.payload_max host.routes4_len
        host.routes6_len host.default4 host.default6 host.now host.last4_until host.last6_until host.routes4 host.routes6 host.want_wake
        host.redirect4_src host.redirect4_dst host.redirect4_tos host.redirect4_set host.redirect4_gw host.redirect4_router
        host.groups4_len host.groups6_len host.groups4 host.groups6 host.reports host.pmtu6 host.path_mtu_entries
        host.has_pmtu4 host.has_pmtu6 host.ident4 host.ident6 host.link_mtu6 host.six host.acquiring4
        host.pmtu4 host.address_limits host.route_limits destination addresses at_ = ok (known || taken) := by
  have last (at_ : Usize) (known : Bool) (done : ¬ at_ < host.v6_len) :
      v6.Host.for_us6_loop mem host.config.gateway4 host.config.gateway6 host.config.hop_limit
        host.config.mtu host.config.path_mtu_expiry_ms host.config.reassembly_timeout_ms
        false host.config.loopback host.config.ipv4_id_key host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.limit host.limit4 host.icmp host.payload_max host.routes4_len
        host.routes6_len host.default4 host.default6 host.now host.last4_until host.last6_until host.routes4 host.routes6 host.want_wake
        host.redirect4_src host.redirect4_dst host.redirect4_tos host.redirect4_set host.redirect4_gw host.redirect4_router
        host.groups4_len host.groups6_len host.groups4 host.groups6 host.reports host.pmtu6 host.path_mtu_entries
        host.has_pmtu4 host.has_pmtu6 host.ident4 host.ident6 host.link_mtu6 host.six host.acquiring4
        host.pmtu4 host.address_limits host.route_limits destination addresses at_ = ok known →
      v6.Host.for_us6_loop mem host.config.gateway4 host.config.gateway6 host.config.hop_limit
        host.config.mtu host.config.path_mtu_expiry_ms host.config.reassembly_timeout_ms
        host.config.any_ip host.config.loopback host.config.ipv4_id_key host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.limit host.limit4 host.icmp host.payload_max host.routes4_len
        host.routes6_len host.default4 host.default6 host.now host.last4_until host.last6_until host.routes4 host.routes6 host.want_wake
        host.redirect4_src host.redirect4_dst host.redirect4_tos host.redirect4_set host.redirect4_gw host.redirect4_router
        host.groups4_len host.groups6_len host.groups4 host.groups6 host.reports host.pmtu6 host.path_mtu_entries
        host.has_pmtu4 host.has_pmtu6 host.ident4 host.ident6 host.link_mtu6 host.six host.acquiring4
        host.pmtu4 host.address_limits host.route_limits destination addresses at_ = ok (known || taken) := by
    intro run
    rw [v6.Host.for_us6_loop.eq_def] at run ⊢
    simp only [done, ↓reduceIte, config_of_fields, host_of_fields, host_of_fields_off] at run ⊢
    obtain ⟨top, shifted, run⟩ := Library.bind_ok_inv run
    rw [shifted, bind_ok]
    have same : Host.has_group6 mem (anyIpOff host) destination = Host.has_group6 mem host destination := rfl
    split at run
    · rename_i group
      rw [ite_eq_left group]
      obtain ⟨joined, member, run⟩ := Library.bind_ok_inv run
      rw [← same, member, bind_ok]
      cases joined with
      | true => simp at run ⊢; subst run; simp
      | false =>
        simp at run; subst run
        cases on : host.config.any_ip with
        | false => simp [setting on]
        | true => simp [ours]
    · rename_i group
      rw [ite_eq_right group]
      simp at run; subst run
      cases on : host.config.any_ip with
      | false => simp [setting on]
      | true => simp [ours]
  intro n
  induction n with
  | zero =>
    intro at_ known bound run
    exact last at_ known (by scalar_tac) run
  | succ n ih =>
    intro at_ known bound run
    by_cases more : at_ < host.v6_len
    · rw [v6.Host.for_us6_loop.eq_def] at run ⊢
      simp only [more, ↓reduceIte] at run ⊢
      obtain ⟨cidr, read, run⟩ := Library.bind_ok_inv run
      obtain ⟨group, solicited, run⟩ := Library.bind_ok_inv run
      rw [read, bind_ok, solicited, bind_ok]
      split at run
      · rename_i hit
        cases Library.ok_inj run
        rw [ite_eq_left hit, Bool.true_or]
      · rename_i miss
        obtain ⟨at1, step, run⟩ := Library.bind_ok_inv run
        have at1_ : at1.val = at_.val + 1 := by
          obtain ⟨_, step', same⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
          obtain rfl := Library.ok_inj (step.symm.trans step'); simpa using same
        rw [ite_eq_right miss, step, bind_ok]
        exact ih at1 known (by scalar_tac) run
    · exact last at_ known more run

/-- An interface-local group is no address the host takes in. -/
theorem takes6_interface_local {view : IpAdmissionView} {destination : U128}
    (group : interfaceLocal6 (natBytes 16 destination.val) = true) :
    view.takes6 destination = false := by
  have top := ((IpAddress.interfaceLocal6_octets _ (u128_lt destination)).1 group).1
  unfold IpAdmissionView.takes6 unicastSource6
  rw [top]
  simp

/-- `v6::Host::for_us6` at either setting of `any_ip`, from its answer with it off. -/
theorem for_us6_any_ip {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) {destination : U128} {known : Bool}
    (off : v6.Host.for_us6 mem (anyIpOff host) destination = ok known) :
    v6.Host.for_us6 mem host destination = ok (known || view.takes6 destination) := by
  unfold v6.Host.for_us6 at off ⊢
  obtain ⟨top, shifted, test⟩ := IpAddress.interfaceLocal6_test destination
  rw [shifted] at off ⊢
  simp only [bind_ok, lift] at off ⊢
  split at off
  · rename_i dropped
    have dropped_ : (decide (top &&& 65295#u128 = 65281#u128) &&
        decide (¬ host.config.loopback = true)) = true := dropped
    cases Library.ok_inj off
    rw [ite_eq_left dropped_, takes6_interface_local (test.symm.trans (Bool.and_eq_true_iff.1 dropped_).1),
      Bool.or_false]
  rename_i heard
  have heard_ : ¬ (decide (top &&& 65295#u128 = 65281#u128) &&
      decide (¬ host.config.loopback = true)) = true := heard
  rw [ite_eq_right heard_]
  split at off
  · rename_i all
    cases Library.ok_inj off
    rw [ite_eq_left all, Bool.true_or]
  · rename_i other
    obtain ⟨addresses, read, off⟩ := Library.bind_ok_inv off
    have read_ : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses := read
    rw [ite_eq_right other, read_, bind_ok]
    exact for_us6_loop_any_ip (reads.takes6_run destination)
      (fun setting => IpAdmissionView.takes6_off (by rw [reads.config]; exact setting) destination) addresses
      host.v6_len.val 0#usize known (by simp) off

end IpLayerTop
