import IpLayer.Top.Admission.Reads

/-! The addresses a host takes in under `any_ip`: none while it is off, and while it is on
each unicast address whose longest live static route, at the clock the host stores, names
an address the host holds. The native test is the function of the host's reading. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The host takes in the IPv6 address `address` under `any_ip`. -/
def IpAdmissionView.takes6 (view : IpAdmissionView) (address : U128) : Bool :=
  view.config.any_ip && unicastSource6 address &&
    !(view.addresses6.duplicates.any fun d => decide (d = address)) &&
    (selectRoute6 view.tried6 address view.stored).any view.holds6

/-- The host sends from what it holds and from what it takes in. -/
theorem IpAdmissionView.sends6_eq (view : IpAdmissionView) (address : U128) :
    view.sends6 address = (view.holds6 address || view.takes6 address) := rfl

open IpAdmissionView in
theorem IpAdmissionView.takes4_off {view : IpAdmissionView} (off : view.config.any_ip = false)
    (address : U32) : view.takes4 address = false := by simp [takes4, off]

open IpAdmissionView in
theorem IpAdmissionView.takes6_off {view : IpAdmissionView} (off : view.config.any_ip = false)
    (address : U128) : view.takes6 address = false := by simp [takes6, off]

/-- `Host::holds6` answers what the reading says. -/
theorem IpAdmissionReads.holds6_run {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (address : U128) :
    Host.holds6 mem host address = ok (view.holds6 address) := by
  obtain ⟨addresses, readAddresses, fits, sameAddresses⟩ := reads.addresses6
  obtain ⟨answer, run, meaning⟩ :=
    ok_of_spec (holds6_spec mem host addresses readAddresses fits address)
  rw [run, meaning, IpAdmissionView.holds6, sameAddresses]

/-- `v6::Host::any_ip_ours6` answers what the reading says, at either setting. -/
theorem IpAdmissionReads.takes6_run {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (address : U128) :
    v6.Host.any_ip_ours6 mem host address = ok (view.takes6 address) := by
  obtain ⟨addresses, readAddresses, fits, sameAddresses⟩ := reads.addresses6
  obtain ⟨table, readTable, sameTable⟩ := reads.routes6
  have owns (address : U128) : v6.Host.own6 mem host address = ok (view.holds6 address) := by
    obtain ⟨answer, run, meaning⟩ :=
      ok_of_spec (own6_spec mem host addresses readAddresses fits address)
    rw [run, meaning, IpAdmissionView.holds6, sameAddresses]
  have unicastRun : routes.is_unicast6 address = ok (unicastSource6 address) := by
    obtain ⟨answer, run, meaning⟩ := ok_of_spec (show routes.is_unicast6 address ⦃ b =>
        b = true ↔ unicastSource6 address = true ⦄ by
      unfold routes.is_unicast6 unicastSource6
      step as ⟨top, value, _⟩
      have top_ : top.val = address.val / 2 ^ 120 := by rw [value, Nat.shiftRight_eq_div_pow]
      simp only [Bool.and_eq_true, bne_iff_ne, ← top_]
      refine and_congr (and_congr (not_congr ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩)
        (not_congr ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩))
        (not_congr ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩))
    rw [run, Bool.eq_iff_iff.mpr meaning]
  unfold v6.Host.any_ip_ours6 v6.Host.any_ip_ours6_at IpAdmissionView.takes6
  rw [← reads.config, IpEffect.is_duplicate_effect]
  cases view.config.any_ip with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and, unicastRun, bind_ok]
    cases unicastSource6 address with
    | false => simp
    | true =>
      have dupEq : isDuplicate host.six address =
          (view.addresses6.duplicates.any fun d => decide (d = address)) := by
        rw [sameAddresses]; rfl
      simp only [↓reduceIte, dupEq]
      cases view.addresses6.duplicates.any fun d => decide (d = address) with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
          readTable, bind_ok, lookup6_eq_selectRoute6, ← sameTable, ← reads.stored]
        cases selectRoute6 view.tried6 address view.stored with
        | none => rfl
        | some gateway => simp [owns]

/-- The same host with `any_ip` off. -/
def anyIpOff (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  { host with config := { host.config with any_ip := false } }

/-- The host, put together again from its fields as the translated loops pass them. -/
theorem host_of_fields (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Host.mk host.config host.v4 host.v4_len host.v6 host.v6_len host.last4 host.last6
      host.limit host.limit4 host.icmp host.payload_max host.routes4_len
      host.routes6_len host.default4 host.default6 host.now host.last4_until host.last6_until host.routes4 host.routes6
      host.want_wake host.redirect4_src host.redirect4_dst host.redirect4_tos host.redirect4_set
      host.redirect4_gw host.redirect4_router host.groups4_len host.groups6_len host.groups4 host.groups6 host.reports host.pmtu6
      host.path_mtu_entries host.has_pmtu4 host.has_pmtu6 host.ident4 host.ident6 host.link_mtu6
      host.six host.acquiring4 host.pmtu4 host.address_limits host.route_limits = host := rfl

theorem host_of_fields_off (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Host.mk { host.config with any_ip := false } host.v4 host.v4_len host.v6 host.v6_len host.last4 host.last6
      host.limit host.limit4 host.icmp host.payload_max host.routes4_len
      host.routes6_len host.default4 host.default6 host.now host.last4_until host.last6_until host.routes4 host.routes6
      host.want_wake host.redirect4_src host.redirect4_dst host.redirect4_tos host.redirect4_set
      host.redirect4_gw host.redirect4_router host.groups4_len host.groups6_len host.groups4 host.groups6 host.reports host.pmtu6
      host.path_mtu_entries host.has_pmtu4 host.has_pmtu6 host.ident4 host.ident6 host.link_mtu6
      host.six host.acquiring4 host.pmtu4 host.address_limits host.route_limits = anyIpOff host := rfl

end IpLayerTop
