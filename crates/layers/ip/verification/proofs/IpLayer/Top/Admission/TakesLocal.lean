import IpLayer.Top.Admission.Takes
import FictionetLayerIp.Groups.Host_takes_local

/-! # The addresses the host delivers to inside

`Host::takes_local` answers whether a packet to an address stays inside: the address is one of the host's own, or one
it takes in under `any_ip` that is on none of its networks and is not link-local. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `address` is on the network of one of `addresses`. -/
def onNet6 (addresses : List Cidr6) (address : U128) : Bool :=
  addresses.any (onNetwork6 address)

/-- The host delivers a packet to `address` inside. -/
def IpAdmissionView.takesLocal (view : IpAdmissionView) : fictionet_core.addresses.Address → Bool
  | .V4 octets =>
    let address := core.num.U32.from_be_bytes octets
    view.holds4 address ||
      !onNet4 view.addresses4 address && decide (address.val / 2 ^ 16 ≠ 43518) && view.takes4 address
  | .V6 octets =>
    let address := core.num.U128.from_be_bytes octets
    view.holds6 address ||
      decide (address.val / 2 ^ 118 ≠ 1018) && !onNet6 view.addresses6.networks address && view.takes6 address

private theorem on_prefix6_loop_eq (count : Usize) (address : U128) (table : Slice Cidr6)
    (fits : count.val ≤ table.length) (at_ : Usize) (hit : Bool) :
    Host.on_prefix6_loop count address table at_ hit =
      ok (hit || onNet6 ((table.val.take count.val).drop at_.val) address) := by
  generalize left : count.val - at_.val = n
  induction n generalizing at_ hit with
  | zero =>
    rw [Host.on_prefix6_loop]
    have done : ¬ at_ < count := by scalar_tac
    have none_ : (table.val.take count.val).drop at_.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; omega
    simp [done, none_, onNet6]
  | succ n ih =>
    rw [Host.on_prefix6_loop]
    have more : at_ < count := by scalar_tac
    cases hit with
    | true => simp
    | false =>
      have inside : at_.val < (table.val.take count.val).length := by
        rw [List.length_take]; simp only [Slice.length] at fits; omega
      obtain ⟨cidr, read, value⟩ := ok_of_spec (Slice.index_usize_spec table at_ (by scalar_tac))
      obtain ⟨mask, masked, bits⟩ := ok_of_spec (mask6_spec cidr.«prefix»)
      obtain ⟨next, step, after⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have same : (cidr.address &&& mask = address &&& mask) ↔
          (cidr.address.bv &&& mask6Of cidr.«prefix».val) = (address.bv &&& mask6Of cidr.«prefix».val) := by
        rw [← bits, ← UScalar.bv_and, ← UScalar.bv_and]
        exact ⟨congrArg _, fun e => UScalar.eq_of_val_eq (congrArg BitVec.toNat e)⟩
      have tail := ih next (decide (cidr.address &&& mask = address &&& mask)) (by scalar_tac)
      have value : cidr = (table.val.take count.val)[at_.val] := by rw [value, List.getElem_take]
      rw [List.drop_eq_getElem_cons inside, ← value]
      have after : next.val = at_.val + 1 := by scalar_tac
      by_cases found : cidr.address &&& mask = address &&& mask <;>
        simp_all [onNet6, onNetwork6, lift]

/-- `Host::routed_here4` answers whether `any_ip` takes in an address that is on none of the host's networks. -/
private theorem IpAdmissionReads.routed_here4_run {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (address : U32) :
    Host.routed_here4 mem host address host.now =
      ok (!onNet4 view.addresses4 address && decide (address.val / 2 ^ 16 ≠ 43518) && view.takes4 address) := by
  obtain ⟨table, read, fits, same⟩ := reads.addresses4
  obtain ⟨near, net, nearIs⟩ := ok_of_spec (on_arrival_net_eq mem host table read fits address)
  obtain ⟨top, shift, value⟩ := ok_of_spec (show address >>> 16#i32 ⦃ r => r.val = address.val / 2 ^ 16 ⦄ by
    step as ⟨r, h, _⟩; rw [h, Nat.shiftRight_eq_div_pow])
  have local_ : top = 43518#u32 ↔ address.val / 2 ^ 16 = 43518 := by
    rw [← value]; exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  rw [← same] at nearIs
  unfold Host.routed_here4
  rw [show v4.Host.any_ip_ours4_at mem host address host.now = _ from reads.takes4_run address]
  simp only [bind_ok, net, shift, nearIs, bne_iff_ne, ne_eq, local_]
  cases onNet4 view.addresses4 address <;> simp
  split <;> simp_all

/-- `Host::takes_local` answers what the reading says. -/
theorem IpAdmissionReads.takes_local_run {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (address : fictionet_core.addresses.Address) :
    Host.takes_local mem host address = ok (view.takesLocal address) := by
  unfold Host.takes_local Host.takes_local_at IpAdmissionView.takesLocal
  rw [← reads.config]
  cases address with
  | V4 octets =>
    simp only [lift, bind_ok, reads.holds4_run, reads.routed_here4_run]
    cases view.holds4 (core.num.U32.from_be_bytes octets) <;> cases any : view.config.any_ip <;>
      simp [IpAdmissionView.takes4_off, any]
  | V6 octets =>
    obtain ⟨table, read, fits, same⟩ := reads.addresses6
    have net : Host.on_prefix6 mem host (core.num.U128.from_be_bytes octets) =
        ok (onNet6 view.addresses6.networks (core.num.U128.from_be_bytes octets)) := by
      unfold Host.on_prefix6
      rw [read, bind_ok, on_link_run, bind_ok, on_prefix6_loop_eq _ _ table fits, same]
      simp [onNet6, Addresses6.networks, Bool.or_comm]
    obtain ⟨top, shift, value⟩ := ok_of_spec (show core.num.U128.from_be_bytes octets >>> 118#i32 ⦃ r =>
      r.val = (core.num.U128.from_be_bytes octets).val / 2 ^ 118 ⦄ by
        step as ⟨r, h, _⟩; rw [h, Nat.shiftRight_eq_div_pow])
    have local_ : top = 1018#u128 ↔ (core.num.U128.from_be_bytes octets).val / 2 ^ 118 = 1018 := by
      rw [← value]; exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
    have takes6 (address : U128) : v6.Host.any_ip_ours6_at mem host address host.now = ok (view.takes6 address) :=
        reads.takes6_run address
    simp only [lift, bind_ok, reads.holds6_run, takes6, net, shift, bne_iff_ne, ne_eq, local_]
    cases view.holds6 (core.num.U128.from_be_bytes octets) <;>
      cases onNet6 view.addresses6.networks (core.num.U128.from_be_bytes octets) <;>
      cases any : view.config.any_ip <;> simp [IpAdmissionView.takes6_off, any]
    all_goals split <;> simp [*]

/-- `Host::takes_local_at` answers what the reading says at the time asked for. -/
theorem IpAdmissionReads.takes_local_at_run {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView} (reads : IpAdmissionReads mem host view)
    (address : fictionet_core.addresses.Address) (now : U64) :
    Host.takes_local_at mem host address now = ok ({ view with stored := now }.takesLocal address) :=
  have at_ : IpAdmissionReads mem { host with now } { view with stored := now } := { reads with stored := rfl }
  at_.takes_local_run address

end IpLayerTop
