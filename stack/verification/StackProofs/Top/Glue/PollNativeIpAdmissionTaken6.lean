import StackProofs.Top.Glue.PollNativeIpAdmissionRecheck
import FictionetLayerIp

/-! An IPv6 unicast destination the host takes a packet for is an address it sends from. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {view : IpAdmissionView}

/-- An address the node takes under `any_ip` is one it sends from. -/
theorem IpAdmissionReads.sends6_of_taken (reads : IpAdmissionReads mem host view) {address : U128}
    (taken : v6.Host.any_ip_ours6 mem host address = ok true) : view.sends6 address = true := by
  obtain ⟨slice, read, fits, _⟩ := reads.addresses6
  obtain ⟨held, run, _⟩ := ok_of_spec (holds6_spec mem host slice read fits address)
  have asked := reads.sends6_run address
  unfold Host.sends_from6 at asked
  rw [run, bind_ok, taken] at asked
  cases held <;> exact (Library.ok_inj asked).symm

/-- `own6` asks whether the node holds the address. -/
theorem IpAdmissionReads.own6_run (reads : IpAdmissionReads mem host view) (address : U128) :
    v6.Host.own6 mem host address = ok (view.holds6 address) := by
  obtain ⟨slice, read, fits, same⟩ := reads.addresses6
  obtain ⟨_, run, value⟩ := ok_of_spec (own6_spec mem host slice read fits address)
  rw [run, value, IpAdmissionView.holds6, same]

/-- A place of the address table below its count holds an address the node sends from. -/
theorem IpAdmissionReads.holds6_of_place (reads : IpAdmissionReads mem host view)
    {slice : Slice Cidr6} {at_ : Usize} {cidr : Cidr6}
    (read : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok slice)
    (active : at_ < host.v6_len) (found : Slice.index_usize slice at_ = ok cidr) :
    view.holds6 cidr.address = true := by
  obtain ⟨_, ran, fits, same⟩ := reads.addresses6
  obtain rfl := Library.ok_inj (read.symm.trans ran)
  have below : at_.val < host.v6_len.val := active
  have inside : at_.val < slice.val.length := Nat.lt_of_lt_of_le below fits
  obtain ⟨_, again, value⟩ := ok_of_spec (Slice.index_usize_spec slice at_ inside)
  obtain rfl := Library.ok_inj (found.symm.trans again)
  have member : cidr ∈ view.addresses6 := by
    rw [same, value]
    exact List.mem_iff_getElem.mpr ⟨at_.val, by rw [List.length_take]; omega, by
      rw [List.getElem_take]⟩
  exact List.any_eq_true.mpr ⟨cidr, member, decide_eq_true rfl⟩

/-- An address held is one sent from. -/
theorem _root_.IpLayerTop.IpAdmissionView.sends6_of_held {address : U128} (held : view.holds6 address = true) :
    view.sends6 address = true := by
  rw [IpAdmissionView.sends6, held, Bool.true_or]

private theorem top_octet (address : U128) : ∃ top, address >>> 120#i32 = ok top ∧
    top.val = address.val / 2 ^ 120 := by
  exact ok_of_spec (show address >>> 120#i32 ⦃ y => y.val = address.val / 2 ^ 120 ⦄ by
    step as ⟨y, hy, _⟩; rw [hy, Nat.shiftRight_eq_div_pow])

private theorem not_group {destination : U128} (unicast : v6.multicast destination = ok false) :
    destination.val / 2 ^ 120 ≠ 255 := by
  obtain ⟨top, run, value⟩ := top_octet destination
  unfold v6.multicast at unicast
  rw [run, bind_ok] at unicast
  intro group
  have same : top = 255#u128 := UScalar.eq_of_val_eq (by rw [value, group]; rfl)
  rw [same] at unicast
  simp at unicast

private theorem solicited_is_group {address group : U128} (run : v6.solicited_node address = ok group) :
    group.val / 2 ^ 120 = 255 := by
  unfold v6.solicited_node at run
  simp only [lift, bind_ok] at run
  rw [← Library.ok_inj run, UScalar.val_or]
  have least := Nat.left_le_or (n := (338963523518870617245727861372719464448#u128 : U128).val)
    (m := (address &&& 16777215#u128).val)
  have most : (338963523518870617245727861372719464448#u128 : U128).val |||
      (address &&& 16777215#u128).val < 2 ^ 128 :=
    Nat.or_lt_two_pow (u128_lt _) (u128_lt _)
  have value : (338963523518870617245727861372719464448#u128 : U128).val =
    338963523518870617245727861372719464448 := rfl
  rw [value] at least most ⊢
  omega

private theorem cursor_step {cursor stop next : Usize} (active : cursor < stop)
    (stepped : cursor + 1#usize = ok next) : stop.val - next.val < stop.val - cursor.val := by
  have below : cursor.val < stop.val := active
  have sum := UScalar.add_equiv cursor 1#usize
  rw [stepped] at sum
  have one : (1#usize : Usize).val = 1 := rfl
  have := sum.2.1
  omega

private theorem for_us6_loop_sends (reads : IpAdmissionReads mem host view)
    {destination : U128} {slice : Slice Cidr6}
    (read : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok slice)
    (unicast : v6.multicast destination = ok false) :
    ∀ (fuel : Nat) (cursor : Usize), host.v6_len.val - cursor.val ≤ fuel →
      v6.Host.for_us6_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.limit host.limit4 host.icmp host.payload_max
        host.routes4_len host.routes6_len host.now host.last4_until host.last6_until
        host.routes4 host.routes6 host.want_wake host.redirect4_src host.redirect4_dst
        host.redirect4_tos host.redirect4_set host.redirect4_gw host.groups4_len host.groups6_len
        host.groups4 host.groups6 host.pmtu6 host.path_mtu_entries host.has_pmtu4 host.has_pmtu6
        host.ident4 host.ident4_wake host.link_mtu6 host.six host.acquiring4 host.pmtu4
        host.address_limits host.route_limits destination slice cursor = ok true →
      view.sends6 destination = true := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro cursor enough run
    rw [v6.Host.for_us6_loop.eq_def] at run
    split at run
    · rename_i active
      obtain ⟨cidr, found, run⟩ := Library.bind_ok_inv run
      obtain ⟨group, solicited, run⟩ := Library.bind_ok_inv run
      split at run
      · rename_i here
        simp only [Bool.or_eq_true, decide_eq_true_eq] at here
        rcases here with same | same
        · rw [← same]; exact IpAdmissionView.sends6_of_held (reads.holds6_of_place read active found)
        · rw [same] at solicited
          exact absurd (solicited_is_group solicited) (not_group unicast)
      · obtain ⟨next, stepped, run⟩ := Library.bind_ok_inv run
        exact ih _ (Nat.lt_of_lt_of_le (cursor_step active stepped) enough) next (Nat.le_refl _) run
    · obtain ⟨top, shifted, value⟩ := top_octet destination
      rw [shifted, bind_ok] at run
      split at run
      · rename_i group
        rw [group] at value
        exact absurd value.symm (not_group unicast)
      · split at run
        · exact reads.sends6_of_taken run
        · simp only [ok.injEq, Bool.false_eq_true] at run

/-- A unicast destination the host takes a packet for is an address it sends from. -/
theorem IpAdmissionReads.sends6_of_for_us6 (reads : IpAdmissionReads mem host view)
    {destination : U128} (taken : v6.Host.for_us6 mem host destination = ok true)
    (unicast : v6.multicast destination = ok false) : view.sends6 destination = true := by
  unfold v6.Host.for_us6 at taken
  split at taken
  · rename_i nodes
    refine absurd ?_ (not_group unicast)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at nodes
    rcases nodes with same | same
    · rw [same, v6.ALL_NODES_1]; decide
    · rw [same, v6.ALL_NODES_2]; decide
  · obtain ⟨slice, read, taken⟩ := Library.bind_ok_inv taken
    exact for_us6_loop_sends reads read unicast _ 0#usize (Nat.le_refl _) taken

#print axioms IpAdmissionReads.sends6_of_for_us6

end StackGlue.Poll
