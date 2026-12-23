import StackProofs.Top.Glue.PollNativeIpAdmissionRecheck
import FictionetLayerIp

/-! An IPv4 destination the host takes as its own is an address it sends from, and
the address `source_for_error4` picks is that one or one the host holds. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}

/-- A place of the address table below its count holds an address the host sends from. -/
theorem IpAdmissionReads.holds4_of_place (reads : IpAdmissionReads mem host view)
    {slice : Slice Cidr4} {at_ : Usize} {cidr : Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok slice)
    (active : at_ < host.v4_len) (found : Slice.index_usize slice at_ = ok cidr) :
    view.holds4 cidr.address = true := by
  obtain ⟨_, ran, fits, same⟩ := reads.addresses4
  obtain rfl := Library.ok_inj (read.symm.trans ran)
  have below : at_.val < host.v4_len.val := active
  have inside : at_.val < slice.val.length := Nat.lt_of_lt_of_le below fits
  obtain ⟨_, again, value⟩ := ok_of_spec (Slice.index_usize_spec slice at_ inside)
  obtain rfl := Library.ok_inj (found.symm.trans again)
  have member : cidr ∈ view.addresses4 := by
    rw [same, value]
    exact List.mem_iff_getElem.mpr ⟨at_.val, by rw [List.length_take]; omega, by
      rw [List.getElem_take]⟩
  exact List.any_eq_true.mpr ⟨cidr, member, decide_eq_true rfl⟩

private theorem cursor_step {cursor stop next : Usize} (active : cursor < stop)
    (stepped : cursor + 1#usize = ok next) : stop.val - next.val < stop.val - cursor.val := by
  have below : cursor.val < stop.val := active
  have sum := UScalar.add_equiv cursor 1#usize
  rw [stepped] at sum
  have one : (1#usize : Usize).val = 1 := rfl
  have := sum.2.1
  omega

private theorem source_for_error4_loop_sends (reads : IpAdmissionReads mem host view)
    {source destination picked : U32} {slice : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok slice)
    (picks : U32 → Prop) (ours : picks destination)
    (place : ∀ address, view.holds4 address = true → picks address) :
    ∀ (fuel : Nat) (cursor : Usize), host.v4_len.val - cursor.val ≤ fuel →
      v4.source_for_error4_loop mem host.config host.v4 host.v4_len
        host.v6 host.v6_len host.last4 host.last6 host.limit host.limit4
        host.icmp host.payload_max host.routes4_len host.routes6_len host.now
        host.last4_until host.last6_until host.routes4 host.routes6
        host.want_wake host.redirect4_src host.redirect4_dst host.redirect4_tos
        host.redirect4_set host.redirect4_gw host.groups4_len host.groups6_len
        host.groups4 host.groups6 host.pmtu6 host.path_mtu_entries host.has_pmtu4
        host.has_pmtu6 host.ident4 host.ident4_wake host.link_mtu6 host.six
        host.acquiring4 host.pmtu4 host.address_limits host.route_limits destination source
        slice cursor = ok picked →
      picks picked := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro cursor enough run
    rw [v4.source_for_error4_loop.eq_def] at run
    split at run
    · rename_i active
      obtain ⟨cidr, found, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      dsimp only at run
      split at run
      · rw [← Library.ok_inj run]; exact place _ (reads.holds4_of_place read active found)
      · obtain ⟨next, stepped, run⟩ := Library.bind_ok_inv run
        exact ih _ (Nat.lt_of_lt_of_le (cursor_step active stepped) enough) next (Nat.le_refl _) run
    · rw [← Library.ok_inj run]; exact ours

/-- The source of an IPv4 Time Exceeded is the destination or an address held. -/
theorem IpAdmissionReads.source_for_error4_picks (reads : IpAdmissionReads mem host view)
    {source destination picked : U32}
    (run : v4.source_for_error4 mem host destination source = ok picked) :
    picked = destination ∨ view.holds4 picked = true := by
  unfold v4.source_for_error4 at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  dsimp only at run
  split at run
  · exact .inl (Library.ok_inj run).symm
  · obtain ⟨slice, read, run⟩ := Library.bind_ok_inv run
    exact source_for_error4_loop_sends reads read
      (fun address => address = destination ∨ view.holds4 address = true) (.inl rfl)
      (fun _ held => .inr held) _ 0#usize (Nat.le_refl _) run

#print axioms IpAdmissionReads.source_for_error4_picks

end StackGlue.Poll
