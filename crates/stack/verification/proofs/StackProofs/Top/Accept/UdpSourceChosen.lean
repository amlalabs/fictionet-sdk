import StackProofs.Top.Accept.SourceHeldNow
import StackProofs.Top.Glue.PollAddressesHeld
import StackProofs.Top.Glue.UdpSourced

/-! # The source IP answers for a datagram that names none

It is an address IP has (`ipHas_of_picked`), one the host may choose (`sourceFor_of_picked`), and IP answers none only
where it has none of the destination's family
(`noSource_of_none`): the interface shows no IPv4 address, or the IPv6 ones it shows are all under test. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackAcceptJoin IpLayerWire
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {s : Settings} {r : Records}
  {remote source : addresses.Address}

/-- IP's choice of an IPv6 source: one of the addresses it has, and none only where each is `::` or a group. -/
private theorem source_six (reached : PublicReached p state m) (dst : U128) :
    ∃ answer, fictionet_layer_ip.Host.source_for6 (ipMem _) state.ifaceState.stack.ip.host dst = ok answer ∧
      (∀ a, answer = some a → IpHas state.ifaceState.stack.ip (.V6 (core.num.U128.to_be_bytes a))) ∧
      (answer = none → ∀ a, IpHas state.ifaceState.stack.ip (.V6 a) → (core.num.U128.from_be_bytes a).val ≠ 0 →
        FictionetSpec.Ip.v6IsMulticast (core.num.U128.from_be_bytes a).val = true) := by
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached_ip reached
  obtain ⟨table, read, fits, -⟩ := at_.inv.addr6
  obtain ⟨answer, run, own, none_⟩ := IpLayerRoutes.source_for6_held (host := state.ifaceState.stack.ip.host) (e6 := ⟨_, []⟩)
    ⟨table, read, fits, rfl⟩ at_.inv.sixLen dst
  have has (a : U128) := Library.ok_of_spec (IpLayerHost.holds6_spec (ipMem _) state.ifaceState.stack.ip.host table
    read fits a)
  refine ⟨answer, run, fun a is_ => ?_, fun is_ a held => ?_⟩
  · obtain ⟨e, among, rfl⟩ := own a is_
    obtain ⟨_, found, yes⟩ := has e.address
    rw [IpHas, UdpLayerRfc.from_to_u128, found, yes]
    exact congrArg ok (List.any_eq_true.mpr ⟨e, among, decide_eq_true rfl⟩)
  · obtain ⟨_, found, yes⟩ := has (core.num.U128.from_be_bytes a)
    obtain ⟨e, among, same⟩ := List.any_eq_true.mp (yes.symm.trans (Library.ok_inj (found.symm.trans held)))
    rw [← of_decide_eq_true same]
    exact none_ is_ e among

/-- It is of the destination's family. -/
theorem family_of_picked {im : IpMemory} {st : stackOn! lm im} (picked : UdpSourceFor st remote (some source)) :
    isV6 source = isV6 remote := by
  cases remote <;>
  · obtain ⟨_, -, is_⟩ := picked
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp is_.symm
    rfl

theorem ipHas_of_picked (reached : PublicReached p state m)
    (picked : UdpSourceFor state.ifaceState.stack remote (some source)) : IpHas state.ifaceState.stack.ip source := by
  cases remote with
  | V4 octets =>
    obtain ⟨answer, run, is_⟩ := picked
    obtain ⟨a, rfl, rfl⟩ := Option.map_eq_some_iff.mp is_.symm
    obtain ⟨_, again, chosen⟩ := IpLayerRoutes.select_source4_rfc
      (Array.to_slice state.ifaceState.stack.ip.host.v4) state.ifaceState.stack.ip.host.v4_len
      (core.num.U32.from_be_bytes octets)
    obtain rfl := Library.ok_inj (run.symm.trans again)
    obtain ⟨⟨_, shown, -, same⟩, -⟩ := chosen
    rw [Array.val_to_slice, table_four reached] at shown
    obtain ⟨c, among, rfl⟩ := List.mem_map.mp shown
    refine (ipHas_four reached _).mpr ⟨_, List.mem_map_of_mem among, ?_⟩
    simp only [valueOf, UdpLayerRfc.from_to_u32]
    exact congrArg BitVec.toNat same
  | V6 octets =>
    obtain ⟨answer, run, is_⟩ := picked
    obtain ⟨a, rfl, rfl⟩ := Option.map_eq_some_iff.mp is_.symm
    obtain ⟨_, again, own, -⟩ := source_six reached (core.num.U128.from_be_bytes octets)
    obtain rfl := Library.ok_inj (run.symm.trans again)
    exact own a rfl

/-- An address a host may have is a unicast one. -/
private theorem unicast_of_host {held : List fictionet_layer_ip.Cidr4} {c : fictionet_layer_ip.Cidr4}
    (may : ¬ IpLayerTop.NotForHosts4 held c) : FictionetSpec.Ip.validUnicast4 c.address.bv := by
  unfold IpLayerTop.NotForHosts4 at may
  rw [FictionetSpec.Ip.validUnicast4, ne_eq (c.address.bv), BitVec.toNat_eq]
  change c.address.val / _ ≠ 0 ∧ c.address.val / _ ≠ 127 ∧ c.address.val / _ < 14 ∧ c.address.val ≠ 2852061183
  omega

/-- **It is one the host may choose for the destination.** -/
theorem sourceFor_of_picked (reached : PublicReached p state m) (valid : AddressesHeld state.ifaceState.cx)
    (holds : HoldsSettings s m) (log : r.ipLog = m.ipLog)
    (picked : UdpSourceFor state.ifaceState.stack remote (some source)) :
    SourceFor s r state.ifaceState.cx.addressing remote (some source) := by
  obtain ⟨shown, tested⟩ := (ipHas_iff reached holds log source).mp (ipHas_of_picked reached picked)
  refine ⟨family_of_picked picked, shown, tested, ?_⟩
  cases remote with
  | V6 => exact nofun
  | V4 octets =>
    rintro - ⟨_, there, shares⟩
    obtain ⟨c, among, rfl⟩ := List.mem_map.mp (show _ ∈ (requested4 _).map _ from there)
    obtain ⟨answer, run, is_⟩ := picked
    obtain ⟨a, rfl, rfl⟩ := Option.map_eq_some_iff.mp is_.symm
    obtain ⟨_, again, chosen⟩ := IpLayerRoutes.select_source4_rfc
      (Array.to_slice state.ifaceState.stack.ip.host.v4) state.ifaceState.stack.ip.host.v4_len
      (core.num.U32.from_be_bytes octets)
    obtain rfl := Library.ok_inj (run.symm.trans again)
    obtain ⟨-, exact_, near⟩ := chosen
    rw [Array.val_to_slice, table_four reached] at exact_ near
    have value : valueOf (.V4 (core.num.U32.to_be_bytes a)) = a.val := congrArg UScalar.val (UdpLayerRfc.from_to_u32 a)
    -- The candidate chosen is `d`, on the network of `remote`.
    suffices ∃ d ∈ requested4 state.ifaceState.cx.addressing, d.address.bv = a.bv ∧
        Shares false (d.address.val, d.prefix.val) (core.num.U32.from_be_bytes octets).val by
      obtain ⟨d, held, same, on⟩ := this
      exact ⟨_, List.mem_map_of_mem held, (congrArg BitVec.toNat same).trans value.symm, on⟩
    by_cases own : ∃ x ∈ (requested4 state.ifaceState.cx.addressing).map
        fun c => (⟨c.address.bv, c.prefix.val⟩ : FictionetSpec.Ip.Ip4Candidate),
        FictionetSpec.Ip.validUnicast4 x.address ∧ x.address = (core.num.U32.from_be_bytes octets).bv
    · have chosen := exact_ own
      obtain ⟨_, member, -, same⟩ := own
      obtain ⟨d, held, rfl⟩ := List.mem_map.mp member
      exact ⟨d, held, same.trans chosen.symm, congrArg (BitVec.toNat · / _) same.symm⟩
    · have may := valid.valid c among
      have fits : c.prefix.val ≤ 32 := Nat.not_lt.mp fun over => may (.inl over)
      obtain ⟨_, member, ⟨-, fits', on⟩, same, -⟩ := near own ⟨_, List.mem_map_of_mem among, unicast_of_host may, fits,
        (IpLayerTop.same_network4_iff _ _ _ fits).mpr shares.symm⟩
      obtain ⟨d, held, rfl⟩ := List.mem_map.mp member
      exact ⟨d, held, same, ((IpLayerTop.same_network4_iff _ _ _ fits').mp on).symm⟩

theorem noSource_of_none (reached : PublicReached p state m) (valid : AddressesHeld state.ifaceState.cx)
    (holds : HoldsSettings s m) (log : r.ipLog = m.ipLog) (none_ : UdpSourceFor state.ifaceState.stack remote none) :
    ∀ c ∈ heldBy state.ifaceState.cx.addressing (isV6 remote),
      isV6 remote = true ∧ NotHeld s r (FictionetSpec.Ip.natBytes 16 c.1) := by
  cases remote with
  | V4 octets =>
    obtain ⟨answer, run, is_⟩ := none_
    obtain rfl := Option.map_eq_none_iff.mp is_.symm
    obtain ⟨_, again, no⟩ := IpLayerRoutes.select_source4_rfc
      (Array.to_slice state.ifaceState.stack.ip.host.v4) state.ifaceState.stack.ip.host.v4_len
      (core.num.U32.from_be_bytes octets)
    obtain rfl := Library.ok_inj (run.symm.trans again)
    intro c shown
    obtain ⟨c, among, rfl⟩ := List.mem_map.mp (show c ∈ (requested4 _).map _ from shown)
    have may := valid.valid c among
    exact (no _ (List.mem_map_of_mem (by rw [Array.val_to_slice, table_four reached]; exact among))
      (unicast_of_host may)).elim
  | V6 octets =>
    obtain ⟨answer, run, is_⟩ := none_
    obtain rfl := Option.map_eq_none_iff.mp is_.symm
    obtain ⟨_, again, -, no⟩ := source_six reached (core.num.U128.from_be_bytes octets)
    obtain rfl := Library.ok_inj (run.symm.trans again)
    intro c shown
    obtain ⟨c, among, rfl⟩ := List.mem_map.mp (show c ∈ (requested6 _).map _ from shown)
    have may := valid.valid6 c among
    unfold IpLayerTop.NotForHosts6 at may
    have reads := UdpLayerRfc.from_to_u128 c.address
    have shows : HoldsNow state.ifaceState.cx.addressing (.V6 (core.num.U128.to_be_bytes c.address)) :=
      ⟨_, shown, by simp only [valueOf, reads]⟩
    by_contra not_
    have held := (ipHas_iff reached holds log (.V6 (core.num.U128.to_be_bytes c.address))).mpr
      ⟨shows, fun ⟨_, _, away⟩ => not_ ⟨rfl, by
        rwa [show RfcFormIpReading.ipAddrOf (.V6 _) = wire _ from rfl, ← u128_from_be_bytes_wire, reads] at away⟩⟩
    have group := no rfl _ held
    rw [reads] at group
    have := of_decide_eq_true (group (by omega))
    omega

#print axioms ipHas_of_picked
#print axioms noSource_of_none

end StackAccept
