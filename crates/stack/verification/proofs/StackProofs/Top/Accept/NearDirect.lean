import IpLayer.Lemmas.Wire
import IpLayer.Top.OnLink
import IpLayer.Top.OnLink6
import StackProofs.Acceptance.Refused
import StackProofs.Top.Accept.ReadsStored

/-! # A remote on a network of the interface is on the link by IP's rules -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop
open RfcFormIpReading (ipAddrOf)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {state : p.State} {m : PublicModel p} {r : Records} {st : IpEvolvedState}

theorem path_v4 (source remote : Std.Array U8 4#usize) (tos : Nat) :
    pathOf (ipAddrOf (.V4 source)) (ipAddrOf (.V4 remote)) tos =
        PathKey.v4 (core.num.U32.from_be_bytes source).val (core.num.U32.from_be_bytes remote).val tos := by
  rw [show ipAddrOf (.V4 source) = _ from (IpLayerWire.u32_from_be_bytes_wire source).symm,
    show ipAddrOf (.V4 remote) = _ from (IpLayerWire.u32_from_be_bytes_wire remote).symm]
  simp [pathOf, natBytes]

theorem path_v6 (source remote : Std.Array U8 16#usize) (tos : Nat) :
    pathOf (ipAddrOf (.V6 source)) (ipAddrOf (.V6 remote)) tos =
        PathKey.v6 (core.num.U128.from_be_bytes source).val (core.num.U128.from_be_bytes remote).val tos := by
  rw [show ipAddrOf (.V6 source) = _ from (IpLayerWire.u128_from_be_bytes_wire source).symm,
    show ipAddrOf (.V6 remote) = _ from (IpLayerWire.u128_from_be_bytes_wire remote).symm]
  simp [pathOf, natBytes]

/-- Every run of IP's record ends with the IPv4 addresses the interface shows. -/
theorem shown_addresses4 (reached : PublicReached p state m) (ip : s.ip = m.base.ipCfg) (log : r.ipLog = m.ipLog)
    (run : ControlRun s.ip (ipStart s) r.ipLog st) : st.addrs4 = requested4 state.ifaceState.cx.asked := by
  rw [log] at run
  rw [(StackAcceptJoin.settings_read reached ip run).addresses4, reached.lower.held.addrs4, reached.lower.held.addresses]
  rfl

private theorem near_onLink6 (reached : PublicReached p state m) (ip : s.ip = m.base.ipCfg) (log : r.ipLog = m.ipLog)
    (run : ControlRun s.ip (ipStart s) r.ipLog st) {source : addresses.Address} {remote : Std.Array U8 16#usize}
    (near : OnNetworkFrom state.ifaceState.cx.asked source (.V6 remote)) :
    onLinkTo6 (st.hostConfig s.ip) (ipAddrOf (.V6 remote)) = true := by
  rw [log] at run
  have read := (StackAcceptJoin.settings_read reached ip run).addresses6
  change _ = ipConfiguredCidrs6 state.ifaceState.stack.ip at read
  have applied := reached.lower.held
  have shown : requested6 state.ifaceState.cx.asked = requested6 m.applied :=
    (congrArg requested6 applied.addresses).trans rfl
  rw [applied.configured6, ← shown] at read
  obtain ⟨_, member, -, same⟩ := near
  change _ ∈ (requested6 state.ifaceState.cx.asked).map (fun e => (e.address.val, e.«prefix».val)) at member
  obtain ⟨cidr, given, rfl⟩ := List.mem_map.mp member
  refine onLinkTo6_of_configured (cidr := IpLayerSend.cidr6Of cidr) (read ▸ List.mem_map_of_mem given) ?_
  simp only [Host.Whole.onPrefix6, IpLayerSend.cidr6Of, beq_iff_eq]
  have destination : ipAddrOf (.V6 remote) = natBytes 16 (core.num.U128.from_be_bytes remote).val :=
    congrArg PathKey.destination (path_v6 remote remote 0)
  rw [destination, IpLayerWire.beNat_natBytes,
    Nat.mod_eq_of_lt (show (core.num.U128.from_be_bytes remote).val < 256 ^ 16 from (core.num.U128.from_be_bytes remote).hBounds),
    IpLayerWire.beNat_natBytes,
    Nat.mod_eq_of_lt (show cidr.address.val < 256 ^ 16 from cidr.address.hBounds)]
  exact same

/-- **A remote on a network of the source** is its own first hop. -/
theorem near_direct (reached : PublicReached p state m) (ip : s.ip = m.base.ipCfg) (log : r.ipLog = m.ipLog)
    (run : ControlRun s.ip (ipStart s) r.ipLog st) {source remote : addresses.Address} (family : isV6 source = isV6 remote)
    (near : OnNetworkFrom state.ifaceState.cx.asked source remote) {tos : Nat} :
    let path := pathOf (ipAddrOf source) (ipAddrOf remote) tos
    direct (st.hostConfig s.ip) path.ipv6 path.source path.destination = true := by
  cases remote with
  | V6 b =>
    simp only [pathOf, show (ipAddrOf (.V6 b)).length = 16 from by simp [RfcFormIpReading.ipAddrOf, RfcFormIpReading.ipWire],
      decide_true]
    exact Bool.or_eq_true_iff.mpr (.inr (near_onLink6 reached ip log run near))
  | V4 b =>
    cases source with
    | V6 a => cases family
    | V4 a =>
      obtain ⟨_, held, own, shares⟩ := near
      obtain ⟨cidr, among, rfl⟩ := List.mem_map.mp held
      have shown := shown_addresses4 reached ip log run
      have sizes : ∀ e ∈ st.addrs4, e.«prefix».val ≤ 32 := fun e there => Nat.le_of_not_lt fun long =>
        reached.lower.held.context.valid e (shown ▸ there) (.inl long)
      rw [path_v4]
      exact (direct4_iff s.ip sizes _ _).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨cidr, shown ▸ among, own rfl, shares⟩)))))))

end StackAccept
