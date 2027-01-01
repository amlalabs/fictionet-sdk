import IpLayer.Effect.Host.AnyIp
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Effect.Host.Hop6For
import IpLayer.Effect.Host.Route6For
import IpLayer.Effect.Initialization4
import IpLayer.Effect.Ip.Header
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Top.NotOwnAnswer6

/-! # The source of a send that gets a header

`Ip::header` gives a header to a send from an address the host holds, to one of an initializing host,
and with `any_ip` on to one from an address its routes lead to. To no other. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerSend
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- What IP stores of its addresses, read: `e4` and `e6` are the addresses the host holds, and the last
IPv6 route names one of them. -/
structure HoldsAddresses (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e4 : List Cidr4) (e6 : Addresses6) : Prop where
  four : ∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4 ∧
    h.v4_len.val ≤ s4.length ∧ s4.val.take h.v4_len.val = e4
  six : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6 ∧
    h.v6_len.val ≤ s6.length ∧ s6.val.take h.v6_len.val = e6.held
  last6 : ∀ source destination hop, h.last6 = (source, destination, some hop) →
    e6.held.any (fun e => decide (e.address = source)) = true

/-- One of the addresses is `source`. -/
def HeldSource (e4 : List Cidr4) (e6 : Addresses6) : fictionet_core.addresses.Address → Prop
  | .V4 s => ∃ e ∈ e4, e.address = core.num.U32.from_be_bytes s
  | .V6 s => ∃ e ∈ e6.held, e.address = core.num.U128.from_be_bytes s

theorem HoldsAddresses.source6 {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {e4 : List Cidr4} {e6 : Addresses6}
    (addresses : HoldsAddresses mem h e4 e6) {s : U128} (holds : Host.holds6 mem h s = ok true) :
    ∃ e ∈ e6.held, e.address = s := by
  obtain ⟨table, read, fits, is⟩ := addresses.six
  obtain ⟨_, run, meaning⟩ := Library.ok_of_spec (holds6_spec mem h table read fits s)
  obtain rfl := Library.ok_inj (run.symm.trans holds)
  rw [is] at meaning
  obtain ⟨e, here, same⟩ := List.any_eq_true.mp meaning.symm
  exact ⟨e, here, of_decide_eq_true same⟩

theorem HoldsAddresses.source4 {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {e4 : List Cidr4} {e6 : Addresses6}
    (addresses : HoldsAddresses mem h e4 e6) {s : U32} (holds : Host.holds4 mem h s = ok true) :
    ∃ e ∈ e4, e.address = s := by
  obtain ⟨table, read, fits, is⟩ := addresses.four
  obtain ⟨_, run, meaning⟩ := Library.ok_of_spec (holds4_spec mem h table read fits s)
  obtain rfl := Library.ok_inj (run.symm.trans holds)
  rw [is] at meaning
  obtain ⟨e, here, same⟩ := List.any_eq_true.mp meaning.symm
  exact ⟨e, here, of_decide_eq_true same⟩

/-- The send says so when the IPv6 initialization test lets it through. -/
theorem initializing_of_asked6 {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {d : Std.Array U8 16#usize}
    (aim : send.destination = .V6 d)
    (asked : initialization6 send (core.num.U128.from_be_bytes d) = ok true) : send.initializing = true := by
  rw [initialization6_eq send send d [] aim rfl rfl rfl] at asked
  have yes := Library.ok_inj asked
  simp only [Initialization6Send, Bool.and_eq_true] at yes
  exact yes.1.1.1

private theorem route6_source {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {e4 : List Cidr4} {e6 : Addresses6}
    (addresses : HoldsAddresses mem h e4 e6) {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    {d : Std.Array U8 16#usize} {hop : Option fictionet_core.addresses.Address} (aim : send.destination = .V6 d)
    (route : Host.route6_for mem h send (core.num.U128.from_be_bytes d) = ok (.Ok hop)) :
    send.initializing = true ∨ h.config.any_ip = true ∨ HeldSource e4 e6 send.source := by
  cases (IpEffect.route6_for_effect mem _ _ _ _).mp route with
  | checked source _ _ _ _ _ _ pick =>
    rw [source]
    cases pick with
    | unspecified _ initialization _ => exact .inl (initializing_of_asked6 aim initialization)
    | cached _ cache _ =>
      unfold IpEffect.cachedHop6 at cache
      split at cache
      · rename_i nextHop stored
        split at cache
        · rename_i named
          obtain ⟨⟨from_, to_⟩, _⟩ := named
          obtain ⟨e, here, same⟩ := List.any_eq_true.mp (addresses.last6 _ _ nextHop
            (show h.last6 = (h.last6.1, h.last6.2.1, some nextHop) by rw [← stored]))
          exact .inr (.inr ⟨e, here, (of_decide_eq_true same).trans from_⟩)
        · cases cache
      · cases cache
    | lookup _ _ found =>
      cases found with
      | held holds _ => exact .inr (.inr (addresses.source6 holds))
      | anyIp _ ours _ => exact .inr (.inl (IpLayerRoutes.any_ip_ours6_taken mem ours).1)

/-- **A send that gets a header** is an initializing host's, or `any_ip` is on, or its source is an
address the host holds. -/
theorem header_now_source {ip next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {e4 : List Cidr4} {e6 : Addresses6}
    (addresses : HoldsAddresses mem ip.host e4 e6) {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    {head : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (header : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header mem ip send =
      ok (.Now head, next)) :
    send.initializing = true ∨ ip.host.config.any_ip = true ∨ HeldSource e4 e6 send.source := by
  have found := ((IpEffect.header_effect mem _ _ _ _).mp header).1
  generalize answered : (fictionet_core.layer.Sending.Now head : fictionet_core.layer.Sending
    (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal) = answer at found
  cases (IpEffect.header_for_effect mem _ _ _).mp found with
  | mixed | zeroTtl | unspecifiedRefused | unowned => cases answered
  | unspecified _ _ _ _ _ initialization _ =>
    rw [IpEffect.initialization4_eq] at initialization
    have yes := Library.ok_inj initialization
    simp only [IpEffect.initializing4, Bool.and_eq_true] at yes
    exact .inl yes.1.1.1
  | held _ source _ _ _ holds _ => rw [source]; exact .inr (.inr (addresses.source4 holds))
  | anyIp _ _ _ _ _ _ ours _ => exact .inr (.inl (IpLayerRoutes.any_ip_ours4_taken mem ours).1)
  | v6 aim hop _ =>
    cases (IpEffect.hop6_for_effect mem _ _ _ _).mp hop with
    | noHop route _ => exact route6_source addresses aim route
    | fits route _ _ => exact route6_source addresses aim route
  | v6Refused _ hop =>
    subst answered
    cases (IpEffect.hop6_for_effect mem _ _ _ _).mp hop with
    | refused route =>
      generalize turned : (.Err (.Now head) : core.result.Result (Option fictionet_core.addresses.Address)
        (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
          fictionet_interface_datagrams.SendRefusal)) = r at route
      cases (IpEffect.route6_for_effect mem _ _ _ _).mp route with
      | v4Source | extension | badDestination | badSource => cases turned
      | checked _ _ _ _ _ _ _ pick =>
        cases pick with
        | unspecified | unspecifiedRefused | cached => cases turned
        | lookup _ _ found =>
          cases found with
          | held | anyIp => cases turned
          | later _ _ is => cases turned; exact (notOwnAnswer6_ne_now is).elim

end IpLayerTop
