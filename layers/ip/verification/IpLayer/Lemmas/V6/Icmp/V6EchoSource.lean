import IpLayer.Lemmas.V6.Icmp.V6EchoReply
import IpLayer.Top.Routed.Config
import IpLayer.Top.Form.Taken
import IpLayer.Top.Routes.Source6

/-! # The address an ICMPv6 Echo Reply goes from (RFC 4443 4.2)

`echo_source_spec`: the address the request was sent to, or, for one sent to a group, the source
the host selects for the requester (`Host::source_for6`), which is a unicast address it holds;
none exactly when it holds no address. The address asked may be one the host only takes in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `own` is the address the host answers an Echo Request from `source` to `destination` from. -/
structure EchoSource (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig) (source destination own : U128) : Prop where
  run : AnswersFrom mem host source destination own
  held : (nodeAddresses cfg).ownUnicast own.bv
  not_group : v6IsMulticast own.val = false
  specified : multicast6 (natBytes 16 destination.val) = true → own.val ≠ 0
  not_loopback : own.val ≠ 1

/-- **The address the reply goes from.** Without one the request went to a group, and the host holds no address. -/
theorem echo_source_spec {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {taken : TakenAddress}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (valid : RoutedConfigOk c e4 e6 g4 g6)
    (addresses : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6.held)
    (small : host.six.len.val ≤ 8) {destination : U128} (outside : destination.val ≠ 1) (source : U128)
    (ours : multicast6 (natBytes 16 destination.val) = false →
      (hostConfigTaking (hostOf c e4 e6 g4 g6) taken).own6 (natBytes 16 destination.val) = true) :
    (∃ own, EchoSource mem host (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) source destination own) ∨
      (Host.source_for6 mem host source = ok none ∧
        multicast6 (natBytes 16 destination.val) = true ∧ e6.held = []) := by
  cases kind : multicast6 (natBytes 16 destination.val) with
  | false =>
    exact .inl ⟨destination, .inr ⟨kind, rfl⟩, ours kind, by rwa [multicast6_natBytes _ (u128_lt _)] at kind,
      fun many => Bool.noConfusion (kind.symm.trans many), outside⟩
  | true =>
    obtain ⟨found, select, from_held, none_held⟩ := IpLayerRoutes.source_for6_held addresses small source
    cases found with
    | none =>
      refine .inr ⟨select, rfl, List.eq_nil_iff_forall_not_mem.mpr fun e entry => ?_⟩
      obtain ⟨-, group, zero, -⟩ := valid.addrs6_ok e entry
      exact group (by simpa [v6IsMulticast] using none_held rfl e entry zero)
    | some own =>
      obtain ⟨e, entry, rfl⟩ := from_held own rfl
      obtain ⟨-, group, zero, one⟩ := valid.addrs6_ok e entry
      have held : (hostConfigTaking (hostOf c e4 e6 g4 g6) taken).own6 (natBytes 16 e.address.val) = true := by
        change ((hostOf c e4 e6 g4 g6).own6 _ || taken.names6 _) = true
        rw [hostOf_own6, Bool.or_eq_true, List.any_eq_true]
        exact .inl ⟨e, entry, beq_self_eq_true _⟩
      exact .inl ⟨e.address, .inl ⟨kind, select⟩, held, by simpa [v6IsMulticast] using group, fun _ => zero, one⟩

end IpLayerV6
