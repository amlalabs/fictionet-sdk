import IpLayer.Lemmas.V6.Icmp.V6EchoReply
import IpLayer.Top.Routes.Source6

/-! # The address an ICMPv6 Echo Reply goes from (RFC 4443 4.2)

`echo_source_spec`: the address the request was sent to, or, for one sent to a group, the source
the host selects for the requester (`Host::source_for6`), which is a unicast address it holds;
none exactly when it holds no address. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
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
  specified : own.val ≠ 0
  not_loopback : own.val ≠ 1

/-- An address the host holds is a unicast address, neither `::` nor `::1`. -/
theorem held6_unicast {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    (ok : ConfigOk c e4 e6 g4 g6) {a : U128} (held : (nodeAddresses (hostOf c e4 e6 g4 g6)).ownUnicast a.bv) :
    v6IsMulticast a.val = false ∧ a.val ≠ 0 ∧ a.val ≠ 1 := by
  change (hostOf c e4 e6 g4 g6).own6 (natBytes 16 a.val) = true at held
  rw [hostOf_own6, List.any_eq_true] at held
  obtain ⟨e, mem, same⟩ := held
  have eq : a = e.address := by
    have h := congrArg addr6 (beq_iff_eq.mp same)
    rw [addr6_natBytes, addr6_natBytes] at h
    exact UScalar.eq_of_val_eq (congrArg BitVec.toNat h)
  obtain ⟨-, group, zero, one⟩ := ok.addrs6_ok e mem
  rw [eq]
  exact ⟨by simpa [v6IsMulticast] using group, zero, one⟩

theorem echo_source_spec {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (valid : ConfigOk c e4 e6 g4 g6)
    (addresses : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6)
    (small : host.six.len.val ≤ 8) (source destination : U128)
    (ours : multicast6 (natBytes 16 destination.val) = false →
      (nodeAddresses (hostOf c e4 e6 g4 g6)).ownUnicast destination.bv) :
    (∃ own, EchoSource mem host (hostOf c e4 e6 g4 g6) source destination own) ∨
      (Host.source_for6 mem host source = ok none ∧
        multicast6 (natBytes 16 destination.val) = true ∧
        ¬ ∃ a, (nodeAddresses (hostOf c e4 e6 g4 g6)).ownUnicast a) := by
  cases kind : multicast6 (natBytes 16 destination.val) with
  | false =>
    have held := ours kind
    obtain ⟨unicast, zero, one⟩ := held6_unicast valid held
    exact Or.inl ⟨destination, .inr ⟨kind, rfl⟩, held, unicast, zero, one⟩
  | true =>
    obtain ⟨found, select, from_held, none_held⟩ := IpLayerRoutes.source_for6_held addresses small source
    cases found with
    | none =>
      refine Or.inr ⟨select, rfl, ?_⟩
      rintro ⟨a, held⟩
      change (hostOf c e4 e6 g4 g6).own6 _ = true at held
      rw [hostOf_own6, List.any_eq_true] at held
      obtain ⟨e, entry, -⟩ := held
      obtain ⟨-, group, zero, -⟩ := valid.addrs6_ok e entry
      exact group (by simpa [v6IsMulticast] using none_held rfl e entry zero)
    | some own =>
      obtain ⟨e, entry, eq⟩ := from_held own rfl
      have held : (nodeAddresses (hostOf c e4 e6 g4 g6)).ownUnicast own.bv := by
        change (hostOf c e4 e6 g4 g6).own6 (natBytes 16 own.val) = true
        rw [hostOf_own6, List.any_eq_true]
        exact ⟨e, entry, by rw [eq]; exact beq_self_eq_true _⟩
      obtain ⟨unicast, zero, one⟩ := held6_unicast valid held
      exact Or.inl ⟨own, .inl ⟨kind, select⟩, held, unicast, zero, one⟩

end IpLayerV6
