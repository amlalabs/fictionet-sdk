import FictionetEngineDns
import Dns.Facts.ProtoSpec
import CoreProofs.Lemmas.AddressSame
import DnsEngine.Effect.Lookup.ServerValid
import DnsEngine.Effect.Tick.Unspecified
import DnsEngine.Record.Notation

/-! # Addresses and endpoints against `rfc/dns`

* `endpoint_valid_rfc`: `lookup::server_valid` is `Dns.Endpoint.Valid`.
* `address_inj`, `endpoint_inj`: two addresses, or two endpoints, that
  `rfc/dns` reads alike are the same.
* `same_family_iff`, `unspecified_iff`: the family and the unspecified
  address, on the octets `rfc/dns` reads. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open DnsEngineNotation
open EndpointsProofs (isV4)

namespace DnsEngineConfig

private theorem u8_ofBitVec_inj {a b : Std.U8}
    (h : UInt8.ofBitVec a.bv = UInt8.ofBitVec b.bv) : a = b := by
  have hbv : a.bv = b.bv := congrArg UInt8.toBitVec h
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat hbv)

private theorem octets_inj {n : Usize} (a b : Array U8 n) : wire(a.val) = wire(b.val) ↔ a = b :=
  ⟨fun h => Aeneas.Std.Array.ext a b (List.map_injective_iff.mpr (fun _ _ => u8_ofBitVec_inj) h),
    fun h => by rw [h]⟩

theorem address_length (a : Address) : addrOf(a).length = if isV4 a then 4 else 16 := by
  cases a <;> simp [isV4]

theorem address_inj (a b : Address) : addrOf(a) = addrOf(b) ↔ a = b := by
  cases a with
  | V4 a =>
    cases b with
    | V4 b => simpa using octets_inj a b
    | V6 b => exact iff_of_false (fun h => by simpa using congrArg List.length h) (by simp)
  | V6 a =>
    cases b with
    | V4 b => exact iff_of_false (fun h => by simpa using congrArg List.length h) (by simp)
    | V6 b => simpa using octets_inj a b

theorem endpoint_inj (a b : Endpoint) : epOf(a) = epOf(b) ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have address := (address_inj a.address b.address).mp (congrArg Dns.Endpoint.addr h)
  have port : a.port = b.port :=
    UScalar.eq_of_val_eq (congrArg (fun e : Dns.Endpoint => e.port.val) h)
  cases a
  cases b
  simp_all

theorem same_family_iff (a b : Endpoint) :
    Dns.Endpoint.SameFamily epOf(a) epOf(b) ↔ isV4 a.address = isV4 b.address := by
  simp only [Dns.Endpoint.SameFamily, address_length]
  cases isV4 a.address <;> cases isV4 b.address <;> simp

private theorem zeros_iff {n : Usize} (a : Array U8 n) :
    a = Array.repeat n 0#u8 ↔ ∀ o ∈ wire(a.val), o = 0 := by
  have zero : ∀ x : U8, UInt8.ofBitVec x.bv = 0 ↔ x = 0#u8 :=
    fun x => ⟨fun h => u8_ofBitVec_inj h, fun h => by rw [h]; rfl⟩
  rw [Aeneas.Std.Array.eq_iff, Array.repeat_val, List.eq_replicate_iff]
  simp [zero]

theorem unspecified_iff (a : Address) :
    DnsEffect.Tick.isUnspecified a = true ↔ ∀ o ∈ addrOf(a), o = 0 := by
  cases a <;> simpa only [DnsEffect.Tick.isUnspecified, decide_eq_true_eq] using zeros_iff _

/-- RFC 791 3.1, RFC 8200 3, RFC 1035 4.2.1/4.2.2: `lookup::server_valid` holds iff
the translated endpoint meets `Dns.Endpoint.Valid` (4 or 16 address octets and
a nonzero port). -/
theorem endpoint_valid_rfc (e : Endpoint) :
    ∃ r, lookup.server_valid e = ok r ∧ (r = true ↔ Dns.Endpoint.Valid epOf(e)) := by
  refine ⟨_, DnsEffect.Lookup.server_valid_eq e, decide_eq_true_iff.trans
    ⟨fun port => ⟨?_, port⟩, fun valid => valid.2⟩⟩
  simp only [address_length]
  cases isV4 e.address <;> simp

end DnsEngineConfig
