import Library
import IpLayer.Lemmas.V4.Base.Taken
import IpLayer.Top.Routes.Lookup4Loop
import IpLayer.Lemmas.Host.BroadcastHop4
import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk

/-! `Host::sends_from4`: a host sends from an IPv4 address it holds, and the
question always has an answer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerSendsFrom

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The host sends from an address it holds. -/
theorem sends_from4_local (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {e4 : List Cidr4} {s4 : Slice Cidr4}
    (readAddresses : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (fits : host.v4_len.val ≤ s4.length) (same : s4.val.take host.v4_len.val = e4)
    {address : U32} (held : IsLocal4 e4 address) :
    Host.sends_from4 mem host address = ok true := by
  obtain ⟨answer, run, meaning⟩ := ok_of_spec (holds4_spec mem host s4 readAddresses fits address)
  obtain ⟨cidr, inside, value⟩ := held
  have yes : answer = true := by
    rw [meaning, same, List.any_eq_true]
    exact ⟨cidr, inside, decide_eq_true (UScalar.eq_of_val_eq value)⟩
  unfold Host.sends_from4
  rw [run, yes, bind_ok]
  rfl

/-- Without `any_ip` the host sends from the addresses it holds and no other. -/
theorem sends_from4_held (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {s4 : Slice Cidr4}
    (readAddresses : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (fits : host.v4_len.val ≤ s4.length) (off : host.config.any_ip = false) (address : U32) :
    Host.sends_from4 mem host address = Host.holds4 mem host address := by
  obtain ⟨held, run, _⟩ := ok_of_spec (holds4_spec mem host s4 readAddresses fits address)
  unfold Host.sends_from4
  rw [run, bind_ok]
  cases held <;> simp [IpLayerAnyIpOff.any_ip_ours4_off mem host address off]

/-- Where `any_ip` takes nothing in, the host sends from the addresses it
holds and no other, `any_ip` on or off. -/
theorem sends_from4_untaken (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {s4 : Slice Cidr4}
    (readAddresses : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (fits : host.v4_len.val ≤ s4.length) (address : U32)
    (untaken : v4.Host.any_ip_ours4 mem host address = ok false) :
    Host.sends_from4 mem host address = Host.holds4 mem host address := by
  obtain ⟨held, run, _⟩ := ok_of_spec (holds4_spec mem host s4 readAddresses fits address)
  unfold Host.sends_from4
  rw [run, bind_ok]
  cases held <;> simp [untaken]

/-- The question has an answer for every address. -/
theorem sends_from4_total (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {s4 : Slice Cidr4} {table : Slice routes.Route4}
    (readAddresses : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (fits : host.v4_len.val ≤ s4.length)
    (readTable : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref host.routes4 = ok table)
    (address : U32) : ∃ answer, Host.sends_from4 mem host address = ok answer := by
  obtain ⟨held, run, _⟩ := ok_of_spec (holds4_spec mem host s4 readAddresses fits address)
  unfold Host.sends_from4
  rw [run, bind_ok]
  cases held with
  | true => exact ⟨true, rfl⟩
  | false =>
    obtain ⟨taken, accepts, _⟩ :=
      IpLayerRoutes.any_ip_ours4_rfc mem host s4 table readAddresses readTable fits address
    obtain ⟨broadcast, broadcastRun, _⟩ :=
      ok_of_spec (broadcast4_spec mem host s4 readAddresses fits address)
    simp only [Bool.false_eq_true, ↓reduceIte, accepts, broadcastRun, bind_ok]
    cases taken <;> simp

end IpLayerSendsFrom

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem sends_from4_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b) (x : U32) :
    Host.sends_from4 mem a x = Host.sends_from4 mem b x := by
  unfold Host.sends_from4
  simp only [holds4_reads mem same, any_ip_ours4_reads mem same, broadcast4_reads mem same]

end IpLayerHost

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- The literal any-IP admission refuses a broadcast address of the host, and
uses the source as invoking destination, unicast classification, the stored
host clock, and an owned gateway. -/
theorem native_sends_from4_source (mem : Mem) {host : HostState} {source : U32}
    (admitted : Host.sends_from4 mem host source = ok true) :
    Host.holds4 mem host source = ok true ∨
      (Host.holds4 mem host source = ok false ∧
        v4.broadcast4 mem host source = ok false ∧ host.config.any_ip = true ∧
        routes.is_unicast4 source = ok true ∧
        ∃ table gateway,
          mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref host.routes4 = ok table ∧
          routes.lookup4 table host.routes4_len host.default4 source host.now = ok (some gateway) ∧
          Host.holds4 mem host gateway = ok true) := by
  unfold Host.sends_from4 at admitted
  obtain ⟨held, holds, accepted⟩ := Library.bind_ok_inv admitted
  cases held
  · right
    simp only [Bool.false_eq_true, ↓reduceIte] at accepted
    obtain ⟨taken, ours, accepted⟩ := Library.bind_ok_inv accepted
    cases taken with
    | false => simp at accepted
    | true =>
    obtain ⟨broadcast, sourceBroadcast, accepted⟩ := Library.bind_ok_inv accepted
    cases broadcast with
    | true => simp at accepted
    | false =>
    refine ⟨holds, sourceBroadcast, ?_⟩
    exact IpLayerRoutes.any_ip_ours4_taken mem ours
  · exact .inl holds

end IpLayerDropTo
