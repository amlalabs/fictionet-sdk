import IpLayer.Lemmas.V4.Base.Taken
import IpLayer.Top.Routes.Lookup4Loop

/-! `Host::sends_from4`: a host sends from an IPv4 address it holds, and the
question always has an answer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4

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

/-- The question has an answer for every address. -/
theorem sends_from4_total (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {s4 : Slice Cidr4} {table : Slice routes.Route4}
    (readAddresses : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (fits : host.v4_len.val ≤ s4.length)
    (readTable : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref host.routes4 = ok table)
    (address : U32) : ∃ answer, Host.sends_from4 mem host address = ok answer := by
  have holds (a : U32) : ∃ b, Host.holds4 mem host a = ok b :=
    (ok_of_spec (holds4_spec mem host s4 readAddresses fits a)).imp fun _ h => h.1
  obtain ⟨held, run⟩ := holds address
  unfold Host.sends_from4
  rw [run, bind_ok]
  cases held with
  | true => exact ⟨true, rfl⟩
  | false =>
    obtain ⟨unicast, unicastRun, _⟩ := ok_of_spec (IpLayerRoutes.is_unicast4_spec address)
    obtain ⟨found, lookup, _⟩ := IpLayerRoutes.lookup4_rfc table host.routes4_len address host.now
    unfold v4.Host.any_ip_ours4
    simp only [Bool.false_eq_true, ↓reduceIte, unicastRun, bind_ok, readTable, lookup]
    cases host.config.any_ip <;> cases unicast <;> cases found <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, exists_eq', holds]

end IpLayerSendsFrom
