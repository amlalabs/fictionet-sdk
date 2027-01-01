import IpLayer.Lemmas.Host.NoRoutes
import Library

/-! `Host::sends_from6` (`crates/layers/ip/src/lib.rs`): the host may send from an address it holds, or
one `any_ip` takes for it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost

set_option autoImplicit false

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem sends_from6_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b) (x : U128) :
    Host.sends_from6 mem a x = Host.sends_from6 mem b x := by
  unfold Host.sends_from6
  simp only [holds6_reads mem same, any_ip_ours6_reads mem same]

/-- Without static routes the host sends from the addresses it holds and no other. -/
theorem sends_from6_noRoutes {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (empty : host.routes6_len = 0#usize) {source : U128}
    {held : Bool} (run : Host.holds6 mem host source = ok held) : Host.sends_from6 mem host source = ok held := by
  unfold Host.sends_from6
  rw [run, IpLayerNoRoutes.any_ip_ours6_noRoutes laws empty]
  cases held <;> simp

end IpLayerHost

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- `Host::sends_from6` answers. -/
theorem sends_from6_answers (mem : Mem) (host : HostState)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressFits : host.v6_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table)
    (source : U128) : ∃ answer, Host.sends_from6 mem host source = ok answer := by
  unfold Host.sends_from6
  obtain ⟨held, run, _⟩ := ok_of_spec (holds6_spec mem host addresses addressRead addressFits source)
  obtain ⟨taken, accepts, _⟩ :=
    IpLayerRoutes.any_ip_ours6_rfc mem host addresses table addressRead tableRead addressFits source
  rw [run, bind_ok]
  cases held
  · exact ⟨taken, accepts⟩
  · exact ⟨true, rfl⟩

/-- The IPv6 any-IP gateway must be a native owned IPv6 address. -/
theorem native_sends_from6_source (mem : Mem) {host : HostState} {source : U128}
    (admitted : Host.sends_from6 mem host source = ok true) :
    Host.holds6 mem host source = ok true ∨
      (Host.holds6 mem host source = ok false ∧ host.config.any_ip = true ∧
        routes.is_unicast6 source = ok true ∧
        IpLayerHost.isDuplicate host.six source = false ∧
        ∃ table gateway,
          mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table ∧
          routes.lookup6 table host.routes6_len host.default6 source host.now = ok (some gateway) ∧
          v6.Host.own6 mem host gateway = ok true) := by
  unfold Host.sends_from6 at admitted
  obtain ⟨held, holds, accepted⟩ := Library.bind_ok_inv admitted
  cases held
  · right
    refine ⟨holds, ?_⟩
    change v6.Host.any_ip_ours6 mem host source = ok true at accepted
    exact IpLayerRoutes.any_ip_ours6_taken mem accepted
  · exact .inl holds

end IpLayerDropTo
