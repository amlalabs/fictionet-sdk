import IpLayer.Lemmas.V4.Base.Taken
import IpLayer.Top.Form.AdmissionView
import IpLayer.Top.Form.SelectedRoute6
import IpLayer.Top.Routes.Lookup4Loop
import IpLayer.Top.Routes.Select4

/-! The native recheck of owed messages is the check of the host's own reading,
in both families and with `any_ip` on or off. -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses (Address)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- `view` is what the host `host` has in memory `mem`. -/
structure IpAdmissionReads (mem : Mem) (host : HostState) (view : IpAdmissionView) : Prop where
  config : view.config = host.config
  stored : view.stored = host.now
  redirect4 : view.redirect4 = redirOf host
  router4 : view.router4 = host.redirect4_router
  addresses4 : ∃ slice, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok slice ∧
    host.v4_len.val ≤ slice.length ∧ view.addresses4 = slice.val.take host.v4_len.val
  addresses6 : ∃ slice, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok slice ∧
    host.v6_len.val ≤ slice.length ∧
    view.addresses6 = ⟨slice.val.take host.v6_len.val, configuredCidrs host.six, duplicateCidrs host.six⟩
  routes4 : ∃ slice, mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref host.routes4 = ok slice ∧
    view.tried4 = triedOrder (·.prefix_len) host.default4.val (slice.val.take host.routes4_len.val)
  routes6 : ∃ slice, mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok slice ∧
    view.tried6 = triedOrder (·.prefix_len) host.default6.val (slice.val.take host.routes6_len.val)

/-- The part of the reading an IPv6 check uses. -/
structure IpAdmissionReads6 (mem : Mem) (host : HostState) (view : IpAdmissionView) : Prop where
  config : view.config = host.config
  stored : view.stored = host.now
  addresses6 : ∃ slice, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok slice ∧
    host.v6_len.val ≤ slice.length ∧
    view.addresses6 = ⟨slice.val.take host.v6_len.val, configuredCidrs host.six, duplicateCidrs host.six⟩
  routes6 : ∃ slice, mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok slice ∧
    view.tried6 = triedOrder (·.prefix_len) host.default6.val (slice.val.take host.routes6_len.val)

theorem IpAdmissionReads.six {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) : IpAdmissionReads6 mem host view :=
  ⟨reads.config, reads.stored, reads.addresses6, reads.routes6⟩

/-- A change of the ring alone leaves the reading as it was. -/
theorem IpAdmissionReads.ring {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    IpAdmissionReads mem { host with icmp := ring } view :=
  { reads with redirect4 := reads.redirect4, router4 := reads.router4 }

theorem unicastSource4_iff (address : U32) :
    unicastSource4 address = true ↔ validUnicast4 address.bv := by
  have value : address.bv.toNat = address.val := rfl
  simp [unicastSource4, validUnicast4, value, and_assoc, IpEffect.link_local_broadcast_bv]

theorem unicastSource6_iff (address : U128) :
    unicastSource6 address = true ↔ validUnicast6 address.bv := by
  have value : address.bv.toNat = address.val := rfl
  have zero : address.bv = 0#128 ↔ address.val = 0 :=
    ⟨fun h => by rw [← value, h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [value, h]; rfl)⟩
  have one : address.bv = 1#128 ↔ address.val = 1 :=
    ⟨fun h => by rw [← value, h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [value, h]; rfl)⟩
  simp [unicastSource6, validUnicast6, value, zero, one, and_assoc]

private theorem is_unicast6_run (address : U128) :
    routes.is_unicast6 address = ok (unicastSource6 address) := by
  obtain ⟨answer, run, meaning⟩ := ok_of_spec (show routes.is_unicast6 address ⦃ b =>
      b = true ↔ unicastSource6 address = true ⦄ by
    unfold routes.is_unicast6 unicastSource6
    step as ⟨i, hi, _⟩
    have h1 : i.val = address.val / 2 ^ 120 := by rw [hi, Nat.shiftRight_eq_div_pow]
    simp only [Bool.and_eq_true, bne_iff_ne, ← h1]
    refine and_congr (and_congr (not_congr ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩)
      (not_congr ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩))
      (not_congr ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩))
  rw [run, Bool.eq_iff_iff.mpr meaning]

private theorem is_unicast4_run (address : U32) :
    routes.is_unicast4 address = ok (unicastSource4 address) := by
  obtain ⟨answer, run, meaning⟩ := ok_of_spec (IpLayerRoutes.is_unicast4_spec address)
  rw [run, Bool.eq_iff_iff.mpr (meaning.trans (unicastSource4_iff address).symm)]

/-- `Host::holds4` answers what the reading says. -/
theorem IpAdmissionReads.holds4_run {mem : Mem}
    {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (address : U32) :
    Host.holds4 mem host address = ok (view.holds4 address) := by
  obtain ⟨addresses, readAddresses, fits, sameAddresses⟩ := reads.addresses4
  obtain ⟨answer, run, meaning⟩ :=
    ok_of_spec (holds4_spec mem host addresses readAddresses fits address)
  rw [run, meaning, IpAdmissionView.holds4, sameAddresses]

/-- `v4::Host::any_ip_ours4` answers what the reading says, at either setting. -/
theorem IpAdmissionReads.takes4_run {mem : Mem}
    {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (address : U32) :
    v4.Host.any_ip_ours4 mem host address = ok (view.takes4 address) := by
  obtain ⟨table, readTable, sameTable⟩ := reads.routes4
  unfold v4.Host.any_ip_ours4 v4.Host.any_ip_ours4_at IpAdmissionView.takes4
  rw [← reads.config]
  cases view.config.any_ip with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and, is_unicast4_run, bind_ok]
    cases unicastSource4 address with
    | false => simp
    | true =>
      simp only [↓reduceIte, readTable, bind_ok, lookup4_eq_selectRoute4, ← sameTable, ← reads.stored]
      cases selectRoute4 view.tried4 address view.stored with
      | none => rfl
      | some gateway => simp [reads.holds4_run]

/-- `v4::broadcast4` answers whether the address is a broadcast address of the reading. -/
theorem IpAdmissionReads.broadcast4_run {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (address : U32) :
    v4.broadcast4 mem host address = ok (bcast4 view.addresses4 address) := by
  obtain ⟨addresses, readAddresses, fits, sameAddresses⟩ := reads.addresses4
  obtain ⟨_, run, meaning⟩ := ok_of_spec (broadcast4_spec mem host addresses readAddresses fits address)
  rw [run, meaning, sameAddresses]

/-- `Host::sends_from4` answers what the reading says. -/
theorem IpAdmissionReads.sends4_run {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (source : U32) :
    Host.sends_from4 mem host source = ok (view.sends4 source) := by
  unfold Host.sends_from4 IpAdmissionView.sends4
  simp only [reads.holds4_run, reads.takes4_run, reads.broadcast4_run, bind_ok]
  cases view.holds4 source <;> cases view.takes4 source <;> simp

/-- `Host::holds6` answers what the reading says. -/
theorem IpAdmissionReads6.holds6_run {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads6 mem host view) (address : U128) :
    Host.holds6 mem host address = ok (view.holds6 address) := by
  obtain ⟨addresses, readAddresses, fits, sameAddresses⟩ := reads.addresses6
  obtain ⟨answer, run, meaning⟩ := ok_of_spec (holds6_spec mem host addresses readAddresses fits address)
  rw [run, meaning, IpAdmissionView.holds6, sameAddresses]

/-- `Host::sends_from6` answers what the reading says. -/
theorem IpAdmissionReads6.sends6_run {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads6 mem host view) (source : U128) :
    Host.sends_from6 mem host source = ok (view.sends6 source) := by
  obtain ⟨addresses, readAddresses, fits, sameAddresses⟩ := reads.addresses6
  obtain ⟨table, readTable, sameTable⟩ := reads.routes6
  have owns (address : U128) : v6.Host.own6 mem host address = ok (view.holds6 address) := by
    obtain ⟨answer, run, meaning⟩ :=
      ok_of_spec (own6_spec mem host addresses readAddresses fits address)
    rw [run, meaning, IpAdmissionView.holds6, sameAddresses]
  unfold Host.sends_from6
  rw [reads.holds6_run, bind_ok]
  cases held : view.holds6 source with
  | true => simp [IpAdmissionView.sends6, held]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, IpAdmissionView.sends6, held, Bool.false_or]
    unfold v6.Host.any_ip_ours6 v6.Host.any_ip_ours6_at
    rw [← reads.config, IpEffect.is_duplicate_effect]
    cases view.config.any_ip with
    | false => simp
    | true =>
      simp only [↓reduceIte, Bool.true_and, is_unicast6_run, bind_ok]
      cases unicastSource6 source with
      | false => simp
      | true =>
        have dupEq : isDuplicate host.six source =
            (view.addresses6.duplicates.any fun d => decide (d = source)) := by
          rw [sameAddresses]; rfl
        simp only [↓reduceIte, dupEq]
        cases view.addresses6.duplicates.any fun d => decide (d = source) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
            readTable, bind_ok, lookup6_eq_selectRoute6, ← sameTable, ← reads.stored]
          cases selectRoute6 view.tried6 source view.stored with
          | none => rfl
          | some gateway => simp [owns]

theorem IpAdmissionReads.sends6_run {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (source : U128) :
    Host.sends_from6 mem host source = ok (view.sends6 source) := reads.six.sends6_run source

/-- `Host::route4_at` is the router that the routes of the reading give. -/
theorem IpAdmissionReads.route4_run {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (destination : U32) (clock : U64) :
    Host.route4_at mem host destination clock =
      ok (staticOrDefault4 view.config view.addresses4 (selectRoute4 view.tried4 destination clock)) := by
  obtain ⟨_, readAddresses, fits, sameAddresses⟩ := reads.addresses4
  obtain ⟨table, readTable, sameTable⟩ := reads.routes4
  obtain ⟨selected, lookup, _, route⟩ := route4_at_static mem host readAddresses fits readTable destination clock
  rw [route, sameAddresses, sameTable, reads.config,
    Result.ok_injective (lookup.symm.trans (lookup4_eq_selectRoute4 table _ _ destination clock))]

/-- `Host::is_direct4` answers whether the path is on the link of the reading. -/
theorem IpAdmissionReads.direct4_run {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (source destination : U32) :
    Host.is_direct4 mem host source destination =
      ok (view.takes4 source && takenDirect4 view.addresses4 source destination ||
        direct4 (hostOf view.config view.addresses4 ⟨[], [], []⟩ [] []) (natBytes 4 source.val)
          (natBytes 4 destination.val)) := by
  obtain ⟨_, readAddresses, fits, sameAddresses⟩ := reads.addresses4
  obtain ⟨_, run, meaning⟩ := ok_of_spec (is_direct4_taken_spec mem host ⟨[], [], []⟩ [] [] _ readAddresses fits
    source destination (reads.takes4_run source))
  rw [run, meaning, Bool.or_comm, sameAddresses, reads.config]

/-- `Host::is_direct4_at` reads the routes at `clock`, and so answers what the reading says with its clock there. -/
theorem IpAdmissionReads.direct4_at_run {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (source destination : U32) (clock : U64) :
    let at_ := { view with stored := clock }
    Host.is_direct4_at mem host source destination clock =
      ok (at_.takes4 source && takenDirect4 at_.addresses4 source destination ||
        direct4 (hostOf at_.config at_.addresses4 ⟨[], [], []⟩ [] []) (natBytes 4 source.val) (natBytes 4 destination.val)) := by
  intro at_
  have there : IpAdmissionReads mem { host with now := clock } at_ := { reads with stored := rfl }
  exact there.direct4_run source destination

/-- From an address the host holds, or to one off its networks, the next hop has no special case. -/
theorem IpAdmissionView.nextHop4_far {view : IpAdmissionView} {source destination : U32} {tos : U8} {clock : U64}
    (far : (view.takes4 source && takenDirect4 view.addresses4 source destination) = false) :
    view.nextHop4 clock source destination tos =
      hop4Routed view.config view.addresses4 view.router4 view.redirect4 (selectRoute4 view.tried4 destination clock)
        source destination tos := by
  simp only [IpAdmissionView.nextHop4, far, Bool.false_eq_true, ↓reduceIte, hop4Routed]

/-- Off the link, with no Redirect, the next hop is the router that the routes give. -/
theorem IpAdmissionView.nextHop4_remote {view : IpAdmissionView} {source destination : U32} {tos : U8} {clock : U64}
    (none_ : view.redirect4 = none)
    (far : (view.takes4 source && takenDirect4 view.addresses4 source destination) = false)
    (remote : direct4 (hostOf view.config view.addresses4 ⟨[], [], []⟩ [] []) (natBytes 4 source.val)
      (natBytes 4 destination.val) = false) :
    view.nextHop4 clock source destination tos =
      staticOrDefault4 view.config view.addresses4 (selectRoute4 view.tried4 destination clock) := by
  rw [IpAdmissionView.nextHop4_far far, none_, hop4Routed_routes remote fun _ held => (by cases held)]

/-- `Host::next_hop4_for_at` is the function of the reading. -/
theorem IpAdmissionReads.next_hop4_run {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (source destination : U32) (tos : U8) (clock : U64) :
    Host.next_hop4_for_at mem host source destination tos clock =
      ok (view.nextHop4 clock source destination tos) := by
  obtain ⟨addresses, readAddresses, fits, sameAddresses⟩ := reads.addresses4
  obtain ⟨table, readTable, sameTable⟩ := reads.routes4
  obtain ⟨selected, lookup, _, spec⟩ := next_hop4_for_at_static_taken_spec mem host addresses table
    readAddresses fits readTable source destination tos clock (reads.takes4_run source)
  obtain ⟨answer, run, meaning⟩ := ok_of_spec spec
  have chosen : selected = selectRoute4 view.tried4 destination clock := by
    rw [sameTable]
    exact Result.ok_injective (lookup.symm.trans (lookup4_eq_selectRoute4 table _ _ destination clock))
  rw [run, meaning, chosen, IpAdmissionView.nextHop4, sameAddresses, reads.config, reads.redirect4, reads.router4]
  rfl

/-- `Host::next_hop6_at` is the function of the reading. -/
theorem IpAdmissionReads6.next_hop6_run {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads6 mem host view) (destination : U128) (clock : U64) :
    Host.next_hop6_at mem host destination clock =
      ok ((view.nextHop6 clock destination).map fun hop => .V6 (core.num.U128.to_be_bytes hop)) := by
  obtain ⟨addresses, readAddresses, fits, sameAddresses⟩ := reads.addresses6
  obtain ⟨table, readTable, sameTable⟩ := reads.routes6
  rw [next_hop6_at_static_exact mem host addresses table readAddresses fits readTable, IpAdmissionView.nextHop6,
    sameAddresses, sameTable, reads.config]

end IpLayerTop
