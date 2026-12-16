import StackProofs.Top.Glue.PollAnyIpTakes
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Effect.Host.Route6For

/-! The source rule of a transport's SEND with `any_ip` on or off: IP makes a header from an
address the host holds and from one it takes in, and from no other. The IPv4 next hop for an
address taken in has its own rule, `takenHop4`: no Redirect, and every network of the host
is connected. For an address the host holds it is that of the owed messages, `hop4`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A destination a send from an address taken in reaches without a router. -/
def connectedAny4 (addresses : List Cidr4) (destination : U32) : Bool :=
  decide (destination = core.num.U32.MAX) || decide (destination = 0#u32) ||
    decide (destination.val / 2 ^ 28 = 14) || decide (destination.val / 2 ^ 16 = 43518) ||
    addresses.any fun cidr => decide
      ((cidr.address.bv &&& maskOf cidr.«prefix».val) = (destination.bv &&& maskOf cidr.«prefix».val))

/-- The next hop at `clock` of a send from an IPv4 address taken in. -/
def IpAdmissionView.takenHop4 (view : IpAdmissionView) (clock : U64) (destination : U32) : Option U32 :=
  if connectedAny4 view.addresses4 destination then some destination
  else match selectRoute4 view.routes4 destination clock with
    | some gateway => gatewayHop4 view.addresses4 gateway
    | none => if view.config.gateway4 = 0#u32 then none else gatewayHop4 view.addresses4 view.config.gateway4

/-- The walk over the host's networks, then its routers. -/
private theorem takenHop4_loop {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (destination : U32) (clock : U64) (addresses : Slice Cidr4)
    (readAddresses : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses)
    (fits : host.v4_len.val ≤ addresses.length) (same : view.addresses4 = addresses.val.take host.v4_len.val) :
    ∀ (n : Nat) (at_ : Usize), host.v4_len.val - at_.val ≤ n →
      Host.next_hop4_v4_at_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.limit host.limit4 host.icmp host.payload_max host.routes4_len
        host.routes6_len host.now host.last4_until host.last6_until host.routes4 host.routes6 host.want_wake
        host.redirect4_src host.redirect4_dst host.redirect4_tos host.redirect4_set host.redirect4_gw
        host.groups4_len host.groups6_len host.groups4 host.groups6 host.pmtu6 host.path_mtu_entries
        host.has_pmtu4 host.has_pmtu6 host.ident4 host.ident4_wake host.link_mtu6 host.six host.acquiring4
        host.pmtu4 host.address_limits host.route_limits destination clock addresses at_ =
      ok (if (view.addresses4.drop at_.val).any fun cidr => decide
          ((cidr.address.bv &&& maskOf cidr.«prefix».val) = (destination.bv &&& maskOf cidr.«prefix».val))
        then some destination
        else match selectRoute4 view.routes4 destination clock with
          | some gateway => gatewayHop4 view.addresses4 gateway
          | none => if view.config.gateway4 = 0#u32 then none
            else gatewayHop4 view.addresses4 view.config.gateway4) := by
  obtain ⟨table, readTable, sameTable⟩ := reads.routes4
  have router (gateway : U32) : Host.gateway4_hop mem host gateway = ok (gatewayHop4 view.addresses4 gateway) := by
    obtain ⟨_, run, value⟩ := ok_of_spec (gateway4_hop_spec mem host addresses readAddresses fits gateway)
    rw [run, value, same]
  have last (at_ : Usize) (done : ¬ at_ < host.v4_len) :
      Host.next_hop4_v4_at_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.limit host.limit4 host.icmp host.payload_max host.routes4_len
        host.routes6_len host.now host.last4_until host.last6_until host.routes4 host.routes6 host.want_wake
        host.redirect4_src host.redirect4_dst host.redirect4_tos host.redirect4_set host.redirect4_gw
        host.groups4_len host.groups6_len host.groups4 host.groups6 host.pmtu6 host.path_mtu_entries
        host.has_pmtu4 host.has_pmtu6 host.ident4 host.ident4_wake host.link_mtu6 host.six host.acquiring4
        host.pmtu4 host.address_limits host.route_limits destination clock addresses at_ =
      ok (match selectRoute4 view.routes4 destination clock with
          | some gateway => gatewayHop4 view.addresses4 gateway
          | none => if view.config.gateway4 = 0#u32 then none
            else gatewayHop4 view.addresses4 view.config.gateway4) := by
    rw [Host.next_hop4_v4_at_loop.eq_def]
    simp only [done, ↓reduceIte, host_of_fields, router, readTable, bind_ok, lookup4_eq_selectRoute4, ← sameTable,
      reads.config]
    by_cases some_ : host.routes4_len > 0#usize
    · simp only [some_, ↓reduceIte]
      cases selectRoute4 view.routes4 destination clock with
      | some gateway => rfl
      | none => dsimp only; split <;> rfl
    · have none_ : view.routes4 = [] := by
        rw [sameTable, show host.routes4_len.val = 0 by scalar_tac, List.take_zero]
      simp only [some_, ↓reduceIte, none_, selectRoute4_nil]
      split <;> rfl
  have empty (at_ : Usize) (done : ¬ at_ < host.v4_len) : view.addresses4.drop at_.val = [] := by
    rw [same]; apply List.drop_eq_nil_of_le; rw [List.length_take]; scalar_tac
  intro n
  induction n with
  | zero =>
    intro at_ bound
    have done : ¬ at_ < host.v4_len := by scalar_tac
    rw [last at_ done, empty at_ done]; rfl
  | succ n ih =>
    intro at_ bound
    by_cases more : at_ < host.v4_len
    · have inside : at_.val < addresses.val.length := by
        have := fits; simp only [Slice.length] at this; scalar_tac
      obtain ⟨cidr, read, value⟩ := ok_of_spec (Slice.index_usize_spec addresses at_ inside)
      obtain ⟨mask, masked, mask_⟩ := ok_of_spec (mask4_spec cidr.«prefix»)
      obtain ⟨at1, step, at1_⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have rest : view.addresses4.drop at_.val = cidr :: view.addresses4.drop (at_.val + 1) := by
        rw [same, List.drop_eq_getElem_cons (by rw [List.length_take]; scalar_tac), List.getElem_take]
        congr 1; simpa using value.symm
      rw [Host.next_hop4_v4_at_loop.eq_def]
      simp only [more, ↓reduceIte, read, bind_ok, masked, lift, rest, List.any_cons]
      have meet : (cidr.address &&& mask = destination &&& mask) ↔
          (cidr.address.bv &&& maskOf cidr.«prefix».val) = (destination.bv &&& maskOf cidr.«prefix».val) := by
        rw [← mask_]
        exact ⟨fun h => congrArg UScalar.bv h, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
      by_cases hit : cidr.address &&& mask = destination &&& mask
      · simp [hit, meet.mp hit]
      · rw [ite_eq_right hit, step, bind_ok, ih at1 (by scalar_tac),
          show at1.val = at_.val + 1 by simpa using at1_, decide_eq_false (mt meet.mpr hit), Bool.false_or]
    · rw [last at_ more, empty at_ more]; rfl

/-- `Host::next_hop4_v4_at` is the function of the reading. -/
theorem IpAdmissionReads.takenHop4_run {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (destination : U32) (clock : U64) :
    Host.next_hop4_v4_at mem host destination clock = ok (view.takenHop4 clock destination) := by
  obtain ⟨addresses, readAddresses, fits, same⟩ := reads.addresses4
  obtain ⟨a, shiftA, a_, _⟩ := ok_of_spec (U32.ShiftRight_IScalar_spec destination 28#i32 (by decide) (by decide))
  obtain ⟨b, shiftB, b_, _⟩ := ok_of_spec (U32.ShiftRight_IScalar_spec destination 16#i32 (by decide) (by decide))
  have a28 : a = 14#u32 ↔ destination.val / 2 ^ 28 = 14 := by
    have v : a.val = destination.val / 2 ^ 28 := by simpa [Nat.shiftRight_eq_div_pow] using a_
    rw [← v]; exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
  have b16 : b = 43518#u32 ↔ destination.val / 2 ^ 16 = 43518 := by
    have v : b.val = destination.val / 2 ^ 16 := by simpa [Nat.shiftRight_eq_div_pow] using b_
    rw [← v]; exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
  unfold Host.next_hop4_v4_at IpAdmissionView.takenHop4 connectedAny4
  rw [shiftA, bind_ok, shiftB, bind_ok]
  simp only [a28, b16]
  split
  · rename_i fixed
    simp only [fixed, Bool.true_or, ↓reduceIte]
  · rename_i open_
    rw [readAddresses, bind_ok,
      takenHop4_loop reads destination clock addresses readAddresses fits same host.v4_len.val 0#usize (by simp)]
    simp only [open_, Bool.false_or, show (0#usize : Usize).val = 0 from rfl, List.drop_zero]

/-- The IPv4 header of a SEND from an assigned source (its first octet is not 0), with a
TTL that is not 0: from an address the host holds, by the ordinary rule; from one it takes
in, by the rule of `header_any_ip4`; from any other, refused. -/
theorem IpAdmissionReads.header4_source {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) {send : fictionet_interface_datagrams.IpSend U32 Unit}
    {s d : Std.Array U8 4#usize} {answer : _}
    (destination : send.destination = .V4 d) (source : send.source = .V4 s)
    (ttl : IpEffect.ttl4 host send ≠ 0#u8) (assigned : (core.num.U32.from_be_bytes s).val / 2 ^ 24 ≠ 0)
    (run : Host.header_for mem host send = ok answer) :
    (view.holds4 (core.num.U32.from_be_bytes s) = true ∧ ∃ top,
        IpEffect.Route4 mem host send top (core.num.U32.from_be_bytes s) (core.num.U32.from_be_bytes d) answer) ∨
    (view.holds4 (core.num.U32.from_be_bytes s) = false ∧ view.takes4 (core.num.U32.from_be_bytes s) = true ∧
        IpEffect.HeaderAnyIp4Run mem host send (core.num.U32.from_be_bytes s) (core.num.U32.from_be_bytes d) answer) ∨
    (view.sends4 (core.num.U32.from_be_bytes s) = false ∧ answer = .Never .Arguments) := by
  have sourceTop {top : U32} (shift : core.num.U32.from_be_bytes s >>> 24#i32 = ok top) : top ≠ 0#u32 := by
    rintro rfl
    obtain ⟨_, run', value, _⟩ := ok_of_spec
      (U32.ShiftRight_IScalar_spec (core.num.U32.from_be_bytes s) 24#i32 (by decide) (by decide))
    obtain rfl := Library.ok_inj (shift.symm.trans run')
    exact assigned (by simpa [Nat.shiftRight_eq_div_pow] using value.symm)
  have same {a b : Std.Array U8 4#usize}
      (h : fictionet_core.addresses.Address.V4 a = .V4 b) : a = b := by cases h; rfl
  cases IpEffect.header_for_to_run mem run with
  | mixed _ other => rw [source] at other; cases other
  | zeroTtl _ _ zero => exact absurd zero ttl
  | unspecifiedRefused _ source' _ shift zero _ | unspecified _ source' _ shift zero _ _ =>
    obtain rfl := same (source.symm.trans source')
    exact absurd zero (sourceTop shift)
  | held destination' source' _ _ _ holds route =>
    obtain rfl := same (source.symm.trans source')
    obtain rfl := same (destination.symm.trans destination')
    exact .inl ⟨Library.ok_inj ((reads.holds4_run _).symm.trans holds), _, route⟩
  | anyIp destination' source' _ _ _ holds ours header =>
    obtain rfl := same (source.symm.trans source')
    obtain rfl := same (destination.symm.trans destination')
    exact .inr (.inl ⟨Library.ok_inj ((reads.holds4_run _).symm.trans holds),
      Library.ok_inj ((reads.takes4_run _).symm.trans ours), IpEffect.header_any_ip4_to_run mem header⟩)
  | unowned _ source' _ _ _ holds ours =>
    obtain rfl := same (source.symm.trans source')
    refine .inr (.inr ⟨?_, rfl⟩)
    rw [IpAdmissionView.sends4_eq, Library.ok_inj ((reads.holds4_run _).symm.trans holds),
      Library.ok_inj ((reads.takes4_run _).symm.trans ours)]
    rfl
  | v6 other => rw [destination] at other; cases other
  | v6Refused other => rw [destination] at other; cases other

/-- The IPv6 route of a SEND from a source that is not `::`: the host's next hop from an
address it holds or takes in, and not yet from any other. -/
theorem IpAdmissionReads.lookup6_source {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) {source destination : U128}
    {answer : core.result.Result (Option fictionet_core.addresses.Address)
      (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal)}
    (found : IpEffect.Lookup6 mem host source destination answer) :
    (view.sends6 source = true ∧ ∃ hop, Host.next_hop6 mem host destination = ok hop ∧ answer = .Ok hop) ∨
    (view.sends6 source = false ∧ answer = .Err .Later) := by
  cases found with
  | held holds route =>
    have held := Library.ok_inj ((reads.holds6_run source).symm.trans holds)
    exact .inl ⟨by rw [IpAdmissionView.sends6_eq, held, Bool.true_or], _, route, rfl⟩
  | anyIp holds ours route =>
    have taken := Library.ok_inj ((reads.takes6_run source).symm.trans ours)
    exact .inl ⟨by rw [IpAdmissionView.sends6_eq, taken, Bool.or_true], _, route, rfl⟩
  | later holds ours =>
    have held := Library.ok_inj ((reads.holds6_run source).symm.trans holds)
    have taken := Library.ok_inj ((reads.takes6_run source).symm.trans ours)
    exact .inr ⟨by rw [IpAdmissionView.sends6_eq, held, taken]; rfl, rfl⟩

#print axioms IpAdmissionReads.takenHop4_run
#print axioms IpAdmissionReads.header4_source
#print axioms IpAdmissionReads.lookup6_source

end StackGlue.Poll
