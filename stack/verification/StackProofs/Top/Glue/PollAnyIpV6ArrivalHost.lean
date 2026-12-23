import StackProofs.Top.Glue.PollAnyIpV6Arrival
import StackProofs.Top.Glue.PollEntryIpTakenAccept
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Arrive
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv

/-! # The RFC host that accepts an IPv6 packet at the routed stack

`hostTaking6` is the host as it is configured, and beside its own addresses the packet's destination,
when the stack's routes take that in at its clock. The stack's answer for the packet is this host's,
with `any_ip` on or off. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The destination of an IPv6 packet as a number. -/
def packetTo6 (p : Bytes) : U128 := ⟨BitVec.ofNat 128 (v6Dst p)⟩

theorem packetTo6_eq {p : Bytes} {destination : U128} (same : destination.val = v6Dst p) :
    packetTo6 p = destination := by
  apply UScalar.eq_of_val_eq
  show (BitVec.ofNat 128 (v6Dst p)).toNat = _
  rw [BitVec.toNat_ofNat, ← same, Nat.mod_eq_of_lt (u128_lt destination)]

/-- What the stack takes in for the packet `p`. -/
def takenFor6 (host : StackDifftest.StackHost R MB) (p : Bytes) : TakenAddress :=
  (ipAdmissionView host).taken (packetTo6 p)

/-- The configured host, with what the stack takes in for the packet `p` among its own. -/
def hostTaking6 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : StackDifftest.StackHost R MB) (p : Bytes) : HostConfig :=
  hostConfigTaking (hostOf c e4 e6 g4 g6) (takenFor6 host p)

theorem hostTaking6_off {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
    {g6 : List U128} {host : StackDifftest.StackHost R MB} (off : host.config.any_ip = false)
    (p : Bytes) : hostTaking6 c e4 e6 g4 g6 host p = hostOf c e4 e6 g4 g6 := by
  unfold hostTaking6 takenFor6
  rw [IpAdmissionView.taken_off off, hostConfigTaking_none]

section Invariant

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
  {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s : StackDriven.IpState R MB} {q : Whole.State}

/-- The native answer for a packet's destination, at either setting of `any_ip`. -/
theorem for_us6_hostTaking6 (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) {p : Bytes}
    {destination : U128} (same : destination.val = v6Dst p) :
    v6.Host.for_us6 (ipMem R MB) s.host destination =
      ok ((!interfaceLocal6 (natBytes 16 destination.val) ||
          (hostTaking6 c e4 e6 g4 g6 s.host p).loopback) &&
        ((hostTaking6 c e4 e6 g4 g6 s.host p).own6 (natBytes 16 destination.val) ||
          (hostTaking6 c e4 e6 g4 g6 s.host p).groups6 (natBytes 16 destination.val))) := by
  obtain ⟨addrs, readAddrs, fits, taken⟩ := inv.addr6
  have whole : addrs = s.host.v6.to_slice := (Library.ok_inj readAddrs).symm
  subst whole
  have fits6 : s.host.v6_len.val ≤ 4 := by simpa using fits
  obtain ⟨addrs4, readAddrs4, fits4, _⟩ := inv.addr4
  have whole4 : addrs4 = s.host.v4.to_slice := (Library.ok_inj readAddrs4).symm
  subst whole4
  have reads := ipAdmissionView_reads s.host (by simpa using fits4) fits6
  have held : (ipAdmissionView s.host).holds6 destination =
      (hostOf c e4 e6 g4 g6).own6 (natBytes 16 destination.val) := by
    have view : (ipAdmissionView s.host).addresses6 = e6 := by
      simpa [ipAdmissionView] using taken
    unfold IpAdmissionView.holds6
    rw [view]
    show _ = (e6.map fun e => (e.address, e.«prefix»)).any
      fun e => natBytes 16 destination.val == natBytes 16 e.1.val
    rw [List.any_map]
    congr 1
    funext cidr
    show decide (cidr.address = destination) =
      (natBytes 16 destination.val == natBytes 16 cidr.address.val)
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by rw [h], fun h =>
      UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) h.symm)⟩
  obtain ⟨answer, run, value⟩ := ok_of_spec (for_us6_native_addr_groups (c := c) (e4 := e4)
    (g4 := g4) (s := { s with host := anyIpOff s.host }) inv.addr6 rfl
    (by show s.host.config.loopback = c.loopback; rw [inv.cfgEq]) inv.groups6Len inv.groups6Take
    (fun g member => (inv.cfgOk.groups6_ok g member).1) destination)
  subst value
  have answer := for_us6_taking reads held run
  rw [← packetTo6_eq same] at answer ⊢
  exact answer

/-- The wider host accepts the packet exactly if the source may send and the answer for the
destination is yes. -/
theorem addressed6_hostTaking6 (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (p : Bytes) :
    Addressed6 (hostTaking6 c e4 e6 g4 g6 s.host p) p ↔
      (multicast6 (source6 p) = false ∧ loopback6 (source6 p) = false) ∧
      ((!interfaceLocal6 (destination6 p) || (hostTaking6 c e4 e6 g4 g6 s.host p).loopback) &&
        ((hostTaking6 c e4 e6 g4 g6 s.host p).own6 (destination6 p) ||
          (hostTaking6 c e4 e6 g4 g6 s.host p).groups6 (destination6 p))) = true := by
  have apart : (takenFor6 s.host p).names6 (destination6 p) = true →
      interfaceLocal6 (destination6 p) = false := by
    intro named
    cases which : (takenFor6 s.host p).v6 with
    | none => simp [TakenAddress.names6, which] at named
    | some d =>
      have at_ : destination6 p = natBytes 16 d.val := by simpa [TakenAddress.names6, which] using named
      obtain ⟨_, takes, _⟩ := IpAdmissionView.taken_v6 which
      cases group : interfaceLocal6 (destination6 p) with
      | false => rfl
      | true =>
        rw [at_] at group
        obtain ⟨rfl, _, _⟩ := IpAdmissionView.taken_v6 which
        rw [takes6_interface_local group] at takes
        cases takes
  have plain := addressed6_iff { c with mtu := 1280#usize, any_ip := false } e4 e6 g4 g6
    { hop_limit_pos := inv.cfgOk.hop_limit_pos
      reassembly_timeout_pos := inv.cfgOk.reassembly_timeout_pos
      mtu_ge := by show (if e6 = [] then 576 else 1280) ≤ (1280#usize : Usize).val; split <;> decide
      mtu_le := by show (1280#usize : Usize).val ≤ 65535; decide
      addrs4_ok := inv.cfgOk.addrs4_ok
      addrs6_ok := inv.cfgOk.addrs6_ok
      groups4_ok := inv.cfgOk.groups4_ok
      groups6_ok := inv.cfgOk.groups6_1280 } p
  change Addressed6 (hostOf c e4 e6 g4 g6) p ↔ _ at plain
  unfold hostTaking6 at *
  rw [addressed6_taking fun d named => takes6_unicast (by
    obtain ⟨rfl, takes, _⟩ := IpAdmissionView.taken_v6 named; exact takes), plain]
  show _ ∨ _ ↔ _ ∧ ((!interfaceLocal6 (destination6 p) || (hostOf c e4 e6 g4 g6).loopback) &&
    (((hostOf c e4 e6 g4 g6).own6 (destination6 p) || (takenFor6 s.host p).names6 (destination6 p)) ||
      (hostOf c e4 e6 g4 g6).groups6 (destination6 p))) = true
  show (_ ∧ ((!interfaceLocal6 (destination6 p) || (hostOf c e4 e6 g4 g6).loopback) &&
    ((hostOf c e4 e6 g4 g6).own6 (destination6 p) ||
      (hostOf c e4 e6 g4 g6).groups6 (destination6 p))) = true) ∨ _ ↔ _
  revert apart
  cases interfaceLocal6 (destination6 p) <;> cases (hostOf c e4 e6 g4 g6).loopback <;>
    cases (hostOf c e4 e6 g4 g6).own6 (destination6 p) <;>
    cases (takenFor6 s.host p).names6 (destination6 p) <;>
    cases (hostOf c e4 e6 g4 g6).groups6 (destination6 p) <;> simp

/-- The two checks of `v6.arrive` on a packet's ends say whether the wider host accepts it. -/
theorem v6_ends_hostTaking6 (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) {p : Bytes}
    (long : 40 ≤ p.length) {source destination : U128}
    (from_ : source.val = v6Src p) (to_ : destination.val = v6Dst p) :
    ∃ good ours, v6.source_ok source = ok good ∧
      v6.Host.for_us6 (ipMem R MB) s.host destination = ok ours ∧
      (Addressed6 (hostTaking6 c e4 e6 g4 g6 s.host p) p ↔ good = true ∧ ours = true) := by
  obtain ⟨good, run, value⟩ := ok_of_spec (source_ok_spec source)
  refine ⟨good, _, run, for_us6_hostTaking6 inv to_, ?_⟩
  rw [addressed6_hostTaking6 inv, source6_eq p long, destination6_eq p long, ← from_, ← to_, value]

end Invariant

#print axioms for_us6_hostTaking6
#print axioms addressed6_hostTaking6
#print axioms v6_ends_hostTaking6

end StackGlue.Poll
