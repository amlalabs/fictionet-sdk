import AddressOctets
import IpLayer.Top.Form.MarkedAddresses
import StackProofs.Acceptance.Sent
import StackProofs.Top.Control.AnyStart

/-! # A datagram kept for no reason

A host at 10.0.0.1/24, with no route, router or Redirect, has a datagram for 10.0.0.9 first in a socket's queue. The program named
0.0.0.0 as its source, so the host chooses one, and 10.0.0.9 is the first hop from it.

* `kept_refuted`: the host does not wait for the link address of 10.0.0.9, and may ask for it now. No clause lets it keep the
  datagram, whatever other hop it waits for.
* `waits_for_hop`: it does wait for that. Then it has the reason `NothingLeft.datagrams` asks for.
* `asks_none_refuted`: a stack that asks for no neighbour keeps no datagram, from a source taken by `any_ip` either.

All are said of the records alone: no theorem carries them to a whole run of the stack. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

/-- What IP's record says: 10.0.0.1/24, no route, no router, no Redirect. -/
structure OneAddress (st : IpEvolvedState) : Prop where
  addrs : st.addrs4 = [⟨0x0A000001#u32, 24#u8⟩]
  routes : st.routes4 = []
  router : st.q.gateway4 = none
  redirects : st.q.paths.routes = []

def ten1 : addresses.Address := .V4 (Array.make 4#usize [10#u8, 0#u8, 0#u8, 1#u8])
def ten9 : addresses.Address := .V4 (Array.make 4#usize [10#u8, 0#u8, 0#u8, 9#u8])

/-- The datagram `d` leaves its source to the host and goes to 10.0.0.9. -/
structure LeftToHost (d : Datagram) : Prop where
  source : d.source = .V4 (Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8])
  permitted : d.permitted = false
  remote : d.to_.remote.address = ten9

variable {o : Offsets} {s : Settings} {r : Records} {g : Program} {addressing : iface.Addressing} {clock : Int} {d : Datagram}

/-- 10.0.0.9 is on the network of 10.0.0.1. -/
theorem straight {c : fictionet_layer_ip.Config} {st : IpEvolvedState} (one : OneAddress st) :
    direct (st.hostConfig c) false [10, 0, 0, 1] [10, 0, 0, 9] = true := by
  simp only [direct, direct4, connected4, sameNet4, broadcastTo4, IpEvolvedState.hostConfig, IpEvolvedState.hosts,
    hostsOfConfig, Whole.Hosts.now, RfcFormIpReading.ipHostAt, one.addrs, List.map, List.any]
  rfl

/-- With no route the host takes in no address that it does not hold. -/
theorem OneAddress.takes_none {st : IpEvolvedState} (one : OneAddress st) (at_ : U64) (address : U32) : st.takes4 at_ address =
    false := by
  rw [IpEvolvedState.takes4, IpEvolvedState.tried4, one.routes, triedOrder_nil, selectRoute4_nil, Option.any_none, Bool.and_false]

/-- So 10.0.0.1 is the host's only IPv4 address, and a packet to any other leaves the host. -/
theorem OneAddress.away {st : IpEvolvedState} (one : OneAddress st) (run : ControlRun s.ip (ipStart s) r.ipLog st) {bareIp : Prop}
    {now : Nat} {to_ : List UInt8} (four : to_.length = 4) (other : to_ ≠ natBytes 4 (0x0A000001#u32).val) :
    ¬ st.Keeps s.ip bareIp now to_ := by
  rintro ⟨-, own | own | ⟨_, -, ⟨_, -, takes, -⟩ | ⟨_, is, -⟩⟩⟩
  · obtain ⟨_, inside, is⟩ := List.any_eq_true.mp own
    obtain ⟨_, there, rfl⟩ := List.mem_map.mp inside
    rw [one.addrs] at there
    obtain rfl := List.mem_singleton.mp there
    exact other (beq_iff_eq.mp is)
  · obtain ⟨_, inside, is⟩ := List.any_eq_true.mp own
    have long := held_sixteen (runs_any_start run.runs) ⟨rfl, rfl⟩ _ inside
    rw [← beq_iff_eq.mp is, four] at long
    cases long
  · cases (one.takes_none _ _).symm.trans takes
  · exact absurd (four.symm.trans ((congrArg List.length is).trans (IpLayerWire.length_natBytes 16 _))) (by decide)

/-- 10.0.0.1 is the one source the host may choose. -/
theorem goes_from_ten1 (left : LeftToHost d) (held : heldBy addressing false = [(0x0A000001, 24)]) (from_ : addresses.Address) :
    GoesFrom s r addressing d from_ ↔ from_ = ten1 := by
  have zero : Unspecified d.source ∧ d.permitted = false := ⟨by rw [left.source]; unfold Unspecified; decide, left.permitted⟩
  rw [GoesFrom, ite_eq_left zero, left.remote]
  constructor
  · rintro ⟨four, ⟨c, there, value⟩, -⟩
    cases from_ with
    | V6 => cases four
    | V4 octets =>
      obtain rfl := List.mem_singleton.mp (held ▸ there)
      exact congrArg _ (AddressOctets.u32_from_be_bytes_inj _ _ (UScalar.eq_of_val_eq (value.symm.trans (by decide))))
  · rintro rfl
    have there : (0x0A000001, 24) ∈ heldBy addressing false := held ▸ List.mem_singleton_self _
    exact ⟨rfl, ⟨_, there, by decide⟩, fun tentative => absurd tentative.1 (by decide),
      fun _ _ => ⟨_, there, by decide, by unfold Shares; decide⟩⟩

theorem kept_refuted {slot : Usize} {n : Nat} {rest : List (Nat × Datagram)}
    (host : ∀ st, ControlRun s.ip (ipStart s) r.ipLog st → OneAddress st) (held : heldBy addressing false = [(0x0A000001, 24)])
    (waits : waiting r slot = (n, d) :: rest) (left : LeftToHost d)
    (idle : ¬ (LinkWaits s r [10, 0, 0, 9] ∨ NoRequestYet s r (msOf clock) [10, 0, 0, 9])) :
    ¬ NothingLeft o s r g False False addressing clock := by
  intro nothing
  rcases nothing.datagrams slot _ rest waits with ⟨from_, goes, hop, ⟨st, run, -, first⟩, asks⟩ | no | ⟨six, -⟩ | ⟨six, -⟩ |
    ⟨-, -, _, ⟨st, run, -, _, _, _, -, -, -, took, -⟩, -⟩
  · obtain rfl := (goes_from_ten1 left held from_).mp goes
    rw [left.remote] at first
    have near := straight (c := s.ip) (host st run)
    cases first with
    | onLink => exact idle asks
    | cached _ far => exact absurd (near.symm.trans far) nofun
    | static4 _ _ far => exact absurd (near.symm.trans far) nofun
    | static6 _ six => cases six
    | byDefault _ far => exact absurd (near.symm.trans far) nofun
  · exact no.elim id id
  · rw [left.source] at six; cases six
  · rw [left.source] at six; cases six
  · cases ((host st run).takes_none _ _).symm.trans took

/-- From any IPv4 source, one taken by `any_ip` too, no datagram is kept by a stack that asks for no neighbour. -/
theorem asks_none_refuted {slot : Usize} {n : Nat} {rest : List (Nat × Datagram)} (waits : waiting r slot = (n, d) :: rest)
    (four : isV6 d.source = false) (idle : ∀ hop, ¬ (LinkWaits s r hop ∨ NoRequestYet s r (msOf clock) hop)) :
    ¬ NothingLeft o s r g False False addressing clock := by
  intro nothing
  rcases nothing.datagrams slot _ rest waits with ⟨_, -, hop, -, asks⟩ | no | ⟨six, -⟩ | ⟨six, -⟩ | ⟨-, -, hop, -, asks⟩
  · exact idle hop asks
  · exact no.elim id id
  · cases four.symm.trans six
  · cases four.symm.trans six
  · exact idle hop asks

theorem waits_for_hop {st : IpEvolvedState} (run : ControlRun s.ip (ipStart s) r.ipLog st) (one : OneAddress st)
    (held : heldBy addressing false = [(0x0A000001, 24)]) (left : LeftToHost d) (asks : LinkWaits s r [10, 0, 0, 9]) :
    ∃ from_, GoesFrom s r addressing d from_ ∧ WaitsForHop s r (msOf clock)
      (pathOf (RfcFormIpReading.ipAddrOf from_) (RfcFormIpReading.ipAddrOf d.to_.remote.address) 0) :=
  ⟨ten1, (goes_from_ten1 left held ten1).mpr rfl, [10, 0, 0, 9], by
    rw [left.remote]; exact ⟨st, run, one.away run rfl (by decide), .onLink (straight one)⟩, .inl asks⟩

end StackAccept
