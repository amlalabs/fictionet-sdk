import StackProofs.Acceptance.OnMemory
import IpLayer.Top.RoutesRest
import LinkLayer.Top.OpenLookup
import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Accept.DatagramsWaitStand
import StackProofs.Top.Accept.LinkStand
import StackProofs.Top.Accept.StandsWith
import StackProofs.Top.Accept.UdpWaitingFirst

/-! # The oldest datagram that waits, in a stack at rest

UDP put it off, and no timer of the layers below went since. So over IPv4 it has a next hop at the time of the rest, and
waits for it (`StandsWith.datagram_waits`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerTop
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {t : U64} {slot : Usize} {x : Nat × Datagram} {others : List (Nat × Datagram)}

/-- Until Link has work and a route ends, the datagram waits for the same next hop. -/
theorem _root_.StackGlue.Poll.DatagramWaits.later {a : stackOn! p.link p.R p.MB} {source destination tos}
    (waits : DatagramWaits a a.last_now source destination tos) (ready : LowerStackReady a)
    (upTo : a.last_now.val ≤ t.val) (timer : t.val < a.link.arp_due.val) (routes : RoutesRest (ipMem p.R p.MB) a.ip t) :
    DatagramWaits a t source destination tos := by
  intro from_ to_ is_ goes some_
  obtain ⟨path, hop⟩ := waits from_ to_ is_ goes some_
  have same {view} (reads) := routes.next_hop4 (view := view) reads ready.ipClock upTo from_ to_ tos
  exact ⟨fun view _ reads held route => (path view _ reads held ((same reads).symm.trans route)).imp_left
      (·.later ready.linkClock timer),
    fun view reads held => (hop view reads held).imp fun _ => (same reads).trans⟩

/-- **At rest** neither the time of Link's next request nor that of a route comes before the rest. -/
theorem AtRest.lower_waits (rest : AtRest state t.val) (reached : PublicReached p state m)
    (table : TcpTableReady p.tcp state.sockets.tcp) (link : LinkStand state m) (small : t.val < U64.max) :
    t.val < state.ifaceState.stack.link.arp_due.val ∧ RoutesRest (ipMem p.R p.MB) state.ifaceState.stack.ip t := by
  obtain ⟨_, _, due, linkPast, ip, ipPast⟩ := rest.lower_layers reached table
  obtain ⟨-, -, timer, -⟩ := link_quiet (by rw [link.called.never_deferred]; exact nofun) due
    (linkPast.elim (small.trans_eq ·.symm) id)
  exact ⟨timer, .of_wake ip (ipPast.elim (small.trans_eq ·.symm) id)⟩

/-- UDP put the oldest datagram of a slot off at the clock of the stack, and it waits since, over IPv4 or IPv6. -/
theorem StandsWith.datagram_path_waits {o : Offsets} (stands : StandsWith o s n state m g r)
    (paths : WaitsStand (DatagramsWait p) state.ifaceState.stack state.sockets) (rest : AtRest state t.val)
    (waits : waiting r slot = x :: others) :
    DatagramPathWaits state.ifaceState.stack state.ifaceState.stack.last_now x.2.source x.2.to_.remote.address 0#u8 := by
  obtain ⟨_, selected, -⟩ := stands.reached.wake_in_time stands.table.ready
  obtain ⟨_, _, udp, -, -, -, -, run, past⟩ := rest.layers selected
  have later : 0 < udp.val := past.elim (·.symm ▸ by simp [U64.max, U64.numBits]) Nat.zero_lt_of_lt
  obtain ⟨_, is_, _, now_, path⟩ := waiting_put_off stands.reached stands.records stands.unowed
    (fun run' => Library.ok_inj (run.symm.trans run') ▸ later) (paths.waits state.sockets.udp.udp.deferred_at) (fun _ => rfl) waits
  rw [is_]
  exact now_ ▸ path

/-- **The oldest datagram that waits in a slot**, over IPv4. -/
theorem StandsWith.datagram_waits {o : Offsets} (stands : StandsWith o s n state m g r)
    (paths : WaitsStand (DatagramsWait p) state.ifaceState.stack state.sockets) (rest : AtRest state t.val)
    (link : LinkStand state m) (small : t.val < U64.max) (waits : waiting r slot = x :: others) :
    DatagramWaits state.ifaceState.stack t x.2.source x.2.to_.remote.address 0#u8 := by
  have reached := stands.reached
  obtain ⟨timer, routes⟩ := rest.lower_waits reached stands.table.ready link small
  exact (stands.datagram_path_waits paths rest waits).held4.later reached.lower.ready rest.clock timer routes

#print axioms AtRest.lower_waits
#print axioms StandsWith.datagram_waits

end StackAccept
