import NetProofs.Acceptance.OpenCalls
import NetProofs.Acceptance.QueuedNetwork
import NetProofs.Lemmas.Calls.Routed
import NetProofs.Top.RefusedConnect
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseOutcome
import StackProofs.Top.Glue.PollPublicUdpLifecycleRemoveClose
import StackProofs.Top.Glue.PollReturnsSyncSockets

/-! # Refused connects that lose something do not meet the statement

* `endsSocket`: a refused `connect_with` also closes a UDP socket of the program.
* `dropsDatagrams`: a refused `connect_with` also drops the datagrams that a socket has queued.

Each runs on a network with a datagram queued, and `connectLeaves` refuses it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls NetAccept.Queued
open StackAccept (newTcpOptions)

set_option autoImplicit false

namespace NetAccept

/-- A refused `connect_with` that also does `harm` to the sockets. -/
def refusedWith (harm : ∀ p : PublicProfile, p.Sockets → Result p.Sockets) : OpenCalls :=
  { nativeOpens with
    connectWith := fun p _ _ toRemote toLocal n to_ from_ options => do
      let (answer, left) ← nativeOpens.connectWith p toRemote toLocal n to_ from_ options
      match answer with
      | .Ok stream => ok (.Ok stream, left)
      | .Err e => do
        let ss ← harm p left.sockets
        ok (.Err e, withSockets left ss) }

def endsSocket (h : sockets.UdpHandle) : OpenCalls :=
  refusedWith fun p ss => do
    let (_, ss) ← sockets.SocketSet.remove_udp p.tcp p.udp ss h
    ok ss

def dropsDatagrams (i : Usize) : OpenCalls :=
  refusedWith fun p ss => do
    let (row, back) ← p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut
      ss.udp.udp.rows i
    let rows := back (row.map fun sock => { sock with tx := { sock.tx with len := 0#usize } })
    ok { ss with udp := { ss.udp with udp := { ss.udp.udp with rows } } }

/-- A refused connect keeps the handles of the UDP sockets, and the datagrams each has queued. -/
private theorem kept {p : PublicProfile} {n asked left : NetOf p} (put : RoutesPut n asked) (tried : RowTried asked left) :
    left.sockets.udp.entries = n.sockets.udp.entries ∧
    ∀ i old, p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        n.sockets.udp.udp.rows i = ok (some old) →
      ∃ new, p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        left.sockets.udp.udp.rows i = ok (some new) ∧ new.tx.len = old.tx.len := by
  rw [tried.sockets]
  refine ⟨by rw [put.sockets.rest], fun i old read => ?_⟩
  obtain ⟨new, read, told⟩ := put.sockets.udpRows.some_ i old read
  exact ⟨new, read, by rw [told.rest]⟩

/-- On a real network the refusal of port 0 does the harm, and `connectLeaves` says that it did none. -/
private theorem harm_seen {harm : ∀ p : PublicProfile, p.Sockets → Result p.Sockets} (meets : OpensMeet (refusedWith harm))
    {n : NetOf Lo} (reached : Reached n) : ∃ asked before after, harm Lo before.sockets = ok after ∧ Reached asked ∧
      RoutesPut n asked ∧ RowTried asked before ∧ RowTried asked (withSockets before after) := by
  let asIs {T : Type} : core.convert.Into T T := ⟨ok⟩
  obtain ⟨_, _, ran, _⟩ := meets.connectNoPort (toRemote := asIs) (toLocal := asIs) (options := newTcpOptions)
    (to_ := { address := .V4 (Array.repeat 4#usize 1#u8), port := 80#u16 })
    (from_ := { address := none, port := .Number 0#u16 }) (addressesSet_owned _ _ _ _) reached rfl rfl rfl
  obtain ⟨_, routes, put, tried⟩ := meets.connectLeaves reached ran
  obtain ⟨⟨answer, before⟩, native, ran⟩ := Library.bind_ok_inv ran
  cases answer with
  | Ok => cases (Library.ok_pair_inj ran).1
  | Err =>
    obtain ⟨after, harms, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran
    obtain ⟨_, again, _, first⟩ := connect_with_leaves reached native
    cases Library.ok_inj (again.symm.trans routes)
    exact ⟨_, before, after, harms, reached.after_routed routes, put, first, tried⟩

theorem endsSocket_refuted : ∃ h, ¬ OpensMeet (endsSocket h) := by
  obtain ⟨_, _, start, ⟨e⟩⟩ := some_exchange
  refine ⟨e.handleA, fun meets => ?_⟩
  have reached : Reached (queuedNet e) := ⟨_, _, ⟨start⟩, ⟨e.setUp (one (sending e))⟩⟩
  obtain ⟨slot, _, named, _⟩ := a_row_may_go start e
  obtain ⟨asked, before, _, ends, there, put, first, tried⟩ := harm_seen meets reached
  obtain ⟨⟨_, after⟩, removes, ends⟩ := Library.bind_ok_inv ends
  cases Library.ok_inj ends
  obtain ⟨_, _, live, -⟩ := there.live
  have named_ {last : NetOf Lo} (tried : RowTried asked last) :
      sockets.udp.UdpSockets.row_of Lo.udp last.sockets.udp e.handleA = ok (.Ok slot) := by
    rw [sockets.udp.UdpSockets.row_of, (kept put tried).1]
    exact named
  have outcome := (udpSockets_close_outcome Lo.storage.udpLayer.rows Lo.storage.udpEntries
    (show UdpSocketOccupiedTable Lo.udp before.sockets.udp _ by
      rw [show before.sockets.udp = asked.sockets.udp by rw [first.sockets]]; exact live.udp.carrier.table)
    e.mintedA (socketSet_remove_udp_closes removes).1).2
  split at outcome
  · cases Library.ok_inj ((named_ first).symm.trans outcome.1)
  · obtain ⟨_, _, _, _, closed⟩ := outcome
    cases Library.ok_inj ((named_ tried).symm.trans closed.stale)

theorem dropsDatagrams_refuted : ∃ i, ¬ OpensMeet (dropsDatagrams i) := by
  obtain ⟨_, _, start, ⟨e⟩⟩ := some_exchange
  obtain ⟨i, sock, -, read, waits⟩ := a_row_may_go start e
  refine ⟨i, fun meets => ?_⟩
  obtain ⟨_, _, _, drops, -, put, first, tried⟩ := harm_seen meets ⟨_, _, ⟨start⟩, ⟨e.setUp (one (sending e))⟩⟩
  obtain ⟨⟨row, back⟩, lent, drops⟩ := Library.bind_ok_inv drops
  cases Library.ok_inj drops
  have laws := Lo.storage.udpLayer.rows
  obtain ⟨_, here, -⟩ := (kept put first).2 i sock read
  obtain ⟨_, _, there, again⟩ := laws.1 _ i
  cases Library.ok_inj (there.symm.trans here)
  cases Library.ok_inj (again.symm.trans lent)
  obtain ⟨_, after, same⟩ := (kept put tried).2 i sock read
  cases Library.ok_inj ((((laws.2.1 _ _ _ _ lent _).2 i).trans (ite_eq_left rfl)).symm.trans after)
  rw [← same] at waits
  exact absurd waits (Nat.not_lt_zero _)

#print axioms endsSocket_refuted
#print axioms dropsDatagrams_refuted

end NetAccept
