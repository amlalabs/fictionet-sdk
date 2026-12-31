import NetProofs.Acceptance.OpenCalls
import NetProofs.Acceptance.QueuedNetwork
import NetProofs.Lemmas.Calls.Live
import StackProofs.Top.Glue.PollPublicNetListenerCases
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseOutcome
import StackProofs.Top.Glue.PollPublicUdpLifecycleRemoveClose
import StackProofs.Top.Glue.PollReturnsSyncSockets

/-! # Refused opens that lose something do not meet the statement

* `endsSocket`: a refused `connect` also closes a UDP socket of the program.
* `dropsDatagrams`: a refused `connect` also drops the datagrams that a socket has queued.
* `listenDrops`: a refused `listen` does.

Each runs on a network with a datagram queued. `connectLeaves` refuses the first two and `listenLeaves` the third. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls NetAccept.Queued
open StackAccept (newTcpOptions)

set_option autoImplicit false

namespace NetAccept

/-- A call that also does `harm` to the sockets when it refuses. -/
def harmed {p : PublicProfile} {S E : Type} (harm : p.Sockets → Result p.Sockets)
    (run : Result (SocketAnswer S E × NetOf p)) : Result (SocketAnswer S E × NetOf p) := do
  let (answer, left) ← run
  match answer with
  | .Ok socket => ok (.Ok socket, left)
  | .Err e => do
    let ss ← harm left.sockets
    ok (.Err e, withSockets left ss)

def refusedWith (harm : ∀ p : PublicProfile, p.Sockets → Result p.Sockets) : OpenCalls :=
  { nativeOpens with
    connect := fun p _ _ toRemote toLocal n to_ from_ buffers options =>
      harmed (harm p) (nativeOpens.connect p toRemote toLocal n to_ from_ buffers options) }

def endsSocket (h : sockets.UdpHandle) : OpenCalls :=
  refusedWith fun p ss => do
    let (_, ss) ← sockets.SocketSet.remove_udp p.tcp p.udp ss h
    ok ss

/-- What waits to be sent on row `i` is gone. -/
def dropped (i : Usize) (p : PublicProfile) (ss : p.Sockets) : Result p.Sockets := do
  let (row, back) ← p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut
    ss.udp.udp.rows i
  let rows := back (row.map fun sock => { sock with tx := { sock.tx with len := 0#usize } })
  ok { ss with udp := { ss.udp with udp := { ss.udp.udp with rows } } }

def dropsDatagrams (i : Usize) : OpenCalls := refusedWith (dropped i)

def listenDrops (i : Usize) : OpenCalls :=
  { nativeOpens with
    listen := fun p _ into n at_ backlog buffers options =>
      harmed (dropped i p) (nativeOpens.listen p into n at_ backlog buffers options) }

/-- A refused connect keeps the handles of the UDP sockets, and the datagrams each has queued. -/
private theorem kept {p : PublicProfile} {n left : NetOf p} (tried : RowsTried n left) :
    left.sockets.udp.entries = n.sockets.udp.entries ∧
    ∀ i old, p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        n.sockets.udp.udp.rows i = ok (some old) →
      ∃ new, p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        left.sockets.udp.udp.rows i = ok (some new) ∧ new.tx.len = old.tx.len := by
  rw [tried.onlyTcp]
  exact ⟨rfl, fun _ old read => ⟨old, read, rfl⟩⟩

private def octets : TcpBuffers := ⟨1500#usize, 1500#usize, 8#usize⟩

/-- The call that runs leaves the UDP sockets when it refuses port 0. -/
private theorem native_keeps {n left : NetOf Lo} {e : ConnectError}
    (ran : nativeOpens.connect Lo ⟨ok⟩ ⟨ok⟩ n { address := .V4 (Array.repeat 4#usize 1#u8), port := 80#u16 }
      { address := none, port := .Number 0#u16 } octets newTcpOptions = ok (.Err e, left)) :
    left.sockets.udp = n.sockets.udp := by
  obtain ⟨_, is, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj is
  obtain ⟨_, is, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj is
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · obtain ⟨⟨added, _⟩, add, ran⟩ := Library.bind_ok_inv ran
    have first := socketSet_add_tcp_keeps_udp add
    cases added with
    | Err _ => cases (Library.ok_pair_inj ran).2; exact first
    | Ok _ =>
      obtain ⟨⟨_, _⟩, lent, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj lent
      obtain ⟨⟨set, _⟩, -, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, is, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj is
      cases set <;>
        (obtain ⟨⟨_, _⟩, remove, ran⟩ := Library.bind_ok_inv ran
         cases (Library.ok_pair_inj ran).2
         exact (socketSet_remove_tcp_keeps_udp remove).trans first)
  · cases (Library.ok_pair_inj ran).2; rfl

/-- On a real network the refusal of port 0 does the harm, and `connectLeaves` says that it did none. -/
private theorem harm_seen {harm : ∀ p : PublicProfile, p.Sockets → Result p.Sockets} (meets : OpensMeet (refusedWith harm))
    {n : NetOf Lo} (reached : Reached n) : ∃ before after, harm Lo before.sockets = ok after ∧
      before.sockets.udp = n.sockets.udp ∧ RowsTried n (withSockets before after) := by
  let asIs {T : Type} : core.convert.Into T T := ⟨ok⟩
  obtain ⟨_, _, ran, _⟩ := meets.connectNoPort (toRemote := asIs) (toLocal := asIs) (buffers := octets)
    (options := newTcpOptions)
    (to_ := { address := .V4 (Array.repeat 4#usize 1#u8), port := 80#u16 })
    (from_ := { address := none, port := .Number 0#u16 }) reached rfl rfl rfl
  have tried := meets.connectLeaves reached ran
  obtain ⟨⟨answer, before⟩, native, ran⟩ := Library.bind_ok_inv ran
  cases answer with
  | Ok => cases (Library.ok_pair_inj ran).1
  | Err =>
    obtain ⟨after, harms, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨before, after, harms, native_keeps native, tried⟩

theorem endsSocket_refuted : ∃ h, ¬ OpensMeet (endsSocket h) := by
  obtain ⟨_, _, start, ⟨e⟩⟩ := some_exchange
  refine ⟨e.handleA, fun meets => ?_⟩
  have reached : Reached (queuedNet e) := ⟨_, _, ⟨start⟩, ⟨e.setUp (one (sending e))⟩⟩
  obtain ⟨slot, _, named, _⟩ := a_row_may_go start e
  obtain ⟨before, _, ends, first, tried⟩ := harm_seen meets reached
  obtain ⟨⟨_, after⟩, removes, ends⟩ := Library.bind_ok_inv ends
  cases Library.ok_inj ends
  obtain ⟨_, _, live, -⟩ := reached.live
  have outcome := (udpSockets_close_outcome Lo.storage.udpLayer Lo.storage.udpEntries Lo.storage.udpMemory
    (show UdpSocketOccupiedTable Lo.udp before.sockets.udp _ by
      rw [first]; exact live.udp.carrier.table)
    e.mintedA (socketSet_remove_udp_closes removes).1).2
  split at outcome
  · cases Library.ok_inj (((congrArg (sockets.udp.UdpSockets.row_of Lo.udp · e.handleA) first).trans named).symm.trans outcome.1)
  · obtain ⟨_, _, _, _, closed⟩ := outcome
    -- The entry would name a socket and not.
    have same := Library.ok_inj (closed.priorEntries.symm.trans
      ((congrArg _ ((congrArg (·.entries) first).trans (kept tried).1.symm)).trans closed.entriesAfter))
    have was := (slice_getElem?_eq_val ..).symm.trans closed.selected
    have now := was
    rw [same, Slice.set_opt_val_eq, CodecMeaning.set_opt_some, List.getElem?_set_self (List.getElem?_eq_some_iff.mp was).1] at now
    have := (congrArg (·.state) (Option.some.inj now)).trans closed.named
    simp only [StackEffect.udpRemovedEntry] at this
    split at this <;> cases this

/-- A datagram that waited is dropped, and `RowsTried` says that it waits. -/
private theorem drop_seen {n before : NetOf Lo} {after : Lo.Sockets} {i : Usize} {sock}
    (drops : dropped i Lo before.sockets = ok after) (first : before.sockets.udp = n.sockets.udp) (tried : RowsTried n (withSockets before after))
    (read : Lo.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row n.sockets.udp.udp.rows i =
      ok (some sock)) (waits : 0 < sock.tx.len.val) : False := by
  obtain ⟨⟨row, back⟩, lent, drops⟩ := Library.bind_ok_inv drops
  cases Library.ok_inj drops
  have laws := Lo.storage.udpLayer.rows
  have here : _ = ok (some sock) := (congrArg (Lo.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
    ·.udp.rows i) first).trans read
  obtain ⟨_, _, there, again⟩ := laws.1 _ i
  cases Library.ok_inj (there.symm.trans here)
  cases Library.ok_inj (again.symm.trans lent)
  obtain ⟨_, after, same⟩ := (kept tried).2 i sock read
  cases Library.ok_inj ((((laws.2.1 _ _ _ _ lent _).2 i).trans (ite_eq_left rfl)).symm.trans after)
  rw [← same] at waits
  exact Nat.not_lt_zero _ waits

theorem dropsDatagrams_refuted : ∃ i, ¬ OpensMeet (dropsDatagrams i) := by
  obtain ⟨_, _, start, ⟨e⟩⟩ := some_exchange
  obtain ⟨i, _, -, read, waits⟩ := a_row_may_go start e
  refine ⟨i, fun meets => ?_⟩
  obtain ⟨_, _, drops, first, tried⟩ := harm_seen meets ⟨_, _, ⟨start⟩, ⟨e.setUp (one (sending e))⟩⟩
  exact drop_seen drops first tried read (Nat.zero_lt_of_lt waits)

theorem listenDrops_refuted : ∃ i, ¬ OpensMeet (listenDrops i) := by
  obtain ⟨_, _, start, ⟨e⟩⟩ := some_exchange
  obtain ⟨i, _, -, read, waits⟩ := a_row_may_go start e
  refine ⟨i, fun meets => ?_⟩
  have reached : Reached (queuedNet e) := ⟨_, _, ⟨start⟩, ⟨e.setUp (one (sending e))⟩⟩
  obtain ⟨⟨answer, _⟩, ran⟩ := meets.listenReturns (into := ⟨ok⟩) (at_ := { address := none, port := 0#u16 }) (backlog := 1#usize)
    (buffers := octets) (options := newTcpOptions) reached rfl
  cases answer with
  | Ok => exact (meets.listens reached rfl ran).1 rfl
  | Err =>
    have tried := meets.listenLeaves reached ran
    obtain ⟨⟨answer, before⟩, native, ran⟩ := Library.bind_ok_inv ran
    cases answer with
    | Ok => cases (Library.ok_pair_inj ran).1
    | Err =>
      obtain ⟨_, drops, ran⟩ := Library.bind_ok_inv ran
      cases (Library.ok_pair_inj ran).2
      obtain ⟨_, is, native⟩ := Library.bind_ok_inv native
      cases Library.ok_inj is
      obtain ⟨⟨_, _⟩, listen, native⟩ := Library.bind_ok_inv native
      -- Port 0 is refused before a row is asked for.
      cases listen_run listen with
      | invalid | port =>
        cases (Library.ok_pair_inj native).2
        exact drop_seen drops rfl tried read (Nat.zero_lt_of_lt waits)
      | opened _ _ _ port | full _ _ _ port => exact absurd rfl port

#print axioms endsSocket_refuted
#print axioms dropsDatagrams_refuted

end NetAccept
