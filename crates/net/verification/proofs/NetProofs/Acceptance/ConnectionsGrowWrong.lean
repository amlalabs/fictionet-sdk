import NetProofs.Acceptance.HeapNetwork
import NetProofs.Acceptance.HeapWitness
import NetProofs.Top.Calls.Accept

/-! # Calls that lack a socket and ask the heap for none do not meet the statement

For each clause of `ConnectionsGrow` there is a stack that it refuses: `neverListens` and `neverConnects` answer `Full`, which
the clauses of `RefusalsMeet` allow, for on a heap a free row has no memory; and `neverRefills` hands clients over and has
a socket less for the next one each time, as `shrinks` does, whose listener no longer says so. Each is tried on a network
with one row, which `native` makes on a heap. `onHeaps` does as the code where memory comes later, and as one of these where
none does: there it is refused for the row that was free.

`MemoryGoesBack` names no call, so no other stack can be put in its place: it is about the one that runs. Here it is only
shown that it speaks of some row (`free_tcp_row`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls SameVec

set_option autoImplicit false

namespace NetAccept

def neverListens : OpenCalls := { nativeOpens with listen := fun _ _ _ n _ _ _ _ => ok (.Err .Full, n) }

def neverConnects : OpenCalls := { nativeOpens with connect := fun _ _ _ _ _ n _ _ _ _ => ok (.Err .Full, n) }

/-- The listener is told of a backlog of none, so the call takes no socket for it. -/
def neverRefills : OpenCalls :=
  { nativeOpens with
    accept := fun p n listener => do
      let (answer, left, kept) ← nativeOpens.accept p n { listening := { listener.listening with backlog := 0#usize } }
      ok (answer, left, { listening := { kept.listening with backlog := listener.listening.backlog } }) }

/-- And the listener that comes back asks for no more sockets than it has. -/
def shrinks : OpenCalls :=
  { nativeOpens with
    accept := fun p n listener => do
      let (answer, left, kept) ← neverRefills.accept p n listener
      ok (answer, left, { listening := { kept.listening with backlog := kept.listening.held } }) }

/-- `wrong`, but as the code where a socket takes its memory when it opens. -/
noncomputable def onHeaps (wrong : OpenCalls) : OpenCalls :=
  open Classical in
  { nativeOpens with
    listen := fun p => if p.tcp.AT_OPEN = ok true then nativeOpens.listen p else wrong.listen p
    connect := fun p => if p.tcp.AT_OPEN = ok true then nativeOpens.connect p else wrong.connect p
    accept := fun p => if p.tcp.AT_OPEN = ok true then nativeOpens.accept p else wrong.accept p }

/-- A call that leaves the network as it is asked the heap for nothing. -/
private theorem nothing_asked {n : NetOf (heapOf false (quiet (bareCaps 1500#usize)) counted_grows)}
    (new : Unused fewPlaces n) {room : Prop} : ¬ NoPlaceOnHeap n n room := by
  intro no
  rcases no.gives rfl counted_counts with more | many | many
  · exact lt_irrefl _ more
  all_goals rw [new.tcp, show (eachOf (limitsOf fewPlaces).tcp).length = 1 from rfl] at many; scalar_tac

theorem neverListens_refuted (right : NewNetworkMeets native.{1}) : ¬ ConnectionsGrow neverListens := fun grows =>
  have ⟨_, new⟩ := one_row right counted_grows (0, 0)
  (grows.listen (into := ⟨ok⟩) (at_ := { address := none, port := 80#u16 }) (backlog := 1#usize) (buffers := defaultTcp)
    (options := StackAccept.newTcpOptions) new.reached rfl).elim (nothing_asked new) new.names

theorem neverConnects_refuted (right : NewNetworkMeets native.{1}) : ¬ ConnectionsGrow neverConnects := fun grows =>
  have ⟨_, new⟩ := one_row right counted_grows (0, 0)
  nothing_asked new (grows.connect (toRemote := ⟨ok⟩) (toLocal := ⟨ok⟩)
    (to_ := { address := .V4 (Array.repeat 4#usize 1#u8), port := 80#u16 }) (from_ := { address := none, port := .Any })
    (buffers := defaultTcp) (options := StackAccept.newTcpOptions) new.reached rfl)

private theorem neverRefills_run {p : PublicProfile} (n : NetOf p) (buffers : TcpBuffers) :
    neverRefills.accept p n (lacksOne buffers) = ok (.Ok none, n, lacksOne buffers) := by
  simp only [neverRefills, nativeOpens, accept_eq, lacksOne]
  unfold sockets.listener.SocketSet.accept sockets.listener.SocketSet.made sockets.listener.SocketSet.made_loop
    sockets.listener.SocketSet.fill sockets.listener.SocketSet.fill_loop
  simp [told, core.result.Result.Insts.CoreOpsTry.branch]

private theorem default_fits : ¬ StackAccept.TcpMisfit defaultTcp := by
  simp only [StackAccept.TcpMisfit, defaultTcp]; scalar_tac

theorem neverRefills_refuted (right : NewNetworkMeets native.{1}) : ¬ ConnectionsGrow neverRefills := fun grows =>
  have ⟨_, new⟩ := one_row right counted_grows (0, 0)
  (grows.accept (listener := lacksOne defaultTcp) new.reached (lacksOne_minted default_fits) (neverRefills_run _ _)
    (by decide)).elim (nothing_asked new) new.names

theorem shrinks_refuted (right : NewNetworkMeets native.{1}) : ¬ ConnectionsGrow shrinks := fun grows =>
  have ⟨_, new⟩ := one_row right counted_grows (0, 0)
  (grows.accept (listener := lacksOne defaultTcp) new.reached (lacksOne_minted default_fits)
    (thenOk (neverRefills_run _ _) rfl) (by decide)).elim (nothing_asked new) new.names

private theorem closed : (heapOf false (quiet (bareCaps 1500#usize)) (shut_grows counted_grows)).tcp.AT_OPEN ≠ ok true :=
  fun on => nomatch Library.ok_inj ((owned_tcp_at_open (shut counted)).symm.trans on : ok false = ok true)

theorem onHeaps_listen_refuted (right : NewNetworkMeets native.{1}) : ¬ ConnectionsGrow (onHeaps neverListens) := fun grows =>
  have ⟨_, new⟩ := one_row right (shut_grows counted_grows) (0, 0)
  (grows.listen (into := ⟨ok⟩) (at_ := { address := none, port := 80#u16 }) (backlog := 1#usize) (buffers := noTcpBytes)
    (options := StackAccept.newTcpOptions) new.reached (by rw [show (onHeaps neverListens).listen _ = neverListens.listen _ from ite_eq_right closed]; rfl)).elim (fun no => (no.fixed rfl).1 (new.room rfl).1) new.names

theorem onHeaps_connect_refuted (right : NewNetworkMeets native.{1}) : ¬ ConnectionsGrow (onHeaps neverConnects) := fun grows =>
  have ⟨_, new⟩ := one_row right (shut_grows counted_grows) (0, 0)
  ((grows.connect (toRemote := ⟨ok⟩) (toLocal := ⟨ok⟩)
    (to_ := { address := .V4 (Array.repeat 4#usize 1#u8), port := 80#u16 }) (from_ := { address := none, port := .Any })
    (buffers := noTcpBytes) (options := StackAccept.newTcpOptions) new.reached (by rw [show (onHeaps neverConnects).connect _ = neverConnects.connect _ from ite_eq_right closed]; rfl)).fixed rfl).1 (new.room rfl).1

theorem onHeaps_accept_refuted (right : NewNetworkMeets native.{1}) : ¬ ConnectionsGrow (onHeaps neverRefills) := fun grows =>
  have ⟨_, new⟩ := one_row right (shut_grows counted_grows) (0, 0)
  (grows.accept (listener := lacksOne noTcpBytes) new.reached (lacksOne_minted (by simp only [StackAccept.TcpMisfit, noTcpBytes]; scalar_tac))
    ((congrFun (congrFun (ite_eq_right closed) _) _).trans (neverRefills_run _ _)) (by decide)).elim (fun no => (no.fixed rfl).1 (new.room rfl).1) new.names

/-- A network on a heap has free rows, of which `MemoryGoesBack` speaks. -/
theorem free_tcp_row (right : NewNetworkMeets native.{1}) :
    ∃ (n : NetOf (heapOf false (quiet (bareCaps 1500#usize)) counted_grows)) (entry : sockets.TcpEntry), Reached n ∧
      n.sockets.tcp.entries.written.slice.val[0]? = some entry ∧ entry.state = .Free := by
  obtain ⟨n, new⟩ := one_row right counted_grows (0, 0)
  have inside : 0 < n.sockets.tcp.entries.written.slice.val.length := Nat.lt_of_lt_of_eq Nat.one_pos new.tcp.symm
  have here := List.getElem?_eq_getElem inside
  refine ⟨n, _, new.reached, here, ?_⟩
  rw [new.tcpFree 0#u32 _ ⟨_, table_as_ref _, here⟩, sockets.TcpEntry.EMPTY]

end NetAccept
