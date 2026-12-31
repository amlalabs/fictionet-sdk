import NetProofs.Lemmas.Calls.HeapRows
import NetProofs.Lemmas.Calls.RowMemory
import TcpLayer.Top.Clone

/-! # `tcp_rows`: the TCP rows of a new network on a heap

The one place the bodies of `tcp_memory` and `tcp_row` on a heap with a log, and of what fills the table, are opened. -/

open Aeneas Aeneas.Std Result
open NetAccept SameVec
open fictionet_stack.sockets.layout (TcpBuffers TcpPlaces)

set_option autoImplicit false

namespace NetCalls

universe u

variable {A : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H A} {log : H → List Event}

/-- The octets of the blocks of one row. -/
noncomputable def tcpRowCost (A : Type) (places : TcpPlaces) : ℕ∞ :=
  let runs := costOf fictionet_layer_tcp.assemble.Run A
  costOf U8 A places.receive + costOf U8 A places.send + runs places.early + runs places.scoreboard + runs places.flights

/-- `tcp_memory`: new memory, and the closed row on it holds every block. -/
private theorem tcp_memory_ends (keeps : Keeps heap log) {places : TcpPlaces} {row : HeapTcpRow} (made : closedOn places = ok row)
    (start : H) : Ends heap log start (tcpRowCost A places) (fictionet_net.iface.owned.tcp_memory heap start places)
      fun memory h => memory = newRowMemory places ∧ Holding heap log start h (tcpRowCost A places) row (Owns row) := by
  unfold fictionet_net.iface.owned.tcp_memory
  refine Ends.next (places_gives keeps .octet (fun _ => rfl) start _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  refine Ends.join keeps held (places_gives keeps .octet (fun _ => rfl) h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  refine Ends.join keeps held (places_gives keeps .run TcpClone.run_copies h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  refine Ends.join keeps held (places_gives keeps .run TcpClone.run_copies h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  refine Ends.join keeps held (places_gives keeps .run TcpClone.run_copies h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  exact .inl ⟨_, h, rfl, rfl, held.as (by
    rintro _ ⟨_, _, ⟨_, _, ⟨_, _, ⟨_, _, rx, tx, rfl⟩, early, rfl⟩, sacked, rfl⟩, flights, rfl⟩
    exact .tcpRow rx tx early sacked flights made)⟩

/-- `tcp_row`: a closed row on new blocks. -/
private theorem tcp_row_gives (keeps : Keeps heap log) {places : TcpPlaces} {row : HeapTcpRow} (made : closedOn places = ok row)
    (start : H) : Gives heap log start (tcpRowCost A places) (fictionet_net.iface.owned.tcp_row heap start places) (· = row) := by
  unfold fictionet_net.iface.owned.tcp_row
  rcases tcp_memory_ends keeps made start with ⟨_, h, ran, rfl, held⟩ | ⟨h, ran, gaveUp⟩
  · exact .inl ⟨row, h, thenOk ran (thenOk made rfl), rfl, held⟩
  · exact .inr ⟨h, thenOk ran rfl, gaveUp⟩

/-- **`tcp_rows`**: a closed row on new blocks for each socket of the groups, with the places it starts with. -/
theorem tcp_rows_gives (keeps : Keeps heap log) {G : Type} {later : fictionet_net.iface.heap.Heap G A} {whether : Bool}
    (is : later.LATER = ok whether) {groups : Slice (Usize × TcpBuffers)} {n : Usize} (count : n.val = (eachOf groups).length) :
    ∃ placed : TcpBuffers → TcpPlaces, (∀ asked, StartPlaces later asked (placed asked)) ∧ ∀ start,
      Gives heap log start (rowsCost HeapTcpRow A n (fun asked => tcpRowCost A (placed asked)) (eachOf groups))
        (fictionet_net.iface.owned.tcp_rows heap start n groups whether)
        fun table => List.Forall₂ (NewTcpRow later) (eachOf groups) table.val := by
  choose placed chosen starts using start_places is
  refine ⟨placed, starts, fun start => ?_⟩
  unfold fictionet_net.iface.owned.tcp_rows
  exact rows_give (make := fun sizes h => fictionet_net.iface.owned.tcp_row heap h sizes)
    (push := fun sizes h rows left => fictionet_net.iface.owned.push_tcp_rows_loop heap h rows sizes left)
    (loop := fun h rows i => fictionet_net.iface.owned.fill_tcp_rows_loop heap h groups whether rows i)
    (fill := fun h rows => fictionet_net.iface.owned.fill_tcp_rows heap h rows groups whether)
    keeps chosen
    (fun asked h => have ⟨_, made, _⟩ := closed_on (placed asked)
      (tcp_row_gives keeps made h).weaken fun is => is ▸ new_tcp_row (starts asked) made)
    (fun _ _ _ _ => by
      rw [fictionet_net.iface.owned.push_tcp_rows_loop]
      split
      exacts [congrArg _ (funext fun | (none, _) | (some _, _) => rfl), rfl])
    (fun _ _ _ => by rw [fictionet_net.iface.owned.fill_tcp_rows_loop]; rfl)
    (fun _ => by rw [fictionet_net.iface.owned.fill_tcp_rows]) (fun _ _ => by rw [fictionet_net.iface.owned.fill_tcp_rows]) count start

end NetCalls
