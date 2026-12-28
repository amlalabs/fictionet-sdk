import NetProofs.Lemmas.Calls.FreshMemory
import NetProofs.Lemmas.Calls.HeapRows
import TcpLayer.Top.Clone
import TcpLayer.Top.Limits

/-! # `tcp_rows`: the TCP rows of a new network on a heap

The one place the bodies of `tcp_row`, `tcp_rows` and what fills them are opened. -/

open Aeneas Aeneas.Std Result
open NetAccept SameVec

set_option autoImplicit false

namespace NetCalls

universe u

variable {A : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H A} {log : H → List Event}

/-- `tcp_row`: a closed row on new blocks. -/
private theorem tcp_row_gives (keeps : Keeps heap log) (cfg : fictionet_layer_tcp.memory.Config) :
    ∃ row, NewTcpRow cfg row ∧ ∀ start, Gives log start (fictionet_net.iface.owned.tcp_row heap start cfg) (· = row) := by
  obtain ⟨runs, counted, meaning⟩ := TcpTop.flight_runs_for_val cfg.send_bytes
  obtain ⟨row, made, _⟩ := closed_row_on cfg runs
  refine ⟨row, ⟨runs, meaning, made⟩, fun start => ?_⟩
  unfold fictionet_net.iface.owned.tcp_row
  refine (places_gives keeps .octet (fun _ => rfl) start _ _).next (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (places_gives keeps .octet (fun _ => rfl) h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (places_gives keeps .run TcpClone.run_copies h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (places_gives keeps .run TcpClone.run_copies h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .after counted ?_
  refine .join keeps held (places_gives keeps .run TcpClone.run_copies h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  exact .done (thenOk made rfl) rfl (held.as (by
    rintro _ ⟨_, _, ⟨_, _, ⟨_, _, ⟨_, _, rx, tx, rfl⟩, early, rfl⟩, sacked, rfl⟩, flights, rfl⟩
    exact .tcpRow rx tx early sacked flights made))

/-- The steps of `fill_tcp_rows`. -/
private theorem fills_rows (cfg : fictionet_layer_tcp.memory.Config) :
    Fills heap (fun h => fictionet_net.iface.owned.tcp_row heap h cfg) cfg.connections
      (fun h rows => fictionet_net.iface.owned.fill_tcp_rows_loop heap h cfg rows)
      (fun h rows => fictionet_net.iface.owned.fill_tcp_rows heap h rows cfg) where
  done len := by
    rw [fictionet_net.iface.owned.fill_tcp_rows_loop]
    exact thenOk len (ite_eq_right (by scalar_tac))
  stop len less made := by
    rw [fictionet_net.iface.owned.fill_tcp_rows_loop]
    exact thenOk len ((ite_eq_left less).trans (thenOk made rfl))
  more len less made pushed := by
    rw [fictionet_net.iface.owned.fill_tcp_rows_loop]
    exact thenOk len ((ite_eq_left less).trans (thenOk made (thenOk pushed rfl)))
  refused := by unfold fictionet_net.iface.owned.fill_tcp_rows; exact rfl
  full looped full := by unfold fictionet_net.iface.owned.fill_tcp_rows; exact thenOk looped (thenOk full rfl)
  short looped full back := by unfold fictionet_net.iface.owned.fill_tcp_rows; exact thenOk looped (thenOk full (thenOk back rfl))

/-- **`tcp_rows`**: `cfg.connections` closed rows, each on new blocks. -/
theorem tcp_rows_gives (keeps : Keeps heap log) (cfg : fictionet_layer_tcp.memory.Config) :
    ∃ row, NewTcpRow cfg row ∧
      ∀ start, Gives log start (fictionet_net.iface.owned.tcp_rows heap start cfg) (· = same row cfg.connections) := by
  obtain ⟨row, new, gives⟩ := tcp_row_gives keeps cfg
  refine ⟨row, new, fun start => ?_⟩
  unfold fictionet_net.iface.owned.tcp_rows
  exact rows_give keeps (fills_rows cfg) gives start

end NetCalls
