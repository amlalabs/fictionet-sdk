import NetProofs.Lemmas.Calls.HeapVec
import StackProofs.Lemmas.OwnedTcpNew
import StackProofs.Top.SocketLayout
import TcpLayer.Top.Clone

/-! # `tcp_rows`: the TCP rows of a new network on the heap

The one place the bodies of `tcp_row`, `tcp_rows` and its loop are opened. -/

open Aeneas Aeneas.Std Result
open SameVec StackEffect

set_option autoImplicit false

namespace NetCalls

/-- The allocator gives one TCP row its five vectors. -/
structure TcpRowGiven (cfg : fictionet_layer_tcp.memory.Config) : Prop where
  receive : Gives U8 cfg.receive_bytes
  send : Gives U8 cfg.send_bytes
  early : Gives fictionet_layer_tcp.assemble.Run cfg.early_runs
  sacked : Gives fictionet_layer_tcp.assemble.Run cfg.runs
  /-- The boundaries of the packets sent: one for each 17 octets of the send buffer, and two more. -/
  flights : ∀ runs : Usize, runs.val = cfg.send_bytes.val / 17 + 2 → Gives fictionet_layer_tcp.assemble.Run runs

/-- The allocator gives the TCP rows: the table, and each row's vectors when there is a row. -/
structure TcpRowsGiven (cfg : fictionet_layer_tcp.memory.Config) : Prop where
  table : Gives VecTcpRow cfg.connections
  row : cfg.connections.val ≠ 0 → TcpRowGiven cfg

/-- `tcp_row`: a closed row on new vectors. -/
theorem tcp_row_gives (cfg : fictionet_layer_tcp.memory.Config) :
    ∃ row, OnFresh cfg row ∧ GivesWhen (fictionet_net.iface.owned.tcp_row cfg) (TcpRowGiven cfg) row := by
  obtain ⟨runs, counted, meaning⟩ := StackTop.SocketLayout.flight_runs_for_spec cfg.send_bytes
  obtain ⟨row, made, on⟩ := TcpEffect.closed_with_flight_on
    (alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8) (alloc.vec.Vec.Insts.CoreConvertAsMutSlice U8)
    (alloc.vec.Vec.Insts.CoreConvertAsRefSlice fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice fictionet_layer_tcp.assemble.Run)
    (same 0#u8 cfg.receive_bytes) (same 0#u8 cfg.send_bytes)
    (same fictionet_layer_tcp.assemble.Run.EMPTY cfg.early_runs)
    (same fictionet_layer_tcp.assemble.Run.EMPTY cfg.runs) (same fictionet_layer_tcp.assemble.Run.EMPTY runs)
  refine ⟨row, on, ?_⟩
  unfold fictionet_net.iface.owned.tcp_row
  refine GivesWhen.of_iff
    ((places_gives (fun _ => rfl) cfg.receive_bytes 0#u8).next rfl
      ((places_gives (fun _ => rfl) cfg.send_bytes 0#u8).next rfl
        ((places_gives TcpClone.run_copies cfg.early_runs _).next rfl
          ((places_gives TcpClone.run_copies cfg.runs _).next rfl
            (Q := Gives fictionet_layer_tcp.assemble.Run runs) ?_)))) ?_
  · simp only [counted, bind_ok]
    exact (places_gives TcpClone.run_copies runs _).last rfl (thenOk made rfl)
  · constructor
    · rintro ⟨receive, send, early, sacked, flights⟩
      exact ⟨receive, send, early, sacked, fun other is => UScalar.eq_of_val_eq (is.trans meaning.symm) ▸ flights⟩
    · exact fun given => ⟨given.receive, given.send, given.early, given.sacked, given.flights runs meaning⟩

variable {cfg : fictionet_layer_tcp.memory.Config} {row : VecTcpRow}

/-- The loop fills the table when the allocator gives each row its vectors. -/
private theorem loop_fills (given : fictionet_net.iface.owned.tcp_row cfg = ok (some row)) (left : Nat) :
    ∀ k : Usize, k.val + left = cfg.connections.val →
      fictionet_net.iface.owned.tcp_rows_loop cfg.connections cfg.receive_bytes cfg.send_bytes cfg.runs cfg.early_runs
        cfg.resets (same row k) = ok (same row cfg.connections) := by
  induction left with
  | zero =>
    intro k full
    obtain rfl : k = cfg.connections := UScalar.eq_of_val_eq full
    rw [fictionet_net.iface.owned.tcp_rows_loop, ite_eq_right (by simp [same])]
  | succ left ih =>
    intro k some_left
    obtain ⟨k', one, pushed⟩ := push_same (value := row) (k := k) (n := cfg.connections) (by omega)
    rw [fictionet_net.iface.owned.tcp_rows_loop, ite_eq_left (by simp [same]; omega)]
    exact thenOk given (thenOk pushed (ih k' (by omega)))

/-- `tcp_rows`: `cfg.connections` closed rows, each on new vectors. -/
theorem tcp_rows_gives (cfg : fictionet_layer_tcp.memory.Config) :
    ∃ row, OnFresh cfg row ∧
      GivesWhen (fictionet_net.iface.owned.tcp_rows cfg) (TcpRowsGiven cfg) (same row cfg.connections) := by
  obtain ⟨row, on, gives⟩ := tcp_row_gives cfg
  refine ⟨row, on, ?_⟩
  have empty : alloc.vec.Vec.new VecTcpRow = same row 0#usize := by
    apply alloc.vec.Vec.ext
    simp [same]
  unfold fictionet_net.iface.owned.tcp_rows
  refine GivesWhen.of_iff ((room_gives VecTcpRow cfg.connections).next rfl
    (Q := cfg.connections.val ≠ 0 → TcpRowGiven cfg) (y := same row cfg.connections) ?_)
    ⟨fun ⟨table, row⟩ => ⟨table, row⟩, fun given => ⟨given.table, given.row⟩⟩
  simp only [empty]
  rcases gives with ⟨given, run⟩ | ⟨refused, run⟩
  · refine .inl ⟨fun _ => given, thenOk (loop_fills run cfg.connections.val 0#usize (by simp)) (ite_eq_left (same_vec_len _ _))⟩
  · by_cases none_asked : cfg.connections.val = 0
    · obtain zero : 0#usize = cfg.connections := UScalar.eq_of_val_eq none_asked.symm
      refine .inl ⟨fun some_asked => absurd none_asked some_asked, ?_⟩
      rw [fictionet_net.iface.owned.tcp_rows_loop, ite_eq_right (by simp [same, none_asked]), bind_ok, ← zero]
      exact ite_eq_left (same_vec_len _ _)
    · refine .inr ⟨fun row => refused (row none_asked), ?_⟩
      rw [fictionet_net.iface.owned.tcp_rows_loop, ite_eq_left (by simp [same]; omega)]
      refine thenOk (thenOk run rfl) (ite_eq_right fun full => none_asked ?_)
      rw [← full, same_vec_len]
      rfl

end NetCalls
