import NetProofs.Lemmas.Calls.HeapVec
import StackProofs.Lemmas.OwnedUdpNew
import UdpLayer.Top.Clone
import UdpLayer.Top.QueueNew

/-! # `udp_rows`: the UDP rows of a new network on the heap

The one place the bodies of `queue`, `unbound`, `udp_row`, `udp_rows` and its
loop are opened. -/

open Aeneas Aeneas.Std Result
open SameVec StackEffect

set_option autoImplicit false

namespace NetCalls

/-- The allocator gives one queue its entries and octets. -/
structure QueueGiven (cfg : fictionet_layer_udp.memory.Config) : Prop where
  entries : Gives fictionet_layer_udp.Meta cfg.entries
  payload : Gives U8 cfg.payload_bytes

/-- The allocator gives the UDP rows: the table, and each row's queues when there is a row. -/
structure UdpRowsGiven (cfg : fictionet_layer_udp.memory.Config) : Prop where
  table : Gives VecUdpRow cfg.sockets
  row : cfg.sockets.val ≠ 0 → QueueGiven cfg

/-- `queue`: an empty queue on new vectors. -/
private theorem queue_gives (cfg : fictionet_layer_udp.memory.Config) :
    GivesWhen (fictionet_net.iface.owned.queue cfg) (QueueGiven cfg) (emptyQueue cfg) := by
  unfold fictionet_net.iface.owned.queue
  exact GivesWhen.of_iff
    ((places_gives UdpClone.meta_copies cfg.entries _).next rfl
      ((places_gives (fun _ => rfl) cfg.payload_bytes 0#u8).last rfl
        (thenOk (UdpLayerTop.queue_new_eq _ _ _ _ _ _) rfl)))
    ⟨fun ⟨entries, payload⟩ => ⟨entries, payload⟩, fun given => ⟨given.entries, given.payload⟩⟩

/-- `udp_row`: an unbound row on new vectors. -/
private theorem udp_row_gives (cfg : fictionet_layer_udp.memory.Config) :
    GivesWhen (fictionet_net.iface.owned.udp_row cfg) (QueueGiven cfg) (emptySocket cfg) := by
  unfold fictionet_net.iface.owned.udp_row
  refine (queue_gives cfg).last rfl ?_
  simp only [fictionet_net.iface.build.unbound, bind_ok]
  rfl

variable {cfg : fictionet_layer_udp.memory.Config} {row : VecUdpRow}

/-- The loop fills the table when the allocator gives each row its vectors. -/
private theorem loop_fills (given : fictionet_net.iface.owned.udp_row cfg = ok (some row)) (left : Nat) :
    ∀ k : Usize, k.val + left = cfg.sockets.val →
      fictionet_net.iface.owned.udp_rows_loop cfg.sockets cfg.entries cfg.payload_bytes (same row k) =
        ok (same row cfg.sockets) := by
  induction left with
  | zero =>
    intro k full
    obtain rfl : k = cfg.sockets := UScalar.eq_of_val_eq full
    rw [fictionet_net.iface.owned.udp_rows_loop, ite_eq_right (by simp [same])]
  | succ left ih =>
    intro k some_left
    obtain ⟨k', one, pushed⟩ := push_same (value := row) (k := k) (n := cfg.sockets) (by omega)
    rw [fictionet_net.iface.owned.udp_rows_loop, ite_eq_left (by simp [same]; omega)]
    exact thenOk given (thenOk pushed (ih k' (by omega)))

/-- `udp_rows`: `cfg.sockets` unbound rows, each on new vectors. -/
theorem udp_rows_gives (cfg : fictionet_layer_udp.memory.Config) :
    GivesWhen (fictionet_net.iface.owned.udp_rows cfg) (UdpRowsGiven cfg) (same (emptySocket cfg) cfg.sockets) := by
  have empty : alloc.vec.Vec.new VecUdpRow = same (emptySocket cfg) 0#usize := by
    apply alloc.vec.Vec.ext
    simp [same]
  unfold fictionet_net.iface.owned.udp_rows
  refine GivesWhen.of_iff ((room_gives VecUdpRow cfg.sockets).next rfl
    (Q := cfg.sockets.val ≠ 0 → QueueGiven cfg) (y := same (emptySocket cfg) cfg.sockets) ?_)
    ⟨fun ⟨table, row⟩ => ⟨table, row⟩, fun given => ⟨given.table, given.row⟩⟩
  simp only [empty]
  rcases udp_row_gives cfg with ⟨given, run⟩ | ⟨refused, run⟩
  · refine .inl ⟨fun _ => given, thenOk (loop_fills run cfg.sockets.val 0#usize (by simp)) (ite_eq_left (same_vec_len _ _))⟩
  · by_cases none_asked : cfg.sockets.val = 0
    · obtain zero : 0#usize = cfg.sockets := UScalar.eq_of_val_eq none_asked.symm
      refine .inl ⟨fun some_asked => absurd none_asked some_asked, ?_⟩
      rw [fictionet_net.iface.owned.udp_rows_loop, ite_eq_right (by simp [same, none_asked]), bind_ok, ← zero]
      exact ite_eq_left (same_vec_len _ _)
    · refine .inr ⟨fun row => refused (row none_asked), ?_⟩
      rw [fictionet_net.iface.owned.udp_rows_loop, ite_eq_left (by simp [same]; omega)]
      refine thenOk (thenOk run rfl) (ite_eq_right fun full => none_asked ?_)
      rw [← full, same_vec_len]
      rfl

end NetCalls
