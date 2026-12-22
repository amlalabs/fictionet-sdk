import TcpLayer.Effect.Memory.BuffersFit
import TcpLayer.Effect.Memory.Layout
import TcpLayer.Effect.Memory.MaxHalf
import TcpLayer.Effect.Memory.ResetRows
import TcpLayer.Effect.Tcp.New

/-! # `Tcp::new` for a host without connections

On any storage, `Tcp::new` makes a host for no connections from an arena of no
rows and enough places for the resets it owes. The host keeps the arena's rows
as they are, owes and reports nothing, and has no device MTU
(`tcp_new_no_connections`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopStart

variable {M B E R O : Type}

theorem tcp_new_no_connections (mem : memory.Memory M B E R O) {config : memory.Config}
    {arenas : memory.Arenas M B E R O} {owed : Slice Owed} (key : Std.Array U8 32#usize)
    (connections : config.connections = 0#usize)
    (receive : config.receive_bytes.val ≤ Usize.max / 2)
    (send : config.send_bytes.val ≤ Usize.max / 2)
    (noRows : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok 0#usize)
    (owedRead : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref arenas.owed = ok owed)
    (owedSome : owed.length ≠ 0) (owedEnough : config.resets.val ≤ owed.length)
    (owedMost : owed.length ≤ Usize.max / 2) :
    ∃ host, Tcp.new mem config arenas key = ok (some host) ∧
      host.rows = arenas.rows ∧ host.device_mtu = 0#u32 ∧ host.owed_len = 0#usize ∧
      host.prepared = .Nothing ∧ host.too_big = none ∧ host.reports_owed = false ∧
      host.advice_owed = false ∧ host.deferred_mask = 0#u8 := by
  have half := TcpEffect.maxHalf_val
  have len := Slice.len_val owed
  have buffers : ((config.receive_bytes > TcpEffect.maxHalf) ||
      (config.send_bytes > TcpEffect.maxHalf)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨fun h => by have : TcpEffect.maxHalf.val < config.receive_bytes.val := h; omega,
      fun h => by have : TcpEffect.maxHalf.val < config.send_bytes.val := h; omega⟩
  have rows : ¬ ((0#usize : Usize) < (TcpEffect.layoutOf config).rows) := by
    change ¬ ((0#usize : Usize) < config.connections)
    rw [connections]; decide
  have places : (((Slice.len owed < (TcpEffect.layoutOf config).owed) || (Slice.len owed = 0#usize)) ||
      (Slice.len owed > TcpEffect.maxHalf)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · have : (Slice.len owed).val < config.resets.val := h
      omega
    · have zero : (Slice.len owed).val = 0 := congrArg UScalar.val h
      omega
    · have : TcpEffect.maxHalf.val < (Slice.len owed).val := h
      omega
  have none (i : Usize) : ¬ (i < 0#usize) := fun h => absurd (show i.val < 0 from h) (Nat.not_lt_zero _)
  have fits := TcpEffect.buffers_fit_effect.mpr (.checked (count_read := noRows)
    (scan := .none (all := fun i _ below => absurd below (none i))) :
      TcpEffect.BuffersFitRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        arenas.rows (TcpEffect.layoutOf config) true)
  have resets := TcpEffect.reset_rows_effect.mpr (.reset (count_read := noRows)
    (fold := .done (past := none 0#usize)) :
      TcpEffect.ResetRowsRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        arenas.rows arenas.rows)
  rw [TcpEffect.Tcp.new_eq, TcpEffect.max_half_eq, bind_ok, TcpEffect.layout_eq, bind_ok]
  simp only [buffers, Bool.false_eq_true, ↓reduceIte, noRows, bind_ok, rows, owedRead, places, fits,
    resets]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end TcpLayerTopStart
