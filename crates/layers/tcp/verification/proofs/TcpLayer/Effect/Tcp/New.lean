import FictionetLayerTcp
import Library
import TcpLayer.Effect.Memory.MaxHalf

/-! # `Tcp::new`, the one place TCP's proofs read it

`Tcp.new_effect` says each answer of `Tcp::new` and when it is given
(`Tcp.NewAnswer`): a host exactly when the arenas hold what the configuration
asks for (`Tcp.NewRun`), and `none` for too few rows, for too few or too many places for owed resets, and
for buffers that do not fit. The host is `Tcp.fresh`: the reset rows, the
caller's reset queue and key, and every other field at its start value.
`Tcp.new_some` is the host's case, `Tcp.new_returns` says the call answers
whenever the storage does; both are read off `Tcp.new_effect`.

`Tcp.new_eq` states the call as the translation writes it, for the stack
proofs that still read it so. It is the only proof of the TCP layer that
unfolds `fictionet_layer_tcp.Tcp.new`; proofs of the stack still do.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type _}

/-- The host before its first call, over the row table `rows`. -/
abbrev Tcp.fresh (rows : Rw) (owed : Ow) (key : Array Std.U8 32#usize) :
    fictionet_layer_tcp.Tcp M Bf Rn Rw Ow :=
  { rows, owed, key
    owed_start := 0#usize
    owed_len := 0#usize
    owed_behind := 0#usize
    cookies := none
    cookie_sent_at := none
    cookie_ack_mtu := 0#u32
    generation := 0#u64
    turn := 0#usize
    prepared := .Nothing
    built := output.Built.NONE
    reports_owed := false
    advice_owed := false
    too_big := none
    device_mtu := 0#u32
    micros := 0#u64
    deferred_mask := 0#u8
    deferred_at := seq.FAR
    text_untimed := false
    clock := 0#u64
    flows := Array.repeat 256#usize (Array.repeat 4#usize FLOW_NONE) }

/-- What the arenas must hold for `Tcp::new` to answer the host `s`. -/
structure Tcp.NewRun (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config)
    (arenas : memory.Arenas M Bf Rn Rw Ow) (key : Array Std.U8 32#usize)
    (s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) : Prop where
  rows_enough : ∃ count, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok count ∧
    config.connections ≤ count
  owed_enough : ∃ owed, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref arenas.owed = ok owed ∧
    config.resets ≤ Slice.len owed ∧ Slice.len owed ≠ 0#usize ∧ Slice.len owed ≤ maxHalf
  buffers : memory.buffers_fit mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
    arenas.rows = ok true
  rows : ∃ rows, memory.reset_rows mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
    arenas.rows = ok rows ∧ s = Tcp.fresh rows arenas.owed key

/-- `Tcp::new` as the translation writes it. -/
theorem Tcp.new_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (config : memory.Config)
  (arenas : memory.Arenas M Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed) (key : Array Std.U8 32#usize) :
    fictionet_layer_tcp.Tcp.new memoryMemoryInst config arenas key =
      ((do
        let i ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
            arenas.rows
        if i < config.connections
        then ok none
        else
          let s ←
            memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref
              arenas.owed
          let owed := Slice.len s
          let i1 ← memory.MAX_HALF
          if ((owed < config.resets) || (owed = 0#usize)) || (owed > i1)
          then ok none
          else
            let b ←
              memory.buffers_fit
                memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
                arenas.rows
            if b
            then
              let t ←
                memory.reset_rows
                  memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                  memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                  memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
                  arenas.rows
              let a := Array.repeat 4#usize FLOW_NONE
              let a1 := Array.repeat 256#usize a
              ok (some
                {
                  rows := t,
                  owed := arenas.owed,
                  owed_start := 0#usize,
                  owed_len := 0#usize,
                  owed_behind := 0#usize,
                  key,
                  cookies := none,
                  cookie_sent_at := none,
                  cookie_ack_mtu := 0#u32,
                  generation := 0#u64,
                  turn := 0#usize,
                  prepared := Prepared.Nothing,
                  built := output.Built.NONE,
                  reports_owed := false,
                  advice_owed := false,
                  too_big := none,
                  device_mtu := 0#u32,
                  micros := 0#u64,
                  deferred_mask := 0#u8,
                  deferred_at := seq.FAR,
                  text_untimed := false,
                  clock := 0#u64,
                  flows := a1
                })
            else ok none
      ) : Result (Option (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

/-- What `Tcp::new` answers. -/
inductive Tcp.NewAnswer (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config)
    (arenas : memory.Arenas M Bf Rn Rw Ow) (key : Array Std.U8 32#usize) :
    Option (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) → Prop
  | host {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} (run : Tcp.NewRun mem config arenas key s) :
      NewAnswer mem config arenas key (some s)
  | few_rows {count : Usize} (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok count)
      (few : count < config.connections) :
      NewAnswer mem config arenas key none
  | owed_places {count : Usize} {owed : Slice Owed} (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok count)
      (enough : config.connections ≤ count)
      (read : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref arenas.owed = ok owed)
      (refused : Slice.len owed < config.resets ∨ Slice.len owed = 0#usize ∨
        maxHalf < Slice.len owed) :
      NewAnswer mem config arenas key none
  | buffers {count : Usize} {owed : Slice Owed} (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok count)
      (enough : config.connections ≤ count)
      (read : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref arenas.owed = ok owed)
      (owed_need : config.resets ≤ Slice.len owed) (owed_some : Slice.len owed ≠ 0#usize)
      (owed_le : Slice.len owed ≤ maxHalf)
      (refused : memory.buffers_fit mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        arenas.rows = ok false) :
      NewAnswer mem config arenas key none

/-- `Tcp::new` answers exactly what `Tcp.NewAnswer` says, with a host or without one. -/
theorem Tcp.new_effect (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config)
    (arenas : memory.Arenas M Bf Rn Rw Ow) (key : Array Std.U8 32#usize)
    (answer : Option (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)) :
    fictionet_layer_tcp.Tcp.new mem config arenas key = ok answer ↔
      Tcp.NewAnswer mem config arenas key answer := by
  rw [Tcp.new_eq]
  simp only [max_half_eq, bind_ok]
  constructor
  · intro run
    obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
    split at run
    · rename_i few
      obtain rfl := Library.ok_inj run
      exact .few_rows counted few
    rename_i enough
    obtain ⟨owed, read, run⟩ := Library.bind_ok_inv run
    split at run
    · rename_i refused
      simp only [gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at refused
      obtain rfl := Library.ok_inj run
      exact .owed_places counted (not_lt.mp enough) read refused
    rename_i fits
    simp only [gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at fits
    obtain ⟨b, buffers, run⟩ := Library.bind_ok_inv run
    cases b
    · obtain rfl := Library.ok_inj run
      exact .buffers counted (not_lt.mp enough) read fits.1.1 fits.1.2 fits.2 buffers
    obtain ⟨rows, reset, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact .host ⟨⟨count, counted, not_lt.mp enough⟩,
      ⟨owed, read, fits.1.1, fits.1.2, fits.2⟩, buffers, ⟨rows, reset, rfl⟩⟩
  · intro answered
    cases answered with
    | host run =>
      obtain ⟨⟨count, counted, enough⟩, ⟨owed, read, owedNeed, owedPos, owedLe⟩,
        buffers, ⟨rows, reset, rfl⟩⟩ := run
      simp only [bind_ok, gt_iff_lt, counted, not_lt.mpr enough, read,
        not_lt.mpr owedNeed, owedPos, not_lt.mpr owedLe, buffers, reset, decide_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]
    | few_rows counted few =>
      simp only [bind_ok, gt_iff_lt, counted, few, ↓reduceIte]
    | owed_places counted enough read refused =>
      simp only [bind_ok, gt_iff_lt, counted, not_lt.mpr enough, read, ↓reduceIte]
      exact ite_eq_left (by simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using refused)
    | buffers counted enough read owedNeed owedPos owedLe refused =>
      simp only [bind_ok, gt_iff_lt, counted, not_lt.mpr enough, read,
        not_lt.mpr owedNeed, owedPos, not_lt.mpr owedLe, refused, decide_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]

/-- `Tcp::new` answers a host exactly when the arenas hold what the configuration asks for. -/
theorem Tcp.new_some (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config)
    (arenas : memory.Arenas M Bf Rn Rw Ow) (key : Array Std.U8 32#usize)
    (s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) :
    fictionet_layer_tcp.Tcp.new mem config arenas key = ok (some s) ↔
      Tcp.NewRun mem config arenas key s := by
  rw [Tcp.new_effect]
  exact ⟨fun answered => by cases answered with | host run => exact run, .host⟩

/-- `Tcp::new` answers, with a host or with none, when the storage answers what it asks. -/
theorem Tcp.new_returns {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config}
    {arenas : memory.Arenas M Bf Rn Rw Ow} (key : Array Std.U8 32#usize) {count : Usize}
    {owed : Slice Owed} {fits : Bool} {rows : Rw}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok count)
    (read : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref arenas.owed = ok owed)
    (checked : memory.buffers_fit mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      arenas.rows = ok fits)
    (reset : memory.reset_rows mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      arenas.rows = ok rows) :
    ∃ answer, fictionet_layer_tcp.Tcp.new mem config arenas key = ok answer := by
  suffices ∃ answer, Tcp.NewAnswer mem config arenas key answer from
    this.imp fun answer => (Tcp.new_effect mem config arenas key answer).mpr
  rcases lt_or_ge count config.connections with few | enough
  · exact ⟨_, .few_rows counted few⟩
  rcases lt_or_ge (Slice.len owed) config.resets with few | need
  · exact ⟨_, .owed_places counted enough read (.inl few)⟩
  by_cases zero : Slice.len owed = 0#usize
  · exact ⟨_, .owed_places counted enough read (.inr (.inl zero))⟩
  rcases lt_or_ge maxHalf (Slice.len owed) with over | most
  · exact ⟨_, .owed_places counted enough read (.inr (.inr over))⟩
  cases fits with
  | false => exact ⟨_, .buffers counted enough read need zero most checked⟩
  | true =>
    exact ⟨_, .host ⟨⟨count, counted, enough⟩, ⟨owed, read, need, zero, most⟩, checked,
      ⟨rows, reset, rfl⟩⟩⟩

end TcpEffect
