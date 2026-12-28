import FictionetLayerTcp
import Library
import TcpLayer.Effect.Memory.Layout
import TcpLayer.Effect.Memory.MaxHalf

/-! # `Tcp::new`, the one place TCP's proofs read it

`Tcp.new_effect` says each answer of `Tcp::new` and when it is given
(`Tcp.NewAnswer`): a host exactly when the arenas hold what the configuration
asks for (`Tcp.NewRun`), and `none` for a size over the half of the sequence
space, for too few rows, for too few or too many places for owed resets, and
for buffers that do not fit. The host is `Tcp.fresh`: the reset rows, the
caller's reset queue and key, the configured buffer sizes, and every other
field at its start value.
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
abbrev Tcp.fresh (config : memory.Config) (rows : Rw) (owed : Ow) (key : Array Std.U8 32#usize) :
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
    flows := Array.repeat 256#usize (Array.repeat 4#usize FLOW_NONE)
    sizes := { receive_bytes := config.receive_bytes, send_bytes := config.send_bytes } }

/-- What the arenas must hold for `Tcp::new` to answer the host `s`. -/
structure Tcp.NewRun (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config)
    (arenas : memory.Arenas M Bf Rn Rw Ow) (key : Array Std.U8 32#usize)
    (s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) : Prop where
  receive_le : config.receive_bytes ≤ maxHalf
  send_le : config.send_bytes ≤ maxHalf
  rows_enough : ∃ count, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok count ∧
    (layoutOf config).rows ≤ count
  owed_enough : ∃ owed, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref arenas.owed = ok owed ∧
    (layoutOf config).owed ≤ Slice.len owed ∧ Slice.len owed ≠ 0#usize ∧ Slice.len owed ≤ maxHalf
  buffers : memory.buffers_fit mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
    arenas.rows (layoutOf config) = ok true
  rows : ∃ rows, memory.reset_rows mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
    arenas.rows = ok rows ∧ s = Tcp.fresh config rows arenas.owed key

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
      let i ← memory.MAX_HALF
      if (config.receive_bytes > i) || (config.send_bytes > i)
      then ok none
      else
        let need ← memory.layout config
        let i1 ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
            arenas.rows
        if i1 < need.rows
        then ok none
        else
          let s ←
            memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref
              arenas.owed
          let owed := Slice.len s
          if ((owed < need.owed) || (owed = 0#usize)) || (owed > i)
          then ok none
          else
            let b ←
              memory.buffers_fit
                memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
                arenas.rows need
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
                  flows := a1,
                  sizes :=
                    {
                      receive_bytes := config.receive_bytes,
                      send_bytes := config.send_bytes
                    }
                })
            else ok none
      ) : Result (Option (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

/-- What `Tcp::new` answers. -/
inductive Tcp.NewAnswer (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config)
    (arenas : memory.Arenas M Bf Rn Rw Ow) (key : Array Std.U8 32#usize) :
    Option (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) → Prop
  | host {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} (run : Tcp.NewRun mem config arenas key s) :
      NewAnswer mem config arenas key (some s)
  | large (over : maxHalf < config.receive_bytes ∨ maxHalf < config.send_bytes) :
      NewAnswer mem config arenas key none
  | few_rows {count : Usize} (receive_le : config.receive_bytes ≤ maxHalf)
      (send_le : config.send_bytes ≤ maxHalf)
      (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok count)
      (few : count < (layoutOf config).rows) :
      NewAnswer mem config arenas key none
  | owed_places {count : Usize} {owed : Slice Owed} (receive_le : config.receive_bytes ≤ maxHalf)
      (send_le : config.send_bytes ≤ maxHalf)
      (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok count)
      (enough : (layoutOf config).rows ≤ count)
      (read : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref arenas.owed = ok owed)
      (refused : Slice.len owed < (layoutOf config).owed ∨ Slice.len owed = 0#usize ∨
        maxHalf < Slice.len owed) :
      NewAnswer mem config arenas key none
  | buffers {count : Usize} {owed : Slice Owed} (receive_le : config.receive_bytes ≤ maxHalf)
      (send_le : config.send_bytes ≤ maxHalf)
      (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok count)
      (enough : (layoutOf config).rows ≤ count)
      (read : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref arenas.owed = ok owed)
      (owed_need : (layoutOf config).owed ≤ Slice.len owed) (owed_some : Slice.len owed ≠ 0#usize)
      (owed_le : Slice.len owed ≤ maxHalf)
      (refused : memory.buffers_fit mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        arenas.rows (layoutOf config) = ok false) :
      NewAnswer mem config arenas key none

/-- `Tcp::new` answers exactly what `Tcp.NewAnswer` says, with a host or without one. -/
theorem Tcp.new_effect (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config)
    (arenas : memory.Arenas M Bf Rn Rw Ow) (key : Array Std.U8 32#usize)
    (answer : Option (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)) :
    fictionet_layer_tcp.Tcp.new mem config arenas key = ok answer ↔
      Tcp.NewAnswer mem config arenas key answer := by
  rw [Tcp.new_eq, max_half_eq, bind_ok, layout_eq]
  constructor
  · intro run
    split at run
    · rename_i over
      simp only [gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq] at over
      obtain rfl := Library.ok_inj run
      exact .large over
    rename_i small
    simp only [gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at small
    rw [bind_ok] at run
    obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
    split at run
    · rename_i few
      obtain rfl := Library.ok_inj run
      exact .few_rows small.1 small.2 counted few
    rename_i enough
    obtain ⟨owed, read, run⟩ := Library.bind_ok_inv run
    dsimp only at run
    split at run
    · rename_i refused
      simp only [gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at refused
      obtain rfl := Library.ok_inj run
      exact .owed_places small.1 small.2 counted (not_lt.mp enough) read refused
    rename_i fits
    simp only [gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at fits
    obtain ⟨b, buffers, run⟩ := Library.bind_ok_inv run
    cases b
    · obtain rfl := Library.ok_inj run
      exact .buffers small.1 small.2 counted (not_lt.mp enough) read fits.1.1 fits.1.2 fits.2 buffers
    obtain ⟨rows, reset, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact .host ⟨small.1, small.2, ⟨count, counted, not_lt.mp enough⟩,
      ⟨owed, read, fits.1.1, fits.1.2, fits.2⟩, buffers, ⟨rows, reset, rfl⟩⟩
  · intro answered
    cases answered with
    | host run =>
      obtain ⟨receive, send, ⟨count, counted, enough⟩, ⟨owed, read, owedNeed, owedPos, owedLe⟩,
        buffers, ⟨rows, reset, rfl⟩⟩ := run
      simp only [bind_ok, gt_iff_lt, not_lt.mpr receive, not_lt.mpr send, counted, not_lt.mpr enough, read,
        not_lt.mpr owedNeed, owedPos, not_lt.mpr owedLe, buffers, reset, decide_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]
    | large over =>
      exact ite_eq_left (by simpa only [gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq] using over)
    | few_rows receive send counted few =>
      simp only [bind_ok, gt_iff_lt, not_lt.mpr receive, not_lt.mpr send, counted, few, decide_false,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    | owed_places receive send counted enough read refused =>
      simp only [bind_ok, gt_iff_lt, not_lt.mpr receive, not_lt.mpr send, counted, not_lt.mpr enough, read,
        decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact ite_eq_left (by simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using refused)
    | buffers receive send counted enough read owedNeed owedPos owedLe refused =>
      simp only [bind_ok, gt_iff_lt, not_lt.mpr receive, not_lt.mpr send, counted, not_lt.mpr enough, read,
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
      arenas.rows (layoutOf config) = ok fits)
    (reset : memory.reset_rows mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      arenas.rows = ok rows) :
    ∃ answer, fictionet_layer_tcp.Tcp.new mem config arenas key = ok answer := by
  suffices ∃ answer, Tcp.NewAnswer mem config arenas key answer from
    this.imp fun answer => (Tcp.new_effect mem config arenas key answer).mpr
  rcases lt_or_ge maxHalf config.receive_bytes with over | receive
  · exact ⟨_, .large (.inl over)⟩
  rcases lt_or_ge maxHalf config.send_bytes with over | send
  · exact ⟨_, .large (.inr over)⟩
  rcases lt_or_ge count (layoutOf config).rows with few | enough
  · exact ⟨_, .few_rows receive send counted few⟩
  rcases lt_or_ge (Slice.len owed) (layoutOf config).owed with few | need
  · exact ⟨_, .owed_places receive send counted enough read (.inl few)⟩
  by_cases zero : Slice.len owed = 0#usize
  · exact ⟨_, .owed_places receive send counted enough read (.inr (.inl zero))⟩
  rcases lt_or_ge maxHalf (Slice.len owed) with over | most
  · exact ⟨_, .owed_places receive send counted enough read (.inr (.inr over))⟩
  cases fits with
  | false => exact ⟨_, .buffers receive send counted enough read need zero most checked⟩
  | true =>
    exact ⟨_, .host ⟨receive, send, ⟨count, counted, enough⟩, ⟨owed, read, need, zero, most⟩, checked,
      ⟨rows, reset, rfl⟩⟩⟩

end TcpEffect
