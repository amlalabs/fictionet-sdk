import TcpLayer.Effect.Arrive.OpenWithWaiter
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Tcp.ArriveRowWaiter
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.SettleTakenSynWaiter
import TcpLayer.Top.Join.RowSteps
import TcpLayer.Top.Join.TickedFirst

/-! # The writes `arrive` makes to a row

Before a segment reaches its row, `arrive` ticks a row, gives the resets owed for the pair of a SYN to the host, seats a
cookie's connection on a listener and ends a TIME-WAIT that hands its place over.
Then one row takes the segment, or the ICMP error. `ArriveSteps mem alone key micros now Ready Taken`
says that
`Ready` holds over each step before and `Taken` over the last one. Then `Taken` holds of every row over the whole call
(`ArriveSteps.arrive`). Where it needs a host that sends no cookies and holds a connection in one row, `alone` is what gives
that. `key`, `micros` and `now` are what the host shows the segment. The rows are held as they were by `RowsKept.of_arrive`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

structure TransportSteps (mem : memory.Memory M Bf Rn Rw Ow) (alone : Prop) (key : Array U8 32#usize) (micros now : U64)
    (Ready Taken : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop) : Prop
    extends RowSteps Ready where
  weaken : ∀ {a b}, Ready a b → Taken a b
  after : ∀ {a b c}, Ready a b → Taken b c → Taken a c
  clocked : ∀ {row : conn.Conn Bf Rn} {now : U64}, row.now.val ≤ now.val → Ready row { row with now }
  ticked : ∀ {row next}, output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok next → Ready row next
  /-- A listener takes the connection of a cookie. -/
  seated : ∀ {row next}, ¬ alone → SameHolder row next → row.incarnation.state = .Listen →
    next.incarnation.state = .SynReceived → Ready row next
  /-- A row's reset goes to the host before a SYN of its pair is answered. -/
  flushed : ∀ row, Ready row (TcpLayerFlushRowReset.flushed row)
  /-- TIME-WAIT hands its place over. -/
  ended : ∀ {row next}, SameHolder row next → next.incarnation.state = .Closed → Ready row next
  segment : ∀ {row next last decoded text bytes network src dst ce tw mtu reply floor},
    SameHolder row last →
    (alone → row.incarnation.state = .SynReceived →
      ∃ old, TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst old now row) →
    arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row key micros decoded text bytes network src dst ce tw now mtu = ok (reply, next) →
    settle_taken_syn mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      next row.incarnation.state floor key micros now = ok last → Taken row last
  /-- The segment that `take_predicted` answers. -/
  predicted : ∀ {before after : Tcp M Bf Rn Rw Ow} {i bytes seq ack w3 w4 offset header flags window now answer},
    RowsKept mem before after →
    Tcp.take_predicted mem before i bytes seq ack w3 w4 offset header flags window now = ok (some answer, after) →
    RowsRel mem (fun _ => Taken) before after

/-- Steps for a segment, a path probe or an ICMP report. -/
structure ArriveSteps (mem : memory.Memory M Bf Rn Rw Ow) (alone : Prop) (key : Array U8 32#usize) (micros now : U64)
    (Ready Taken : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop) : Prop
    extends TransportSteps mem alone key micros now Ready Taken where
  /-- An ICMP error, after which the row may be closed or back in LISTEN. -/
  reported : ∀ {row next last message v6 quoted total ihl effect}, SameHolder row last →
    icmp.Conn.icmp_error_with_quote mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row message v6 quoted total ihl = ok (effect, next) → (effect ≠ .Abort → last = next) →
    (effect = .Abort → last.incarnation.state = .Closed ∨ last.incarnation.state = .Listen) → Taken row last

namespace TransportSteps

variable {alone : Prop} {key : Array U8 32#usize} {micros now : U64} {Ready Taken : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}
  {origin before after : Tcp M Bf Rn Rw Ow}

theorem then_taken (steps : TransportSteps mem alone key micros now Ready Taken) (held : RowsRel mem (fun _ => Ready) origin before)
    (step : RowsRel mem (fun _ => Taken) before after) : RowsRel mem (fun _ => Taken) origin after :=
  held.comp step fun _ _ _ _ => steps.after

/-- The rows stay after the segment. -/
theorem taken_rows (held : RowsRel mem (fun _ => Taken) origin before) (same : after.rows = before.rows) :
    RowsRel mem (fun _ => Taken) origin after :=
  held.comp (.of_rows (R := fun _ => Eq) (fun _ _ => rfl) same) fun _ _ _ _ taken same => same ▸ taken

theorem write (steps : TransportSteps mem alone key micros now Ready Taken) (laws : TcpStorageLaws mem) {at_ : Usize}
    {old row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (held : RowsRel mem (fun _ => Ready) origin before)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ = ok (some old, back))
    (written : after.rows = back (some row)) (one : Taken old row) : RowsRel mem (fun _ => Taken) origin after :=
  steps.then_taken held (.of_write laws select written (fun _ row => steps.weaken (steps.refl row)) one)

/-- No row takes the segment. -/
theorem none_taken (steps : TransportSteps mem alone key micros now Ready Taken) (held : RowsRel mem (fun _ => Ready) origin before) :
    RowsRel mem (fun _ => Taken) origin before := held.mono fun _ _ _ => steps.weaken

end TransportSteps

/-- The holders over the steps of `arrive`. -/
theorem ArriveSteps.holders {key : Array U8 32#usize} {micros now : U64} :
    ArriveSteps mem False key micros now SameHolder SameHolder where
  toRowSteps := .holder
  weaken := id
  after := .trans
  clocked _ := .of_waiter (by keeps_row)
  ticked run := .of_waiter (TcpEffect.tick_waiter run)
  seated _ same _ _ := same
  flushed _ := .of_waiter (by keeps_row)
  ended same _ := same
  segment same _ _ _ := same
  predicted kept _ := kept
  reported same _ _ _ := same

end TcpLayerTopJoin
