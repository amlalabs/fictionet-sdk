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
Then one row takes the segment, or the ICMP error. `ArriveSteps mem alone key micros now Ready Taken` says that
`Ready` holds over each step before and `Taken` over the last one. Then `Taken` holds of every row over the whole call
(`ArriveSteps.arrive`). `TransportSteps` leaves out the ICMP error. `SegmentSteps` has the writes that follow the timers,
where a row at a place of `At` takes the segment, and opens connections for the pairs `opens`. Where a step needs a host that
sends no cookies and holds a connection in one row, `alone` is what gives that. `key`, `micros` and `now` are what the host
shows the segment. The rows are held as they were by `RowsKept.of_arrive`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

structure SegmentSteps (mem : memory.Memory M Bf Rn Rw Ow) (alone : Prop) (key : Array U8 32#usize) (micros now : U64)
    (At : Usize → Prop) (opens : conn.Ends → Prop) (Ready Taken : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop)
    (Text : arrive.Seg → Prop := fun _ => True) : Prop extends RowSteps Ready where
  weaken : ∀ {i a b}, Ready i a b → Taken i a b
  after : ∀ {i a b c}, Ready i a b → Taken i b c → Taken i a c
  /-- A listener takes the connection of a cookie. -/
  seated : ∀ {i row next}, ¬ alone → At i → SameHolder row next opens → row.incarnation.state = .Listen →
    next.incarnation.state = .SynReceived → next.incarnation.isn = .Seated → Ready i row next
  /-- TIME-WAIT hands its place over. -/
  ended : ∀ {i row next}, SameHolder row next → next.incarnation.state = .Closed → next.reset = row.reset → Ready i row next
  segment : ∀ {i row next last decoded text bytes network src dst ce tw mtu reply floor}, At i → Text text →
    SameHolder row last opens →
    (alone → row.incarnation.state = .SynReceived →
      ∃ old, TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst old now row) →
    arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row key micros decoded text bytes network src dst ce tw now mtu = ok (reply, next) →
    settle_taken_syn mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      next row.incarnation.state floor key micros now = ok last → Taken i row last

/-- The steps for a segment. -/
structure TransportSteps (mem : memory.Memory M Bf Rn Rw Ow) (alone : Prop) (key : Array U8 32#usize) (micros now : U64)
    (Ready Taken : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop)
    (At : Usize → Prop := fun _ => True) (opens : conn.Ends → Prop := fun _ => True) : Prop
    extends SegmentSteps mem alone key micros now At opens Ready Taken where
  clocked : ∀ {i} {row : conn.Conn Bf Rn} {now : U64}, row.now.val ≤ now.val → Ready i row { row with now }
  ticked : ∀ {i row next}, output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok next → Ready i row next
  /-- A row's reset goes to the host before a SYN of its pair is answered. -/
  flushed : ∀ i row, Ready i row (TcpLayerFlushRowReset.flushed row)
  /-- The segment that `take_predicted` answers. -/
  predicted : ∀ {before after : Tcp M Bf Rn Rw Ow} {i bytes seq ack w3 w4 offset header flags window now answer},
    RowsKept mem before after →
    Tcp.take_predicted mem before i bytes seq ack w3 w4 offset header flags window now = ok (some answer, after) →
    RowsRel mem Taken before after

/-- The steps for a segment, a path probe or an ICMP error. -/
structure ArriveSteps (mem : memory.Memory M Bf Rn Rw Ow) (alone : Prop) (key : Array U8 32#usize) (micros now : U64)
    (Ready Taken : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop)
    (At : Usize → Prop := fun _ => True) (opens : conn.Ends → Prop := fun _ => True) : Prop
    extends TransportSteps mem alone key micros now Ready Taken At opens where
  /-- An ICMP error, after which the row may be closed or back in LISTEN. -/
  reported : ∀ {i row next last message v6 quoted total ihl effect}, SameHolder row last →
    icmp.Conn.icmp_error_with_quote mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row message v6 quoted total ihl = ok (effect, next) → (effect ≠ .Abort → last = next) →
    (effect = .Abort → last.incarnation.state = .Closed ∨ last.incarnation.state = .Listen) → Taken i row last

namespace SegmentSteps

variable {alone : Prop} {key : Array U8 32#usize} {micros now : U64} {At : Usize → Prop} {opens : conn.Ends → Prop}
  {Ready Taken : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop} {Text : arrive.Seg → Prop}
      {origin before after : Tcp M Bf Rn Rw Ow}

/-- The steps where fewer places take the segment, and open fewer pairs. -/
theorem mono {Here : Usize → Prop} {pairs : conn.Ends → Prop}
    (steps : SegmentSteps mem alone key micros now At opens Ready Taken Text)
    (at_ : ∀ i, Here i → At i) (sub : ∀ ends, pairs ends → opens ends) :
    SegmentSteps mem alone key micros now Here pairs Ready Taken Text :=
  { steps with
    seated := fun lone here same => steps.seated lone (at_ _ here) (same.mono sub)
    segment := fun here text same => steps.segment (at_ _ here) text (same.mono sub) }

theorem then_taken (steps : SegmentSteps mem alone key micros now At opens Ready Taken Text)
    (held : RowsRel mem Ready origin before)
    (step : RowsRel mem Taken before after) : RowsRel mem Taken origin after :=
  held.comp step fun _ _ _ _ => steps.after

/-- The rows stay after the segment. -/
theorem taken_rows (held : RowsRel mem Taken origin before) (same : after.rows = before.rows) :
    RowsRel mem Taken origin after :=
  held.comp (.of_rows (R := fun _ => Eq) (fun _ _ => rfl) same) fun _ _ _ _ taken same => same ▸ taken

theorem write (steps : SegmentSteps mem alone key micros now At opens Ready Taken Text) (laws : TcpStorageLaws mem) {at_ : Usize}
    {old row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} (held : RowsRel mem Ready origin before)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ = ok (some old, back))
    (written : after.rows = back (some row)) (one : Taken at_ old row) : RowsRel mem Taken origin after :=
  steps.then_taken held (.of_write laws select written (fun i row => steps.weaken (steps.refl i row)) one)

/-- No row takes the segment. -/
theorem none_taken (steps : SegmentSteps mem alone key micros now At opens Ready Taken Text)
    (held : RowsRel mem Ready origin before) :
    RowsRel mem Taken origin before := held.mono fun _ _ _ => steps.weaken

end SegmentSteps

/-- The holders over the steps of `arrive`, where a place of `At` takes the segment and opens a pair of `opens`. -/
theorem ArriveSteps.holders {key : Array U8 32#usize} {micros now : U64} {At : Usize → Prop} {opens : conn.Ends → Prop} :
    ArriveSteps mem False key micros now (fun _ old row => SameHolder old row opens) (fun _ old row => SameHolder old row opens)
      At opens where
  toRowSteps := .holder
  weaken := id
  after := .trans
  clocked _ := .of_waiter (by keeps_row)
  ticked run := (SameHolder.of_waiter (TcpEffect.tick_waiter run)).mono fun _ => False.elim
  seated _ _ same _ _ _ := same
  flushed _ _ := .of_waiter (by keeps_row)
  ended same _ _ := same.mono fun _ => False.elim
  segment _ _ same _ _ _ := same
  predicted kept _ := kept.mono fun _ _ _ same => same.mono fun _ => False.elim
  reported same _ _ _ := same.mono fun _ => False.elim

/-- The holders over the steps that open no connection. -/
theorem ArriveSteps.kept {key : Array U8 32#usize} {micros now : U64} :
    ArriveSteps mem False key micros now (fun _ old row => SameHolder old row) (fun _ old row => SameHolder old row)
      (fun _ => False) fun _ => False := .holders

end TcpLayerTopJoin
