import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Lemmas.Close.Arrive.Closing.Tick
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.PreludeStep
import TcpLayer.Lemmas.RowsInvPlus.Host.TickEnds
import TcpLayer.Lemmas.Timers.Tick.Calm.Main
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Ecn.Main

/-! # A row after a tick that kept its connection

Its timers are settled: a second tick at the same time changes nothing. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveClosingTick (Settled TickPremises)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusHost

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : RowPlaces} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {i : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
  {reports advice : Bool}

/-- The states after both SYNs in which a timer that ends the connection is its only end. -/
def IsLiveState (state : conn.State) : Prop :=
  IsOpenDataState state ∨ state = .Closing ∨ state = .LastAck

theorem IsLiveState.four {state : conn.State} (live : IsLiveState state) : HasFourTuple state := by
  cases state <;> first | trivial | exact live.elim False.elim nofun

theorem isLiveState_of_four {state : conn.State} (four : HasFourTuple state) (open_ : state ≠ .TimeWait)
    (opened : ¬ (state = .SynSent ∨ state = .SynReceived)) : IsLiveState state := by
  cases state <;> simp_all [IsLiveState, IsOpenDataState, HasFourTuple]

/-- The row holds a connection that a segment still reaches after its next tick. -/
structure Lives (row : conn.Conn Bf Rn) (now : U64) : Prop where
  state : IsLiveState row.state
  clock : row.now = now
  settled : Settled row now
  quiet : IsOpenDataState row.state →
    TcpLayerTopTimersTickRto.KaQuiet row now ∧ TcpEffect.isFinWait2Due row now ≠ true

/-- The timers of the row that are due at `now` ran: they change nothing when they run once more. -/
def TickFixed (mem : memory.Memory M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (now : U64) : Prop :=
  ∀ ⦃time next⦄, time.val ≤ now.val → TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := time } now next → next = { row with now }

private theorem clock_of_le {time : U64} (le : time.val ≤ now.val) : (if now > time then now else time) = now := by
  split
  · rfl
  · exact UScalar.eq_of_val_eq (by scalar_tac)

/-- No timer of the row is due. -/
theorem TickFixed.of_early (early : ¬ TcpLayerTopTimersTickEarly.TickDue row now) : TickFixed mem row now := by
  intro _ _ le run
  dsimp only [TcpLayerTickRowForTake.TickRun] at run
  rw [clock_of_le le, ite_eq_right fun due => early (due.imp_right .inr)] at run
  exact run

theorem Lives.fixed (lives : Lives row now) (premises : TickPremises row) : TickFixed mem row now := by
  obtain ⟨state, rfl, settled, quiet⟩ := lives
  have fixed : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row row.now = ok row :=
    state.elim
      (fun open_ => TcpLayerTopDataArriveDueKeep.tick_settled_open _ _ _ _ row _ premises open_ rfl settled (quiet open_))
      fun closing => TcpLayerTopCloseArriveClosingTick.tick_settled _ _ _ _ row _ premises closing rfl settled
  intro _ _ le run
  dsimp only [TcpLayerTickRowForTake.TickRun] at run
  rw [clock_of_le le] at run
  split at run
  · exact Library.ok_inj (run.symm.trans fixed)
  · exact run

/-- The next tick does not end the connection. -/
theorem Lives.stays (lives : Lives row now) (premises : TickPremises row) : ¬ TickEnds mem row now := by
  have state := lives.state
  rintro (waits | ⟨row1, closed, run⟩)
  · rw [waits] at state
    exact state.elim id nofun
  · obtain rfl := lives.fixed premises (lives.clock ▸ le_rfl) run
    rw [show row.state = _ from closed] at state
    exact state.elim id nofun

/-- The reset of an older connection that goes to the queue leaves the row's connection as it was. -/
theorem Lives.flushed (lives : Lives row now) : Lives (TcpLayerFlushRowReset.flushed row) now where
  state := lives.state
  clock := lives.clock
  settled := by
    refine ⟨?_, lives.settled.2⟩
    have state := lives.state
    have open_ : TcpLayerTickRowForTake.stateClosed row.incarnation.state = false := by
      cases is : row.incarnation.state <;> first
        | rfl
        | (rw [show row.state = _ from is] at state; exact state.elim False.elim nofun)
    change (if _ then false else row.owes) = true
    rw [open_]
    exact lives.settled.1
  quiet := lives.quiet

/-- A due tick that keeps the state of the row leaves it live. -/
theorem lives_of_tick
    (inv : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l now reports advice i row)
    (state : IsLiveState row.state) (due : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1)
    (kept : row1.state = row.state) : Lives row1 now := by
  have premises := TcpLayerTopTimersTickCloseRow.tick_premises inv state.four
  rcases state with open_ | closing
  · obtain ⟨clock, settled, quiet⟩ := TcpLayerTopDataArriveDueKeep.tick_settles_open _ _ _ _ row row1 now premises open_
      inv.row_now_le inv.timers_wake_eq due run kept
    exact ⟨.inl (kept ▸ open_), clock, settled, fun _ => quiet⟩
  · obtain ⟨clock, settled⟩ := TcpLayerTopCloseArriveClosingTick.tick_settles _ _ _ _ row row1 now premises closing
      inv.row_now_le inv.timers_wake_eq due run kept
    refine ⟨.inr (kept ▸ closing), clock, settled, fun open_ => ?_⟩
    rw [kept] at open_
    rcases closing with is | is <;> rw [is] at open_ <;> exact open_.elim

/-- The probe step leaves the two sockets of the row. -/
private theorem probeStep_ends {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)} {due : Prop}
    (step : TcpLayerTopTimersTickProbe.ProbeStep bR bM eR eM due row now row1) : row1.ends = row.ends := by
  cases step <;> rfl

/-- A tick whose main step logs nothing leaves the two sockets of the row. -/
theorem ends_of_plain_tick
    (inv : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l now reports advice i row)
    (four : HasFourTuple row.state) (plain : TcpLayerTopTimersTickCalm.TickPlain row now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1) :
    row1.ends = row.ends := by
  obtain ⟨main, step, probe, -⟩ := TcpLayerTopTimersTickCalm.tick_plain_main inv four rfl plain run
  exact (probeStep_ends probe).trans (TcpLayerTopTimersTickCalm.slotInv_plain_main inv four rfl step).2.2.2.1

/-- The tick that ends a hold after an echo leaves the two sockets of the row. -/
theorem ends_of_release
    (inv : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l now reports advice i row)
    (release : TcpLayerTopTimersTickEcnShape.TickEcnRelease row now) (first : row.retrans.first_handoff = .None)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1) :
    row1.ends = row.ends := by
  obtain ⟨main, ⟨_, _, _, _, _, _, kept, mask, -, -, -, rfl⟩, probe, -⟩ :=
    TcpLayerTopTimersTickEcnMain.tick_ecn_main _ _ _ _ inv rfl release first run
  obtain ⟨_, mask', -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _ _
  obtain rfl := Library.ok_inj (mask'.symm.trans mask)
  exact (probeStep_ends probe).trans (TcpLayerTopTimersTickCalmIdle.idleKept_fields kept).ends

end TcpLayerTopRowsInvPlusHost
