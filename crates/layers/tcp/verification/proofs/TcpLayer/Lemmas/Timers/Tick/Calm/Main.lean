import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Probe.Step

/-! # The two steps of a plain tick

`tick_plain_main`: a tick whose main step logs nothing is that step (`PlainMain`) and then the
probe step. `tick_calm_main`: with no probe due the tick is the main step alone. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickProbe (ProbeStep ProbeReady probeStep_of_tail)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickCalm

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The persist deadline is reached on a tick that runs its timers. -/
abbrev PersistDue (row : conn.Conn Bf Rn) (now : U64) : Prop :=
  TcpEffect.tickWakeDue row now = true ∧
    (row.timers.persist.val ≤ now.val ∧ row.timers.persist.val < seq.FAR.val)

theorem tick_plain_main {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (four : HasFourTuple row.state) (clock : now = clk) (plain : TickPlain row now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok after) :
    ∃ main, PlainMain row main now ∧
      ProbeStep mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (PersistDue row now) main now after ∧
      (TcpEffect.probing main = true → PersistDue row now →
        (row.state = .TimeWait → ¬ TcpLayerTopTimersWaits.Waits row) →
        TcpLayerTopRowReads.FinPastIss row → ProbeReady main now) := by
  subst clock
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
    TcpLayerTopTimersTickCloseRow.tick_premises inv four
  have bumped : (if row.now.val < now.val then now else row.now) = now := by
    have := inv.row_now_le
    split <;> [rfl; exact UScalar.eq_of_val_eq (by omega)]
  have spec := TcpLayerTopTimersTickRto.output_tick_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row now p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  dsimp only at spec
  rw [bumped] at spec
  obtain ⟨row', ran, early, _, _, woken⟩ := spec
  obtain rfl := ok_inj (run.symm.trans ran)
  by_cases wakes : TcpEffect.tickWakeDue row now = true
  swap
  · refine ⟨_, Or.inl rfl, ?_, fun _ due => absurd due.1 wakes⟩
    rw [early ⟨wakes, plain.timeWait⟩]
    exact .none fun due => absurd due.1 wakes
  have timers := plain.timers wakes
  have open_ : IdleNoClose
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) now :=
    ⟨timers.1, timers.2.1, timers.2.2.1⟩
  obtain ⟨closed, idle, idles, _, keeps⟩ := woken ⟨wakes, plain.timeWait, plain.orphan⟩
  obtain ⟨idle', idles'⟩ := idle_due_kept_of _ _ _ _
    ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) now
    p1 p10 open_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (idles.symm.trans idles'))
  obtain ⟨kept, _⟩ := idle_due_kept _ _ _ _
    ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) idle now
    p1 p10 idles'
  have fields := idleKept_fields kept
  obtain ⟨ready, step, ack, ackAt, persist, wake, acks, persists, wakeAt, settled, probes⟩ :=
    keeps rfl
  have noRetry : ¬ (idle.timers.retransmit.val ≤ now.val ∧
      idle.timers.retransmit.val < seq.FAR.val) := by
    rw [fields.timers_retransmit]; exact timers.2.2.2
  rw [ite_eq_right noRetry] at step
  subst step
  have dueSame : (ready.timers.persist.val ≤ now.val ∧ ready.timers.persist.val < seq.FAR.val) ↔
      (row.timers.persist.val ≤ now.val ∧ row.timers.persist.val < seq.FAR.val) := by
    rw [fields.timers_persist]
  have persists : persist = seq.FAR ∧ TcpLayerNothingLeft.Stopped ready ∨ persist = ready.timers.persist := by
    split at persists
    case isTrue stops => exact .inl ⟨persists, stops.2⟩
    case isFalse => exact .inr persists
  refine ⟨_, Or.inr ⟨ready, ack, ackAt, persist, wake, kept, acks, persists, wakeAt,
      rfl⟩, probeStep_of_tail (acked := { ready with
        incarnation.ack_owed := ack, incarnation.timers := { ready.timers with ack := ackAt } })
      (fun _ opening => ?_) (fun due => dueSame.2 due.2) persists
      (fun quiet => settled fun due => quiet ⟨wakes, dueSame.1 due⟩)
      (fun due => probes (dueSame.2 due.2)), fun probing _ waits finPast => ?_⟩
  · change ready.send.una.val ≤ ready.send.iss.val
    rw [fields.send]
    exact Nat.le_of_eq (congrArg UScalar.val
      ((inv.syn_una_iss_sync four).1 (fields.state ▸ opening)))
  · have probingRow : TcpEffect.probing
        ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) =
          true := by
      rw [← probing]
      exact TcpEffect.probing_frame fields.send.symm
        (congrArg (·.len) fields.send_buffer.symm)
    obtain ⟨_, _, _, some_⟩ := TcpEffect.probing_iff_waits.mp probingRow
    refine ⟨fields.now, ?_, ?_, fields.owes, ?_⟩
    · change HasFourTuple ready.state
      rw [fields.state]; exact four
    · change ready.state ≠ .TimeWait
      rw [fields.state]
      exact fun timeWait => waits timeWait some_
    · intro _
      change ∀ at' : U64, ready.send.fin = conn.Fin.Sent at' →
        ready.send.iss.val < at'.val ∧ at'.val < ready.send.max.val
      rw [fields.send]; exact finPast four

/-- With no probe due the tick leaves the main step's row. -/
theorem tick_calm_main {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (four : HasFourTuple row.state) (clock : now = clk) (calm : TickCalm row now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok after) :
    PlainMain row after now := by
  obtain ⟨main, plain, probe, _⟩ := tick_plain_main inv four clock calm.toTickPlain run
  have quiet (due : PersistDue row now) (probing : TcpEffect.probing main = true) :
      False := by
    obtain ⟨window, empty, synced, waits⟩ := TcpEffect.probing_iff_waits.mp probing
    have send : main.incarnation.send = row.incarnation.send := by
      rcases plain with rfl | ⟨idle, _, _, _, _, kept, _, _, _, rfl⟩
      · rfl
      · exact (idleKept_fields kept).send
    have buffer : main.send_buffer = row.send_buffer := by
      rcases plain with rfl | ⟨idle, _, _, _, _, kept, _, _, _, rfl⟩
      · rfl
      · exact (idleKept_fields kept).send_buffer
    rw [send] at window empty synced
    exact calm.quiet due.1 due.2 ⟨window, empty, synced, waits.of_frame
      (by rw [buffer]) (by rw [send]) (by rw [send]) (by rw [send])⟩
  cases probe with
  | none _ => exact plain
  | early due probing | owed due probing | closed due probing => exact (quiet due probing).elim

#print axioms tick_plain_main

end TcpLayerTopTimersTickCalm
