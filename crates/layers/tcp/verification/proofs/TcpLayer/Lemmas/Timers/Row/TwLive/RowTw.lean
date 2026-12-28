import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Lemmas.Timers.Quiet.QuietRowWfOfRel
import TcpLayer.Lemmas.Timers.Quiet.TickQuietTimers
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.ProbePast
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Tick.TwLive

/-! # The timers of a row a pull offers (`RowTw`)

A pull ticks each row it offers, unless the row's wake has not come or the row was put off at the same time. In each
case the timers of the row it then plans run out after that time. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersQuiet (tick_quiet_timers quietRowWf_of_rel)

set_option autoImplicit false

namespace TcpLayerTopTimersRowTwLive

/-- What the walk reads of a row of the loop-start state at the prepare's clock
`eff`: the wake is no later than the deadlines (`timers_wake_eq`), a
deferred row has them past `eff` (`deferred_timers`, with `deferred_at = eff` after
`maybe_clear_deferred`), and a tick at `eff` leaves them past it. -/
def RowTw {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (eff : U64) (r : conn.Conn B E) : Prop :=
  (r.incarnation.timers.wake.val ≤ r.incarnation.timers.time_wait.val ∧
    r.incarnation.timers.wake.val ≤ r.incarnation.timers.retransmit.val ∧
    r.incarnation.timers.wake.val ≤ r.incarnation.timers.persist.val) ∧
  ((r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → TimersPast eff r) ∧
  (TcpEffect.TickRuns r eff →
    TcpLayerTier1.offerWakeActive r = true → r.incarnation.timers.wake.val ≤ eff.val →
    (∃ r1, output.Conn.tick bR bM eR eM r eff = ok r1) ∧
    ∀ r1, output.Conn.tick bR bM eR eM r eff = ok r1 → TimersPast eff r1)

/-- The persist timer of a row whose wake has not come runs out after `eff`. -/
theorem RowTw.probe_of_early {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {eff : U64} {r : conn.Conn B E} (tw : RowTw bR bM eR eM eff r) (before : eff.val < seq.FAR.val)
    (early : ¬ (r.timers.wake.val ≤ eff.val ∧ TcpLayerTier1.offerWakeActive r = true)) : ProbePast eff r :=
  .of_later (Nat.lt_of_not_le fun over =>
    have come := tw.1.2.2.trans over
    early ⟨come, TcpLayerTier1.offerWakeActive_of_finite (come.trans_lt before)⟩)

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `RowTw` of every row of a host with the invariants, at a clock `eff` at or past
its own, when a deferral is at `eff`. -/
theorem rowTw_of_rel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (eff : U64)
    (le : s.clock.val ≤ eff.val) (before : eff.val < seq.FAR.val)
    (hda : s.deferred_mask ≠ 0#u8 → s.deferred_at = eff)
    (j : Usize) (r : conn.Conn Bf Rn) (hslot : SlotSome mem s j r) :
    RowTw mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst eff r := by
  obtain ⟨cs, _, rows, nb, due⟩ := rel.witness
  have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  refine ⟨?_, fun hbit => ?_, fun hbit hwf hle => ?_⟩
  · have hw := nb.timers_wake_eq j r hslot
    change r.incarnation.timers.wake.val = _ at hw
    rw [hw]
    dsimp only [conn.Conn.timers]
    omega
  · have hlive : r.state ≠ .Closed := fun h0 => hbit ((rows.slot_wf j r hslot).closed h0).2.2
    have hd := rel.host_queue.deferred_timers j r hslot hlive hbit
    have hm : s.deferred_mask ≠ 0#u8 := fun h0 => by
      apply rel.host_queue.deferred_rows_sync ⟨j, r, hslot, hlive, hbit⟩
      rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
    rw [hda hm] at hd
    exact hd
  · have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows nb due hslot
    have due' : TcpLayerTopTimersTickEarly.TickDue r eff :=
      (TcpLayerTopTimersProgress.offerWakeDue_cases hle hwf).imp id Or.inr
    have hft := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv due'
    have prem := TcpLayerTopTimersTickCloseRow.tick_premises inv hft
    refine ⟨TcpLayerTopTimersTickRelCalm.output_tick_exists _ _ _ _ eff inv hft, fun r1 ht => ?_⟩
    have quiet := tick_quiet_timers _ _ _ _ (runsLaw laws) s.clock eff r r1 (quietRowWf_of_rel rel hslot) le hbit ht
    refine ⟨fun _ => (quiet.2.1 before).1, TcpLayerTopTimersTickTwLive.tick_tw_live _ _ _ _ r r1 eff prem (fun htw => ?_) ht,
      TcpEffect.tick_probePast ht before ?_ fun four => Nat.zero_lt_of_lt (quiet.2.2.1 four)⟩
    swap
    · rw [nb.timers_wake_eq j r hslot]
      omega
    have hfr := (rows.slot_wf j r hslot).connected
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc, _, hrm, _⟩ := hfr hft
    exact hrm.tw_retransmit_clear htw

end TcpLayerTopTimersRowTwLive
