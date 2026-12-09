import TcpLayer.Lemmas.Close.Arrive.Reopen.HandoffSelected
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.LiveStep.TakeGeneralTwDonor

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerStepClock (effNow)
open TcpLayerTopInv TcpLayerTopCloseArriveCommon TcpLayerTopCloseSpec
open TcpLayerTopTimersTickFrame (SlotUpdate)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveHandoff

private theorem user_timeout_off_in_time_wait
    {M B E R O : Type} {mem : memory.Memory M B E R O} {laws : TcpStorageLaws mem}
    {host : Tcp M B E R O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn B E}
    (timing : NotBeforeInv mem laws host cs l) (slot : SlotSome mem host i row)
    (state : row.state = .TimeWait) :
    row.user_timeout_at = seq.FAR := by
  obtain ⟨_, _, off, on, _⟩ := timing.idle_deadlines_exact i row slot
  have inactive : userTimeoutDeadline row = seq.FAR.val := by
    unfold userTimeoutDeadline
    simp [state]
  cases idle : row.idle
  · obtain ⟨_, timeout, _⟩ := off idle
    exact timeout
  · obtain ⟨_, timeout⟩ := on idle
    exact UScalar.eq_of_val_eq (timeout.trans inactive)

/-- The retained donor's read runs its own timer check at the same clock.
When its discard guard is set, the ordinary row write stores the ticked row. -/
theorem RetainedTimeWait.take_discarded
    {M B E R O : Type} {mem : memory.Memory M B E R O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize} {s : Tcp M B E R O}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {input : Bl} {i : Usize} {row : conn.Conn B E} {inc : Inc Msg}
    (frame : RetainedTimeWait mem laws config key s cs l h now input i row inc)
    (silent : TcpLayerTier1.timeWaitDonorDiscards frame.ticked frame.seg frame.offers = true) :
    ∃ final after,
      (tcpTakes mem).arrive s now input = ok (.Done, final) ∧
      SlotUpdate mem frame.stepped final i after ∧
      TwPreserved frame.ticked after (effNow frame.start now) := by
  let clock := effNow frame.start now
  let first := frame.ticked
  have state : first.state = .TimeWait := frame.preserved.state
  have notDue := frame.notDue
  rw [frame.atClock] at notDue
  have rowTime : first.now = clock := frame.preserved.now
  obtain ⟨_, _, _, keepAlive, idle, _, _⟩ :=
    timeWait_send_clean frame.reads frame.rows frame.timing frame.live state
  have userOff := user_timeout_off_in_time_wait frame.timing frame.live.slot state
  have keptIdle : ¬ (first.timers.idle.val < seq.FAR.val ∧ first.timers.idle.val ≤ clock.val) := by
    rw [idle, userOff]
    exact fun due => (Nat.lt_irrefl _ due.1).elim
  have far := frame.live.matched.tw_retransmit_clear state
  have second :
      ∃ after, (if decide (first.incarnation.timers.wake.val < seq.FAR.val ∧
          first.incarnation.timers.wake.val ≤ clock.val)
        then output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst { first with now := clock } clock
        else ok { first with now := clock }) = ok after ∧
        TwPreserved first after clock ∧ isTimeWaitDue after clock = false := by
    by_cases wake : first.incarnation.timers.wake.val < seq.FAR.val ∧
        first.incarnation.timers.wake.val ≤ clock.val
    · obtain ⟨after, tick, kept, _, _, _, future, _, _, _⟩ :=
        tick_timeWait_live_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst first clock state notDue keptIdle idle keepAlive far
      exact ⟨after, by simpa [wake] using tick, kept, future⟩
    · have same : { first with now := clock } = first := by rw [← rowTime]
      exact ⟨first, by simp [wake, same], same ▸ TwPreserved.with_clock clock first.owes state, notDue⟩
  obtain ⟨after, tickAfter, kept, future⟩ := second
  have unchangedGuard := TcpLayerTier1.timeWaitDonorDiscards_congr frame.seg frame.offers
    (kept.reopen_scope_eq state frame.seg) (kept.reopen_freshness_eq frame.seg frame.offers) kept.agreed
  have discard := unchangedGuard.trans silent
  have arrived := TcpLayerTier1.time_wait_donor_discard_silent mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst after frame.decoded frame.seg frame.bytes frame.ce frame.offers discard
  obtain ⟨final, run, written⟩ := TcpLayerTopCloseArriveTwClassify.take_general_time_wait_donor (noKey := frame.noKey) mem laws
    frame.clockRead frame.decode frame.segment frame.keep frame.find frame.tick frame.retained
    frame.live.slot state frame.preserved.now tickAfter kept.state future arrived
  exact ⟨final, after, frame.publicRun _ _ run, written, kept⟩

#print axioms RetainedTimeWait.take_discarded

end TcpLayerTopCloseArriveHandoff
