import TcpLayer.Lemmas.Timers.Quiet.ProgressClause4Quiet

/-! # After a `prepare` that has no segment, no row's user timeout is reached

A row that was put off by the layer below is ticked too once its user timeout is reached
(`Tcp::tick_if_not_deferred`), so this holds of every row. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLetGo

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)} {h h' : List LayerEv}

/-- The user timeout of every row lies after the time of the call, or the row has none. -/
theorem user_timeout_ahead (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (after : TcpTopRel mem laws config key cookieKey deviceMtu s' l' h')
    {at_ : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s' at_ row)
    (armed : row.incarnation.user_timeout_at.val < seq.FAR.val) :
    max s.clock.val (callTime now) < row.incarnation.user_timeout_at.val := by
  by_contra late
  have reached : row.incarnation.user_timeout_at.val ≤ max s.clock.val (callTime now) := by omega
  have ticks : TcpEffect.TickRuns row (TcpLayerStepClock.effNow s now) :=
    Or.inr ⟨by rw [TcpLayerStepClock.effNow_val]; omega, armed⟩
  obtain ⟨wake, -⟩ :=
    (TcpLayerTopTimersQuiet.prepare_none_quiet_of_tick mem now rel run at_ row slot).2 fun _ => ticks
  have far : max s.clock.val (callTime now) < seq.FAR.val := by
    have clock := rel.clock_inv.clock_lt_far
    have := seq.FAR_val
    have := U64.max_eq
    unfold callTime
    omega
  have past := wake far
  have wf := TcpLayerTopTimersQuiet.quietRowWf_of_rel after slot
  have wakes := wf.wake_eq
  have idle := wf.idle_exact.1
  omega

/-- No row's user timeout is reached at the clock the host is left with. -/
theorem no_user_timeout_reached (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (after : TcpTopRel mem laws config key cookieKey deviceMtu s' l' h')
    {at_ : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s' at_ row) :
    s'.clock.val < row.incarnation.user_timeout_at.val := by
  by_contra reached
  obtain ⟨_, -, before, -⟩ := rel.witness
  obtain ⟨count, counted, -⟩ := before.count_ok
  obtain ⟨-, -, -, none_⟩ := TcpLayerTopTimersProgress.choose_len_facts mem laws.rows s s' now none count
    counted rel.clock_inv.clock_lt_far (TcpLayerTopTimersProgress.prepare_none_inv mem laws.rows s s' now
      count counted rel.clock_inv.clock_lt_far run)
  have upTo := (none_ rfl).1
  have near := after.clock_inv.clock_lt_far
  have := user_timeout_ahead rel run after slot (by omega)
  omega

end TcpLayerLetGo
