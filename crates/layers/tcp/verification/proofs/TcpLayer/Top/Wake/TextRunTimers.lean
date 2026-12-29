import TcpLayer.Lemmas.Late.Rest.RowTimers
import TcpLayer.Top.Calls.PreparedSteps
import TcpLayer.Top.Calls.RunTimers
import TcpLayer.Top.Calls.UnblockedKept
import TcpLayer.Top.Calls.WithTurn
import TcpLayer.Top.Join.ResolutionPrepare
import TcpLayer.Top.Wake.TextDeferred
import TcpLayer.Top.Wake.TextPrepare
import TcpLayer.Top.Wake.TextRows
import TcpLayer.Top.Wake.TextTimed

/-! # `run_timers` keeps the time from which text waits

What it does to each row keeps it (`RestKept.of_row_timers`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle} {now : U64} {nm since : Nat}

/-- What TCP puts off first keeps it (`deferred_rows`), and so does what the call does to each row then. -/
private theorem run_timers_resting (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : Tcp.run_timers mem s now = ok s') : RowsRel mem (fun _ => Resting) s s' := by
  have steps := rest_steps laws (t := now)
  obtain ⟨_, _, _, _, _, _, letGo, putOff, told, clock, _, walk⟩ := TcpEffect.run_timers_ran mem run
  have free := rel.unblocked letGo
  obtain ⟨⟨_, _, relDrained⟩, drained⟩ := TcpEffect.put_off_firsts_ran mem
    (P := fun host => (∃ l h, TcpRel mem laws config key cookieKey deviceMtu host l h) ∧
      RowsRel mem (fun _ => Resting) _ host) putOff ⟨⟨_, _, free⟩, .of_rows (fun _ => .refl) rfl⟩
    (fun place ⟨⟨_, _, there⟩, held⟩ => ⟨⟨_, _, free.with_turn there held.count place⟩, { held with }⟩)
    (fun ⟨⟨_, _, rel⟩, held⟩ offered put =>
      have ⟨_, ⟨_, _, chosen, _⟩, after, _⟩ := rel.prepare_deferred_steps offered put
      ⟨⟨_, _, after⟩, (held.comp (prepare_rows rel offered) fun _ _ _ _ => .trans).comp
        (deferred_rows laws chosen.toRel.clock_inv.row_now_le put) fun _ _ _ _ => .trans⟩)
    fun ⟨⟨_, _, rel⟩, held⟩ offered =>
      ⟨⟨_, _, (rel.prepare_steps offered).choose_spec.1⟩, held.comp (prepare_rows rel offered) fun _ _ _ _ => .trans⟩
  refine ((rows_resting rel (.of_unblocked laws steps.refl steps.walked letGo)).comp drained fun _ _ _ _ => .trans).comp
    (rows_resting relDrained (walk (RowsRel mem (fun _ => RestKept (runsLaw laws)) _)
    (steps.rows (.of_unblocked laws steps.refl steps.walked told) (rows_of_step_clock clock))
    fun _ _ _ _ step held => ?_)) fun _ _ _ _ => .trans
  unfold TcpEffect.timersAt at step
  obtain ⟨⟨slot, _⟩, read, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases slot with
  | none =>
    cases Library.ok_inj step
    exact steps.rows held (laws.rows.2.2.2 _ _ _ read)
  | some =>
    obtain ⟨_, row, step⟩ := Library.bind_ok_inv step
    cases Library.ok_inj step
    exact steps.write laws held read rfl (.of_row_timers row)

theorem run_timers_keeps_timed (run : Tcp.run_timers mem s now = ok s') : s'.text_untimed = s.text_untimed :=
  congrArg Prod.snd (run_timers_keeps_aside run)

theorem TextSince.of_run_timers (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (run : Tcp.run_timers mem s now = ok s')
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) : TextSince mem s' nm since :=
  from_.of_resting rel' waited (run_timers_resting rel run)

theorem TextTimed.of_run_timers (timed : TextTimed mem s) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : Tcp.run_timers mem s now = ok s')
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') : TextTimed mem s' :=
  timed.of_resting rel rel' (run_timers_keeps_timed run) (run_timers_resting rel run)

end TcpTop
