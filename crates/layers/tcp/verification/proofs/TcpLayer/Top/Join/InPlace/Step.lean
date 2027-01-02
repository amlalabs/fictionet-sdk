import TcpLayer.Lemmas.RowsInvPlus.Host.OnlyAborts
import TcpLayer.Top.Join.SettleRel
import TcpLayer.Top.Join.ResolutionActiveFailure
import TcpLayer.Top.Join.InPlace.Names

/-! # A step on a row of the table keeps the open relation, on time -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- A step of the base log at the time `now` is one of the log with settlements, and on time there. -/
theorem step_on_clock {s s' : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {es : List (CallsEv Msg)}
    {h : List LayerEvSettle} {hBase xs : List LayerEv} {now : U64}
    (kept : Kept (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle log h)
    (before : OpenResolutionRelOf mem laws (config.after log) key cookieKey deviceMtu (SettledBefore log) s (project log) hBase)
    (after : OpenResolutionRelOf mem laws (config.after log) key cookieKey deviceMtu (SettledBefore log) s' (project log ++ es)
      (hBase ++ xs))
    (timed : let r := tcpHostForm (config.after log).receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      r.At (r.clock (project log) now) es)
    (onTime : let r := tcpHostForm (config.after log).receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      OnTime r (project log) es (r.clock (project log) now) (r.clock (project log) now)) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s' (log ++ es.map .base) (h ++ xs.map liftEv) ∧
      r.At (r.clock log now) (es.map .base) ∧ OnTime r log (es.map .base) (r.clock log now) (r.clock log now) := by
  refine ⟨step_base kept before after, ?_, ?_⟩ <;> rw [settle_clock_host kept.allowed.2]
  · exact settle_at_map_base (config' := config.after log) (settled := SettledBefore log) timed
  · exact settle_onTime_of_base kept.allowed.2 (after.onTime (onTime_strict after.2.1.refused onTime))

/-- A step at the time `now` that keeps who holds the rows, and that crosses the boundary as `crossed`. -/
theorem OpenResolutionRelWithSettle.of_rows_step
    {s s' : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle} (now : U64) {crossed : List LayerEv}
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h)
    (quiet : crossed.filterMap crossedResolution = []) (whole : ∀ why, .unsent why ∉ crossed)
    (silent : downs crossed = []) (closed : ∀ x ∈ crossed, ¬ MayOpen x) (stays : TcpEffect.QueueStays mem s s')
    (settled_ : TcpTop.SettledKept mem s s')
    {taken : Usize → Nat} (rows : RowsTaken mem taken s s')
    (stable : RowsRel mem (fun _ old row => row.incarnation.wait_v6 = old.incarnation.wait_v6) s s')
    (step : ∀ {config l hBase settled}, Lasting settled → TcpTopInvPlus mem laws config key cookieKey deviceMtu s l hBase →
      NamesOk mem settled s l →
      let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      ∃ es, TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) (hBase ++ crossed) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧ NamesOk mem settled s' (l ++ es)) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ es, OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s' (log ++ es)
        (h ++ crossed.map liftEv) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) := by
  obtain ⟨kept, hBase, base⟩ := related
  obtain ⟨es, after, timed, onTime, names⟩ := step (lasting_settledBefore log) base.1 base.2.1
  exact ⟨_, step_on_clock kept base
    (base.of_ordinary after names quiet (·.of_waiterKept (.of_taken rows)) (·.of_taken · rows (.of_stable stable))
      (.of_crossed rfl base.1.kept after.kept whole) (base.skips_of_silent after silent)
      (base.leads_of_silent after (base.leads.free.of_rows base.pairsOnce (rows.mono fun _ _ _ => (·.1.pair)))
        (base.leads.waits.quiet base.1 after closed stays (rows.connections fun same => ⟨same.1.toHeldAs, same.1.pair⟩))
        (base.leads.known.kept base.1 after settled_ fun _ _ inside => closed _ inside trivial) silent))
      timed onTime⟩

/-- A step of the rows that the base history reads as one call of the application at the time `now`, which sends nothing. -/
theorem OpenResolutionRelWithSettle.of_in_place
    {s s' : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle} (now : U64) {q : HostQ}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer × List U8}
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h)
    (closed : ¬ MayOpen (.above (.call q))) (stays : TcpEffect.QueueStays mem s s')
    (settled_ : TcpTop.SettledKept mem s s')
    {taken : Usize → Nat} (rows : RowsTaken mem taken s s')
    (stable : RowsRel mem (fun _ old row => row.incarnation.wait_v6 = old.incarnation.wait_v6) s s')
    (step : ∀ {config l hBase settled}, Lasting settled → TcpTopInvPlus mem laws config key cookieKey deviceMtu s l hBase →
      NamesOk mem settled s l →
      let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      ∃ es, TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es)
          (hBase ++ [.above (.call q), .up (.answer x)]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧ NamesOk mem settled s' (l ++ es) ∧
        OnlyAborts es) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ es, OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s' (log ++ es)
        (h ++ [.above (.call (.inl q)), .up (.answer (.inl x))]) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) ∧ OnlyAborts (project es) := by
  obtain ⟨kept, hBase, base⟩ := related
  obtain ⟨es, after, timed, onTime, names, sends⟩ := step (lasting_settledBefore log) base.1 base.2.1
  obtain ⟨rel, timed, onTime⟩ := step_on_clock kept base
    (base.of_ordinary after names rfl (·.of_waiterKept (.of_taken rows)) (·.of_taken · rows (.of_stable stable))
      (.of_crossed rfl base.1.kept after.kept (by simp)) (base.skips_of_silent after)
      (base.leads_of_silent after (base.leads.free.of_rows base.pairsOnce (rows.mono fun _ _ _ => (·.1.pair)))
        (base.leads.waits.quiet base.1 after (by simpa [MayOpen] using closed) stays
          (rows.connections fun same => ⟨same.1.toHeldAs, same.1.pair⟩))
        (base.leads.known.kept base.1 after settled_ (by simp)))) timed onTime
  exact ⟨_, rel, timed, onTime, by rwa [project_map_base]⟩

end TcpLayerTopJoin
