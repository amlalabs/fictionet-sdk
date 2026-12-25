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
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- A step at the time `now` that keeps who holds the rows, and that crosses the boundary as `crossed`. -/
theorem OpenResolutionRelWithSettle.of_rows_step
    {s s' : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle} (now : U64) {crossed : List LayerEv}
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h)
    (quiet : crossed.filterMap crossedResolution = []) {taken : Usize → Nat} (rows : RowsTaken mem taken s s')
    (step : ∀ {l hBase settled}, Lasting settled → TcpTopInvPlus mem laws config key cookieKey deviceMtu s l hBase →
      NamesOk mem settled s l →
      let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      ∃ es, TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) (hBase ++ crossed) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧ NamesOk mem settled s' (l ++ es)) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ es, OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s' (log ++ es)
        (h ++ crossed.map liftEv) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) := by
  intro r
  obtain ⟨kept, hBase, base⟩ := related
  obtain ⟨es, after, timed, onTime, names⟩ := step (lasting_settledBefore log) base.1 base.2.1
  have both := base.of_ordinary ⟨after, names⟩ quiet (·.of_waiterKept (.of_taken rows)) (·.of_taken · rows)
  have clock : (openResolutionForm config deviceMtu key cookieKey (SettledBefore log)).clock (project log) now =
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (project log) now :=
    (resolution_clock _ _).trans (strict_clock _ _)
  refine ⟨_, step_base kept base both, ?_, ?_⟩
  · dsimp only [r]
    rw [settle_clock_eq kept.allowed.2, clock]
    exact settle_at_map_base (settled := SettledBefore log) timed
  · dsimp only [r]
    rw [settle_clock_eq kept.allowed.2, clock]
    exact settle_onTime_of_base kept.allowed.2 (both.onTime (onTime_strict names.refused onTime))

/-- A step of the rows that the base history reads as one call of the application at the time `now`. -/
theorem OpenResolutionRelWithSettle.of_in_place
    {s s' : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle} (now : U64) {q : HostQ}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer × List U8}
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h)
    {taken : Usize → Nat} (rows : RowsTaken mem taken s s')
    (step : ∀ {l hBase settled}, Lasting settled → TcpTopInvPlus mem laws config key cookieKey deviceMtu s l hBase →
      NamesOk mem settled s l →
      let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      ∃ es, TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es)
          (hBase ++ [.above (.call q), .up (.answer x)]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧ NamesOk mem settled s' (l ++ es)) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ es, OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s' (log ++ es)
        (h ++ [.above (.call (.inl q)), .up (.answer (.inl x))]) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) := by
  simpa [liftEv, liftAsked, liftTold] using related.of_rows_step now rfl rows step

end TcpLayerTopJoin
