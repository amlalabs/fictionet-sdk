import TcpLayer.Top.Calls.DeferredSteps
import TcpLayer.Top.Assembly.Discharges.PhaseFourTimers

/-! # What `Layer::prepare` puts in the log, and which deferrals a log holds

`prepare` runs the due timers, restarts idle windows and moves an owed reset into the queue. Every
event it logs is TCP's own, at the host's clock, and none is a deferral. So after `prepare` and
`deferred`, each deferral the log gained is one of `deferredSteps`, which the call of `deferred`
made. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerTopRowsInvPlusPrepare (deferredSteps)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s chosen next : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
  {now : U64} {answer : Option (fictionet_core.layer.Header Rd)} {hd : fictionet_core.layer.Header Rd}

/-- **`prepare` logs no deferral.** The log may grow by events of TCP alone, at the host's clock. -/
theorem TcpRel.prepare_steps (before : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (answer, chosen)) :
    ∃ made : List (CallsEv Msg),
      TcpRel mem laws config key cookieKey deviceMtu chosen (log ++ made.map .base) h ∧
      (tcpForm config key cookieKey deviceMtu).At ((tcpForm config key cookieKey deviceMtu).clock log now)
        (made.map .base) ∧
      (∀ e ∈ made, (tcpForm config key cookieKey deviceMtu).Own (.base e)) ∧
      ∀ time nm, .deferred time nm ∉ made := by
  obtain ⟨kept, hBase, base⟩ := before
  obtain ⟨_, _, made, read, grown, timers, cleared, _, _⟩ :=
    TcpLayerTopAssemblyDischarges.phaseFourTimersPlus.prepare_step now base.1
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (prepared.symm.trans read)
  have after : TcpTopInvPlus mem laws config key cookieKey deviceMtu chosen (project log ++ made) (hBase ++ []) := by
    simpa only [List.append_nil] using grown
  have rows := (RowsKept.refl s).of_prepare (laws := laws) prepared
  have quiet : ∀ asked ∈ tookAbove tcpReading hBase [], asked = .call 0 .abort := by simp [tookAbove]
  have names := base.2.1.of_quiet (lasting_settledBefore log) base.1.toRel.kept after.toRel.kept
    after.toRel.only_logged quiet rows.holders
    (base.2.1.opened.of_quiet base.1.toRel.kept after.toRel quiet timers.at)
  refine ⟨made, ?_, ?_, fun e member => ?_, timers.no_deferral⟩
  · have ready := step_base kept base (base.of_rowsKept ⟨after, names⟩ rfl rows cleared
      ((TcpLayerNoHangs.keeps_fixed s).prepare ⟨_, _, base.1⟩ (.refl _) prepared).runs)
    rw [List.map_nil, List.append_nil] at ready
    exact ready
  · have sameClock : (openResolutionForm config deviceMtu key cookieKey (SettledBefore log)).clock (project log) now =
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (project log) now :=
      (resolution_clock _ now).trans (strict_clock _ now)
    rw [settle_clock_eq kept.allowed.2, sameClock]
    exact settle_at_map_base (settled := SettledBefore log) timers.at
  · exact (settle_own_iff _).mpr ⟨e, rfl, (timers e member).2.1⟩

/-- **A deferral in the log is one that `deferred` made.** `s` prepared `chosen` at `now`, and the
layer below answered "later". The log grows by what `prepare` logged and by `deferredSteps`, and
every deferral it gained is among the latter. -/
theorem TcpRel.prepare_deferred_steps (before : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, chosen))
    (deferred : (tcpTakes mem).LayerInst.deferred chosen now = ok next) :
    ∃ made : List (CallsEv Msg),
      TcpRel mem laws config key cookieKey deviceMtu chosen (log ++ made.map .base) h ∧
      TcpRel mem laws config key cookieKey deviceMtu next
        (log ++ made.map .base ++ (deferredSteps mem chosen now).map .base) (h ++ [.deferred (callTime now)]) ∧
      ∀ time nm, .base (.deferred time nm) ∈
          log ++ made.map .base ++ (deferredSteps mem chosen now).map .base →
        .base (.deferred time nm) ∈ log ∨ .deferred time nm ∈ deferredSteps mem chosen now := by
  obtain ⟨made, ready, -, -, none_⟩ := before.prepare_steps prepared
  refine ⟨made, ready, before.deferred_steps prepared ready deferred, fun time nm member => ?_⟩
  have strip : ∀ {es : List (CallsEv Msg)}, TcpSettleEv.base (.deferred time nm) ∈ es.map .base →
      .deferred time nm ∈ es := fun found => by
    obtain ⟨_, found, same⟩ := List.mem_map.mp found
    cases same
    exact found
  rcases List.mem_append.mp member with earlier | last
  · exact (List.mem_append.mp earlier).imp_right fun timer => (none_ time nm (strip timer)).elim
  · exact .inr (strip last)

end TcpTop

#print axioms TcpTop.TcpRel.prepare_steps
#print axioms TcpTop.TcpRel.prepare_deferred_steps
