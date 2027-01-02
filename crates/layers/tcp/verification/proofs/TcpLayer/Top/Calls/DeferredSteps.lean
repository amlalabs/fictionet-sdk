import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.AfterPrepare
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.ResolutionDeferred
import TcpLayer.Top.Join.ResolutionWaiting

/-! # What `Layer::deferred` puts in the log, named from the run

`prepare` chose a segment or an owed reset, and the layer below answered "later". The chosen host and
the time decide the steps (`deferredSteps`): one deferral of the connection that owns the chosen row,
with the start of its first timeout where the native call starts one; nothing for a reset that stays
owed; and `droppedReply` for a reset at the end of the clock. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopRowsInvPlusPrepare (deferredSteps)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s chosen next : Tcp M Bf Rn Rw Ow} {log ready : List TcpSettleEv} {prior h : List LayerEvSettle}
  {now : U64} {hd : fictionet_core.layer.Header Rd}

/-- **The run decides the steps of a deferral.** `s` prepared `chosen` at `now`, and the layer below
answered "later". The log and the history that grow are those of the chosen host. -/
theorem TcpRel.deferred_steps (before : TcpRel mem laws config key cookieKey deviceMtu s log prior)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, chosen))
    (rel : TcpRel mem laws config key cookieKey deviceMtu chosen ready h)
    (deferred : (tcpTakes mem).LayerInst.deferred chosen now = ok next) :
    TcpRel mem laws config key cookieKey deviceMtu next (ready ++ (deferredSteps mem chosen now).map .base)
      (h ++ [.deferred (callTime now)]) := by
  obtain ⟨-, _, first⟩ := before
  obtain ⟨kept, hBase, base⟩ := rel
  obtain ⟨_, _, _, read, planned⟩ := tcp_prepare_keeps now first.1
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (read.symm.trans prepared)
  obtain ⟨_, made, grown, timed, -, owed⟩ :=
    TcpLayerTopRowsInvPlusPrepare.deferred_after_prepare_plus now first.1 prepared planned base.1
  obtain rfl := Library.ok_inj (made.symm.trans deferred)
  have after := recordDeferred now grown
  have stable := RowsRel.of_prepared_deferred (laws := laws) first.1.toRel prepared deferred
  have rows : RowsKept mem _ _ := stable.mono (fun _ _ _ step => step.1)
  have quiet : ∀ asked ∈ tookAbove tcpReading hBase [.deferred (callTime now)], asked = .call 0 .abort := by
    simp [tookAbove]
  have names := base.2.1.of_quiet (lasting_settledBefore ready) base.1.toRel.kept after.toRel.kept
    after.toRel.only_logged quiet rows.holders
    (base.2.1.opened.of_quiet base.1.toRel.kept after.toRel quiet timed)
  exact step_base kept base (base.of_rowsKept after names rfl rows owed
    (NumbersKept.of_deferred (scope := .still) laws base.1.counted deferred).settled
    (.of_stable (stable.mono fun _ _ _ step => step.2)))

end TcpTop

#print axioms TcpTop.TcpRel.deferred_steps
