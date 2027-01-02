import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.OwedAt
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Reset.Deferred
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Reset.Emit
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Reset.Unsent
import TcpLayer.Lemmas.Timers.ColdReset.ChooseLenResetFacts

/-! # What follows a `prepare` that chose an owed reply -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpLayerStepClock (effNow_of_le effNow_val)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersRowUnsentCond (LossesDue)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- The layer below takes the reply `prepare` chose, refuses it, or puts it off. The log and the
history may have grown since (`kept`). -/
theorem resetAfterPrepare_plus {priorConfig : TcpHostConfig}
    {s s' : Tcp M Bf Rn Rw Ow} {before after : List (CallsEv Msg)} {prior h : List LayerEv}
    (now : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (H : TcpTopInvPlus mem laws priorConfig key cookieKey deviceMtu s before prior)
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (reset : s'.prepared = .Reset)
    (kept : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' after h) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let Rel := TcpTopInvPlus mem laws config key cookieKey deviceMtu
    hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧
    (∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
        Rel s'' (after ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
        r.At (r.clock after now) es' ∧
        OnTime r after es' (r.clock after now) (r.clock after now) ∧
        SegmentKept mem s' config key cookieKey deviceMtu after es' ∧ OwedAfter laws s' s'' after es') ∧
    (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
      Rel s'' (after ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
      r.At (r.clock after now) es' ∧
      OnTime r after es' (r.clock after now) (r.clock after now) ∧ LossesDue es' ∧
      SegmentKept mem s' config key cookieKey deviceMtu after es' ∧ OwedAfter laws s' s'' after es') ∧
    (∃ s'', m.LayerInst.deferred s' now = ok s'' ∧
      Rel s'' (after ++ deferredSteps mem s' now) h ∧
      r.At (r.clock after now) (deferredSteps mem s' now) ∧
      OnTime r after (deferredSteps mem s' now) (r.clock after now) (r.clock after now) ∧
      OwedAfter laws s' s'' after (deferredSteps mem s' now)) := by
  intro m r Rel
  obtain ⟨_, _, rows, -⟩ := H.witness
  obtain ⟨count, counted, -⟩ := rows.1.count_ok
  have prepares := (TcpEffect.Tcp.prepare_effect mem s now _ _).mp run
  obtain ⟨clock, since, reply, chosen, size⟩ :=
    TcpLayerTopTimersColdReset.choose_len_reset_facts mem laws counted H.clock_inv.owed_ring
      (fun waits => (H.host_queue.deferred_owed_imp waits).1) prepares.offered reset
  cases prepares with
  | row _ other => cases reset.symm.trans other
  | reset _ _ first request =>
    obtain rfl := ok_inj (first.symm.trans
      (TcpEffect.Tcp.owed_at_chosen kept.clock_inv.owed_ring chosen))
    obtain rfl := size
    exact ⟨(wireLen_le _).trans (by simp [TcpProtoSpec.maxIpPayload]),
      fun _ room => emit_reset_plus now kept reset chosen request room,
      fun why => unsent_reset_plus now why kept reset chosen request,
      deferred_reset_plus now kept reset chosen.below
        (effNow_of_le s' now (by rw [clock, effNow_val]; exact Nat.le_max_left _ _)).symm since⟩

end TcpLayerTopRowsInvPlusPrepare
