import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.NoHangs.Deferred.PrepareChosen
import TcpLayer.Lemmas.Queue.ChosenEntry
import TcpLayer.Lemmas.Timers.ColdReset.ChooseLenResetFacts

/-! # A reset `prepare` offers is in the queue, and deferring it passes it over -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerStepClock (effNow)
open TcpEffect (chosenOwed)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- The reset `prepare` offers is an owed reply. -/
theorem prepare_reset_owed {s s₁ : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (hreset : s₁.prepared = .Reset) : (chosenOwed s₁).val < s₁.owed_len.val := by
  obtain ⟨len, hcl⟩ := prepare_choose_len hprep
  obtain ⟨_, _, hRows, _, _⟩ := rel.toRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  obtain ⟨-, -, _, chosen, -⟩ := TcpLayerTopTimersColdReset.choose_len_reset_facts mem laws hcnt
    rel.clock_inv.owed_ring (fun waits => (rel.host_queue.deferred_owed_imp waits).1) hcl hreset
  exact chosen.below

/-- Below the clock's ceiling, `deferred` on a chosen reset moves the clock and chooses the reply
behind it; the rows and the queue stay. -/
theorem deferred_reset_fields {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (hp : s.prepared = .Reset) (below : (effNow s now).val < seq.FAR.val - 1)
    (owed : (chosenOwed s).val < s.owed_len.val) (run : Tcp.deferred_chosen mem s now = ok s') :
    s'.clock = effNow s now ∧ s'.deferred_at = effNow s now ∧ s'.rows = s.rows ∧
      s'.owed_len = s.owed_len ∧ (chosenOwed s').val = (chosenOwed s).val + 1 := by
  rw [TcpLayerTopTimersChosen.deferred_chosen_reset mem s now hp below,
    TcpLayerStepClock.stepped_eq] at run
  obtain rfl := Library.ok_inj run
  exact ⟨rfl, rfl, rfl, rfl,
    TcpEffect.chosenOwed_deferred rfl rfl (Nat.lt_of_lt_of_le owed (by scalar_tac))⟩

end TcpLayerNoHangs
