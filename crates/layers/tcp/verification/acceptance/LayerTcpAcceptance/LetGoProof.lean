import LayerTcpAcceptance.LetGo
import LayerTcpAcceptance.SettleFormMeets
import TcpLayer.Top.Calls.LetGo
import LayerTcpAcceptance.ReleaseMutants

/-! # TCP sends what the layer below put off when that layer lets go: `LetGo` holds -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- The clause of `LetGo` on the host the layer below let go of, in every state `TcpRel` holds of. -/
theorem let_go_of_rel {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    (c : TcpInit M Bf Rn Rw Ow) {s free : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
    (rel : TcpRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val s l h)
    (run : (tcpTakes mem).LayerInst.unblocked s = ok free) :
    let form := settleForm (c.host mem) c.key c.cookieKey c.deviceMtu.val
    (∀ w, (tcpTakes mem).LayerInst.wake free = ok w → w.val ≤ form.latest l ∨
      ∀ cs, Reads mem c l cs → ∀ nm ∈ names (toHostLog (project l)), ∀ i ∈ cs nm,
        NoneLate i.agreed (proj (entries i.log)) w.val) ∧
    ∀ now s' es, (tcpTakes mem).LayerInst.prepare free now = ok (none, s') →
      TcpRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val s' (l ++ es) h →
      ∀ cs, Reads mem c (l ++ es) cs → ∀ nm ∈ names (toHostLog (project (l ++ es))), ∀ i ∈ cs nm,
        NoneLate i.agreed (proj (entries i.log)) (form.clock l now) := by
  constructor
  · intro w wakes
    refine (let_go_wakes rel run wakes).imp (fun now => by rw [now]; exact Nat.zero_le _) ?_
    rintro inTime cs reads nm named inc member x ⟨live, i, owed⟩
    exact inTime cs (by rw [tcpCookieTags_eq_map]; exact reads) nm named inc member live i x owed
  · rintro now s' es none_ rel' cs reads nm named inc member x ⟨live, i, owed⟩
    rw [settleForm_clock]
    exact let_go_sends rel run none_ rel' cs (by rw [tcpCookieTags_eq_map]; exact reads) nm named inc member live
      i x owed

/-- `LetGo` holds of TCP as it runs. -/
theorem tcp_let_go : LetGo tcpTakes Tcp.settle Tcp.refit := by
  intro M Bf Rn Rw Ow mem laws counts
  refine ⟨fun c => GivesRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val, gives_starts counts,
    fun memoryOf c => ⟨?_, fun s l h given free run => ?_⟩⟩
  · rw [settlesBy_runs]
    exact tcp_meets_settle_form
  · obtain ⟨wakes, sends⟩ := let_go_of_rel c given.1 run
    exact ⟨wakes, fun now s' es none_ after => sends now s' es none_ after.1⟩

end TcpLayerAcceptance
