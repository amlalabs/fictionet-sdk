import TcpLayer.Lemmas.NoHangs.Keeps
import TcpLayer.Lemmas.Settle.SettleKeeps
import TcpLayer.Top.Join.SettleRel

/-! # What every call of the API with settlement keeps of TCP's host

`keeps_host` and `keeps_fixed` for `tcpHostApiWithSettleOn`: the host's calls and the pull of a report
are those of `keeps_host`, and `Tcp::settle` keeps the host too (`settle_kept`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32}

theorem keeps_host_settle {P : Tcp M Bf Rn Rw Ow → Prop} (kept : ∀ {s s'}, HostKept mem s s' → P s → P s')
    (deferred : ∀ {s s' now}, P s → (tcpTakes mem).LayerInst.deferred s now = ok s' → P s') :
    Keeps (tcpTakes mem) (tcpHostApiWithSettleOn mem deviceMtu)
      (fun s => ∃ l h, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) P :=
  have base := keeps_host (laws := laws) (config := config) (key := key) (cookieKey := cookieKey)
    (deviceMtu := deviceMtu) kept deferred
  { arrive := base.arrive
    refused := base.refused
    call := by
      intro s s' now q x related p run
      rcases q with q | place | ⟨⟩ <;> dsimp only [tcpHostApiWithSettleOn] at run <;>
        obtain ⟨⟨answer, _⟩, call, run⟩ := Library.bind_ok_inv run <;>
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      · exact base.call related p call
      · exact kept (TcpLayerSettle.settle_kept laws call (.refl _)) p
      · exact base.pull related p call
    pull := base.pull
    header := base.header
    wrap := base.wrap
    want := base.want
    prepare := base.prepare
    emit := base.emit
    unsent := base.unsent
    deferred := base.deferred
    unblocked := base.unblocked
    release := base.release }

theorem keeps_fixed_settle (s₁ : Tcp M Bf Rn Rw Ow) :
    Keeps (tcpTakes mem) (tcpHostApiWithSettleOn mem deviceMtu)
      (fun s => ∃ l h, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (Fixed mem s₁) :=
  keeps_host_settle (fun kept p => p.kept kept) (deferred_fixed laws)

end TcpLayerNoHangs
