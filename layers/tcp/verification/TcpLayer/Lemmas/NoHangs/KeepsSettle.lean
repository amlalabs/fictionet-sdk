import TcpLayer.Lemmas.NoHangs.Keeps
import TcpLayer.Lemmas.Settle.SettleKeeps
import TcpLayer.Top.Join.SettleRel

/-! # Every call of the API with settlement keeps TCP's arena counts

`keeps_fixed` for `tcpHostApiWithSettleOn`: the host's calls and the pull of a report are those of
`keeps_fixed`, and `Tcp::settle` keeps `Fixed` too (`settle_fixed`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32}

theorem keeps_fixed_settle (s₁ : Tcp M Bf Rn Rw Ow) :
    Keeps (tcpTakes mem) (tcpHostApiWithSettleOn mem deviceMtu)
      (fun s => ∃ l h, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (Fixed mem s₁) :=
  have base := keeps_fixed (laws := laws) (config := config) (key := key) (cookieKey := cookieKey)
    (deviceMtu := deviceMtu) s₁
  { arrive := base.arrive
    refused := base.refused
    call := by
      intro s s' now q x related kept run
      rcases q with q | place | ⟨⟩ <;> dsimp only [tcpHostApiWithSettleOn] at run <;>
        obtain ⟨⟨answer, _⟩, call, run⟩ := Library.bind_ok_inv run <;>
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      · exact base.call related kept call
      · exact TcpLayerSettle.settle_fixed laws call kept
      · exact base.pull related kept call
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

end TcpLayerNoHangs
