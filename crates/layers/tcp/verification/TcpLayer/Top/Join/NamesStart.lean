import TcpLayer.Lemmas.Start.KeyedStart
import TcpLayer.Lemmas.Start.ResolutionWaiters
import TcpLayer.Top.Join.NamesKept

/-! # The new host gave no name

`Tcp::new` leaves every row without a generation, and neither the cookie key nor the device's
MTU changes a row, so `NamesOk` holds of the host before its first call. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {cookieKey : Option TcpCookieKey}

theorem RowsUntagged.on_cookie_key {s next : Tcp M Bf Rn Rw Ow}
    (untagged : TcpLayerTop.RowsUntagged mem s.rows)
    (installed : TcpLayerTopStart.InstallsCookieKey mem s next cookieKey) :
    TcpLayerTop.RowsUntagged mem next.rows := by
  cases cookieKey with
  | none =>
    change next = s at installed
    rw [installed]
    exact untagged
  | some key =>
    change Tcp.set_cookie_key mem s { seed := key } = ok next at installed
    rw [TcpEffect.set_cookie_key_eq] at installed
    obtain rfl := (Library.ok_inj installed).symm
    exact untagged

theorem NamesOk.of_new {settled : Nat → Nat → Prop}
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow} {key : Std.Array U8 32#usize}
    {s₀ s₁ s₂ : Tcp M Bf Rn Rw Ow} (start : Tcp.new mem config arenas key = ok (some s₀))
    (installed : TcpLayerTopStart.InstallsCookieKey mem s₀ s₁ cookieKey) {deviceMtu : U32}
    (onDevice : Tcp.set_device_mtu mem s₁ deviceMtu = ok s₂) : NamesOk mem settled s₂ [] :=
  .start fun i row ⟨_, _, _, read⟩ =>
    ((RowsUntagged.on_cookie_key (TcpLayerTop.RowsUntagged.of_new rows start) installed).on_device onDevice i row read).2

#print axioms NamesOk.of_new

end TcpLayerTopJoin
