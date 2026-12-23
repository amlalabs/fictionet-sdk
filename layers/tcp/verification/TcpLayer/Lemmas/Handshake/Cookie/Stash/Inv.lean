import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Reads

/-! # The host invariants with the cookie MTU stash

`RowsInv`, `NotBeforeInv` and `HostQueueInv` do not read `cookie_ack_mtu`:
they hold of the host with the device MTU in the stash (`stash m s`) exactly
when they hold of `s`. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerCookieStash

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {m : U32}

theorem rowsBody_stash (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) :
    RowsBody mem laws config key cookieKey deviceMtu (stash m s) cs l := by
  cases h; constructor <;> assumption

theorem rowsBody_of_stash (h : RowsBody mem laws config key cookieKey deviceMtu (stash m s) cs l) :
    RowsBody mem laws config key cookieKey deviceMtu s cs l := by
  cases h; constructor <;> assumption

theorem rowsInv_stash (h : RowsInv mem laws config key cookieKey deviceMtu s cs l) :
    RowsInv mem laws config key cookieKey deviceMtu (stash m s) cs l := by
  have body := rowsBody_stash (m := m) h.toRowsBody
  cases h; constructor <;> assumption

theorem rowsInv_of_stash (h : RowsInv mem laws config key cookieKey deviceMtu (stash m s) cs l) :
    RowsInv mem laws config key cookieKey deviceMtu s cs l := by
  have body := rowsBody_of_stash h.toRowsBody
  cases h; constructor <;> assumption

theorem notBeforeInv_stash (h : NotBeforeInv deviceMtu mem laws s cs l) :
    NotBeforeInv deviceMtu mem laws (stash m s) cs l := by
  cases h; constructor <;> assumption

theorem notBeforeInv_of_stash (h : NotBeforeInv deviceMtu mem laws (stash m s) cs l) :
    NotBeforeInv deviceMtu mem laws s cs l := by
  cases h; constructor <;> assumption

theorem hostQueueInv_stash (h : HostQueueInv mem laws s l) : HostQueueInv mem laws (stash m s) l := by
  cases h; constructor <;> assumption

theorem hostQueueInv_of_stash (h : HostQueueInv mem laws (stash m s) l) : HostQueueInv mem laws s l := by
  cases h; constructor <;> assumption

end TcpLayerCookieStash
