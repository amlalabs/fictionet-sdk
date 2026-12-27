import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Cookie.Tag

/-! # A LISTEN row was not reopened from TIME-WAIT

`RowsInv.reopen_saved_sync`: a row marked reopened from TIME-WAIT
(`reopen.from_tw`) is in SYN-RECEIVED. So a LISTEN row carries no such mark,
and the row a LISTEN `<SYN>` opens starts without one.
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeArriveListenSyn

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- A LISTEN row is not marked reopened from TIME-WAIT. -/
theorem listen_from_tw_false {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen) : row.reopen.from_tw = false := by
  cases marked : row.reopen.from_tw
  · rfl
  · obtain ⟨-, inc0, hlast0, hrm0, -⟩ := (hrows.slot_wf at_ row hslot).listener hlis
    have saved := hrows.reopen_saved_sync at_ row inc0
      ⟨hslot, (by rw [hlis]; intro h; cases h), hlast0, hrm0⟩ marked
    rw [hlis] at saved
    cases saved.1

end TcpLayerTopHandshakeArriveListenSyn
