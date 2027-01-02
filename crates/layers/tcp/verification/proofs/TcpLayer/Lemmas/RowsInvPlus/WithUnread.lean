import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # `TcpTopInvPlus` reads none of `prepared`, `owed_behind`, `reply_last`, `micros` and `text_untimed`

The `prepared` slot only names what `emit` sends next. `owed_behind` only names the reply the next
choice starts from, and `reply_last` whose turn it is. The microseconds of the clock only choose the
next initial sequence number, and the mark says only that a call left
something for the next poll to time. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

theorem TcpTopInvPlus.with_unread {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (p : Prepared) (owed_behind : Usize) (reply_last : Bool) (micros : U64) (untimed : Bool) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu
      { s with prepared := p, owed_behind, reply_last, micros, text_untimed := untimed } l h := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  exact
    { kept := H.kept
      clock_inv := { H.clock_inv with }
      host_queue := { H.host_queue with }
      witness := ⟨cs, reads, ⟨{ rows.1 with }, rows.2⟩, { notBefore with }, { due with }⟩
      only_logged := H.only_logged
      opened := H.opened }

end TcpLayerTopRowsInvPlus
