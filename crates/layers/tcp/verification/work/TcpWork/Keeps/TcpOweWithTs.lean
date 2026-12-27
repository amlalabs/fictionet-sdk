import FictionetLayerTcpCounted.Tcp_owe_with_ts
import TcpLayer.Effect.Tcp.OweWithTs
import TcpWork.Explore.Rows

/-! # What `Tcp.owe_with_ts` keeps of the table

It moves the owed ring only (`TcpEffect.owe_with_ts_effect`): the table is
kept. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem keeps_owe_with_ts {self out : Tcp M Bf Rn Rw Ow} {ends : conn.Ends}
    {reply : arrive.Reply} {tos : Std.U8} {hop_limit : Option Std.U8} {ts_present : Bool}
    {ts_val ts_ecr : Std.U32}
    (h : _root_.fictionet_layer_tcp.Tcp.owe_with_ts mem self ends reply tos hop_limit ts_present
      ts_val ts_ecr = ok out) :
    TableKeeps mem self.rows out.rows := by
  cases (TcpEffect.owe_with_ts_effect mem self ends reply tos hop_limit ts_present ts_val ts_ecr
    out).mp h with
  | none => exact TableKeeps.refl _
  | advise => exact TableKeeps.refl _
  | reset _ queue => cases queue <;> exact TableKeeps.refl _
  | resetAck _ queue => cases queue <;> exact TableKeeps.refl _

theorem Tcp.owe_with_ts.keeps {self : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {reply : arrive.Reply}
    {tos : Std.U8} {hop_limit : Option Std.U8} {ts_present : Bool} {ts_val ts_ecr : Std.U32}
    {out : Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.owe_with_ts mem self ends reply tos hop_limit ts_present ts_val ts_ecr).run =
      ok (out, c)) :
    TableKeeps mem self.rows out.rows :=
  keeps_owe_with_ts ((Tcp.owe_with_ts.erase mem self ends reply tos hop_limit ts_present ts_val
    ts_ecr out).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
