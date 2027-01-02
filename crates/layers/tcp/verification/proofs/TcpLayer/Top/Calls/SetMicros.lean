import TcpLayer.Effect.Tcp.SetMicros
import TcpLayer.Lemmas.RowsInvPlus.WithUnread
import TcpLayer.Top.Calls.Relation

/-! # `Tcp::set_micros`

The stack gives TCP the microseconds of its clock before every poll. No clause of the relation reads
them, and the call adds nothing to the log: they only choose the next initial sequence number. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpLayerTopJoin.TcpSettleEv} {h : List TcpLayerTopJoin.LayerEvSettle}

/-- The call writes the microseconds and nothing else. -/
theorem set_micros (micros : U64) : Tcp.set_micros mem s micros = ok { s with micros } :=
  TcpEffect.Tcp.set_micros_eq mem s micros

/-- The relation holds at any microseconds. -/
theorem TcpRel.withMicros (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) (micros : U64) :
    TcpRel mem laws config key cookieKey deviceMtu { s with micros } log h := by
  obtain ⟨kept, base, inv, names, waits, trace, agrees, accounted, held, due, skips, leads⟩ := rel
  exact ⟨kept, base, inv.with_unread _ _ _ micros _, { names with }, waits, trace, agrees, accounted, { held with }, due,
    skips, { leads with known := { leads.known with } }⟩

end TcpTop
