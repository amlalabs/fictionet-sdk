import TcpLayer.Lemmas.Close.Spec.SlotEnds
import TcpLayer.Lemmas.Recoverable.ConnLogs

/-! # The connection log an accepted reset leaves

The peer's reset `x` adds its receipt and the report of the end to the log (`resetInc`).
`rowEnd_of_accepted_reset` is the clause of the row it closes (`ResetKeeps`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopCloseRowEnd

/-- The log of `inc` after the reset `x` and the report `rep` at `t`. -/
abbrev resetInc (inc : Inc Msg) (x : Rx) (m : RecvMore) (t : Nat) (rep : Report) : Inc Msg :=
  { inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.report t rep)] }

/-- What the row the reset closed keeps, and the end it records. -/
structure ResetKeeps {Bf Rn : Type} (row row' : conn.Conn Bf Rn) : Prop where
  buffer : row'.recv_buffer = row.recv_buffer
  fin : row'.incarnation.recv.fin = row.incarnation.recv.fin
  orphaned : row'.orphaned = row.orphaned
  ended : row'.incarnation.ended = some (TcpLayerReset.endReason row)

theorem rowEnd_of_accepted_reset {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {slot : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    {t : Nat} {rep : Report}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s slot row) (connected : HasFourTuple row.state)
    (record : cs (slotRecordId slot row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (action : x.d.action = .reset)
    (queued : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.queued = rs.queued)
    (keeps : ResetKeeps row row') (generation : row'.generation = row.generation) :
    RowEnd (bufLaw laws) row' (init ++ [resetInc inc x m t rep]) := by
  refine rowEnd_of_slot_reset (m := m) (es := [.report t rep]) reads rows present connected record hm rfl
    ?_ action rfl rfl queued rfl (by simp) rfl keeps.buffer keeps.fin keeps.orphaned generation
    keeps.ended
  show entries (inc.carried ++ ((inc.own ++ [.entry (.received x m)]) ++ [.entry (.report t rep)])) = _
  rw [← List.append_assoc, ← List.append_assoc, TcpLayerTopRecoverable.entries_append,
    TcpLayerTopRecoverable.entries_append]
  show (entries inc.log ++ [.received x m]) ++ [.report t rep] = _
  rw [List.append_assoc]
  rfl

#print axioms rowEnd_of_accepted_reset

end TcpLayerTopCloseRowEnd
