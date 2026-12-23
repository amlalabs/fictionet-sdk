import TcpLayer.Lemmas.Late.Clock
import TcpLayer.Lemmas.NothingLeft.OpenRow
import TcpLayer.Lemmas.NothingLeft.PutOff

/-! # A first SYN that did not go was put off

The row of the connection owes its SYN or SYN,ACK, so a `prepare` with no segment put it off. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerNothingLeft

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle}

/-- An open connection under any reading whose first SYN did not go was put off at this very time. -/
theorem first_syn_put_off (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (none_ : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project (l ++ es))) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project (l ++ es)))) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false)
    (opened : phase inc.agreed inc.proto ≠ .start ∨ activeOpen inc.log = true)
    (unsent : ourSyns inc.proto = []) :
    Tcp.waits_below mem s' = ok true ∧
      CallsEv.deferred ((tcpForm config key cookieKey deviceMtu).clock l now) nm ∈ project (l ++ es) := by
  rw [TcpTop.clock_of_rel rel]
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨-, _, inv', -⟩ := rel'
  obtain ⟨own, reads₀, rows, -, due⟩ := inv'.toRel.witness
  obtain ⟨i, row, inc₀, active, rfl, four, proto, -⟩ :=
    row_of_open inv'.toRel reads₀ rows reads named member live (holds_tcb live opened)
  exact owing_row_put_off inv.toRel none_ inv'.toRel.host_queue active.1 active.2.1
    (first_syn_owed reads₀ rows due active four ((Uniq.ourSyns_protoRel proto).trans unsent))

end TcpLayerNothingLeft
