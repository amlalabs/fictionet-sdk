import TcpLayer.Lemmas.Late.PlansSyn
import TcpLayer.Lemmas.NothingLeft.OpenRow
import TcpLayer.Lemmas.NothingLeft.PutOff

/-! # Before the wake, a first SYN that did not go was put off

The row of the connection owes its SYN or SYN,ACK, and plans it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerNothingLeft

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {w : U64} {t : Nat}

/-- An open connection under any reading whose first SYN did not go was put off at the host's clock. -/
theorem first_syn_put_off (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) (later : t < w.val) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false)
    (opened : phase inc.agreed inc.proto ≠ .start ∨ activeOpen inc.log = true)
    (unsent : ourSyns inc.proto = []) : PutOff mem s nm := by
  obtain ⟨own, reads₀, rows, -, due⟩ := rel.witness
  obtain ⟨i, row, inc₀, active, rfl, four, proto, -⟩ :=
    row_of_open rel reads₀ rows reads named member live (holds_tcb live opened)
  obtain ⟨owes, atIss⟩ := first_syn_owed reads₀ rows due active four ((Uniq.ourSyns_protoRel proto).trans unsent)
  have timed : row.state ≠ .TimeWait := fun waits => by
    have wf := (rows.slot_wf i row active.1).connected four
    have := wf.iss_le_una; have := wf.una_le_next
    rcases (rows.syn_una_iss_sync i row active.1 four).2 (UScalar.eq_of_val_eq (by rw [atIss] at this; omega))
      with is | is | is | is <;> cases is.symm.trans waits
  exact owing_put_off rows rel.host_queue run later active.1 active.2.1 owes
    (TcpLayerLetGo.plans_first_syn four timed atIss)

end TcpLayerNothingLeft
