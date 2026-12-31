import RfcFormTcpInPlace
import TcpLayer.Lemmas.RowsInvPlus.Host.Steps
import TcpLayer.Effect.Conn.MatchesName
import TcpLayer.Inv.TopInv.TcpTopRel

/-! # What a host owes for a RECEIVE

A RECEIVE is answered from the record of its name as long as a row holds the name, so it is
the one call whose proof reads more of the host than `TcpTopInvPlus`: that the log names
each row (`NamesOk`). The top theorems take it apart from the other calls (`ReceiveMeets`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type}

/-- The call is a RECEIVE. -/
def IsReceive (q : HostQ) : Prop := ∃ nm count, q.1 = .ReceiveRead nm count

/-- The RECEIVE of a host on the relation `Rel`, over the form with every name settled: what
a call owes with its log steps, and that the host logs a refusal of its own only when no row holds the name. -/
def ReceiveMeets (mem : memory.Memory M Bf Rn Rw Ow) (receiveBytes : Nat → Usize) (deviceMtu : U32)
    (key : Std.Array U8 32#usize) (cookies : Option Cookie.Tag)
    (Rel Rel' : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop) : Prop :=
  let r := tcpHostForm receiveBytes deviceMtu key cookies
  ∀ {s l h} (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize)
    (data : Slice U8), Rel s l h →
    ∃ x s' es, es = TcpLayerTopRowsInvPlus.receiveSteps mem s nm (.ReceiveRead nm count, data) (r.clock l now) x ∧
      inPlaceCall mem s now (.ReceiveRead nm count, data) = ok (x, s') ∧
      Rel' s' (l ++ es) (h ++ [.above (.call (.ReceiveRead nm count, data)), .up (.answer x)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ e ∈ es, e.receiveQuiet = false → es = [e] ∧ ∀ row,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
        TcpEffect.ownsName row nm.generation → tcpNameId nm ∉ HostForm.names (toHostLog l)

end TcpLayerTopJoin
