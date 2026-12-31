import TcpLayer.Lemmas.Data.Recv.CallReceiveRecords
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Top.Join.ReceiveMeets
import TcpLayer.Top.Join.StrictForm

/-! # The RECEIVE of a host that keeps its names

`receive_meets`: over the host's invariant and the names it gave, a RECEIVE meets the form and is
refused off the record only on a name that no row holds. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {settled : Nat → Nat → Prop}

theorem receive_meets : ReceiveMeets mem config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    (WithNames mem settled (TcpTopInvPlus mem laws config key cookieKey deviceMtu))
    (TcpTopInvPlus mem laws config key cookieKey deviceMtu) := by
  intro s l h now nm count data before
  obtain ⟨inv, names, -⟩ := before
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := inv.witness_records
  obtain ⟨x, s', es, steps, call, rel, at_, on, recs, free⟩ :=
    TcpLayerTopDataRecv.call_receive_records now nm count data inv.toRel reads rows notBefore due
      (fun row slot => records.ends nm.row row slot) fun row slot given => names.named slot given
  exact ⟨x, s', es, steps, call, .of_step rel recs records, at_, on, free⟩

#print axioms receive_meets

end TcpLayerTopJoin
