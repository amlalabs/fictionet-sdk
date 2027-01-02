import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Top.Calls.MadeDown
import TcpLayer.Top.Calls.SegmentOnRecord
import TcpLayer.Top.Calls.SynNoReset
import TcpLayer.Top.Join.SynOnRecord

/-! # A SYN gets on record only with a segment that goes down -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {tx : Tx}

theorem no_syn_of_no_down {before made : List (CallsEv Msg)} {past : List LayerEv}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s (before ++ made) past) (down : ∀ e ∈ made, e.down = [])
    {id : Nat}
    {y : Tagged Msg} {more : SendMore} (there : .conn id y ∈ toHostLog made) (is : y.ev = .entry (.sent tx more)) :
    tx.seg.header.flags.syn = false := by
  by_contra syn
  replace syn := Bool.of_not_eq_false syn
  obtain ⟨_, reads, -⟩ := rel.witness
  have inside : .conn id y ∈ toHostLog (before ++ made) := by
    rw [toHostLog_append]; exact List.mem_append_right _ there
  obtain ⟨_, _, ends, -⟩ := sent_between reads inside is
  obtain ⟨e, among, _, _, _, _, _, _, gives⟩ := sent_made_down
    (fun e here => rel.clock_inv.log_owes.resets e (List.mem_append_right _ here)) there is
    (syn_no_reset reads (mem_subLog_of_entry inside) is syn) ends
  exact List.ne_nil_of_mem gives (down e among)

end TcpTop
