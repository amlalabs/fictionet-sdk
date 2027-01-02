import TcpLayer.Inv.TopInv.ActiveOfOpen
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Top.Join.SteadyRows

/-! # What the rows of the host are between two calls -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerNoHangs TcpRowKept

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow}
  {log : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}

/-- A host with nothing on record has no connection. -/
theorem closed_of_start (initial : TcpTopInvPlus mem laws config key cookieKey deviceMtu s [] h) (slot : SlotSome mem s i row) :
    row.incarnation.state = .Closed := by
  obtain ⟨_, -, rows, -⟩ := initial.witness
  by_contra open_
  exact nomatch (active_of_open rows.1 slot open_).choose_spec.1.in_names

theorem Steady.of_settled (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h) (slot : SlotSome mem s i row)
    (settled : Settled row) : Steady row := by
  refine ⟨settled, fun state => ?_⟩
  obtain ⟨_, -, rows, early, -⟩ := inv.witness
  have four : HasFourTuple row.state := by rw [show row.state = _ from state]; trivial
  have wf := (rows.1.slot_wf i row slot).connected four
  exact ⟨(congrArg UScalar.val (((rows.1.rows i row slot).syn_una_iss_sync four).1 (.inr state))).le, wf.config_valid,
    wf.estimate_bounded, (early.rtt_min_floor i row slot).1, wf.rto_min⟩

end TcpLayerTopJoin
