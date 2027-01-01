import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Row.Flags
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Tos
import TcpLayer.Lemmas.Stream.ResendGate

/-! # What `prepare` fixed about the row it chose

The facts the row-emit residual reads from the `prepare` that chose the row: the planner's
flag facts and the held-planner bound (`prepare_row_plan_facts`), the R1/R2 check the plan
passed (`prepare_resend_gate_owes`), and the TOS byte the IP header carries
(`prepare_row_tx_tos`). They read the row, the built plan, the clock and the header only. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmitResidual

variable {M Bf Rn Rw Ow : Type}

/-- The facts about the chosen row that the `prepare` choosing it fixed. -/
structure PreparedRowPlan (mem : memory.Memory M Bf Rn Rw Ow) (s' : Tcp M Bf Rn Rw Ow)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (row : conn.Conn Bf Rn) : Prop where
  flags : PlanFlagFacts row s'.built.plan
  held : HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built.plan
  gate : TcpLayerTopStreamResendGate.ResendGate row s'.clock s'.built.plan
  owes : row.owes = true
  tos : ∃ tos : U8,
    conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan.seq s'.built.plan.text s'.built.plan.flags = ok tos ∧
    hd.requested.tos = tos

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The row `prepare` chose has the facts it fixed. -/
theorem PreparedRowPlan.of_prepare {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (hslot : SlotSome mem s' at_ row) :
    PreparedRowPlan mem s' hd row where
  flags := (prepare_row_plan_facts laws now hd at_ row prep selected hslot).1
  held := (prepare_row_plan_facts laws now hd at_ row prep selected hslot).2
  gate := (TcpLayerTopStreamResendGate.prepare_resend_gate_owes laws now hd at_ row prep selected hslot).1
  owes := (TcpLayerTopStreamResendGate.prepare_resend_gate_owes laws now hd at_ row prep selected hslot).2
  tos := prepare_row_tx_tos now hd at_ row hRows prep selected hslot

/-- The ECN field of the header's TOS byte is ECT(0) or ECT(1) only with ECN agreed. -/
theorem PreparedRowPlan.tx_ect {mem : memory.Memory M Bf Rn Rw Ow} {s' : Tcp M Bf Rn Rw Ow}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {row : conn.Conn Bf Rn} (P : PreparedRowPlan mem s' hd row) :
    ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)) = true →
      row.agreed.ecn = .On := by
  obtain ⟨tos, htx, heq⟩ := P.tos
  rw [heq]
  exact tx_ect_of_tx_tos row _ _ _ tos htx

end TcpLayerTopTimersRowEmitResidual
