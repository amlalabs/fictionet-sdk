import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PreparedRowPlan
import TcpLayer.Lemmas.Timers.Row.TwLive.PrepareRowTwLive

/-! # The row a host has chosen to send from

`ChosenRow mem s' at_ hd row`: the host has `Prepared.Row at_` with `row` at that slot, and
the row has every fact the `prepare` that chose it fixed: it is ready for the built plan
(`PreparedRowReady`), the plan's FIN and text facts, the row's clock, the header's TOS byte
and IP fields, the planner facts the row-emit residual reads (`PreparedRowPlan`), and a
TIME-WAIT row there is live. `ChosenRow.of_prepare` gives them after `prepare`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmit

variable {M Bf Rn Rw Ow : Type}

/-- The row at the chosen slot, with the facts the choosing `prepare` fixed. -/
structure ChosenRow (mem : memory.Memory M Bf Rn Rw Ow) (s' : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (row : conn.Conn Bf Rn) : Prop where
  selected : s'.prepared = .Row at_
  slot : SlotSome mem s' at_ row
  ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len
  finOk : TcpLayerSegmentFin.FinOk row s'.built.plan
  span : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan
  rowNow : row.now = s'.clock
  send : ∃ tos : U8,
    conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan.seq s'.built.plan.text s'.built.plan.flags = ok tos ∧
    send_of_with row.incarnation.ends.network hd.len tos row.settings.hop_limit =
      ok hd.requested ∧
    tos.val / 4 = row.settings.tos.val / 4
  plan : TcpLayerTopTimersRowEmitResidual.PreparedRowPlan mem s' hd row
  twLive : ∀ c, SlotSome mem s' at_ c → TcpLayerTopInv.TimersPast s'.clock c

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The row `prepare` chose. -/
theorem ChosenRow.of_prepare {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (at_ : Usize)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (rel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (row : conn.Conn Bf Rn) (hslot : SlotSome mem s' at_ row) :
    ChosenRow mem s' at_ hd row := by
  obtain ⟨row0, hslot0, ready, finOk, span, _, _, rowNow, tos, tosRun, send, div, _⟩ :=
    prepare_row_origin_spec now hd at_ rel prep selected rel'
  have ⟨_, _, _, hr0⟩ := hslot0
  have ⟨_, _, _, hr⟩ := hslot
  have same : row0 = row := Option.some.inj (ok_inj (hr0.symm.trans hr))
  subst row0
  obtain ⟨_, _, rows, _, _⟩ := rel'.witness
  exact
    { selected := selected
      slot := hslot
      ready := ready
      finOk := finOk
      span := span
      rowNow := rowNow
      send := ⟨tos, tosRun, send, div⟩
      plan := TcpLayerTopTimersRowEmitResidual.PreparedRowPlan.of_prepare now hd at_ row rows prep
        selected hslot
      twLive := (TcpLayerTopTimersRowTwLive.prepare_row_tw_live rel prep selected).2 }

end TcpLayerTopTimersRowEmit
