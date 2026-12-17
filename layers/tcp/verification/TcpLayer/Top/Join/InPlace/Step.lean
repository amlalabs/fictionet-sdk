import TcpLayer.Top.Join.SettleRel
import TcpLayer.Top.Join.ResolutionHost.Frame
import TcpLayer.Top.Join.InPlace.Names

/-! # A step on a row of the table keeps the open relation -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- A step of the rows that the base history reads as one SEND or RECEIVE of the host. -/
theorem OpenResolutionRelWithSettle.of_in_place
    {s s' : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle} {q : HostQ}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer × List U8}
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h)
    (onRow : OnRow q.1) (rows : RowsKept mem s s')
    (step : ∀ {l hBase settled}, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l hBase →
      NamesOk mem settled s l →
      ∃ es t, TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es)
          (hBase ++ [.above (.call q), .up (.answer x)]) ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At t es ∧
        ∀ nm count, q.1 = .ReceiveRead nm count → ∀ e ∈ es, e.receiveQuiet = false → es = [e] ∧ ∀ row,
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
          TcpEffect.ownsName row nm.generation → tcpNameId nm ∉ names (toHostLog l)) :
    ∃ es, OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s' (log ++ es)
      (h ++ [.above (.call (.inl q)), .up (.answer (.inl x))]) := by
  obtain ⟨kept, hBase, base⟩ := related
  obtain ⟨es, t, after, timed, receive⟩ := step base.1 base.2.1
  have names := base.2.1.of_row_step (lasting_settledBefore log) base.1.toRel onRow after.toRel rows timed receive
  have both := base.of_ordinary ⟨after, names⟩ rfl (fun marks => marks.of_waiterKept (.of_rowsKept rows))
  exact ⟨_, by simpa [liftEv, liftAsked, liftTold] using step_base kept base both⟩

end TcpLayerTopJoin
