import StackProofs.Top.Glue.PollTcpTakeGeneralRows
import StackProofs.Top.Glue.PollTcpTakePredictedRows
import TcpLayer.Effect.Tcp.TakeUnfiled
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Effect.Tcp.TakesArrive

/-! Native TCP receive congruence across row-agreeing tables (`RowsAgree`) for
`take_unfiled`, `take`, `take_with_ce`, `take_cookie_ack`, `take_with_mtu`, and
`Tcp::arrive` on transport datagrams and probe timers.

Every theorem preserves the exact returned answer, every non-row field of `Tcp`
(all 19 non-row fields including `flows`, `too_big`, `owed` FIFO, cookie state,
`cookie_ack_mtu`, `reports_owed`, and `device_mtu`), and `RowsAgree` on the
returned row tables, requiring only `RowsLawful rowOps` (with `TcpStorageLaws`
convenience wrappers via `laws.rows`) and zero row extensionality.

Separable boundary outside this module: `.Upward (.Error _ _)` (`Tcp.report`,
ICMP-only error handling), which is handled separately from unicast segment
arrival. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage (RowsLawful)

set_option autoImplicit false

namespace StackGlue.Poll

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "Host" => Tcp M B G C O
local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

local macro "peel_all " r:ident : tactic =>
  `(tactic| repeat (refine step_bind_rows $r (fun _ $r => ?_); try dsimp only at $r ⊢))

/-- `Tcp.take_unfiled` scans via `find_for`, attempts `take_predicted` and
`file`, and falls back to `take_general_looked` with `.Missing` or `.Found at_`. -/
theorem tcp_take_unfiled_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {now : U64} {ans : Arrived}
    (run : Tcp.take_unfiled tcp host network bytes syns now = ok (ans, next)) :
    ∃ written,
      Tcp.take_unfiled tcp { host with rows := other } network bytes syns now =
        ok (ans, { next with rows := written }) ∧
      RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.take_unfiled_eq] at run ⊢
  peel_all run
  obtain ⟨found, hFind, run⟩ := Library.bind_ok_inv run
  rw [tcp_find_for_rows same hFind, bind_ok]
  cases found with
  | none =>
    dsimp only at run ⊢
    exact tcp_take_general_looked_rows law same run
  | some at_ =>
    dsimp only at run ⊢
    obtain ⟨⟨opt, mid⟩, hPred, run⟩ := Library.bind_ok_inv run
    obtain ⟨midRows, hPredOther, hMidAgree⟩ := tcp_take_predicted_rows law same hPred
    rw [hPredOther, bind_ok]
    simp only [uncurry_apply_pair] at run ⊢
    cases opt with
    | none =>
      exact tcp_take_general_looked_rows law hMidAgree run
    | some taken =>
      dsimp only at run ⊢
      peel_all run
      refine step_ite_rows run (fun run => ?_) (fun run => ?_)
      · peel_all run
        obtain ⟨filed, hF, run⟩ := Library.bind_ok_inv run
        obtain ⟨hFOther, hFiledAgree⟩ := tcp_file_rows hMidAgree hF
        rw [hFOther, bind_ok]
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨midRows, rfl, hFiledAgree⟩
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨midRows, rfl, hMidAgree⟩

/-- `Tcp.take` steps the clock, checks fixed-header fast-path eligibility,
tries `find_filed` + `take_predicted` (or `take_unfiled`), and falls back to
`take_general_looked` on `.Found at_` or `.Unlooked`. -/
theorem tcp_take_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {now : U64} {ans : Arrived}
    (run : Tcp.take tcp host network bytes syns now = ok (ans, next)) :
    ∃ written,
      Tcp.take tcp { host with rows := other } network bytes syns now =
        ok (ans, { next with rows := written }) ∧
      RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.take_eq] at run ⊢
  obtain ⟨⟨now1, s1⟩, hClk, run⟩ := Library.bind_ok_inv run
  obtain ⟨hClkOther, hClkAgree⟩ := tcp_step_clock_rows same hClk
  rw [hClkOther, bind_ok]
  dsimp only at run ⊢
  refine step_ite_rows run (fun run => ?_) (fun run => ?_)
  · peel_all run
    refine step_ite_rows run (fun run => ?_) (fun run => ?_)
    · obtain ⟨filed, hFind, run⟩ := Library.bind_ok_inv run
      rw [tcp_find_filed_rows hClkAgree hFind, bind_ok]
      cases filed with
      | none =>
        dsimp only at run ⊢
        exact tcp_take_unfiled_rows law hClkAgree run
      | some at_ =>
        dsimp only at run ⊢
        obtain ⟨⟨opt, s2⟩, hPred, run⟩ := Library.bind_ok_inv run
        obtain ⟨s2Rows, hPredOther, hS2Agree⟩ := tcp_take_predicted_rows law hClkAgree hPred
        rw [hPredOther, bind_ok]
        simp only [uncurry_apply_pair] at run ⊢
        cases opt with
        | none =>
          exact tcp_take_general_looked_rows law hS2Agree run
        | some taken =>
          dsimp only at run ⊢
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨s2Rows, rfl, hS2Agree⟩
    · exact tcp_take_general_looked_rows law hClkAgree run
  · exact tcp_take_general_looked_rows law hClkAgree run

/-- `Tcp.take_with_ce` dispatches CE-marked segments to `take_general` and
unmarked segments to `take`. -/
theorem tcp_take_with_ce_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {ans : Arrived}
    (run : Tcp.take_with_ce tcp host network bytes syns ce now = ok (ans, next)) :
    ∃ written,
      Tcp.take_with_ce tcp { host with rows := other } network bytes syns ce now =
        ok (ans, { next with rows := written }) ∧
      RowsAgree rowOps next.rows written := by
  rw [TcpLayerTakeWithCe.take_with_ce_eq] at run ⊢
  cases ce with
  | true =>
    simp only [↓reduceIte] at run ⊢
    exact tcp_take_general_rows law same run
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run ⊢
    exact tcp_take_rows law same run

/-- `Tcp.take_cookie_ack` factors through `take_with_ce`, `take_general_with_mtu`,
and `take` with `cookie_ack_mtu := mtu` restored to `0#u32`. -/
theorem tcp_take_cookie_ack_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {mtu : U32} {ans : Arrived}
    (run : Tcp.take_cookie_ack tcp host network bytes syns ce now mtu = ok (ans, next)) :
    ∃ written,
      Tcp.take_cookie_ack tcp { host with rows := other } network bytes syns ce now mtu =
        ok (ans, { next with rows := written }) ∧
      RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.take_cookie_ack_eq] at run ⊢
  refine step_ite_rows run (fun run => tcp_take_with_ce_rows law same run) (fun run => ?_)
  peel_all run
  refine step_ite_rows run (fun run => tcp_take_with_ce_rows law same run) (fun run => ?_)
  cases ce with
  | true =>
    simp only [↓reduceIte] at run ⊢
    exact tcp_take_general_with_mtu_rows law same run
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run ⊢
    obtain ⟨⟨arr, s1⟩, hTake, run⟩ := Library.bind_ok_inv run
    obtain ⟨written, hTakeOther, hAgree⟩ :=
      tcp_take_rows law (host := { host with cookie_ack_mtu := mtu }) same hTake
    rw [hTakeOther, bind_ok]
    simp only [uncurry_apply_pair] at run ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨written, rfl, hAgree⟩

/-- Primary Lane 13c handoff theorem: unconditional row-agreement congruence
for `Tcp.take_with_mtu` at arbitrary `mtu`, `ce`, `syns`, and `bytes`, requiring
only `RowsLawful rowOps` (zero row extensionality). Preserves the exact returned
`Arrived` answer, every non-row field of `Tcp`, and `RowsAgree` on the returned
row tables. -/
theorem tcp_take_with_mtu_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {mtu : U32} {ans : Arrived}
    (run : Tcp.take_with_mtu tcp host network bytes syns ce now mtu = ok (ans, next)) :
    ∃ written,
      Tcp.take_with_mtu tcp { host with rows := other } network bytes syns ce now mtu =
        ok (ans, { next with rows := written }) ∧
      RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.take_with_mtu_eq] at run ⊢
  refine step_ite_rows run (fun run => tcp_take_with_ce_rows law same run) (fun run => ?_)
  dsimp only at run ⊢
  refine step_ite_rows run (fun run => ?_) (fun run => tcp_take_general_with_mtu_rows law same run)
  peel_all run
  refine step_ite_rows run (fun run => ?_) (fun run => tcp_take_general_with_mtu_rows law same run)
  exact step_ite_rows run (fun run => tcp_take_with_ce_rows law same run)
    (fun run => tcp_take_cookie_ack_rows law same run)

/-- Symmetric `RowsAgree rowOps other host.rows` phrasing of `tcp_take_with_mtu_rows`. -/
theorem tcp_take_with_mtu_rows_symm (law : RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps other host.rows)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {mtu : U32} {ans : Arrived}
    (run : Tcp.take_with_mtu tcp host network bytes syns ce now mtu = ok (ans, next)) :
    ∃ written,
      Tcp.take_with_mtu tcp { host with rows := other } network bytes syns ce now mtu =
        ok (ans, { next with rows := written }) ∧
      RowsAgree rowOps next.rows written :=
  tcp_take_with_mtu_rows law same.symm run

/-- Convenience wrapper for callers carrying `TcpLayerTopInv.TcpStorageLaws tcp`. -/
theorem tcp_take_with_mtu_rows_of_laws (laws : TcpLayerTopInv.TcpStorageLaws tcp)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {mtu : U32} {ans : Arrived}
    (run : Tcp.take_with_mtu tcp host network bytes syns ce now mtu = ok (ans, next)) :
    ∃ written,
      Tcp.take_with_mtu tcp { host with rows := other } network bytes syns ce now mtu =
        ok (ans, { next with rows := written }) ∧
      RowsAgree rowOps next.rows written :=
  tcp_take_with_mtu_rows laws.rows same run

/-- Full `Tcp::arrive` row-agreement congruence for every transport datagram
(`.Upward (.Transport protocol d)` — unicast non-group via `tcp_take_with_mtu_rows`,
and unicast group / broadcast / multicast via `tcp_step_clock_rows`). -/
theorem tcp_takes_arrive_transport_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    {now : U64} {protocol : U8} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {taken : fictionet_core.layer.Arrival
      (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError)
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8)))}
    (run : (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple tcp).arrive
      host now (.Upward (.Transport protocol d)) = ok (taken, next)) :
    ∃ written,
      (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple tcp).arrive
        { host with rows := other } now (.Upward (.Transport protocol d)) =
        ok (taken, { next with rows := written }) ∧
      RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.takes_arrive_transport_eq] at run ⊢
  cases hd : d.delivery with
  | Unicast =>
    simp only [hd] at run ⊢
    peel_all run
    refine step_ite_rows run (fun run => ?_) (fun run => ?_)
    · obtain ⟨⟨_, s1⟩, hClk, run⟩ := Library.bind_ok_inv run
      obtain ⟨hClkOther, hClkAgree⟩ := tcp_step_clock_rows same hClk
      rw [hClkOther, bind_ok]
      simp only [uncurry_apply_pair] at run ⊢
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨other, rfl, hClkAgree⟩
    · peel_all run
      obtain ⟨⟨_, s1⟩, hTake, run⟩ := Library.bind_ok_inv run
      obtain ⟨written, hTakeOther, hAgree⟩ := tcp_take_with_mtu_rows law same hTake
      rw [hTakeOther, bind_ok]
      simp only [uncurry_apply_pair] at run ⊢
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨written, rfl, hAgree⟩
  | Broadcast | Multicast =>
    simp only [hd] at run ⊢
    obtain ⟨⟨_, s1⟩, hClk, run⟩ := Library.bind_ok_inv run
    obtain ⟨hClkOther, hClkAgree⟩ := tcp_step_clock_rows same hClk
    rw [hClkOther, bind_ok]
    simp only [uncurry_apply_pair] at run ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨other, rfl, hClkAgree⟩

/-- `Tcp::arrive` row-agreement congruence for `.ProbeDue` (advances only clock). -/
theorem tcp_takes_arrive_probe_rows
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    {now : U64} {p : U8} {pn : fictionet_interface_datagrams.PathNotice}
    {taken : fictionet_core.layer.Arrival
      (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError)
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8)))}
    (run : (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple tcp).arrive
      host now (.ProbeDue p pn) = ok (taken, next)) :
    (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple tcp).arrive
      { host with rows := other } now (.ProbeDue p pn) =
      ok (taken, { next with rows := other }) ∧
    RowsAgree rowOps next.rows other := by
  change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
    tcp host now (.ProbeDue p pn) = ok (taken, next) at run
  change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
    tcp { host with rows := other } now (.ProbeDue p pn) = ok (taken, { next with rows := other }) ∧ _
  rw [TcpEffect.Tcp.takes_arrive_eq, TcpEffect.Tcp.arrive_slow_eq] at run ⊢
  dsimp only at run ⊢
  obtain ⟨⟨_, s1⟩, hClk, run⟩ := Library.bind_ok_inv run
  obtain ⟨hClkOther, hClkAgree⟩ := tcp_step_clock_rows same hClk
  rw [hClkOther, bind_ok]
  simp only [uncurry_apply_pair] at run ⊢
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  exact ⟨rfl, hClkAgree⟩

#print axioms tcp_take_unfiled_rows
#print axioms tcp_take_rows
#print axioms tcp_take_with_ce_rows
#print axioms tcp_take_cookie_ack_rows
#print axioms tcp_take_with_mtu_rows
#print axioms tcp_take_with_mtu_rows_symm
#print axioms tcp_take_with_mtu_rows_of_laws
#print axioms tcp_takes_arrive_transport_rows
#print axioms tcp_takes_arrive_probe_rows

end StackGlue.Poll
