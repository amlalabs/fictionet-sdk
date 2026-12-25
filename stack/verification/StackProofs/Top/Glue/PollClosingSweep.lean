import StackProofs.Top.Glue.PollTcpRoomsEnded
import StackProofs.Top.Glue.PollClosingSweepRows
import StackProofs.Top.Glue.PollReach
import StackProofs.Top.Glue.TransportReportPull

/-! Closing sweep receipt for `sockets.upper.SocketSet.finish_egress_poll`
(`PollPublicRun.lean:155`, `PollReach.lean:290`): lifts `pull_reports`,
`sweep_leaving`, `Tcp.settle`, and `settle_pending` bookkeeping into
`PollReach` and `RelatedByRows`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackDriven.Prepare (transportsTakes transportsLearns networkTakes networkTold)

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private abbrev udpTakesOf (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr) :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
    udpMem

/-- Bookkeeping and post-sweep closing wake facts guaranteed by
`sockets.upper.SocketSet.finish_egress_poll`. -/
structure ClosingSweepBookkeeping
    (tcp : sockets.TcpMemory TM TE B G C O)
    (before : Sockets) (swept : Bool) (after : Sockets) : Prop where
  udpKept : after.udp = before.udp
  countKept : after.tcp.count = before.tcp.count
  nowKept : after.tcp.now = before.tcp.now
  touchedFalse : after.tcp.touched = false
  calledCleared : before.tcp.touched = true → after.tcp.called = false
  reportedCleared : before.tcp.touched = true → after.tcp.reported = false
  /-- A report the closing sweep itself takes from the layer counts too. -/
  sweptEq : ∃ told,
    swept = (before.arrived_changed || before.tcp.touched && (before.tcp.called || before.tcp.reported || told)) ∧
    (told = true ↔ before.tcp.touched = true ∧ before.tcp.pending = true ∧
      StackEffect.SweepHasReport tcp before.tcp)
  arrivedCleared : after.arrived_changed = false
  pendingWake :
    before.tcp.touched = true → before.tcp.pending = true →
    after.tcp.host.reports_owed = false ∧
    (after.tcp.pending = false →
      sockets.tcp.TcpSockets.any_leaving tcp after.tcp = ok false ∧
      (after.tcp.count = 0#usize →
        fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
          tcp.fictionet_layer_tcpmemoryMemoryInst after.tcp.host = ok core.num.U64.MAX))

/-- Lift a single TCP pull into `pollTakes.pull` on the full joined chain
when the network pull is idle (and, for an empty TCP pull, UDP's pull leaves
its state unchanged). -/
private theorem joined_pull_tcp_step
    {joined : Layers} {now : U64}
    {report : layer.Pulled (fictionet_interface_streams.Notice
      fictionet_interface_streams.tcp.TcpRowReport
      fictionet_interface_streams.tcp.TcpError)}
    {nextTcp : fictionet_layer_tcp.Tcp TM B G C O}
    (networkIdle : (networkTakes R MB).pull joined.lower now = ok (.Nothing, joined.lower))
    (udpNoop : report = .Nothing →
      ∃ p, (udpTakesOf Udp).pull joined.upper.second now = ok (p, joined.upper.second))
    (step : (tcpTakesOf Tcp).pull joined.upper.first now = ok (report, nextTcp)) :
    ∃ p, (pollTakes tcp udp R MB).pull joined now =
      ok (p, { joined with upper := { joined.upper with first := nextTcp } }) := by
  have hPair : ∃ p, (transportsTakes Tcp Udp).pull joined.upper now =
      ok (p, { joined.upper with first := nextTcp }) := by
    unfold transportsTakes
    dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither]
    unfold layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull
    rw [step, Std.bind_ok]
    simp only [Std.uncurry_apply_pair]
    cases report with
    | Up a => exact ⟨.Up (.First a), rfl⟩
    | Taken => exact ⟨.Taken, rfl⟩
    | Nothing =>
      dsimp only
      obtain ⟨p1, hp1⟩ := udpNoop rfl
      dsimp only [udpTakesOf] at hp1
      rw [hp1, Std.bind_ok]
      simp only [Std.uncurry_apply_pair]
      cases p1 with
      | Up b => exact ⟨.Up (.Second b), rfl⟩
      | Taken => exact ⟨.Taken, rfl⟩
      | Nothing => exact ⟨.Nothing, rfl⟩
  obtain ⟨p, hPair⟩ := hPair
  refine ⟨p, ?_⟩
  unfold pollTakes
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.pull layer.pull_through
  rw [networkIdle, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  unfold transportsTakes at hPair
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither] at hPair
  rw [hPair, Std.bind_ok]
  simp only [Std.uncurry_apply_pair, Std.bind_ok]

/-- Lift a finite `TcpPullSteps` sequence to `PollReach`: needs zero premises
when `reports = []`, and uses `Reach.pull` via `networkIdle` (plus `udpNoop`
on any `.Nothing` step) otherwise. -/
theorem tcp_pull_steps_reaches
    {Q A : Type} {api : Api Layers Q A}
    {joined : Layers} {now : U64}
    {reports : List (layer.Pulled (fictionet_interface_streams.Notice
      fictionet_interface_streams.tcp.TcpRowReport
      fictionet_interface_streams.tcp.TcpError))}
    {nextTcp : fictionet_layer_tcp.Tcp TM B G C O}
    (steps : TcpPullSteps Tcp now joined.upper.first reports nextTcp)
    (networkIdle : reports ≠ [] →
      (networkTakes R MB).pull joined.lower now = ok (.Nothing, joined.lower))
    (udpNoop : .Nothing ∈ reports →
      ∃ p, (udpTakesOf Udp).pull joined.upper.second now = ok (p, joined.upper.second)) :
    PollReach tcp udp api joined { joined with upper := { joined.upper with first := nextTcp } } := by
  generalize hsrc : joined.upper.first = src at steps
  induction steps generalizing joined with
  | nil _ =>
    cases hsrc
    exact Reach.start
  | @cons a b c rep rest hstep htail ih =>
    cases hsrc
    have hnet : (networkTakes R MB).pull joined.lower now = ok (.Nothing, joined.lower) :=
      networkIdle (List.cons_ne_nil _ _)
    have hudp : rep = .Nothing →
        ∃ p, (udpTakesOf Udp).pull joined.upper.second now = ok (p, joined.upper.second) := by
      intro hEq
      subst hEq
      exact udpNoop (List.mem_cons_self ..)
    obtain ⟨p, hpull⟩ := joined_pull_tcp_step (tcp := tcp) (udp := udp) hnet hudp hstep
    let mid : Layers := { joined with upper := { joined.upper with first := b } }
    have h1 : PollReach tcp udp api joined mid := Reach.pull Reach.start hpull
    have h2 : PollReach tcp udp api mid { mid with upper := { mid.upper with first := c } } :=
      ih (joined := mid) (fun _ => hnet) (fun hmem => udpNoop (List.mem_cons_of_mem rep hmem)) rfl
    exact PollReach.append h1 h2

/-- Lift a finite `TcpSettleSteps` sequence to `PollReach` via a parametric
`settleCall` step hook (takes 0 steps and never invokes `settleCall` when
`settled = []`). -/
theorem tcp_settle_steps_reaches
    {Q A : Type} {api : Api Layers Q A}
    {initial joined : Layers} {settled : List Usize}
    {nextTcp : fictionet_layer_tcp.Tcp TM B G C O}
    (prior : PollReach tcp udp api initial joined)
    (steps : TcpSettleSteps Tcp joined.upper.first settled nextTcp)
    (settleCall : ∀ (j : Layers) (at_ : Usize) (nextHost : fictionet_layer_tcp.Tcp TM B G C O),
      PollReach tcp udp api initial j →
      fictionet_layer_tcp.Tcp.settle Tcp j.upper.first at_ = ok (true, nextHost) →
      PollReach tcp udp api j { j with upper := { j.upper with first := nextHost } }) :
    PollReach tcp udp api joined { joined with upper := { joined.upper with first := nextTcp } } := by
  generalize hsrc : joined.upper.first = src at steps
  induction steps generalizing joined with
  | nil _ =>
    cases hsrc
    exact Reach.start
  | @cons a b c at_ rest hstep htail ih =>
    cases hsrc
    let mid : Layers := { joined with upper := { joined.upper with first := b } }
    have h1 : PollReach tcp udp api joined mid := settleCall joined at_ b prior hstep
    have h2 : PollReach tcp udp api mid { mid with upper := { mid.upper with first := c } } :=
      ih (joined := mid) (PollReach.append prior h1) rfl
    exact PollReach.append h1 h2

/-- Unconditional bookkeeping and closing wake receipt for
`sockets.upper.SocketSet.finish_egress_poll`. -/
theorem finish_egress_poll_bookkeeping
    (rowsLaw : Machines.Storage.RowsLawful rowOps)
    {before after : Sockets} {swept : Bool}
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp before = ok (swept, after)) :
    ClosingSweepBookkeeping tcp before swept after := by
  unfold sockets.upper.SocketSet.finish_egress_poll at sweep
  cases ht : before.tcp.touched with
  | false =>
    rw [ht, ite_eq_right Bool.false_ne_true] at sweep
    cases Library.ok_inj sweep
    exact ⟨rfl, rfl, rfl, ht,
      (fun hc => by rw [ht] at hc; cases hc),
      (fun hc => by rw [ht] at hc; cases hc),
      ⟨false, by simp [ht], by simp [ht]⟩, rfl,
      (fun hc => by rw [ht] at hc; cases hc)⟩
  | true =>
    rw [ht, ite_eq_left rfl] at sweep
    obtain ⟨⟨entries, ep, rg⟩, _, sweep⟩ := Library.bind_ok_inv sweep
    simp only [Std.uncurry_apply_pair] at sweep
    cases hp : before.tcp.pending with
    | false =>
      rw [hp, ite_eq_right Bool.false_ne_true] at sweep
      cases Library.ok_inj sweep
      exact ⟨rfl, rfl, rfl, rfl, (fun _ => rfl), (fun _ => rfl), ⟨false, by simp [ht], by simp [hp]⟩, rfl,
        (fun _ hc => by rw [hp] at hc; cases hc)⟩
    | true =>
      rw [hp, ite_eq_left rfl] at sweep
      obtain ⟨⟨told, ts⟩, hsettle, sweep⟩ := Library.bind_ok_inv sweep
      cases Library.ok_inj sweep
      obtain ⟨_, _, _, _, _, _, _, _, _, hq2, hC, hN, hT, hCa, hR, _, hwake, _⟩ :=
        tcp_settle_pending_rows rowsLaw (Machines.Storage.RowsAgree.refl rowOps _) hsettle
      refine ⟨rfl, hC, hN, hT, (fun _ => hCa), (fun _ => hR),
        ⟨told, by simp [ht, Bool.or_assoc], by
          simpa [ht, hp, StackEffect.SweepHasReport] using StackEffect.tcpSockets_settle_pending_reported hsettle⟩, rfl, (fun _ _ => ⟨hq2, ?_⟩)⟩
      intro hpf
      obtain ⟨hany, h0⟩ := hwake hpf
      exact ⟨hany, fun hc0 => (h0 hc0).1⟩

/-- Match the closing sweep using a replay of its TCP report pulls and settlements. -/
theorem finish_egress_poll_reaches_of_tcp_calls
    {Q A : Type} {api : Api Layers Q A}
    {initial joined : Layers} {mid out : State} {control : Control} {swept : Bool}
    (rowsLaw : Machines.Storage.RowsLawful rowOps)
    (run : PollReach tcp udp api initial joined)
    (related : RelatedByRows rowOps mid.ifaceState mid.sockets control joined)
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets))
    (ifaceEq : mid.ifaceState = out.ifaceState)
    (pullReports : ∀ {reports nextHost},
      mid.sockets.tcp.touched = true → mid.sockets.tcp.pending = true →
      TcpPullSteps Tcp mid.sockets.tcp.now joined.upper.first reports nextHost →
      (reports ≠ [] → mid.sockets.tcp.host.reports_owed = true) →
      PollReach tcp udp api joined { joined with upper := { joined.upper with first := nextHost } })
    (settleCall : ∀ (j : Layers) (at_ : Usize) (nextHost : fictionet_layer_tcp.Tcp TM B G C O),
      PollReach tcp udp api initial j →
      fictionet_layer_tcp.Tcp.settle Tcp j.upper.first at_ = ok (true, nextHost) →
      PollReach tcp udp api j { j with upper := { j.upper with first := nextHost } }) :
    ∃ final,
      PollReach tcp udp api initial final ∧
      PollReach tcp udp api joined final ∧
      RelatedByRows rowOps out.ifaceState out.sockets control final ∧
      ClosingSweepBookkeeping tcp mid.sockets swept out.sockets := by
  have hbook := finish_egress_poll_bookkeeping (tcp := tcp) (udp := udp) rowsLaw sweep
  unfold sockets.upper.SocketSet.finish_egress_poll at sweep
  cases ht : mid.sockets.tcp.touched with
  | false =>
    rw [ht, ite_eq_right Bool.false_ne_true] at sweep
    obtain ⟨_, hout⟩ := Prod.mk.inj (Library.ok_inj sweep)
    refine ⟨joined, run, Reach.start, ?_, hbook⟩
    rw [← ifaceEq, ← hout]
    exact related
  | true =>
    rw [ht, ite_eq_left rfl] at sweep
    obtain ⟨⟨entries, ep, rg⟩, _, sweep⟩ := Library.bind_ok_inv sweep
    simp only [Std.uncurry_apply_pair] at sweep
    cases hp : mid.sockets.tcp.pending with
    | false =>
      rw [hp, ite_eq_right Bool.false_ne_true] at sweep
      obtain ⟨_, hout⟩ := Prod.mk.inj (Library.ok_inj sweep)
      refine ⟨joined, run, Reach.start, ?_, hbook⟩
      rw [← ifaceEq, ← hout]
      exact ⟨related.1, related.2⟩
    | true =>
      rw [hp, ite_eq_left rfl] at sweep
      obtain ⟨⟨_, ts⟩, hsettle, sweep⟩ := Library.bind_ok_inv sweep
      obtain ⟨_, hout⟩ := Prod.mk.inj (Library.ok_inj sweep)
      have hfirst : joined.upper.first = { mid.sockets.tcp.host with rows := joined.upper.first.rows } := by
        have hEq := congrArg (fun st : Layers => st.upper.first) related.2
        simpa [withTcpRows, joinedView] using hEq
      have hsame0 : RowsAgree rowOps
          ({ mid.sockets.tcp with
              touched := false, called := false, reported := false,
              pending := true, entries, epoch := ep, room_given := rg }).host.rows
          joined.upper.first.rows := related.1
      obtain ⟨midHost, midRows, outRows, reports, settled, hpull, hsettleSteps, hagree,
        _, _, _, _, _, _, _, hnoOwed, _, _⟩ :=
        tcp_settle_pending_rows rowsLaw hsame0 hsettle
      rw [← hfirst] at hpull
      have hpullReach : PollReach tcp udp api joined
          { joined with upper := { joined.upper with first := { midHost with rows := midRows } } } :=
        pullReports ht hp hpull (fun nonempty => by
          cases owed : mid.sockets.tcp.host.reports_owed with
          | false => exact (nonempty (hnoOwed owed).1).elim
          | true => rfl)
      let jMid : Layers :=
        { joined with upper := { joined.upper with first := { midHost with rows := midRows } } }
      have hsettleReach : PollReach tcp udp api jMid
          { jMid with upper := { jMid.upper with first := { ts.host with rows := outRows } } } :=
        tcp_settle_steps_reaches (PollReach.append run hpullReach) hsettleSteps settleCall
      let final : Layers :=
        { jMid with upper := { jMid.upper with first := { ts.host with rows := outRows } } }
      have hsteps : PollReach tcp udp api joined final := PollReach.append hpullReach hsettleReach
      refine ⟨final, PollReach.append run hsteps, hsteps, ?_, hbook⟩
      rw [← ifaceEq, ← hout]
      refine ⟨hagree, ?_⟩
      have hbase := related.2
      change final = withTcpRows (joinedView mid.ifaceState { mid.sockets with tcp := ts } control) outRows
      simp only [final, jMid, withTcpRows, joinedView]
      have hlow : joined.lower = ⟨mid.ifaceState.stack.link, mid.ifaceState.stack.ip, control.networkPending⟩ := by
        simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.lower) hbase
      have hsec : joined.upper.second = mid.sockets.udp.udp := by
        simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.upper.second) hbase
      have hpf : joined.upper.first_number = fictionet_layer_tcp.PROTOCOL := by
        simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.upper.first_number) hbase
      have hps : joined.upper.second_number = fictionet_layer_udp.PROTOCOL := by
        simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.upper.second_number) hbase
      have hturn : joined.upper.turn = mid.ifaceState.stack.turn := by
        simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.upper.turn) hbase
      have hhold : joined.upper.holder = control.holder := by
        simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.upper.holder) hbase
      have hpend : joined.pending = control.transportPending := by
        simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.pending) hbase
      cases joined with
      | mk lo up pe =>
        cases up with
        | mk f fp s sp tu ho =>
          simp only at hlow hsec hpf hps hturn hhold hpend
          subst hlow hsec hpf hps hturn hhold hpend
          rfl

/-- General closing sweep receipt for `sockets.upper.SocketSet.finish_egress_poll`
(`PollPublicRun.lean:155`, `PollReach.lean:290`): extends `PollReach`, preserves
`RelatedByRows` with the same `Control`, and yields `ClosingSweepBookkeeping`. -/
theorem finish_egress_poll_reaches
    {Q A : Type} {api : Api Layers Q A}
    {initial joined : Layers} {mid out : State} {control : Control} {swept : Bool}
    (rowsLaw : Machines.Storage.RowsLawful rowOps)
    (run : PollReach tcp udp api initial joined)
    (related : RelatedByRows rowOps mid.ifaceState mid.sockets control joined)
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets))
    (ifaceEq : mid.ifaceState = out.ifaceState)
    (networkIdle : mid.sockets.tcp.touched = true → mid.sockets.tcp.pending = true →
      mid.sockets.tcp.host.reports_owed = true →
      (networkTakes R MB).pull joined.lower mid.sockets.tcp.now = ok (.Nothing, joined.lower))
    (udpNoop : mid.sockets.tcp.touched = true → mid.sockets.tcp.pending = true →
      mid.sockets.tcp.host.reports_owed = true →
      ∃ p, (udpTakesOf Udp).pull joined.upper.second mid.sockets.tcp.now = ok (p, joined.upper.second))
    (settleCall : ∀ (j : Layers) (at_ : Usize) (nextHost : fictionet_layer_tcp.Tcp TM B G C O),
      PollReach tcp udp api initial j →
      fictionet_layer_tcp.Tcp.settle Tcp j.upper.first at_ = ok (true, nextHost) →
      PollReach tcp udp api j { j with upper := { j.upper with first := nextHost } }) :
    ∃ final,
      PollReach tcp udp api initial final ∧
      PollReach tcp udp api joined final ∧
      RelatedByRows rowOps out.ifaceState out.sockets control final ∧
      ClosingSweepBookkeeping tcp mid.sockets swept out.sockets := by
  refine finish_egress_poll_reaches_of_tcp_calls rowsLaw run related sweep ifaceEq ?_ settleCall
  intro reports nextHost touched pending steps owed
  exact tcp_pull_steps_reaches steps
    (fun ne => networkIdle touched pending (owed ne))
    (fun mem => by
      have ne : reports ≠ [] := by intro nil; simp [nil] at mem
      exact udpNoop touched pending (owed ne))

/-- Zero-`settleCall` specialization of `finish_egress_poll_reaches` (works
directly under `tcpHostApiOn` or any `api`) when no entry in `mid.sockets.tcp`
is leaving (or `touched = false` or `pending = false`). -/
theorem finish_egress_poll_no_settle_reaches
    {Q A : Type} {api : Api Layers Q A}
    {initial joined : Layers} {mid out : State} {control : Control} {swept : Bool}
    (rowsLaw : Machines.Storage.RowsLawful rowOps)
    (entriesLaw : Machines.Storage.SliceLawful
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (run : PollReach tcp udp api initial joined)
    (related : RelatedByRows rowOps mid.ifaceState mid.sockets control joined)
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets))
    (ifaceEq : mid.ifaceState = out.ifaceState)
    (networkIdle : mid.sockets.tcp.touched = true → mid.sockets.tcp.pending = true →
      mid.sockets.tcp.host.reports_owed = true →
      (networkTakes R MB).pull joined.lower mid.sockets.tcp.now = ok (.Nothing, joined.lower))
    (udpNoop : mid.sockets.tcp.touched = true → mid.sockets.tcp.pending = true →
      mid.sockets.tcp.host.reports_owed = true →
      ∃ p, (udpTakesOf Udp).pull joined.upper.second mid.sockets.tcp.now = ok (p, joined.upper.second))
    (noLeaving : mid.sockets.tcp.touched = true → mid.sockets.tcp.pending = true →
      ∀ rows, sockets.tcp.TcpSockets.rows tcp mid.sockets.tcp = ok rows →
        ∀ i : Usize, i.val < rows.val → sockets.tcp.TcpSockets.leaving tcp mid.sockets.tcp i = ok false) :
    ∃ final,
      PollReach tcp udp api initial final ∧
      PollReach tcp udp api joined final ∧
      RelatedByRows rowOps out.ifaceState out.sockets control final ∧
      ClosingSweepBookkeeping tcp mid.sockets swept out.sockets := by
  have hbook := finish_egress_poll_bookkeeping (tcp := tcp) (udp := udp) rowsLaw sweep
  unfold sockets.upper.SocketSet.finish_egress_poll at sweep
  cases ht : mid.sockets.tcp.touched with
  | false =>
    rw [ht, ite_eq_right Bool.false_ne_true] at sweep
    obtain ⟨_, hout⟩ := Prod.mk.inj (Library.ok_inj sweep)
    refine ⟨joined, run, Reach.start, ?_, hbook⟩
    rw [← ifaceEq, ← hout]
    exact related
  | true =>
    rw [ht, ite_eq_left rfl] at sweep
    obtain ⟨⟨entries, ep, rg⟩, marks, sweep⟩ := Library.bind_ok_inv sweep
    simp only [Std.uncurry_apply_pair] at sweep
    cases hp : mid.sockets.tcp.pending with
    | false =>
      rw [hp, ite_eq_right Bool.false_ne_true] at sweep
      obtain ⟨_, hout⟩ := Prod.mk.inj (Library.ok_inj sweep)
      refine ⟨joined, run, Reach.start, ?_, hbook⟩
      rw [← ifaceEq, ← hout]
      exact ⟨related.1, related.2⟩
    | true =>
      rw [hp, ite_eq_left rfl] at sweep
      obtain ⟨⟨_, ts⟩, hsettle, sweep⟩ := Library.bind_ok_inv sweep
      obtain ⟨_, hout⟩ := Prod.mk.inj (Library.ok_inj sweep)
      have hfirst : joined.upper.first = { mid.sockets.tcp.host with rows := joined.upper.first.rows } := by
        have hEq := congrArg (fun st : Layers => st.upper.first) related.2
        simpa [withTcpRows, joinedView] using hEq
      have hsame0 : RowsAgree rowOps
          ({ mid.sockets.tcp with
              touched := false, called := false, reported := false,
              pending := true, entries, epoch := ep, room_given := rg }).host.rows
          joined.upper.first.rows := related.1
      obtain ⟨midHost, midRows, outRows, reports, settled, hpull, _, hagree,
        _, _, _, _, _, _, _, hnoOwed, _, hnoLv⟩ :=
        tcp_settle_pending_rows rowsLaw hsame0 hsettle
      obtain ⟨_, hhostEq, hrowsEq⟩ := hnoLv entriesLaw fun rows count i inside =>
        ((roomsEnded_metaEq entriesLaw (StackEffect.rooms_ended marks)).leaving
          (noLeaving ht hp rows count i inside) :)
      rw [← hfirst] at hpull
      have hpullReach : PollReach tcp udp api joined
          { joined with upper := { joined.upper with first := { midHost with rows := midRows } } } :=
        tcp_pull_steps_reaches hpull
          (fun hne => by
            cases how : mid.sockets.tcp.host.reports_owed with
            | false => exact absurd (hnoOwed how).1 hne
            | true => exact networkIdle ht hp how)
          (fun hmem => by
            cases how : mid.sockets.tcp.host.reports_owed with
            | false =>
              rw [(hnoOwed how).1] at hmem
              cases hmem
            | true => exact udpNoop ht hp how)
      let final : Layers :=
        { joined with upper := { joined.upper with first := { ts.host with rows := outRows } } }
      have hfinalEq : { joined with upper := { joined.upper with first := { midHost with rows := midRows } } } = final := by
        dsimp only [final]
        rw [hhostEq, hrowsEq]
      rw [hfinalEq] at hpullReach
      refine ⟨final, PollReach.append run hpullReach, hpullReach, ?_, hbook⟩
      rw [← ifaceEq, ← hout]
      refine ⟨hagree, ?_⟩
      have hbase := related.2
      change final = withTcpRows (joinedView mid.ifaceState { mid.sockets with tcp := ts } control) outRows
      simp only [final, withTcpRows, joinedView]
      have hlow : joined.lower = ⟨mid.ifaceState.stack.link, mid.ifaceState.stack.ip, control.networkPending⟩ := by
        simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.lower) hbase
      have hsec : joined.upper.second = mid.sockets.udp.udp := by
        simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.upper.second) hbase
      have hpf : joined.upper.first_number = fictionet_layer_tcp.PROTOCOL := by
        simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.upper.first_number) hbase
      have hps : joined.upper.second_number = fictionet_layer_udp.PROTOCOL := by
        simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.upper.second_number) hbase
      have hturn : joined.upper.turn = mid.ifaceState.stack.turn := by
        simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.upper.turn) hbase
      have hhold : joined.upper.holder = control.holder := by
        simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.upper.holder) hbase
      have hpend : joined.pending = control.transportPending := by
        simpa [withTcpRows, joinedView] using congrArg (fun st : Layers => st.pending) hbase
      cases joined with
      | mk lo up pe =>
        cases up with
        | mk f fp s sp tu ho =>
          simp only at hlow hsec hpf hps hturn hhold hpend
          subst hlow hsec hpf hps hturn hhold hpend
          rfl

#print axioms finish_egress_poll_bookkeeping
#print axioms tcp_pull_steps_reaches
#print axioms tcp_settle_steps_reaches
#print axioms finish_egress_poll_reaches_of_tcp_calls
#print axioms finish_egress_poll_reaches
#print axioms finish_egress_poll_no_settle_reaches

end StackGlue.Poll
