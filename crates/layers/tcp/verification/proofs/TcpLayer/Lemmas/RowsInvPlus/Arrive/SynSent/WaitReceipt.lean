import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTake
import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitReceipt
import TcpLayer.Top.Join.ResolutionArrival

/-! A SYN-SENT arrival whose timer retains the selected row leaves other slots alone. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpLayerTopHandshakeArriveBase TcpLayerTopHandshakeSpecs TcpLayerTickRowForTake TcpLayerTakeGeneral

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
  {slot : Usize} {row : conn.Conn Bf Rn}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "bR" => mem.coreconvertAsRefSelf_BufferSliceU8Inst
local notation "bM" => mem.coreconvertAsMutSelf_BufferSliceU8Inst
local notation "eR" => mem.coreconvertAsRefSelf_RunsSliceRunInst
local notation "eM" => mem.coreconvertAsMutSelf_RunsSliceRunInst

/-- A tick's input and output reads select its native row run. -/
theorem tick_run_of_slots {before after : Tcp M Bf Rn Rw Ow} {current : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    (laws : TcpStorageLaws mem) (old : SlotSome mem before slot row) (new : SlotSome mem after slot current)
    (run : Tcp.tick_row_for_take mem before slot now = ok (closed, after)) : TickRun bR bM eR eM row now current := by
  obtain ⟨_, _, _, readOld⟩ := old
  obtain ⟨_, _, _, readNew⟩ := new
  obtain ⟨_, _, looked, borrowed⟩ := laws.rows.1 before.rows slot
  cases (tick_row_for_take_effect mem before slot now closed after).mp run with
  | vacant read =>
    obtain rfl := congrArg Prod.fst (Library.ok_inj (borrowed.symm.trans read))
    cases Library.ok_inj (readOld.symm.trans looked)
  | @live _ tickedRow back read tick =>
    obtain rfl := congrArg Prod.fst (Library.ok_inj (borrowed.symm.trans read))
    obtain rfl := Option.some.inj (Library.ok_inj (readOld.symm.trans looked))
    obtain ⟨_, written⟩ := laws.rows.2.1 _ _ _ _ read tickedRow
    change (rowOps).row (back (some tickedRow)) slot = ok (some current) at readNew
    rw [written, ite_eq_left rfl] at readNew
    obtain rfl := Option.some.inj (Library.ok_inj readNew)
    exact tick

private theorem other_of_take_syn_sent {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {syns : Syns} {now : U64} {traffic : U8} {mtu : U32}
    {out : Arrived} {after : Tcp M Bf Rn Rw Ow} {current : conn.Conn Bf Rn}
    (laws : TcpStorageLaws mem) (selected : SlotSome mem s slot row) (opening : row.incarnation.state = .SynSent)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (one : TcpLayerFlow.OneConnection mem s.rows net decoded.fields.source_port decoded.fields.destination_port)
    (matched : MatchesPeerConn row net decoded.fields.source_port decoded.fields.destination_port)
    (tick : TickRun bR bM eR eM row (TcpLayerStepClock.effNow s now) current)
    (kept : current.incarnation.state = .SynSent)
    (take : Tcp.take mem s net bytes syns traffic now mtu = ok (out, after)) :
    ∀ i, i ≠ slot → (rowOps).row after.rows i = (rowOps).row s.rows i := by
  have onHost : ∀ {host : Tcp M Bf Rn Rw Ow}, ReadsAs mem s.rows host.rows →
      TcpLayerFlow.OneConnection mem host.rows net decoded.fields.source_port decoded.fields.destination_port ∧
        SlotSome mem host slot row := by
    intro host ⟨count, reads⟩
    simp only [TcpLayerFlow.OneConnection, TcpLayerFindFor.Answers, SlotSome, count, reads]
    exact ⟨one, selected⟩
  cases segmentRoute_of_take laws take with
  | @general host final _ _ _ _ start _ named took rows =>
    obtain ⟨one, onSlot⟩ := onHost start
    have lookup := (named decoded decode one).trans (TcpLayerFlow.find_for_of_matched laws.rows one onSlot matched)
    cases looked_to_run mem took with
    | dropped bad => cases Library.ok_inj (decode.symm.trans bad)
    | ignored _ _ _ => exact fun j _ => (congrArg (fun rows => (rowOps).row rows j) rows.symm).trans (start.2 j)
    | kept again _ _ found =>
      cases core.result.Result.Ok.inj (Library.ok_inj (decode.symm.trans again))
      obtain ⟨_, back, read, edit⟩ := laws.rows.1 host.rows slot
      obtain ⟨n, counted, inside, atRow⟩ := onSlot
      obtain rfl := Library.ok_inj (read.symm.trans atRow)
      let ticked : Tcp M Bf Rn Rw Ow := raiseFlags current { host with rows := back (some current) }
      have tickedRun : Tcp.tick_row_for_take mem host slot (TcpLayerStepClock.effNow s now) = ok (false, ticked) := by
        have run := tick_row_for_take_spec mem host slot _ row current back edit tick
        simpa only [kept, stateClosed] using run
      obtain ⟨sameCount, stored⟩ := laws.rows.2.1 _ _ _ _ edit current
      have tickedSlot : SlotSome mem ticked slot current :=
        ⟨n, sameCount.trans counted, inside, (stored slot).trans (ite_eq_left rfl)⟩
      have notTw : current.incarnation.state ≠ .TimeWait := by rw [kept]; nofun
      have other := found_other_of_retained_tick laws tickedRun tickedSlot notTw (by simpa only [lookup] using found)
      intro j outside
      rw [← rows, other j outside]
      exact ((stored j).trans (ite_eq_right outside)).trans (start.2 j)
  | @predicted host final j _ _ _ _ _ _ _ _ _ _ start named _ took _ =>
    obtain ⟨one, onSlot⟩ := onHost start
    obtain rfl := Option.some.inj (Library.ok_inj
      ((named decoded decode one).trans (TcpLayerFlow.find_for_of_matched laws.rows one onSlot matched)))
    obtain ⟨_, _, read, edit⟩ := laws.rows.1 host.rows j
    obtain ⟨_, _, _, atRow⟩ := onSlot
    obtain rfl := Library.ok_inj (read.symm.trans atRow)
    exact (take_predicted_past_syn_sent edit took opening).elim

/-- A SYN-SENT arrival retaining its target during the timer prefix needs no logged wait retirement. -/
theorem synSent_waits_retained {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {current : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (addr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (bytesRead : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem s slot row) (opening : row.incarnation.state = .SynSent)
    (tick : TickRun bR bM eR eM row (TcpLayerStepClock.effNow s now) current)
    (kept : current.incarnation.state = .SynSent)
    (receipt : ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg))) :
    ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have ran := receipt
  obtain ⟨answer, after, run, _, _⟩ := ran
  have done := TcpEffect.arrive_ready_answer_done mem run
  subst answer
  refine ArriveWithWaits.of_retirement receipt run fun _ i old next prior final _ live changed => ?_
  by_cases same : i = slot
  · subst i
    obtain rfl := SlotSome.unique selected prior
    obtain ⟨_, was, frame⟩ := (RowsRel.of_arrive_syn_sent (laws := laws) run).back slot next final
    obtain rfl := SlotSome.unique selected was
    exact (changed (frame opening live)).elim
  · obtain ⟨_, _, records, _, _, _⟩ := H.witness_records
    have one := TcpLayerFlow.oneConnection_of_rowsInv records net decoded.fields.source_port decoded.fields.destination_port
    have readStart := selected
    obtain ⟨_, _, _, chosen⟩ := readStart
    obtain ⟨_, _, picks⟩ := (TcpLayerFindFor.find_for_effect _ _ _ _ _).mp find
    have matched : MatchesPeerConn row net decoded.fields.source_port decoded.fields.destination_port := by
      obtain ⟨_, matchRun, connection, listener⟩ := matches_peer_spec row net
        decoded.fields.source_port decoded.fields.destination_port
      cases picks with
      | connection _ answers _ => exact connection.mp (Library.ok_inj (matchRun.symm.trans (TcpLayerFindFor.answers_row chosen answers)))
      | listener _ answers _ _ =>
        have listens := listener.mp (Library.ok_inj (matchRun.symm.trans (TcpLayerFindFor.answers_row chosen answers)))
        cases opening.symm.trans listens.1
    have native := run
    have delivery : dg.delivery = .Unicast := by cases a : dg.delivery <;> simp_all
    have notGroup : TcpEffect.endpointsGroup dg.endpoints = false :=
      (TcpLayerHost.endpoints_group_local net dg addr network).trans (by cases net <;> exact (Bool.or_eq_false_iff.mp unicast).2)
    rw [TcpEffect.Tcp.arrive_ready_mtu_eq] at native
    simp only [delivery, TcpEffect.destination_group_eq, notGroup, Bool.false_eq_true, ↓reduceIte,
      TcpEffect.network_of_addresses dg addr network, bytesRead, bind_ok] at native
    obtain ⟨_, _, native⟩ := Library.bind_ok_inv native
    obtain ⟨⟨_, taken⟩, take, native⟩ := Library.bind_ok_inv native
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj native
    have other := other_of_take_syn_sent laws selected opening decode one matched tick kept take i same
    obtain ⟨_, _, _, readOld⟩ := prior
    obtain ⟨_, _, _, readNext⟩ := final
    obtain rfl := Option.some.inj (Library.ok_inj (readNext.symm.trans (other.trans readOld)))
    exact (changed rfl).elim

/-- A timer is quiet on a SYN-SENT row, including the special TIME-WAIT clock value. -/
theorem synSent_quiet_tick {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (selected : SlotSome mem s slot row) (opening : row.incarnation.state = .SynSent)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR)) :
    ∃ current, TickRun bR bM eR eM row (TcpLayerStepClock.effNow s now) current ∧ current.incarnation.state = .SynSent := by
  obtain ⟨_, _, _, notBefore, _⟩ := H.witness
  have far : row.incarnation.tw_at_far = false := (notBefore.time_wait_only slot row selected
    ⟨by rw [show row.state = .SynSent from opening]; nofun, .inl (by rw [show row.state = .SynSent from opening]; nofun)⟩).2
  have time := TcpLayerTopTimersReset.effNow_eq_clock now H.clock_inv
  exact ⟨_, tickRun_quiet _ _ _ _ row _ (by rw [time]; exact quiet) (by simp [far]), opening⟩

/-- Close the originally selected row, then carry the exact wait receipt of redispatch. -/
theorem synSent_waits_redispatch {ticked : Tcp M Bf Rn Rw Ow} {current : conn.Conn Bf Rn} {now : U64} {b : Bl}
    (closedSlot : SlotSome mem ticked slot current) (closed : current.incarnation.state = .Closed)
    (count : (rowOps).count ticked.rows = (rowOps).count s.rows)
    (other : ∀ j, j ≠ slot → (rowOps).row ticked.rows j = (rowOps).row s.rows j)
    (receipt : TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (fun final log crossed => TcpTopInvPlus mem laws config key cookieKey deviceMtu final log crossed ∧
        RedispatchWaits mem ticked final (log.drop l.length)) s l h now b) :
    ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now b :=
  TcpLayerTopArriveOver.ArriveOblOver.mono (fun _ _ _ step => ⟨step.1,
    step.2.after_closed_tick closedSlot closed (fun j _ outside ⟨n, counted, inside, read⟩ =>
      ⟨n, count.trans counted, inside, (other j outside).trans read⟩)⟩) receipt

end TcpLayerTopJoin
