import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTake
import TcpLayer.Effect.Tcp.ResetsBeforeAnswer
import TcpLayer.Effect.Tcp.ResetsFirst
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Flow.RowFor
import TcpLayer.Lemmas.Handshake.Cookie.Path.ConfirmsCookie
import TcpLayer.Lemmas.Handshake.Specs.AsksToOpen
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.CallForm.ReportClosed

/-! # An arrival on a host whose rows are all CLOSED

No reset waits there, so a segment that may open a connection is answered at once, with the clock stepped before. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpLayerTopInv
open TcpLayerStepClock (stepped)

set_option autoImplicit false

namespace TcpLayerTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {n : Usize} {now : U64}
  {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst mem.coreconvertAsMutSelf_OwedSliceOwedInst}
  {cap : Nat} {q : List TcpProtoSpec.HostCalls.QueuedReply}

private theorem stepped_rows : (stepped s now).rows = s.rows := by rw [TcpLayerStepClock.stepped_eq]

/-- The step before the answer only steps the clock. -/
private theorem resets_before_answer_closed (rows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (closed : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (queue : QueueMatch lw cap s q) (endpoints : fictionet_interface_datagrams.DatagramEndpoints) {bytes : Slice U8}
    (long : 4 ≤ bytes.length) :
    Tcp.resets_before_answer mem s now endpoints bytes = ok (true, stepped s now) := by
  have closed' : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n (stepped s now).rows :=
    stepped_rows.symm ▸ closed
  obtain ⟨source, destination, ports, -⟩ := TcpLayerTopHandshakeSpecs.portsOf_spec long
  have owed : (stepped s now).owed = s.owed := by rw [TcpLayerStepClock.stepped_eq]
  have owedLen : (stepped s now).owed_len = s.owed_len := by rw [TcpLayerStepClock.stepped_eq]
  obtain ⟨asks, asked, -⟩ := TcpLayerTopHandshakeSpecs.asks_to_open_spec bytes
  have none_ := find_for_closed rows _ n closed' (TcpEffect.endpointsNetwork endpoints) source destination
  refine TcpEffect.resets_before_answer_quiet (opens := asks) ports (TcpLayerStepClock.step_clock_eq mem s now)
    (TcpLayerFlow.rowFor_of_find_for rows (TcpLayerFlow.oneConnection_of_find_for rows closed'.1 none_ nofun) closed'.1 none_)
    rfl rfl (fun ends => by
      simp only [TcpEffect.opensAt, asked, bind_ok, TcpLayerCookieConfirmTotal.confirms_cookie_none]; cases asks <;> rfl)
    rfl nofun closed'.1 (fun i => ?_) (lw.as_ref _)
    (by rw [owedLen, owed, queue.cap_eq]; exact queue.len_le)
  obtain ⟨o, _, read, -⟩ := rows.1 (stepped s now).rows i
  refine ⟨o, read, fun row is => ?_⟩
  subst is
  by_cases inside : i.val < n.val
  · exact (closed'.2 i row inside read).2.2.2
  · cases Library.ok_inj (read.symm.trans (rows.2.2.1 _ n i closed'.1 (Nat.le_of_not_lt inside)))

/-- What an arrival gives once the resets of its pair are on their way, with the clock stepped or not, it gives. -/
theorem arrive_closed (rows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (closed : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (queue : QueueMatch lw cap s q) {protocol : U8} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {bytes : Slice U8} (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok bytes)
    {P : Tcp M Bf Rn Rw Ow → Prop}
    (ready : ∀ mid, mid = s ∨ mid = stepped s now →
      ∃ t, Tcp.arrive_ready mem mid now (.Upward (.Transport protocol d)) = ok (.Done, t) ∧ P t) :
    ∃ t, (tcpTakes mem).arrive s now (.Upward (.Transport protocol d)) = ok (.Done, t) ∧ P t := by
  obtain ⟨may, _, asked, -, -, opens⟩ := TcpLayerTopHandshakeSpecs.may_open_spec mem s bytes
  rw [TcpEffect.takes_arrive_transport_eq]
  cases may with
  | false => simpa only [data, bind_ok, asked, Bool.false_eq_true, ↓reduceIte] using ready s (.inl rfl)
  | true =>
    have long : 4 ≤ bytes.length := le_trans (by decide) (opens rfl).1
    simpa only [data, bind_ok, asked, ↓reduceIte, resets_before_answer_closed rows closed queue d.endpoints long,
      uncurry_apply_pair] using ready _ (.inr rfl)

/-- `Tcp::take` steps the clock itself. -/
private theorem take_stepped {mtu : U32} (rows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (closed : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8) :
    Tcp.take mem (stepped s now) net bytes syns traffic now mtu = Tcp.take mem s net bytes syns traffic now mtu := by
  have again : stepped (stepped s now) now = stepped s now :=
    TcpLayerStepClock.stepped_of_le _ _ (by
      rw [TcpLayerStepClock.stepped_clock, TcpLayerStepClock.effNow_val]; exact Nat.le_max_left _ _)
  have clock : TcpLayerStepClock.effNow (stepped s now) now = TcpLayerStepClock.effNow s now := by
    rw [← TcpLayerStepClock.stepped_clock, again, TcpLayerStepClock.stepped_clock]
  rw [take_falls_to_general rows _ n (stepped_rows.symm ▸ closed), take_falls_to_general rows s n closed,
    TcpLayerTakeGeneral.take_general_step mem (stepped s now), TcpLayerTakeGeneral.take_general_step mem s,
    ← TcpLayerStepClock.stepped_eq, ← TcpLayerStepClock.stepped_eq, again, clock]

/-- A segment that a unicast carrier delivered to a host address ends as `take` at the device MTU does. -/
theorem arrive_closed_unicast (rows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (closed : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (queue : QueueMatch lw cap s q) (protocol : U8) (d : fictionet_interface_datagrams.Datagram (Slice U8))
    {source destination : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {r : Arrived} {s' : Tcp M Bf Rn Rw Ow}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d = ok (source, destination))
    (network : network_of source destination = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok bytes) (readSyns : syns_of d = ok syns)
    (unicast : ((match d.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (taken : Tcp.take mem s net bytes syns d.traffic_class now s.device_mtu = ok (r, s')) :
    (tcpTakes mem).arrive s now (.Upward (.Transport protocol d)) = ok (.Done, s') := by
  obtain ⟨_, run, rfl⟩ := arrive_closed (now := now) (protocol := protocol) (P := (· = s')) rows closed queue data
    fun mid is => by
      have same : mid.device_mtu = s.device_mtu ∧
          Tcp.take mem mid net bytes syns d.traffic_class now s.device_mtu = ok (r, s') := by
        rcases is with rfl | rfl
        · exact ⟨rfl, taken⟩
        · exact ⟨by rw [TcpLayerStepClock.stepped_eq], (take_stepped rows closed ..).trans taken⟩
      exact ⟨_, TcpLayerTopCloseArriveUntaken.arrive_ready_of_take mem mid s' now protocol d addresses network data
        readSyns rfl same.1 same.2 unicast, rfl⟩
  exact run

/-- A segment to a group only steps the clock. -/
theorem arrive_closed_group (rows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (closed : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (queue : QueueMatch lw cap s q) (protocol : U8) (d : fictionet_interface_datagrams.Datagram (Slice U8))
    {source destination : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok bytes)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d = ok (source, destination))
    (network : network_of source destination = ok (some net))
    (group : (TcpLayerHost.groupDelivery d || TcpLayerHost.transportLocalGroup net) = true) :
    (tcpTakes mem).arrive s now (.Upward (.Transport protocol d)) = ok (.Done, stepped s now) := by
  obtain ⟨_, run, rfl⟩ := arrive_closed (now := now) (protocol := protocol) (P := (· = stepped s now))
    rows closed queue data fun mid is => by
      refine ⟨_, TcpLayerHost.arrive_discard_group mem mid now protocol d source destination net addresses network group, ?_⟩
      change stepped mid now = _
      rcases is with rfl | rfl
      · rfl
      · exact TcpLayerStepClock.stepped_of_le _ _ (by
          rw [TcpLayerStepClock.stepped_clock, TcpLayerStepClock.effNow_val]; exact Nat.le_max_left _ _)
  exact run

end TcpLayerTop
