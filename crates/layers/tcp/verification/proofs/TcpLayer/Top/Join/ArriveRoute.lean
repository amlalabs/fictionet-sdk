import TcpLayer.Lemmas.Handshake.Specs.AsksToOpen
import TcpLayer.Lemmas.Handshake.Specs.DecodedWords
import TcpLayer.Lemmas.RowsInvPlus.Host.ResetsBeforeAnswer
import TcpLayer.Top.Join.ResolutionArrival
import TcpLayer.Top.Join.ResolutionTakePredicted
import TcpLayer.Top.Join.SegmentRoute
import TcpLayer.Top.Join.SteadyRows

/-! # A record that may open a connection

Every record leaves each row with what it held, or it is a segment that the general path takes for the row that a lookup
finds (`ArriveRoute`). What opens a connection there may open one before the host does anything for the segment
(`before_answer_of_ready`), so what is owed for the pair is in the queue. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTakeGeneral TcpLayerFlow
open TcpLayerTopHandshakeSpecs (Opening)
open TcpLayerStepClock (effNow)
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusHost
open TcpLayerTopRowsInvPlusPrepare (TickDeferredReceiptPlus)
open fictionet_interface_datagrams (DatagramSharedASliceU8.datagram)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

variable (mem) in
/-- What a record does to the rows, in a call at `now`. Where no row takes a segment on the general path, a listener's connection
that is being opened was so before. -/
inductive ArriveRoute (before : Tcp M Bf Rn Rw Ow) (now : U64) (b : Bl) (after : Tcp M Bf Rn Rw Ow) : Prop
  | kept (rows : RowsKept mem before after) (settled : RowsRel mem (fun _ => StaysSettled) before after)
  /-- The general path takes a segment for the row `i`, on a host whose rows read as before and that shows and owes the same. -/
  | found {protocol d bytes decoded seg syns traffic mtu out} {host : Tcp M Bf Rn Rw Ow} {i : Usize}
      (is : b = .Upward (.Transport protocol d)) (data : DatagramSharedASliceU8.datagram d = ok bytes)
      (decode : fictionet_proto_tcp.segment.decode_received (TcpEffect.endpointsNetwork d.endpoints) bytes = ok (.Ok decoded))
      (read : arrive.seg_of decoded (Slice.len bytes) = ok seg) (start : ReadsAs mem before.rows host.rows)
      (opening : ∀ {ends}, Opening mem host ends seg (effNow before now) → Opening mem before ends seg (effNow before now))
      (owed : host.owed_len = before.owed_len)
      (one : OneConnection mem before.rows (TcpEffect.endpointsNetwork d.endpoints) decoded.fields.source_port
        decoded.fields.destination_port)
      (look : Tcp.find_for mem before (TcpEffect.endpointsNetwork d.endpoints) decoded.fields.source_port
        decoded.fields.destination_port = ok (some i))
      (run : Found mem host (TcpEffect.endpointsNetwork d.endpoints) bytes decoded seg syns traffic (effNow before now)
        mtu (ok (some i)) out after)

private theorem ArriveRoute.of_reads {a b : Tcp M Bf Rn Rw Ow} {now : U64} {b' : Bl} (same : ReadsAs mem a.rows b.rows) :
    ArriveRoute mem a now b' b :=
  .kept (.of_reads same.1 fun i => .inl (same.2 i))
    (.of_reads (fun _ _ steady => ⟨steady.settled, .refl⟩) same.1 fun i => .inl (same.2 i))

theorem arriveRoute_of_ready (laws : TcpStorageLaws mem) {s after : Tcp M Bf Rn Rw Ow} {now : U64} {b answer}
    (one : ∀ net sp dp, OneConnection mem s.rows net sp dp) (run : Tcp.arrive_ready mem s now b = ok (answer, after)) :
    ArriveRoute mem s now b after := by
  cases readyRoute_of_arrive run with
  | still same => exact .of_reads (same ▸ ⟨rfl, fun _ => rfl⟩)
  | reported _ same run =>
    have steady := steady_steps (key := s.key) (micros := s.micros) (now := effNow s now) laws
    exact .kept ((ArriveSteps.kept (key := s.key) (micros := s.micros) (now := now)).report laws (RowsKept.of_rows same) run)
      (steady.report laws (.of_rows steady.refl same) run)
  | taken is data run =>
    cases segmentRoute_of_take laws run with
    | @predicted host _ _ _ _ _ _ _ _ _ _ _ _ start _ _ run rows =>
      have steady := steady_steps (key := s.key) (micros := s.micros) (now := effNow s now) laws
      have kept := (RowsKept.refl host).of_take_predicted (laws := laws) run
      have same : RowsRel mem (fun _ => StaysSteady (effNow s now)) s host :=
        .of_reads steady.refl start.1 fun i => .inl (start.2 i)
      exact .kept ((RowsKept.of_reads start.1 fun i => .inl (start.2 i)).trans (kept.trans (.of_rows rows.symm)))
        (SegmentSteps.taken_rows (steady.then_taken same (steady.predicted kept run)) rows.symm)
    | @general host _ _ _ _ start shown named run =>
      cases looked_to_run mem run with
      | dropped | ignored => exact .of_reads start
      | kept decode read _ found =>
        rw [show lookOf mem host _ _ _ _ = _ from named _ decode (start.one (one _ _ _))] at found
        rcases SegmentSteps.rows_of_found found with same | ⟨i, look⟩
        · exact .of_reads (same ▸ start)
        rw [look] at found
        obtain ⟨codec, sent⟩ : host.cookies = s.cookies ∧ host.cookie_sent_at = s.cookie_sent_at :=
          ⟨congrArg (·.1) shown, congrArg (·.2.1) shown⟩
        exact .found is data decode read start (by simp only [Opening, cookie.Tcp.cookie_of, codec, sent, imp_self, implies_true])
          (congrArg (·.2.2.1) shown) (one _ _ _) (TcpLayerFindFor.find_for_congr_rows start.1.symm
              (fun j => (start.2 j).symm) look) found

/-- The timers of a row leave the cookies. -/
theorem cookie_of_ticked {host ticked : Tcp M Bf Rn Rw Ow} {i : Usize} {closed : Bool} {ends : conn.Ends} {seg : arrive.Seg}
    {now : U64} (tick : Tcp.tick_row_for_take mem host i now = ok (closed, ticked)) :
    cookie.Tcp.cookie_of mem ticked ends seg now = cookie.Tcp.cookie_of mem host ends seg now := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem host i now closed ticked).mp tick <;> rfl

/-- Where the host is ready for a segment that may open a connection, it cleared the way for one with the sockets of the
segment. -/
theorem before_answer_of_ready {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s mid : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {endpoints : fictionet_interface_datagrams.DatagramEndpoints} {bytes : Slice U8}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu)
    (may : Tcp.may_open mem s bytes = ok true) (before : Tcp.resets_before_answer mem s now endpoints bytes = ok (true, mid)) :
    ∃ source destination ends found es asks, BeforeAnswer mem laws config key cookieKey deviceMtu s mid log es h now
        (TcpEffect.endpointsNetwork endpoints) source destination ends found bytes asks true ∧
      ends_of (TcpEffect.endpointsNetwork endpoints) source destination = ok ends ∧
      ∀ {decoded}, fictionet_proto_tcp.segment.decode_received (TcpEffect.endpointsNetwork endpoints) bytes = ok (.Ok decoded) →
        decoded.fields.source_port = source ∧ decoded.fields.destination_port = destination ∧
          (TcpEffect.AsksToOpen decoded.fields.flags → asks = true) := by
  obtain ⟨_, _, rows, -⟩ := H.witness
  obtain ⟨_, asks, may', asked, -, whole⟩ := TcpLayerTopHandshakeSpecs.may_open_spec mem s bytes
  cases Library.ok_inj (may.symm.trans may')
  have long := (whole rfl).1
  obtain ⟨source, destination, ports, -⟩ := TcpLayerTopHandshakeSpecs.portsOf_spec (bytes := bytes)
    (by unfold fixedHeaderLen at long; omega)
  obtain ⟨ends, named⟩ : ∃ ends, ends_of (TcpEffect.endpointsNetwork endpoints) source destination = ok ends := by
    cases TcpEffect.endpointsNetwork endpoints <;> exact ⟨_, rfl⟩
  obtain ⟨_, counted, -⟩ := rows.1.count_ok
  obtain ⟨found, lookup⟩ := TcpLayerFindFor.find_for_ok laws.rows s (TcpEffect.endpointsNetwork endpoints) source destination
    counted
  obtain ⟨_, _, es, before', step⟩ := step_resets_before_answer H deferred now endpoints asked long ports named lookup
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (before.symm.trans before')
  refine ⟨source, destination, ends, found, es, asks, step, named, fun decode => ?_⟩
  obtain ⟨-, ports', -⟩ := TcpLayerTopHandshakeSpecs.decoded_words decode
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ports.symm.trans ports')
  exact ⟨rfl, rfl, fun opens => Library.ok_inj (asked.symm.trans
    (TcpLayerTopHandshakeSpecs.asks_of_decoded decode opens))⟩

end TcpLayerTopJoin
