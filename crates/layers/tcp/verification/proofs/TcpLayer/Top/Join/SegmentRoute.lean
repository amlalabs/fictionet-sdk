import TcpLayer.Effect.Tcp.File
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Effect.Tcp.TakeUnfiled
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TakeGeneralLooked
import TcpLayer.Effect.Tcp.TakePredictedDeclined
import TcpLayer.Lemmas.Data.Take.Predicted.Decode
import TcpLayer.Lemmas.Flow.FindFor
import TcpLayer.Lemmas.Walk

/-! # The way of a segment to its row

`SegmentRoute`: a segment that TCP takes ends in one of two calls, on a host whose rows read as they did before: the
general path, or header prediction that answers. Either works on the row of the segment's connection.
`segmentRoute_of_take`: every run of `take_with_mtu` is one of the two. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTakeGeneral TcpLayerFlow
open TcpLayerFindFor (Answers)
open TcpLayerTopHandshakeSpecs (MatchesPeerConn)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

variable (mem) in
/-- The rows `b` read as the rows `a`. -/
def ReadsAs (a b : Rw) : Prop :=
  (rowOps).count b = (rowOps).count a ∧ ∀ i, (rowOps).row b i = (rowOps).row a i

theorem ReadsAs.one {a b : Rw} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} (reads : ReadsAs mem a b)
    (one : OneConnection mem a net sp dp) : OneConnection mem b net sp dp := by
  simpa only [OneConnection, Answers, reads.2] using one

/-- What the host shows of itself to a segment: whether it answers with cookies, the key, and the microseconds. -/
def shows (host : Tcp M Bf Rn Rw Ow) := (host.cookies, host.key, host.micros)

variable (mem) in
/-- The lookup `look` gives the place of the segment's connection. -/
def NamesRow (host : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (look : U16 → U16 → Result (Option Usize)) : Prop :=
  ∀ d i row, fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d) →
    OneConnection mem host.rows net d.fields.source_port d.fields.destination_port → SlotSome mem host i row →
    MatchesPeerConn row net d.fields.source_port d.fields.destination_port →
    look d.fields.source_port d.fields.destination_port = ok (some i)

/-- The words of the header that a take reads before it looks a row up. -/
structure ReadWords (bytes : Slice U8) (w0 seqWire ackWire w3 w4 i1 i3 i4 : U32) (headerLen : Usize) : Prop where
  w0_ok : be32 bytes 0#usize = ok w0
  seq_ok : be32 bytes 4#usize = ok seqWire
  ack_ok : be32 bytes 8#usize = ok ackWire
  w3_ok : be32 bytes 12#usize = ok w3
  w4_ok : be32 bytes 16#usize = ok w4
  i1_ok : w0 >>> 16#i32 = ok i1
  i3_ok : w3 >>> 28#i32 = ok i3
  i4_ok : w3 >>> 16#i32 = ok i4
  len_ok : UScalar.cast .Usize i3 * 4#usize = ok headerLen

variable (mem) in
/-- How a segment comes to its row, in a call at `now`. -/
inductive SegmentRoute (before : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (now : U64) (after : Tcp M Bf Rn Rw Ow) : Prop
  /-- By the general path. -/
  | general {host final : Tcp M Bf Rn Rw Ow} {looked : Lookup} {ce : Bool} {mtu : U32} {out : Arrived}
      (start : ReadsAs mem before.rows host.rows) (shown : shows host = shows before)
      (named : NamesRow mem host net bytes fun sp dp => lookOf mem host net sp dp looked)
      (run : Tcp.take_general_looked mem host net bytes syns ce now mtu looked = ok (out, final))
      (rows : final.rows = after.rows)
  /-- By header prediction. -/
  | predicted {host final : Tcp M Bf Rn Rw Ow} {i headerLen : Usize} {out : Arrived}
      {w0 seqWire ackWire w3 w4 i1 i3 i4 : U32} (start : ReadsAs mem before.rows host.rows)
      (named : NamesRow mem host net bytes fun _ _ => ok (some i))
      (words : ReadWords bytes w0 seqWire ackWire w3 w4 i1 i3 i4 headerLen)
      (run : Tcp.take_predicted mem host i bytes seqWire ackWire w3 w4 (UScalar.cast .Usize i3) headerLen
        (UScalar.cast .U8 (i4 &&& 255#u32)) (UScalar.cast .U16 (w3 &&& 65535#u32)) now = ok (some out, final))
      (rows : final.rows = after.rows)

section

variable {before host after : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
  {syns : Syns} {now : U64} {out : Arrived}

/-- `find_for` names the row of the segment's connection. -/
theorem namesRow_find_for (laws : TcpStorageLaws mem) :
    NamesRow mem host net bytes (Tcp.find_for mem host net) := by
  intro d i row _ one ⟨n, counted, below, read⟩ matched
  obtain ⟨m, answer, connection, -⟩ := TcpLayerTopHandshakeSpecs.matches_peer_spec row net d.fields.source_port
    d.fields.destination_port
  exact find_for_connection laws.rows one counted below (.inr ⟨row, read, connection.mpr matched ▸ answer⟩)

private theorem of_unlooked (laws : TcpStorageLaws mem) {ce : Bool} {mtu : U32}
    (start : ReadsAs mem before.rows host.rows) (shown : shows host = shows before)
    (run : Tcp.take_general_looked mem host net bytes syns ce now mtu .Unlooked = ok (out, after)) :
    SegmentRoute mem before net bytes syns now after :=
  .general start shown (namesRow_find_for laws) run rfl

private theorem of_general (laws : TcpStorageLaws mem) {ce : Bool} {mtu : U32}
    (run : Tcp.take_general_with_mtu mem before net bytes syns ce now mtu = ok (out, after)) :
    SegmentRoute mem before net bytes syns (TcpLayerStepClock.effNow before now) after := by
  rw [TcpLayerTakeGeneralLooked.general_stepped] at run
  exact of_unlooked laws (by unfold TcpLayerStepClock.stepped; split <;> exact ⟨rfl, fun _ => rfl⟩)
    (by unfold TcpLayerStepClock.stepped; split <;> rfl) run

/-- The row that header prediction works on, named by the ports it read. -/
private theorem names_predicted (laws : TcpStorageLaws mem) {i headerLen : Usize}
    {w0 seqWire ackWire w3 w4 i1 i3 i4 : U32} (words : ReadWords bytes w0 seqWire ackWire w3 w4 i1 i3 i4 headerLen)
    (found : Tcp.find_filed mem host net (UScalar.cast .U16 i1) (UScalar.cast .U16 (w0 &&& 65535#u32)) =
        ok (some i) ∨
      Tcp.find_for mem host net (UScalar.cast .U16 i1) (UScalar.cast .U16 (w0 &&& 65535#u32)) = ok (some i)) :
    NamesRow mem host net bytes fun _ _ => ok (some i) := by
  intro d j row decoded one slot matched
  have named := namesRow_find_for laws d j row decoded one slot matched
  obtain ⟨source, destination, -⟩ := TcpLayerTopDataTakePredictedDecode.predicted_seg net bytes d decoded w0 seqWire
    ackWire w3 i1 i3 i4 headerLen words.w0_ok words.seq_ok words.ack_ok words.w3_ok words.i1_ok words.i3_ok
    words.i4_ok words.len_ok
  rw [source, destination] at named one
  exact (found.elim (find_filed_find_for laws.rows one) id).symm.trans named

/-- Header prediction declined: the general path works on the same row. -/
private theorem of_declined (laws : TcpStorageLaws mem) {next : Tcp M Bf Rn Rw Ow} {i headerLen : Usize}
    {seqWire ackWire w3 w4 : U32} {offset : Usize} {flags : U8} {window : U16}
    (start : ReadsAs mem before.rows host.rows) (shown : shows host = shows before)
    (named : NamesRow mem host net bytes fun _ _ => ok (some i))
    (declined : Tcp.take_predicted mem host i bytes seqWire ackWire w3 w4 offset headerLen flags window now =
      ok (none, next))
    (run : Tcp.take_general_looked mem next net bytes syns false now 0#u32 (.Found i) = ok (out, after)) :
    SegmentRoute mem before net bytes syns now after := by
  obtain ⟨same, count, reads⟩ := TcpLayerTakePredictedDeclined.take_predicted_declined_rows mem laws.rows host i bytes
    seqWire ackWire w3 w4 offset headerLen flags window now next declined
  refine .general ⟨count.trans start.1, fun j => (reads j).trans (start.2 j)⟩ ((congrArg shows same).trans shown) ?_ run rfl
  intro d j row decoded one slot matched
  simp only [OneConnection, Answers, SlotSome, count, reads] at one slot
  exact named d j row decoded one slot matched

private theorem of_unfiled (laws : TcpStorageLaws mem) (start : ReadsAs mem before.rows host.rows)
    (shown : shows host = shows before)
    (run : Tcp.take_unfiled mem host net bytes syns now = ok (out, after)) :
    SegmentRoute mem before net bytes syns now after := by
  rw [TcpEffect.Tcp.take_unfiled_eq] at run
  simp only [lift, bind_ok] at run
  obtain ⟨w0, w0Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨i1, i1Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, seqRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, ackRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, w3Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, i3Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, i4Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, w4Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, lenRun, run⟩ := Library.bind_ok_inv run
  have words : ReadWords bytes _ _ _ _ _ _ _ _ _ := ⟨w0Run, seqRun, ackRun, w3Run, w4Run, i1Run, i3Run, i4Run, lenRun⟩
  obtain ⟨slot, found, run⟩ := Library.bind_ok_inv run
  cases slot with
  | none =>
    refine .general start shown ?_ run rfl
    intro d j row decoded one slot matched
    have named := namesRow_find_for laws d j row decoded one slot matched
    obtain ⟨source, destination, -⟩ := TcpLayerTopDataTakePredictedDecode.predicted_seg net bytes d decoded _ _ _ _ _ _
      _ _ w0Run seqRun ackRun w3Run i1Run i3Run i4Run lenRun
    rw [source, destination] at named
    cases Library.ok_inj (found.symm.trans named)
  | some i =>
    obtain ⟨⟨predicted, next⟩, read, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have named := names_predicted laws words (.inr found)
    cases predicted with
    | none => exact of_declined laws start shown named read run
    | some out =>
      refine .predicted start named words read ?_
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, file, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        rw [TcpEffect.file_flows_of_run _ _ _ _ file]
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        rfl

private theorem of_take (laws : TcpStorageLaws mem)
    (run : Tcp.take mem before net bytes syns now = ok (out, after)) :
    SegmentRoute mem before net bytes syns (TcpLayerStepClock.effNow before now) after := by
  rw [TcpEffect.Tcp.take_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at run
  simp only [uncurry_apply_pair] at run
  have start : ReadsAs mem before.rows (TcpLayerStepClock.stepped before now).rows := by
    unfold TcpLayerStepClock.stepped; split <;> exact ⟨rfl, fun _ => rfl⟩
  have shown : shows (TcpLayerStepClock.stepped before now) = shows before := by
    unfold TcpLayerStepClock.stepped; split <;> rfl
  split at run
  · simp only [lift, bind_ok] at run
    obtain ⟨w0, w0Run, run⟩ := Library.bind_ok_inv run
    obtain ⟨i1, i1Run, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, seqRun, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, ackRun, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, w3Run, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, i3Run, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, i4Run, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, w4Run, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, lenRun, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨slot, found, run⟩ := Library.bind_ok_inv run
      cases slot with
      | none => exact of_unfiled laws start shown run
      | some i =>
        have words : ReadWords bytes _ _ _ _ _ _ _ _ _ :=
          ⟨w0Run, seqRun, ackRun, w3Run, w4Run, i1Run, i3Run, i4Run, lenRun⟩
        obtain ⟨⟨predicted, next⟩, read, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        have named := names_predicted laws words (.inl found)
        cases predicted with
        | none => exact of_declined laws start shown named read run
        | some out =>
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact .predicted start named words read rfl
    · exact of_unlooked laws start shown run
  · exact of_unlooked laws start shown run

private theorem of_take_with_ce (laws : TcpStorageLaws mem) {ce : Bool}
    (run : Tcp.take_with_ce mem before net bytes syns ce now = ok (out, after)) :
    SegmentRoute mem before net bytes syns (TcpLayerStepClock.effNow before now) after := by
  rw [TcpLayerTakeWithCe.take_with_ce_eq] at run
  split at run
  · exact of_general laws run
  · exact of_take laws run

private theorem of_take_cookie_ack (laws : TcpStorageLaws mem) {ce : Bool} {mtu : U32}
    (run : Tcp.take_cookie_ack mem before net bytes syns ce now mtu = ok (out, after)) :
    SegmentRoute mem before net bytes syns (TcpLayerStepClock.effNow before now) after := by
  rw [TcpEffect.Tcp.take_cookie_ack_eq] at run
  split at run
  · exact of_take_with_ce laws run
  · simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact of_take_with_ce laws run
    · split at run
      · exact of_general laws run
      · obtain ⟨⟨_, next⟩, take, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        cases of_take laws take with
        | general start shown named run rows => exact .general start shown named run rows
        | predicted start named words run rows => exact .predicted start named words run rows

/-- **Every segment that TCP takes comes to its row by one of the two ways.** -/
theorem segmentRoute_of_take (laws : TcpStorageLaws mem) {ce : Bool} {mtu : U32}
    (run : Tcp.take_with_mtu mem before net bytes syns ce now mtu = ok (out, after)) :
    SegmentRoute mem before net bytes syns (TcpLayerStepClock.effNow before now) after := by
  rw [TcpEffect.Tcp.take_with_mtu_eq] at run
  split at run
  · exact of_take_with_ce laws run
  · dsimp only at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      simp only [lift, bind_ok] at run
      split at run
      · split at run
        · exact of_take_with_ce laws run
        · exact of_take_cookie_ack laws run
      · exact of_general laws run
    · exact of_general laws run

end

end TcpLayerTopJoin
