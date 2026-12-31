import TcpLayer.Lemmas.Data.Tick.RowTimers
import TcpLayer.Top.Join.ResolutionArrival

/-! # What a segment makes of its row

`RowTaken`: what a segment does to the row of its connection. On the general path the row's timers run first; if they
close it, it stays CLOSED. Otherwise the row takes the segment by `arrive_row_with_mtu`, or stays as the timers left
it, for a segment that would owe a reset there is no place for. Header prediction works on the row as it is. Before an
acknowledgment that may confirm a cookie the timers of its row run once more.
`row_taken`: every segment that TCP takes does one of these to the row of its connection. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTakeGeneral
open TcpLayerTickRowForTake (TickRun)
open TcpLayerFlow (OneConnection)
open TcpLayerTopHandshakeSpecs (MatchesPeerConn)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "bR" => mem.coreconvertAsRefSelf_BufferSliceU8Inst
local notation "bM" => mem.coreconvertAsMutSelf_BufferSliceU8Inst
local notation "eR" => mem.coreconvertAsRefSelf_RunsSliceRunInst
local notation "eM" => mem.coreconvertAsMutSelf_RunsSliceRunInst

variable (mem) in
/-- What a segment makes of the row `row`. `ticked` is the row after its timers. -/
inductive RowTaken (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns)
    (decoded : fictionet_proto_tcp.segment.Decoded) : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop
  /-- The timers closed the row, and brought nothing to read. -/
  | closed {row next} (gone : next.incarnation.state = .Closed) (empty : TcpEffect.StaysEmpty row next) :
      RowTaken net bytes syns decoded row next
  /-- The host ignores a SYN to a group address. -/
  | ignored {row sg} (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
      (ignore : syn_ignored sg.flags syns net = ok true) : RowTaken net bytes syns decoded row row
  /-- The segment owes a reset and the host has no place for it. -/
  | refused {row ticked sg now mtu} {s : Tcp M Bf Rn Rw Ow} {i : Usize}
      (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg) (tick : TickRun bR bM eR eM row now ticked)
      (read : (rowOps).row s.rows i = ok (some ticked))
      (owes : Tcp.row_would_owe_reset mem s i sg = ok true ∨
        Tcp.syn_would_owe_reset mem s i sg decoded.options.mss net mtu = ok true) :
      RowTaken net bytes syns decoded row ticked
  /-- The row, still open after its timers, takes the segment. -/
  | taken {row ticked next reply offers sg now mtu ce key micros} (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
      (tick : TickRun bR bM eR eM row now ticked) (live : ticked.incarnation.state ≠ .Closed)
      (take : arrive_row_with_mtu bR bM eR eM ticked key micros decoded sg bytes net decoded.fields.source_port
        decoded.fields.destination_port ce offers now mtu = ok (reply, next)) :
      RowTaken net bytes syns decoded row next
  /-- Header prediction answers the segment. -/
  | predicted {row next} {host final : Tcp M Bf Rn Rw Ow} {i headerLen now out w0 seqWire ackWire w3 w4 i1 i3 i4}
      (slot : SlotSome mem host i row) (words : ReadWords bytes w0 seqWire ackWire w3 w4 i1 i3 i4 headerLen)
      (run : Tcp.take_predicted mem host i bytes seqWire ackWire w3 w4 (UScalar.cast .Usize i3) headerLen
        (UScalar.cast .U8 (i4 &&& 255#u32)) (UScalar.cast .U16 (w3 &&& 65535#u32)) now = ok (some out, final))
      (left : SlotSome mem final i next) : RowTaken net bytes syns decoded row next
  /-- The timers of the row ran before the segment came to it. -/
  | again {row ticked next now} (tick : TickRun bR bM eR eM row now ticked) (live : ticked.incarnation.state ≠ .Closed)
      (taken : RowTaken net bytes syns decoded ticked next) : RowTaken net bytes syns decoded row next

/-- Only a row in LISTEN is confirmed by a cookie. -/
private theorem confirm_other {s after : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {syns : Syns} {now : U64} {mtu : U32} (read : (rowOps).row s.rows i = ok (some row))
    (other : row.incarnation.state ≠ .Listen)
    (run : cookie.Tcp.confirm_cookie mem s i net decoded sg syns now mtu = ok after) : after = s := by
  have same : ∀ {x}, (rowOps).row s.rows i = ok (some x) → x = row :=
    fun e => Option.some.inj (Library.ok_inj (e.symm.trans read))
  cases (TcpEffect.open_cookie_listener_effect mem s i net decoded sg syns now mtu after).mp run with
  | noKey | flags | noRow | notListen => rfl
  | noCookie _ _ slot state | noRoute _ _ slot state | synIgnored _ _ slot state | vacant _ _ slot state
  | seated _ _ slot state => exact absurd (same slot ▸ state) other

/-- The timers of the row in the place `i` run, and say whether they closed it. -/
theorem slot_ticked (laws : TcpStorageLaws mem) {h ticked : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} (slot : SlotSome mem h i row)
    (tick : Tcp.tick_row_for_take mem h i now = ok (closed, ticked)) :
    ∃ c, SlotSome mem ticked i c ∧ TickRun bR bM eR eM row now c ∧
      closed = TcpLayerTickRowForTake.stateClosed c.incarnation.state ∧
      ∀ j found, j ≠ i → (SlotSome mem ticked j found ↔ SlotSome mem h j found) := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem h i now closed ticked).mp tick with
  | vacant read =>
    obtain ⟨_, _, seen, edit⟩ := laws.rows.1 h.rows i
    obtain rfl := congrArg Prod.fst (Library.ok_inj (edit.symm.trans read))
    obtain ⟨_, _, _, there⟩ := slot
    cases Library.ok_inj (there.symm.trans seen)
  | @live old c back read ran =>
    obtain ⟨others, -, written⟩ := slot_write laws
      (after := TcpLayerTickRowForTake.raiseFlags c { h with rows := back (some c) }) read rfl
    obtain ⟨rfl, there⟩ := written row slot
    exact ⟨c, there, ran, rfl, others⟩

/-- The segment at its row, in a take on the general path. -/
private theorem row_found (laws : TcpStorageLaws mem) {h after : Tcp M Bf Rn Rw Ow}
    {i : Usize} {row : conn.Conn Bf Rn} {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {traffic : U8} {now : U64}
    {mtu : U32} {out : Arrived} (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg) (slot : SlotSome mem h i row)
    (other : ∀ now ticked, TickRun bR bM eR eM row now ticked →
      ticked.incarnation.state ≠ .Listen ∧ ticked.incarnation.state ≠ .TimeWait)
    (run : Found mem h net bytes decoded sg syns traffic now mtu (ok (some i)) out after) :
    ∃ next, SlotSome mem after i next ∧ RowTaken mem net bytes syns decoded row next := by
  obtain ⟨closed, ticked, tick, since⟩ := ArriveSteps.holders.since_tick laws nofun rfl run
  obtain ⟨c, there, ran, isClosed, -⟩ := slot_ticked laws slot tick
  obtain ⟨next, nextSlot, kept⟩ := since.forth i c there
  refine ⟨next, nextSlot, ?_⟩
  obtain ⟨notListen, notTw⟩ := other now c ran
  have ended : closed = true → RowTaken mem net bytes syns decoded row next := fun e => by
    have gone : c.incarnation.state = .Closed := by
      revert isClosed
      rw [e]; unfold TcpLayerTickRowForTake.stateClosed
      cases c.incarnation.state <;> simp
    exact .closed (kept.closed gone) fun none_ => kept.drained gone ((TcpLayerRowTimers.ticked_leaves ran).empty none_)
  cases run with
  | untaken find | cookie find | closed find => cases Library.ok_inj find
  | gone find again | goneCookie find again | goneClosed find again | moved find again =>
    obtain rfl := Option.some.inj (Library.ok_inj find)
    exact ended (Prod.mk.inj (Library.ok_inj (tick.symm.trans again))).1
  | @row _ ticked' confirmed _ _ find again confirm arrival =>
    obtain rfl := Option.some.inj (Library.ok_inj find)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (again.symm.trans tick))
    have live : c.incarnation.state ≠ .Closed := fun gone => by
      rw [gone] at isClosed; cases isClosed
    obtain ⟨_, _, _, read⟩ := id there
    obtain rfl : ticked' = confirmed := (confirm_other read notListen confirm).symm
    have none_ {offers handed} (handoff : Tcp.time_wait_handoff mem ticked' i net decoded.fields.source_port
        decoded.fields.destination_port sg decoded.options.mss mtu = ok (offers, handed)) : handed = none :=
      (Prod.mk.inj (Library.ok_inj (handoff.symm.trans
        (TcpEffect.time_wait_handoff_non_tw_eq mem ticked' i net _ _ sg _ mtu c read notTw)))).2
    cases arrival with
    | refused handoff _ _ owes =>
      obtain rfl := none_ handoff
      obtain rfl := SlotSome.unique nextSlot there
      exact .refused (mtu := mtu) seg ran read (.inl owes)
    | refusedSyn handoff _ _ _ owes =>
      obtain rfl := none_ handoff
      obtain rfl := SlotSome.unique nextSlot there
      exact .refused seg ran read (.inr owes)
    | taken handoff _ _ hand arrive =>
      obtain rfl := none_ handoff
      cases hand with
      | vacant hand | live hand => cases hand
      | none =>
        cases arrive with
        | vacant slot =>
          obtain ⟨_, _, seen, edit⟩ := laws.rows.1 ticked'.rows i
          obtain rfl := congrArg Prod.fst (Library.ok_inj (edit.symm.trans slot))
          cases Library.ok_inj (read.symm.trans seen)
        | @live old arrived final back reply tos hop value _ slot take settle _ owed =>
          obtain ⟨-, -, written⟩ := slot_write laws (after := after) (row := final) slot (by
            cases owed with
            | none => split <;> rfl
            | reset _ _ owe =>
              obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem owe
              split <;> rfl)
          obtain ⟨rfl, there'⟩ := written c there
          obtain rfl := Library.ok_inj ((TcpEffect.settle_taken_syn_same (.inl notListen)).symm.trans settle)
          obtain rfl := SlotSome.unique nextSlot there'
          exact .taken seg ran live take

/-- **Every segment that TCP takes makes of the row of its connection what `RowTaken` says.** -/
theorem row_taken (laws : TcpStorageLaws mem)
    {before after : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {syns : Syns} {traffic : U8} {now : U64} {mtu : U32} {out : Arrived}
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (one : OneConnection mem before.rows net decoded.fields.source_port decoded.fields.destination_port)
    (slot : SlotSome mem before i row)
    (matched : MatchesPeerConn row net decoded.fields.source_port decoded.fields.destination_port)
    (other : ∀ now ticked, TickRun bR bM eR eM row now ticked →
      ticked.incarnation.state ≠ .Listen ∧ ticked.incarnation.state ≠ .TimeWait)
    (run : Tcp.take mem before net bytes syns traffic now mtu = ok (out, after)) :
    ∃ next, SlotSome mem after i next ∧ RowTaken mem net bytes syns decoded row next := by
  have onHost : ∀ {host : Tcp M Bf Rn Rw Ow}, ReadsAs mem before.rows host.rows →
      OneConnection mem host.rows net decoded.fields.source_port decoded.fields.destination_port ∧
        SlotSome mem host i row := by
    intro host ⟨count, reads⟩
    simp only [OneConnection, TcpLayerFindFor.Answers, SlotSome, count, reads]
    exact ⟨one, slot⟩
  cases segmentRoute_of_take laws run with
  | @general host final _ _ _ _ start _ named run rows =>
    obtain ⟨one, slot⟩ := onHost start
    have look : lookOf mem host net _ _ _ = _ :=
      (named decoded decode one).trans (TcpLayerFlow.find_for_of_matched laws.rows one slot matched)
    simp only [SlotSome, ← rows]
    cases looked_to_run mem run with
    | dropped bad => cases Library.ok_inj (decode.symm.trans bad)
    | ignored again seg ignore =>
      cases Library.ok_inj (decode.symm.trans again)
      exact ⟨row, slot, .ignored seg ignore⟩
    | kept again seg _ found =>
      cases Library.ok_inj (decode.symm.trans again)
      exact row_found laws seg slot other (look ▸ found)
  | @predicted host final j _ _ _ _ _ _ _ _ _ _ start named words run rows =>
    obtain ⟨one, slot⟩ := onHost start
    obtain rfl := Option.some.inj (Library.ok_inj
      ((named decoded decode one).trans (TcpLayerFlow.find_for_of_matched laws.rows one slot matched)))
    obtain ⟨next, left, -⟩ := ((RowsKept.refl host).of_take_predicted (laws := laws) run).forth _ row slot
    refine ⟨next, ?_, .predicted slot words run left⟩
    simpa only [SlotSome, rows] using left

end TcpLayerTopJoin
