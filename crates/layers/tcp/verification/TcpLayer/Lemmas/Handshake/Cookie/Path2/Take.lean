import TcpLayer.Lemmas.Handshake.Cookie.Path2.SeatStep
import TcpLayer.Lemmas.Handshake.TakeRow

/-!
# The take from the lookup that named a slot

`take_general` once the lookup named slot `at_` of the host `after`
(`ListenLookup`: the first lookup with the row's tick leaving it open, or the
second lookup after the first row closed in its tick), and the confirm hook
ran there. `run_of_lookup` is the run; `takeOut_of_lookup` is
`TcpLayerTopHandshakeTakeRow.TakeOut` when the hook left the host as it was.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerCookieListenSplit

variable {M Bf Rn Rw Ow : Type}

/-- The run of `take_general` from the lookup that named `at_`, the confirm
hook's run and what the row then did (`AtRow`). -/
theorem run_of_lookup (mem : memory.Memory M Bf Rn Rw Ow)
    {start clocked after s3 s' : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {startNow clock : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {at_ : Usize} {r : Arrived}
    (advance : Tcp.step_clock mem start startNow = ok (clock, clocked))
    (dec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (ign : syn_ignored sg.flags sy net = ok false)
    (lookup : ListenLookup mem clocked after net decoded clock at_)
    (confirm : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after at_ net decoded sg sy clock 0#u32 = ok s3)
    (atRow : TcpLayerTakeGeneral.AtRow mem s3 at_ net bytes decoded sg ce clock 0#u32 r s') :
    Tcp.take_general mem start net bytes sy ce startNow = ok (r, s') := by
  cases lookup with
  | kept find tick =>
    exact TcpLayerTakeGeneral.of_run mem (.kept advance dec seg ign (.row find tick confirm atRow))
  | moved find tick findAgain =>
    exact TcpLayerTakeGeneral.of_run mem
      (.kept advance dec seg ign (.moved find tick findAgain confirm atRow))

/-- `TakeOut` from the lookup that named `at_`, the confirm hook leaving
`after` as it was. -/
theorem takeOut_of_lookup (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {start clocked after : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {startNow clock : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {at_ : Usize}
    {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} {ends : conn.Ends}
    {wr present : Bool} {ecr : U32}
    (advance : Tcp.step_clock mem start startNow = ok (clock, clocked))
    (dec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (ign : syn_ignored sg.flags sy net = ok false)
    (lookup : ListenLookup mem clocked after net decoded clock at_)
    (quiet : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after at_ net decoded sg sy clock 0#u32 = ok after)
    (marks : TcpLayerTopHandshakeSynRecvTake.StampMarks sg present ecr)
    (mutate : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut after.rows at_ =
      ok (some row, back))
    (notTimeWait : row.incarnation.state ≠ .TimeWait)
    (readEnds : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (wouldReset : after.owed_len = Slice.len ((owedLaw laws).view after.owed) →
      Tcp.row_would_owe_reset mem after at_ sg = ok wr)
    (opening : after.owed_len = Slice.len ((owedLaw laws).view after.owed) →
      TcpEffect.synResetWithoutDevice mem after at_ sg decoded.options.mss = ok false) :
    TcpLayerTopHandshakeTakeRow.TakeOut mem laws start net bytes sy ce startNow clock decoded sg at_
      after row back ends wr present ecr :=
  TcpLayerTopHandshakeTakeRow.takeOut_of_reach mem laws
    (fun _ _ atRow => run_of_lookup mem advance dec seg ign lookup quiet atRow)
    marks mutate notTimeWait readEnds wouldReset opening

/-- `TakeOut` from the lookup that named `at_`, the confirm hook leaving
`after` as it was, with both reset gates read (`wr` for the row, `opening` for
an opening SYN): a full ring refuses when either owes a reset. -/
theorem takeOut_gates_of_lookup (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {start clocked after : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {startNow clock : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {at_ : Usize}
    {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} {ends : conn.Ends}
    {present : Bool} {ecr : U32}
    (advance : Tcp.step_clock mem start startNow = ok (clock, clocked))
    (dec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (ign : syn_ignored sg.flags sy net = ok false)
    (lookup : ListenLookup mem clocked after net decoded clock at_)
    (quiet : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after at_ net decoded sg sy clock 0#u32 = ok after)
    (marks : TcpLayerTopHandshakeSynRecvTake.StampMarks sg present ecr)
    (mutate : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut after.rows at_ =
      ok (some row, back))
    (notTimeWait : row.incarnation.state ≠ .TimeWait)
    (readEnds : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (wr opening : Bool)
    (wouldReset : after.owed_len = Slice.len ((owedLaw laws).view after.owed) →
      Tcp.row_would_owe_reset mem after at_ sg = ok wr)
    (opens : after.owed_len = Slice.len ((owedLaw laws).view after.owed) →
      TcpEffect.synResetWithoutDevice mem after at_ sg decoded.options.mss = ok opening) :
    TcpLayerTopHandshakeTakeRow.TakeOut mem laws start net bytes sy ce startNow clock decoded sg at_
      after row back ends (wr || opening) present ecr := by
  have reach : ∀ r s', TcpLayerTakeGeneral.AtRow mem after at_ net bytes decoded sg ce clock 0#u32 r s' →
      Tcp.take_general mem start net bytes sy ce startNow = ok (r, s') := fun _ _ atRow =>
    run_of_lookup mem advance dec seg ign lookup quiet atRow
  cases opening
  · simp only [Bool.or_false]
    exact TcpLayerTopHandshakeTakeRow.takeOut_of_reach mem laws reach marks mutate notTimeWait
      readEnds wouldReset opens
  · simp only [Bool.or_true]
    constructor
    · rintro ⟨full, _⟩
      have selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows at_ =
          ok (some row) := by
        obtain ⟨opt, back', read, write⟩ := laws.rows.1 after.rows at_
        rw [mutate] at write
        simpa only [← (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1] using read
      have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem after at_ net
        decoded.fields.source_port decoded.fields.destination_port sg decoded.options.mss 0#u32 row
        selected notTimeWait
      have view := (owedLaw laws).as_ref after.owed
      apply reach
      cases wr
      · exact .refusedSyn handoff view full (wouldReset full) (opens full)
      · exact .refused handoff view full (wouldReset full)
    · intro canTake
      have room : after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) :=
        fun full => canTake ⟨full, rfl⟩
      exact (takeOut_of_lookup mem laws (wr := true) advance dec seg ign lookup quiet marks mutate
        notTimeWait readEnds (fun full => (room full).elim) (fun full => (room full).elim)).2 canTake

end TcpLayerCookieListenSplit
