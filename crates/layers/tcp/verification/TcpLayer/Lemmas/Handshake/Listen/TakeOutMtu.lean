import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.Listen.UntakenMtu

/-! # A row takes a segment at the device MTU

`TcpLayerTopHandshakeTakeRow.TakeOut` and `takeOut_of_reach` hold at MTU 0.
Here they are at the device MTU `mtu`, the one `Tcp::arrive` passes
(`take_with_mtu … self.device_mtu`):

* `arrive_of_marks_with_mtu`: the row's `Arrive` at `mtu` from what its
  `arrive_row_with_mtu` answered, its reset marks and, for a reply, the reset owed.
* `TakeOut`: what `take_general_with_mtu … mtu` does with a segment the lookup
  sends to slot `at_`: `Untaken` when the owed ring is full and the row owes a
  reset, else the row's `arrive_row_with_mtu`, its report flag and its reply owed.
* `takeOut_of_reach`: `TakeOut` from `reach`, which builds the run from the row
  on (`AtRow` at `mtu`), with the row's reset check (`wr`) and the SYN check
  at `mtu` (`opening`, RFC 9293 section 3.7.1) read on a full ring.
* `takeOut_of_lookup`: `takeOut_of_reach` once the lookup named `at_` and the
  confirm hook at `mtu` left the host as it was.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks stampMarks_eq resetFields_of_marks)

set_option autoImplicit false

namespace TcpLayerListenTakeMtu

variable {M Bf Rn Rw Ow : Type}

/-- The row's arrival at the device MTU `mtu` (`Arrive`), from what the row's
`arrive_row_with_mtu` answered, its reset marks and, for a reply, the reset owed. -/
theorem arrive_of_marks_with_mtu (mem : memory.Memory M Bf Rn Rw Ow) {h : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce twOffers : Bool} {eff : U64}
    {mtu : U32} {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    {r1 : arrive.Reply} {tos : U8} {hop : Option U8} {ends : conn.Ends}
    {present : Bool} {ecr : U32}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut h.rows at_ = ok (some row, back))
    (harr : arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row h.key h.micros decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce twOffers eff mtu = ok (r1, row'))
    (hm : ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row' tos hop)
    (hmarks : StampMarks sg present ecr)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends) :
    (r1 = .None → TcpLayerTakeGeneral.Arrive mem h at_ net bytes decoded sg ce eff mtu twOffers none
      { h with rows := back (some row'), reports_owed := row'.reports.pending || h.reports_owed }) ∧
    (∀ s4, r1 ≠ .None →
      Tcp.owe_with_ts mem
          { h with rows := back (some row'), reports_owed := row'.reports.pending || h.reports_owed }
        ends r1 tos hop present (TcpLayerTopCloseSpec.resetTimestampValue row') ecr = ok s4 →
      TcpLayerTakeGeneral.Arrive mem h at_ net bytes decoded sg ce eff mtu twOffers none s4) := by
  obtain ⟨rfl, rfl⟩ := stampMarks_eq hmarks
  have reported : ((if row'.reports.pending
        then { h with rows := back (some row'), reports_owed := true }
        else { h with rows := back (some row') }) : Tcp M Bf Rn Rw Ow) =
      { h with rows := back (some row'), reports_owed := row'.reports.pending || h.reports_owed } := by
    cases row'.reports.pending <;> rfl
  refine ⟨fun none => ?_, fun s4 replied owe => ?_⟩
  · subst none
    have arrive : TcpLayerTakeGeneral.Arrive mem h at_ net bytes decoded sg ce eff mtu twOffers none
        (if row'.reports.pending
          then { h with rows := back (some row'), reports_owed := true }
          else { h with rows := back (some row') }) :=
      .live hmut harr (.none rfl) (.quiet (Or.inl rfl)) (.none rfl)
    rwa [reported] at arrive
  · refine .live hmut harr (.none rfl) (resetFields_of_marks mem replied hm) ?_
    rw [reported]
    exact .reset replied hends owe

/-- What `Tcp.take_general_with_mtu … mtu` does with a segment the lookup sends
to slot `at_`, once the host before the row's step is `s2` holding `row2`. -/
def TakeOut (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64) (mtu : U32)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (at_ : Usize) (s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32) : Prop :=
  ((s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
    Tcp.take_general_with_mtu mem s net bytes sy ce now mtu = ok (.Untaken, s2)) ∧
  (¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
    ∀ (r1 : arrive.Reply) (row' : conn.Conn Bf Rn) (tos : U8) (hop : Option U8),
      arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s2.key s2.micros decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce
        (TcpEffect.rowSynOffer row2 sg) now1 mtu = ok (r1, row') →
      ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row' tos hop →
      (r1 = .None →
        Tcp.take_general_with_mtu mem s net bytes sy ce now mtu =
          ok (.Row at_, { s2 with rows := back (some row'),
                                  reports_owed := row'.reports.pending || s2.reports_owed })) ∧
      (∀ s4, r1 ≠ .None →
        Tcp.owe_with_ts mem { s2 with rows := back (some row'),
                                      reports_owed := row'.reports.pending || s2.reports_owed }
          ends r1 tos hop present (TcpLayerTopCloseSpec.resetTimestampValue row') ecr = ok s4 →
        Tcp.take_general_with_mtu mem s net bytes sy ce now mtu = ok (.Row at_, s4)))

/-- `TakeOut` at `mtu` from `reach`, which builds the run from the row `at_`
the segment reaches as `s2` on. On a full ring the row's own reset check reads
`wr`; when it reads `false`, the SYN check at `mtu` (`opening`) owes none. -/
theorem takeOut_of_reach (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {sy : Syns} {ce : Bool} {now now1 : U64} {mtu : U32}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {s2 : Tcp M Bf Rn Rw Ow} {row2 : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {ends : conn.Ends} {wr : Bool}
    {present : Bool} {ecr : U32}
    (reach : ∀ r s', TcpLayerTakeGeneral.AtRow mem s2 at_ net bytes decoded sg ce now1 mtu r s' →
      Tcp.take_general_with_mtu mem s net bytes sy ce now mtu = ok (r, s'))
    (hmarks : StampMarks sg present ecr)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (notTimeWait : row2.incarnation.state ≠ .TimeWait)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (opening : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) → wr = false →
      Tcp.syn_would_owe_reset mem s2 at_ sg decoded.options.mss net mtu = ok false) :
    TakeOut mem laws s net bytes sy ce now now1 mtu decoded sg at_ s2 row2 back ends wr present ecr := by
  have selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ =
      ok (some row2) := by
    obtain ⟨option, back', read, write⟩ := laws.rows.1 s2.rows at_
    rw [hmut] at write
    simpa only [← (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1] using read
  have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem s2 at_ net decoded.fields.source_port
    decoded.fields.destination_port sg decoded.options.mss mtu row2 selected notTimeWait
  have view := (owedLaw laws).as_ref s2.owed
  refine ⟨fun ⟨full, owes⟩ => reach _ _ (.refused handoff view full (owes ▸ hrw full)),
    fun canTake r1 row' tos hop harr hm => ?_⟩
  have room (full : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed)) :
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false ∧
        Tcp.syn_would_owe_reset mem s2 at_ sg decoded.options.mss net mtu = ok false := by
    cases wr with
    | false => exact ⟨hrw full, opening full rfl⟩
    | true => exact absurd ⟨full, rfl⟩ canTake
  obtain ⟨quiet, replied⟩ := arrive_of_marks_with_mtu mem hmut harr hm hmarks hends
  exact ⟨fun none => reach _ _ (.taken handoff view room (.none rfl) (quiet none)),
    fun s4 hne owe => reach _ _ (.taken handoff view room (.none rfl) (replied s4 hne owe))⟩

/-- `takeOut_of_reach` once the lookup named `at_` and the confirm hook at
`mtu` left the host `after` as it was. -/
theorem takeOut_of_lookup (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {start clocked after : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {startNow clock : U64} {mtu : U32}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {at_ : Usize}
    {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} {ends : conn.Ends}
    {wr present : Bool} {ecr : U32}
    (advance : Tcp.step_clock mem start startNow = ok (clock, clocked))
    (dec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (ign : syn_ignored sg.flags sy net = ok false)
    (lookup : TcpLayerCookieListenSplit.ListenLookup mem clocked after net decoded clock at_)
    (quiet : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after at_ net decoded sg sy clock mtu =
      ok after)
    (marks : StampMarks sg present ecr)
    (mutate : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut after.rows at_ =
      ok (some row, back))
    (notTimeWait : row.incarnation.state ≠ .TimeWait)
    (readEnds : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (wouldReset : after.owed_len = Slice.len ((owedLaw laws).view after.owed) →
      Tcp.row_would_owe_reset mem after at_ sg = ok wr)
    (opening : after.owed_len = Slice.len ((owedLaw laws).view after.owed) → wr = false →
      Tcp.syn_would_owe_reset mem after at_ sg decoded.options.mss net mtu = ok false) :
    TakeOut mem laws start net bytes sy ce startNow clock mtu decoded sg at_ after row back ends wr
      present ecr :=
  takeOut_of_reach mem laws
    (fun _ _ atRow => TcpLayerListenMtu.run_of_lookup_with_mtu mem advance dec seg ign lookup quiet atRow)
    marks mutate notTimeWait readEnds wouldReset opening

end TcpLayerListenTakeMtu
