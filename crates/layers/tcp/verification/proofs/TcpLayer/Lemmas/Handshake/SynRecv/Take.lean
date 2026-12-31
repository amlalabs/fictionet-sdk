import TcpLayer.Lemmas.Cookie.ConfirmQuietOf
import TcpLayer.Lemmas.Cookie.OverflowRst
import TcpLayer.Effect.Arrive.ResetFor
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Conn.ResetTos
import TcpLayer.Effect.Conn.TxTos
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.ConfirmQuiet

/-! # Phase 1 (`Handshake`) host-arrival `*_spec` lemmas for a row taking a segment

Per-function `*_spec` lemmas for the host side of a segment that `find_for`
sends to a row (`TcpEffect.takeGeneral` past `find_for`), used by the
`SYN-RECEIVED` arrival (`TcpLayerTopHandshakeSynRecv*`):

* `StampMarks`, `stampMarks_exists`: what `takeGeneral` reads off the TSopt for a reset.
* `tick_row_for_take_quiet_spec`: `Tcp.tick_row_for_take` on a live row with
  no timer reached: the row's clock steps to `now`, the report and advice flags take the row's.
* `arrive_row_with_synReceived_quiet_spec`: `arrive_row_with_mtu` on a
  `SYN-RECEIVED` row with no timer reached is `arrive_open_with` on it.
* `take_general_row_spec`: `TcpEffect.takeGeneral` once `find_for` named slot
  `at_` and `tick_row_for_take` left it open: `Untaken` when the reset ring
  is full and the row would owe a reset, else the row's `arrive_row_with_mtu`,
  its report flag, and its reply owed with `owe_with_ts`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvTake

variable {M Bf Rn Rw Ow : Type}

/-- `Tcp.tick_row_for_take` on a row that is not `CLOSED` and whose timers are
not reached at `now` (and not the `TIME-WAIT` at `FAR` case): the row's clock
steps to `now`, and the report and advice flags pick up the row's. -/
theorem tick_row_for_take_quiet_spec (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hwake : ¬ (row.incarnation.timers.wake ≤ now ∧ row.incarnation.timers.wake < seq.FAR))
    (htw : ¬ (now = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (hst : row.incarnation.state ≠ .Closed) :
    Tcp.tick_row_for_take mem s at_ now =
      ok (false,
        { s with
          rows := back (some { row with now := if now > row.now then now else row.now })
          reports_owed := row.reports.pending || s.reports_owed
          advice_owed := row.incarnation.retrans.negative_advice_owed || s.advice_owed }) := by
  have run := TcpLayerTickRowForTake.tickRun_quiet mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row now hwake htw
  rw [TcpLayerTickRowForTake.tick_row_for_take_spec mem s at_ now row _ back hmut run]
  cases hs : row.incarnation.state with
  | Closed => exact absurd hs hst
  | _ => simp only [TcpLayerTickRowForTake.stateClosed, TcpLayerTickRowForTake.raiseFlags, hs]

/-- `arrive_row_with_mtu` on a `SYN-RECEIVED` row whose timers are not reached at
`now`: the row's clock steps to `now`, then `arrive_open_with`, and what waits starts to wait. -/
theorem arrive_row_with_synReceived_quiet_spec {mtu : U32} {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Std.Array U8 32#usize) {micros : Std.U64}
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce twOffers : Bool) (now : U64)
    (hst : row.incarnation.state = .SynReceived)
    (hwake : ¬ (row.incarnation.timers.wake ≤ now ∧ row.incarnation.timers.wake < seq.FAR)) :
    arrive_row_with_mtu iR iM eR eM row key micros decoded sg bytes net sp dp ce twOffers now mtu =
      TcpEffect.thenWaits (arrive.Conn.arrive_open_with iR iM eR eM
        { row with now := if now > row.now then now else row.now } decoded sg bytes ce twOffers) := by
  apply TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
  · unfold TcpLayerTopDataGeneralRowWith.rowTick
    have quiet : ((row.incarnation.timers.wake <= now) && (row.incarnation.timers.wake < seq.FAR)) = false := by
      apply Bool.eq_false_iff.mpr
      intro reached
      exact hwake (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using reached)
    rw [quiet]
    rfl
  · exact Or.inl hst

/-- A row whose clock already reached `now`: `arrive_row_with_mtu`'s clock step
leaves it. -/
theorem now_step_idem {B E : Type} (row : conn.Conn B E) (now : U64) (h : now.val ≤ row.now.val) :
    ({ row with now := if now > row.now then now else row.now } : conn.Conn B E) = row := by
  have hng : ¬ (now > row.now) := by
    intro hgt; have : row.now.val < now.val := hgt; omega
  simp only [hng, ↓reduceIte]

/-- What `takeGeneral` reads off the segment's timestamps for a reset it
owes: whether a TSopt came, and its TSval (RFC 7323 §4.2: the reset echoes
it). -/
def StampMarks (sg : arrive.Seg) (present : Bool) (ecr : U32) : Prop :=
  (sg.stamps = none ∧ present = false ∧ ecr = 0#u32) ∨
  (∃ e, sg.stamps = some (ecr, e) ∧ present = true)

theorem stampMarks_exists (sg : arrive.Seg) : ∃ present ecr, StampMarks sg present ecr := by
  cases h : sg.stamps with
  | none => exact ⟨false, 0#u32, Or.inl ⟨h, rfl, rfl⟩⟩
  | some p => exact ⟨true, p.1, Or.inr ⟨p.2, by rw [h], rfl⟩⟩

/-- The marks `StampMarks` names are the ones `takeGeneral` owes a reset
with: whether a TSopt came, and the TSval it echoes. -/
theorem stampMarks_eq {sg : arrive.Seg} {present : Bool} {ecr : U32}
    (marks : StampMarks sg present ecr) :
    present = sg.stamps.isSome ∧ ecr = TcpLayerTakeGeneral.stampEcr sg := by
  rcases marks with ⟨stamps, rfl, rfl⟩ | ⟨e, stamps, rfl⟩ <;>
    simp [TcpLayerTakeGeneral.stampEcr, stamps]

/-- A reset that a connection owes has the connection's type of service, hop limit and TSval. -/
theorem resetFields_live (mem : memory.Memory M Bf Rn Rw Ow) {before row : conn.Conn Bf Rn} {traffic : U8}
    {reply : arrive.Reply} (replied : reply ≠ .None) (closed : before.incarnation.state ≠ .Closed)
    (listen : before.incarnation.state ≠ .Listen) :
    TcpLayerTakeGeneral.ResetFields mem before row traffic reply (row.settings.tos &&& 252#u8)
      row.settings.hop_limit (TcpLayerTopCloseSpec.resetTimestampValue row) :=
  .live replied closed listen (TcpLayerTopHandshakeSynRecvArmRstItem.tx_tos_rst_spec _ _ _ _ row)
    (TcpLayerTopCloseSpec.reset_tsval_spec _ _ _ _ row)

/-- The row's arrival at the device MTU `mtu` (`Arrive`), from what the row's
`arrive_row_with_mtu` answered, its settled row and, for a reply, the reset owed. -/
theorem arrive_of_marks (mem : memory.Memory M Bf Rn Rw Ow) {h : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {traffic : U8} {twOffers : Bool} {eff : U64}
    {mtu : U32} {row row' settled : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    {r1 : arrive.Reply} {ends : conn.Ends}
    {present : Bool} {ecr : U32}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut h.rows at_ = ok (some row, back))
    (harr : arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row h.key h.micros decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (TcpEffect.ceOf traffic) twOffers eff mtu = ok (r1, row'))
    (settle : settle_taken_syn mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row' row.incarnation.state none h.key h.micros eff = ok settled)
    (hmarks : StampMarks sg present ecr)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends) :
    (r1 = .None → TcpLayerTakeGeneral.Arrive mem h at_ net bytes decoded sg traffic eff mtu twOffers none
      { h with rows := back (some settled), reports_owed := settled.reports.pending || h.reports_owed }) ∧
    (∀ {tos hop tsVal s4}, r1 ≠ .None →
      TcpLayerTakeGeneral.ResetFields mem row settled traffic r1 tos hop tsVal →
      Tcp.owe_with_ts mem
          { h with rows := back (some settled), reports_owed := settled.reports.pending || h.reports_owed }
        ends r1 tos hop present tsVal ecr = ok s4 →
      TcpLayerTakeGeneral.Arrive mem h at_ net bytes decoded sg traffic eff mtu twOffers none s4) := by
  obtain ⟨rfl, rfl⟩ := stampMarks_eq hmarks
  have reported : ((if settled.reports.pending
        then { h with rows := back (some settled), reports_owed := true }
        else { h with rows := back (some settled) }) : Tcp M Bf Rn Rw Ow) =
      { h with rows := back (some settled), reports_owed := settled.reports.pending || h.reports_owed } := by
    cases settled.reports.pending <;> rfl
  refine ⟨fun none => ?_, fun replied fields owe => ?_⟩
  · subst none
    have arrive : TcpLayerTakeGeneral.Arrive mem h at_ net bytes decoded sg traffic eff mtu twOffers none
        (if settled.reports.pending
          then { h with rows := back (some settled), reports_owed := true }
          else { h with rows := back (some settled) }) :=
      .live hmut harr settle (.quiet (Or.inl rfl)) (.none rfl)
    rwa [reported] at arrive
  · refine .live hmut harr settle fields ?_
    rw [reported]
    exact .reset replied hends owe

/-- `takeGeneral` past the row `at_` the segment reaches as `s2` (holding
`row2`), from `reach`, which builds the run from that row on: `Untaken`
when the reset ring is full and the row would owe a reset, else the row's
`arrive_row_with_mtu`, its report flag and its reply owed. The row's step leaves
no SYN taken by a listener (`settled`). -/
theorem take_of_reach {mtu : U32} (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {sy : Syns} {traffic : U8} {now eff : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {s2 : Tcp M Bf Rn Rw Ow} {row2 : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {ends : conn.Ends} {wr : Bool}
    {present : Bool} {ecr : U32}
    (reach : ∀ r s', TcpLayerTakeGeneral.AtRow mem s2 at_ net bytes decoded sg traffic eff mtu r s' →
      TcpEffect.takeGeneral mem s net bytes sy traffic now mtu = ok (r, s'))
    (hmarks : StampMarks sg present ecr)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (notTimeWait : row2.incarnation.state ≠ .TimeWait)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (opening : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.syn_would_owe_reset mem s2 at_ sg decoded.options.mss net mtu = ok false)
    (settled : ∀ r1 row', arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s2.key s2.micros decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (TcpEffect.ceOf traffic)
          (TcpEffect.rowSynOffer row2 sg) eff mtu = ok (r1, row') →
      row2.incarnation.state ≠ .Listen ∨ TcpEffect.synUnsent row' = false) :
    ((s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
      TcpEffect.takeGeneral mem s net bytes sy traffic now mtu = ok (.Untaken, s2)) ∧
    (¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
      ∀ (r1 : arrive.Reply) (row' : conn.Conn Bf Rn),
        arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s2.key s2.micros decoded sg bytes net
          decoded.fields.source_port decoded.fields.destination_port (TcpEffect.ceOf traffic)
              (TcpEffect.rowSynOffer row2 sg) eff mtu = ok (r1, row') →
        (r1 = .None →
          TcpEffect.takeGeneral mem s net bytes sy traffic now mtu =
            ok (.Row at_, { s2 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s2.reports_owed })) ∧
        (∀ {tos hop tsVal s4}, r1 ≠ .None →
          TcpLayerTakeGeneral.ResetFields mem row2 row' traffic r1 tos hop tsVal →
          Tcp.owe_with_ts mem { s2 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s2.reports_owed }
            ends r1 tos hop present tsVal ecr = ok s4 →
          TcpEffect.takeGeneral mem s net bytes sy traffic now mtu = ok (.Row at_, s4))) := by
  have selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row2) := by
    obtain ⟨option, back', read, write⟩ := laws.rows.1 s2.rows at_
    rw [hmut] at write
    simpa only [← (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1] using read
  have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem s2 at_ net decoded.fields.source_port
    decoded.fields.destination_port sg decoded.options.mss mtu row2 selected notTimeWait
  have view := (owedLaw laws).as_ref s2.owed
  refine ⟨fun ⟨full, owes⟩ => reach _ _ (.refused handoff view full (owes ▸ hrw full)),
    fun canTake r1 row' harr => ?_⟩
  have room (full : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed)) :
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false ∧
        Tcp.syn_would_owe_reset mem s2 at_ sg decoded.options.mss net mtu = ok false := by
    cases wr with
    | false => exact ⟨hrw full, opening full⟩
    | true => exact absurd ⟨full, rfl⟩ canTake
  obtain ⟨quiet, replied⟩ := arrive_of_marks mem hmut harr (TcpEffect.settle_taken_syn_same (settled _ _ harr)) hmarks hends
  exact ⟨fun none => reach _ _ (.taken handoff view room (.none rfl) (quiet none)),
    fun hne fields owe => reach _ _ (.taken handoff view room (.none rfl) (replied hne fields owe))⟩

/-- After the arrival tick, the take uses either the retained slot or the slot
found by redispatch, and the confirm hook leaves the host `s3` with a
SYN-RECEIVED row in it. The reset gate and the row writeback use that same
selected slot. -/
theorem take_general_confirmed_row_spec {mtu : U32} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (traffic : U8) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (initial at_ : Usize) (clocked s2 s3 : Tcp M Bf Rn Rw Ow)
    (closed : Bool) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, clocked))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some initial))
    (htick : Tcp.tick_row_for_take mem clocked initial now1 = ok (closed, s2))
    (hselect : if closed then Tcp.find_for mem s2 net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) else initial = at_)
    (confirm : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s2 at_ net decoded sg sy now1 mtu = ok s3)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s3.rows at_ = ok (some row2, back))
    (hstate : row2.incarnation.state = .SynReceived)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s3.owed_len = Slice.len ((owedLaw laws).view s3.owed) →
      Tcp.row_would_owe_reset mem s3 at_ sg = ok wr)
    :
    ((s3.owed_len = Slice.len ((owedLaw laws).view s3.owed) ∧ wr = true) →
      TcpEffect.takeGeneral mem s net bytes sy traffic now mtu = ok (.Untaken, s3)) ∧
    (¬ (s3.owed_len = Slice.len ((owedLaw laws).view s3.owed) ∧ wr = true) →
      ∀ (r1 : arrive.Reply) (row' : conn.Conn Bf Rn),
        arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s3.key s3.micros decoded sg bytes net
          decoded.fields.source_port decoded.fields.destination_port (TcpEffect.ceOf traffic)
              (TcpEffect.rowSynOffer row2 sg) now1 mtu = ok (r1, row') →
        (r1 = .None →
          TcpEffect.takeGeneral mem s net bytes sy traffic now mtu =
            ok (.Row at_, { s3 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s3.reports_owed })) ∧
        (∀ {tos hop tsVal s4}, r1 ≠ .None →
          TcpLayerTakeGeneral.ResetFields mem row2 row' traffic r1 tos hop tsVal →
          Tcp.owe_with_ts mem { s3 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s3.reports_owed }
            ends r1 tos hop present tsVal ecr = ok s4 →
          TcpEffect.takeGeneral mem s net bytes sy traffic now mtu = ok (.Row at_, s4))) := by
  have selected := TcpLayerCookieQuiet.row_of_row_mut laws.rows hmut
  have reach : ∀ r s', TcpLayerTakeGeneral.AtRow mem s3 at_ net bytes decoded sg traffic now1 mtu r s' →
      TcpEffect.takeGeneral mem s net bytes sy traffic now mtu = ok (r, s') := by
    intro r s' atRow
    refine TcpLayerTakeGeneral.of_run mem (.kept hclk hdec hseg hign ?_)
    cases closed
    · have same : initial = at_ := hselect
      subst same
      exact .row hfind htick confirm atRow
    · exact .moved hfind htick hselect confirm atRow
  exact take_of_reach mem laws reach hmarks hmut (by rw [hstate]; nofun) hends hrw
    (fun _ => TcpEffect.syn_would_owe_reset_quiet mem sg decoded.options.mss net mtu selected
      (by rw [hstate]; nofun) (by rw [hstate]; nofun))
    (fun _ _ _ => .inl (by rw [hstate]; nofun))

/-- `take_general_confirmed_row_spec` on a row already in SYN-RECEIVED, which
seats no cookie connection, whatever the key (RFC 4987 §3.6). -/
theorem take_general_after_tick_row_spec {mtu : U32} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (traffic : U8) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (initial at_ : Usize) (clocked s2 : Tcp M Bf Rn Rw Ow)
    (closed : Bool) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, clocked))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some initial))
    (htick : Tcp.tick_row_for_take mem clocked initial now1 = ok (closed, s2))
    (hselect : if closed then Tcp.find_for mem s2 net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) else initial = at_)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (hstate : row2.incarnation.state = .SynReceived)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    :
    ((s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
      TcpEffect.takeGeneral mem s net bytes sy traffic now mtu = ok (.Untaken, s2)) ∧
    (¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
      ∀ (r1 : arrive.Reply) (row' : conn.Conn Bf Rn),
        arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s2.key s2.micros decoded sg bytes net
          decoded.fields.source_port decoded.fields.destination_port (TcpEffect.ceOf traffic)
              (TcpEffect.rowSynOffer row2 sg) now1 mtu = ok (r1, row') →
        (r1 = .None →
          TcpEffect.takeGeneral mem s net bytes sy traffic now mtu =
            ok (.Row at_, { s2 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s2.reports_owed })) ∧
        (∀ {tos hop tsVal s4}, r1 ≠ .None →
          TcpLayerTakeGeneral.ResetFields mem row2 row' traffic r1 tos hop tsVal →
          Tcp.owe_with_ts mem { s2 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s2.reports_owed }
            ends r1 tos hop present tsVal ecr = ok s4 →
          TcpEffect.takeGeneral mem s net bytes sy traffic now mtu = ok (.Row at_, s4))) :=
  take_general_confirmed_row_spec mem laws s net bytes sy traffic now now1 decoded sg initial at_ clocked
    s2 s2 closed row2 back ends wr present ecr hclk hdec hseg hign hmarks hfind htick hselect
    (TcpLayerCookieQuiet.open_cookie_listener_quiet mem (TcpLayerCookieQuiet.row_of_row_mut laws.rows hmut)
      (TcpLayerCookieQuiet.quiet_of_state (by rw [hstate]; nofun)))
    hmut hstate hends hrw

/-- `TcpEffect.takeGeneral` on a segment `find_for` sends to slot `at_`, when
`tick_row_for_take` left the slot open (`false`) as `s2` holding `row2`:
`Untaken` when the reset ring is full and the row would owe a reset, else
the row takes the segment (`arrive_row_with_mtu`), the host writes it back and
notes the row's report, and a reply the row gives is owed with `owe_with_ts`. -/
theorem take_general_synReceived_spec {mtu : U32} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (traffic : U8) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (at_ : Usize) (s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (htick : Tcp.tick_row_for_take mem { s with clock := now1 } at_ now1 = ok (false, s2))
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : row2.incarnation.state = .SynReceived)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    :
    ((s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
      TcpEffect.takeGeneral mem s net bytes sy traffic now mtu = ok (.Untaken, s2)) ∧
    (¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
      ∀ (r1 : arrive.Reply) (row' : conn.Conn Bf Rn),
        arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s2.key s2.micros decoded sg bytes net
          decoded.fields.source_port decoded.fields.destination_port (TcpEffect.ceOf traffic)
              (TcpEffect.rowSynOffer row2 sg) now1 mtu = ok (r1, row') →
        (r1 = .None →
          TcpEffect.takeGeneral mem s net bytes sy traffic now mtu =
            ok (.Row at_, { s2 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s2.reports_owed })) ∧
        (∀ {tos hop tsVal s4}, r1 ≠ .None →
          TcpLayerTakeGeneral.ResetFields mem row2 row' traffic r1 tos hop tsVal →
          Tcp.owe_with_ts mem { s2 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s2.reports_owed }
            ends r1 tos hop present tsVal ecr = ok s4 →
          TcpEffect.takeGeneral mem s net bytes sy traffic now mtu = ok (.Row at_, s4))) :=
  take_general_after_tick_row_spec mem laws s net bytes sy traffic now now1 decoded sg
    at_ at_ { s with clock := now1 } s2 false row2 back ends wr present ecr hclk hdec hseg
    hign hmarks hfind htick rfl hmut hst2 hends hrw

#print axioms take_general_after_tick_row_spec

/-- The arrival continues at the same slot when its tick does not close it.
When the tick closes it, the subsequent native lookup either selects an
occupied slot in the updated host or finds no match. -/
theorem find_after_tick_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (ticked : Tcp M Bf Rn Rw Ow)
    (slot : Usize) (current : conn.Conn Bf Rn) (closed : Bool)
    (net : fictionet_proto_tcp.segment.Network) (sourcePort destinationPort : U16)
    (present : SlotSome mem ticked slot current) :
    (∃ selected row, SlotSome mem ticked selected row ∧
      (if closed then
        Tcp.find_for mem ticked net sourcePort destinationPort = ok (some selected)
       else slot = selected)) ∨
    (closed = true ∧ Tcp.find_for mem ticked net sourcePort destinationPort = ok none) := by
  cases closed
  · exact Or.inl ⟨slot, current, present, rfl⟩
  · obtain ⟨count, counted, _, _⟩ := present
    obtain ⟨result, lookup, found, _⟩ :=
      TcpLayerTopHandshakeSpecs.find_for_spec laws.rows ticked count counted
        net sourcePort destinationPort
    cases result with
    | none => exact Or.inr ⟨rfl, lookup⟩
    | some selected =>
      obtain ⟨row, selectedSlot, _⟩ := found selected rfl
      exact Or.inl ⟨selected, row, selectedSlot, lookup⟩


/-- After the selected row expires and the second lookup finds no match,
the rest of the native take is exactly a closed-port take on the ticked host
at the effective clock. This lets the closed-port proof consume the actual
timer writeback and event prefix. -/
theorem take_general_after_tick_no_match_eq
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s clocked ticked : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (traffic : U8) (now eff : U64) (mtu : U32)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (slot : Usize)
    (clock : Tcp.step_clock mem s now = ok (eff, clocked))
    (clockTicked : Tcp.step_clock mem ticked eff = ok (eff, ticked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags syns net = ok false)
    (selected : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot))
    (tick : Tcp.tick_row_for_take mem clocked slot eff = ok (true, ticked))
    (noMatch : Tcp.find_for mem ticked net decoded.fields.source_port
      decoded.fields.destination_port = ok none)
    (guard : ((seg.flags &&& arrive.RST) != 0#u8) = false ∨
      ticked.owed_len ≠ Slice.len ((owedLaw laws).view ticked.owed)) :
    TcpEffect.takeGeneral mem s net bytes syns traffic now mtu =
      TcpEffect.takeGeneral mem ticked net bytes syns traffic eff mtu := by
  refine TcpLayerTakeGeneral.take_general_after_tick_no_match_eq mem s clocked ticked net bytes syns traffic
    now eff mtu decoded seg slot _ _ clock clockTicked decode segment keep selected tick noMatch
    (fun _ h => TcpLayerCookie.cookie_overflow_none mem h)
    ((owedLaw laws).as_ref ticked.owed) (TcpLayerHas.has_eq seg.flags arrive.RST) ?_
  rcases guard with hRst | hSpace
  · exact Or.inl hRst
  · exact Or.inr hSpace

#print axioms take_general_after_tick_no_match_eq

/-- A reset after expiry takes the closed-port path regardless of ring
space, at any cookie key: `cookie_overflow` answers nothing to a reset
(`cookie_overflow_none_of_rst`). It queues nothing and preserves the
underlying queue view. -/
theorem take_general_after_tick_no_match_rst_spec
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s clocked ticked : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (traffic : U8) (now eff : U64) (mtu : U32)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (slot : Usize)
    (clock : Tcp.step_clock mem s now = ok (eff, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags syns net = ok false)
    (selected : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot))
    (tick : Tcp.tick_row_for_take mem clocked slot eff = ok (true, ticked))
    (noMatch : Tcp.find_for mem ticked net decoded.fields.source_port
      decoded.fields.destination_port = ok none)
    (rst : ((seg.flags &&& arrive.RST) != 0#u8) = true) :
    ∃ owed', (owedLaw laws).view owed' = (owedLaw laws).view ticked.owed ∧
      TcpEffect.takeGeneral mem s net bytes syns traffic now mtu = ok (.Closed, { ticked with owed := owed' }) := by
  obtain ⟨present, echo, stamp⟩ := stampMarks_exists seg
  obtain ⟨rfl, rfl⟩ := stampMarks_eq stamp
  obtain ⟨ends, endsRun⟩ : ∃ ends,
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends := by
    cases net <;> exact ⟨_, rfl⟩
  have resetRun : arrive.reset_for seg = ok .None :=
    TcpEffect.reset_for_rst (bne_iff_ne.mp rst)
  obtain ⟨_, counted, -⟩ := (TcpLayerFindFor.find_for_effect ticked net _ _ none).mp noMatch
  have quiet := TcpLayerCookieCongr.cookie_overflow_none_of_rst laws.rows counted net decoded seg eff
    mtu rst
  refine ⟨ticked.owed, rfl, ?_⟩
  refine TcpLayerTakeGeneral.of_run mem (.kept clock decode segment keep
    (.goneClosed selected tick noMatch quiet ((owedLaw laws).as_ref ticked.owed)
      (TcpLayerHas.has_eq seg.flags arrive.RST) ?_ endsRun resetRun
      ((TcpEffect.owe_with_ts_effect mem ticked ends _ _ _ _ _ _ ticked).mpr (.none rfl))))
  rintro ⟨-, clear⟩
  rw [rst] at clear
  cases clear

#print axioms take_general_after_tick_no_match_rst_spec
#print axioms find_after_tick_spec

end TcpLayerTopHandshakeSynRecvTake
