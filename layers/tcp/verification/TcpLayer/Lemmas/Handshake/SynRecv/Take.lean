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
import TcpLayer.Effect.Conn.TxTos
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.ConfirmQuiet

/-! # Phase 1 (`Handshake`) host-arrival `*_spec` lemmas for a row taking a segment

Per-function `*_spec` lemmas for the host side of a segment that `find_for`
sends to a row (`Tcp.take_general` past `find_for`), used by the
`SYN-RECEIVED` arrival (`TcpLayerTopHandshakeSynRecv*`):

* `StampMarks`, `stampMarks_exists`: what `take_general` reads off the TSopt for a reset.
* `tick_row_for_take_quiet_spec`: `Tcp.tick_row_for_take` on a live row with
  no timer reached: the row's clock steps to `now`, the report and advice flags take the row's.
* `arrive_row_with_synReceived_quiet_spec`: `arrive_row_with` on a
  `SYN-RECEIVED` row with no timer reached is `arrive_open_with` on it.
* `take_general_row_spec`: `Tcp.take_general` once `find_for` named slot
  `at_` and `tick_row_for_take` left it open: `Untaken` when the reset ring
  is full and the row would owe a reset, else the row's `arrive_row_with`,
  its report flag, and its reply owed with `owe_with_ts`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvArmRstItem

/-- `tx_tos` of a reset: the row's TOS with the ECN bits cleared. -/
theorem tx_tos_rst_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    conn.Conn.tx_tos iR iM eR eM c 0#u64 0#u64 arrive.RST = ok (c.tos &&& 252#u8) := by
  rewrite [conn.Conn.tx_tos_eq]
  cases c.agreed.ecn with
  | Off => simp [bind_ok]
  | On =>
    have hbit : (arrive.RST &&& (arrive.SYN ||| arrive.RST) != 0#u8) = true := by
      rewrite [arrive.SYN_eq, arrive.RST_eq]; decide
    simp [bind_ok, lift, hbit]

end TcpLayerTopHandshakeSynRecvArmRstItem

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

/-- `arrive_row_with` on a `SYN-RECEIVED` row whose timers are not reached at
`now`: the row's clock steps to `now`, then `arrive_open_with`. -/
theorem arrive_row_with_synReceived_quiet_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Std.Array U8 32#usize)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce twOffers : Bool) (now : U64)
    (hst : row.incarnation.state = .SynReceived)
    (hwake : ¬ (row.incarnation.timers.wake ≤ now ∧ row.incarnation.timers.wake < seq.FAR)) :
    arrive_row_with iR iM eR eM row key decoded sg bytes net sp dp ce twOffers now =
      arrive.Conn.arrive_open_with iR iM eR eM
        { row with now := if now > row.now then now else row.now } decoded sg bytes ce twOffers := by
  apply TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
  · unfold TcpLayerTopDataGeneralRowWith.rowTick
    have quiet : ((row.incarnation.timers.wake <= now) && (row.incarnation.timers.wake < seq.FAR)) = false := by
      apply Bool.eq_false_iff.mpr
      intro reached
      exact hwake (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using reached)
    rw [quiet]
    rfl
  · exact Or.inl hst

/-- A row whose clock already reached `now`: `arrive_row_with`'s clock step
leaves it. -/
theorem now_step_idem {B E : Type} (row : conn.Conn B E) (now : U64) (h : now.val ≤ row.now.val) :
    ({ row with now := if now > row.now then now else row.now } : conn.Conn B E) = row := by
  have hng : ¬ (now > row.now) := by
    intro hgt; have : row.now.val < now.val := hgt; omega
  simp only [hng, ↓reduceIte]

/-- The send-side `tos` and hop limit `take_general` owes a reset with, by the
row's state after the arrival. -/
def ResetMarks {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row' : conn.Conn B E) (tos : U8) (hop : Option U8) : Prop :=
  ((row'.incarnation.state = .Closed ∨ row'.incarnation.state = .Listen) → tos = 0#u8 ∧ hop = none) ∧
  ((row'.incarnation.state ≠ .Closed ∧ row'.incarnation.state ≠ .Listen) →
    conn.Conn.tx_tos iR iM eR eM row' 0#u64 0#u64 arrive.RST = ok tos ∧ hop = row'.hop_limit)

/-- What `take_general` reads off the segment's timestamps for a reset it
owes: whether a TSopt came, and its TSval (RFC 7323 §4.2: the reset echoes
it). -/
def StampMarks (sg : arrive.Seg) (present : Bool) (ecr : U32) : Prop :=
  (sg.stamps = none ∧ present = false ∧ ecr = 0#u32) ∨
  (∃ e, sg.stamps = some (ecr, e) ∧ present = true)

theorem stampMarks_exists (sg : arrive.Seg) : ∃ present ecr, StampMarks sg present ecr := by
  cases h : sg.stamps with
  | none => exact ⟨false, 0#u32, Or.inl ⟨h, rfl, rfl⟩⟩
  | some p => exact ⟨true, p.1, Or.inr ⟨p.2, by rw [h], rfl⟩⟩

/-- The marks `StampMarks` names are the ones `take_general` owes a reset
with: whether a TSopt came, and the TSval it echoes. -/
theorem stampMarks_eq {sg : arrive.Seg} {present : Bool} {ecr : U32}
    (marks : StampMarks sg present ecr) :
    present = sg.stamps.isSome ∧ ecr = TcpLayerTakeGeneral.stampEcr sg := by
  rcases marks with ⟨stamps, rfl, rfl⟩ | ⟨e, stamps, rfl⟩ <;>
    simp [TcpLayerTakeGeneral.stampEcr, stamps]

/-- The row's reset marks `ResetMarks` names, with the TSval
`resetTimestampValue`, are the ones `take_general` reads off the row. -/
theorem resetFields_of_marks (mem : memory.Memory M Bf Rn Rw Ow) {row' : conn.Conn Bf Rn}
    {reply : arrive.Reply} {tos : U8} {hop : Option U8} (replied : reply ≠ .None)
    (marks : ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row' tos hop) :
    TcpLayerTakeGeneral.ResetFields mem row' reply tos hop
      (TcpLayerTopCloseSpec.resetTimestampValue row') := by
  by_cases quiet : row'.incarnation.state = .Closed ∨ row'.incarnation.state = .Listen
  · obtain ⟨rfl, rfl⟩ := marks.1 quiet
    have zero : TcpLayerTopCloseSpec.resetTimestampValue row' = 0#u32 := by
      unfold TcpLayerTopCloseSpec.resetTimestampValue
      rcases quiet with state | state <;> rw [state]
    rw [zero]
    exact .quiet (Or.inr quiet)
  · have closed : row'.incarnation.state ≠ .Closed := fun e => quiet (.inl e)
    have listen : row'.incarnation.state ≠ .Listen := fun e => quiet (.inr e)
    obtain ⟨readTos, rfl⟩ := marks.2 ⟨closed, listen⟩
    refine .live replied closed listen readTos ?_
    rw [TcpLayerTopCloseSpec.reset_tsval_spec]
    unfold TcpLayerTopCloseSpec.resetTimestampValue
    cases state : row'.incarnation.state <;>
      first
      | exact absurd state closed
      | exact absurd state listen
      | rfl

/-- The row's arrival in `take_general` (`Arrive`), from what the row's
`arrive_row_with` answered, its reset marks and, for a reply, the reset owed. -/
theorem arrive_of_marks (mem : memory.Memory M Bf Rn Rw Ow) {h : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce twOffers : Bool} {eff : U64}
    {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} {r1 : arrive.Reply}
    {tos : U8} {hop : Option U8} {ends : conn.Ends}
    {present : Bool} {ecr : U32}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut h.rows at_ = ok (some row, back))
    (harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row h.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce twOffers eff = ok (r1, row'))
    (hm : ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row' tos hop)
    (hmarks : StampMarks sg present ecr)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends) :
    (r1 = .None → TcpLayerTakeGeneral.Arrive mem h at_ net bytes decoded sg ce eff twOffers none
      { h with rows := back (some row'), reports_owed := row'.reports.pending || h.reports_owed }) ∧
    (∀ s4, r1 ≠ .None →
      Tcp.owe_with_ts mem
          { h with rows := back (some row'), reports_owed := row'.reports.pending || h.reports_owed }
        ends r1 tos hop present (TcpLayerTopCloseSpec.resetTimestampValue row') ecr = ok s4 →
      TcpLayerTakeGeneral.Arrive mem h at_ net bytes decoded sg ce eff twOffers none s4) := by
  obtain ⟨rfl, rfl⟩ := stampMarks_eq hmarks
  have reported : ((if row'.reports.pending
        then { h with rows := back (some row'), reports_owed := true }
        else { h with rows := back (some row') }) : Tcp M Bf Rn Rw Ow) =
      { h with rows := back (some row'), reports_owed := row'.reports.pending || h.reports_owed } := by
    cases row'.reports.pending <;> rfl
  refine ⟨fun none => ?_, fun s4 replied owe => ?_⟩
  · subst none
    have arrive : TcpLayerTakeGeneral.Arrive mem h at_ net bytes decoded sg ce eff twOffers none
        (if row'.reports.pending
          then { h with rows := back (some row'), reports_owed := true }
          else { h with rows := back (some row') }) :=
      .live hmut harr (.none rfl) (.quiet (Or.inl rfl)) (.none rfl)
    rwa [reported] at arrive
  · refine .live hmut harr (.none rfl) (resetFields_of_marks mem replied hm) ?_
    rw [reported]
    exact .reset replied hends owe

/-- `take_general` past the row `at_` the segment reaches as `s2` (holding
`row2`), from `reach`, which builds the run from that row on: `Untaken`
when the reset ring is full and the row would owe a reset, else the row's
`arrive_row_with`, its report flag and its reply owed. -/
theorem take_of_reach (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {sy : Syns} {ce : Bool} {now eff : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {s2 : Tcp M Bf Rn Rw Ow} {row2 : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {ends : conn.Ends} {wr : Bool}
    {present : Bool} {ecr : U32}
    (reach : ∀ r s', TcpLayerTakeGeneral.AtRow mem s2 at_ net bytes decoded sg ce eff r s' →
      Tcp.take_general mem s net bytes sy ce now = ok (r, s'))
    (hmarks : StampMarks sg present ecr)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (notTimeWait : row2.incarnation.state ≠ .TimeWait)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (opening : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.listen_syn_would_owe_reset mem s2 at_ sg decoded.options.mss = ok false) :
    ((s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
      Tcp.take_general mem s net bytes sy ce now = ok (.Untaken, s2)) ∧
    (¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
      ∀ (r1 : arrive.Reply) (row' : conn.Conn Bf Rn) (tos : U8) (hop : Option U8),
        arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s2.key decoded sg bytes net
          decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row2 sg) eff = ok (r1, row') →
        ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row' tos hop →
        (r1 = .None →
          Tcp.take_general mem s net bytes sy ce now =
            ok (.Row at_, { s2 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s2.reports_owed })) ∧
        (∀ s4, r1 ≠ .None →
          Tcp.owe_with_ts mem { s2 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s2.reports_owed }
            ends r1 tos hop present (TcpLayerTopCloseSpec.resetTimestampValue row') ecr = ok s4 →
          Tcp.take_general mem s net bytes sy ce now = ok (.Row at_, s4))) := by
  have selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row2) := by
    obtain ⟨option, back', read, write⟩ := laws.rows.1 s2.rows at_
    rw [hmut] at write
    simpa only [← (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1] using read
  have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem s2 at_ net decoded.fields.source_port
    decoded.fields.destination_port sg decoded.options.mss 0#u32 row2 selected notTimeWait
  have view := (owedLaw laws).as_ref s2.owed
  refine ⟨fun ⟨full, owes⟩ => reach _ _ (.refused handoff view full (owes ▸ hrw full)),
    fun canTake r1 row' tos hop harr hm => ?_⟩
  have room (full : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed)) :
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false ∧
        Tcp.listen_syn_would_owe_reset mem s2 at_ sg decoded.options.mss = ok false := by
    cases wr with
    | false => exact ⟨hrw full, opening full⟩
    | true => exact absurd ⟨full, rfl⟩ canTake
  obtain ⟨quiet, replied⟩ := arrive_of_marks mem hmut harr hm hmarks hends
  exact ⟨fun none => reach _ _ (.taken handoff view room (.none rfl) (quiet none)),
    fun s4 hne owe => reach _ _ (.taken handoff view room (.none rfl) (replied s4 hne owe))⟩

/-- After the arrival tick, the real take uses either the retained slot or
the slot found by redispatch. The reset gate and the row writeback use that
same selected slot. -/
theorem take_general_after_tick_row_spec (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64)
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
      Tcp.take_general mem s net bytes sy ce now = ok (.Untaken, s2)) ∧
    (¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
      ∀ (r1 : arrive.Reply) (row' : conn.Conn Bf Rn) (tos : U8) (hop : Option U8),
        arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s2.key decoded sg bytes net
          decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row2 sg) now1 = ok (r1, row') →
        ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row' tos hop →
        (r1 = .None →
          Tcp.take_general mem s net bytes sy ce now =
            ok (.Row at_, { s2 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s2.reports_owed })) ∧
        (∀ s4, r1 ≠ .None →
          Tcp.owe_with_ts mem { s2 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s2.reports_owed }
            ends r1 tos hop present (TcpLayerTopCloseSpec.resetTimestampValue row') ecr = ok s4 →
          Tcp.take_general mem s net bytes sy ce now = ok (.Row at_, s4))) := by
  have selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row2) := by
    obtain ⟨option, back', read, write⟩ := laws.rows.1 s2.rows at_
    rw [hmut] at write
    simpa only [← (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1] using read
  have notSynSent : row2.incarnation.state ≠ .SynSent := by
    rw [hstate]
    intro h
    cases h
  have noOpeningReset : Tcp.listen_syn_would_owe_reset mem s2 at_ sg decoded.options.mss = ok false := by
    rw [TcpLayerTier1.opening_syn_would_owe_reset_spec mem s2 at_ row2 sg
      decoded.options.mss selected notSynSent]
    simp only [hstate, Bool.and_false]
  -- A SYN-RECEIVED row seats no cookie connection, whatever the key (RFC 4987 §3.6).
  have quiet : cookie.Tcp.open_cookie_listener mem s2 at_ net decoded sg sy now1 0#u32 = ok s2 :=
    TcpLayerCookieQuiet.open_cookie_listener_quiet mem selected
      (TcpLayerCookieQuiet.quiet_of_state (by rw [hstate]; nofun))
  have reach : ∀ r s', TcpLayerTakeGeneral.AtRow mem s2 at_ net bytes decoded sg ce now1 r s' →
      Tcp.take_general mem s net bytes sy ce now = ok (r, s') := by
    intro r s' atRow
    refine TcpLayerTakeGeneral.of_run mem (.kept hclk hdec hseg hign ?_)
    cases closed
    · have same : initial = at_ := hselect
      subst same
      exact .row hfind htick quiet atRow
    · exact .moved hfind htick hselect quiet atRow
  exact take_of_reach mem laws reach hmarks hmut (by rw [hstate]; nofun) hends hrw
    (fun _ => noOpeningReset)

/-- `Tcp.take_general` on a segment `find_for` sends to slot `at_`, when
`tick_row_for_take` left the slot open (`false`) as `s2` holding `row2`:
`Untaken` when the reset ring is full and the row would owe a reset, else
the row takes the segment (`arrive_row_with`), the host writes it back and
notes the row's report, and a reply the row gives is owed with `owe_with_ts`. -/
theorem take_general_synReceived_spec (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64)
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
      Tcp.take_general mem s net bytes sy ce now = ok (.Untaken, s2)) ∧
    (¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
      ∀ (r1 : arrive.Reply) (row' : conn.Conn Bf Rn) (tos : U8) (hop : Option U8),
        arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s2.key decoded sg bytes net
          decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row2 sg) now1 = ok (r1, row') →
        ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row' tos hop →
        (r1 = .None →
          Tcp.take_general mem s net bytes sy ce now =
            ok (.Row at_, { s2 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s2.reports_owed })) ∧
        (∀ s4, r1 ≠ .None →
          Tcp.owe_with_ts mem { s2 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s2.reports_owed }
            ends r1 tos hop present (TcpLayerTopCloseSpec.resetTimestampValue row') ecr = ok s4 →
          Tcp.take_general mem s net bytes sy ce now = ok (.Row at_, s4))) :=
  take_general_after_tick_row_spec mem laws s net bytes sy ce now now1 decoded sg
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
    (syns : Syns) (ce : Bool) (now eff : U64)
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
    Tcp.take_general mem s net bytes syns ce now =
      Tcp.take_general mem ticked net bytes syns ce eff := by
  refine TcpLayerTakeGeneral.take_general_after_tick_no_match_eq mem s clocked ticked net bytes syns ce
    now eff decoded seg slot _ _ clock clockTicked decode segment keep selected tick noMatch
    (fun _ h => TcpLayerCookie.cookie_overflow_none mem h)
    ((owedLaw laws).as_ref ticked.owed) (TcpLayerHas.has_eq seg.flags arrive.RST) ?_
  rcases guard with hRst | hSpace
  · exact Or.inl hRst
  · exact Or.inr hSpace

#print axioms take_general_after_tick_no_match_eq

/-- When the tick closes the selected row, a second lookup with no match takes
the closed-port path in the actual arrival. Both outcomes retain the tick's
writeback. The closed outcome also applies the exact reset queue operation. -/
theorem take_general_after_tick_no_match_spec
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s clocked ticked : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool) (now eff : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (slot : Usize) (present : Bool) (echo : U32)
    (clock : Tcp.step_clock mem s now = ok (eff, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags syns net = ok false)
    (stamps : StampMarks seg present echo)
    (selected : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot))
    (tick : Tcp.tick_row_for_take mem clocked slot eff = ok (true, ticked))
    (noMatch : Tcp.find_for mem ticked net decoded.fields.source_port
      decoded.fields.destination_port = ok none)
    (noKey : s.cookies = none := by cookie_none) :
    (ticked.owed_len = Slice.len ((owedLaw laws).view ticked.owed) →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      Tcp.take_general mem s net bytes syns ce now = ok (.Untaken, ticked)) ∧
    (ticked.owed_len ≠ Slice.len ((owedLaw laws).view ticked.owed) ∨
      ((seg.flags &&& arrive.RST) != 0#u8) = true →
      ∀ (ends : conn.Ends) (reply : arrive.Reply) (after : Tcp M Bf Rn Rw Ow),
        ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends →
        arrive.reset_for seg = ok reply →
        Tcp.owe_with_ts mem ticked ends reply 0#u8 none present 0#u32 echo = ok after →
        Tcp.take_general mem s net bytes syns ce now = ok (.Closed, after)) := by
  obtain ⟨rfl, rfl⟩ := stampMarks_eq stamps
  have view := (owedLaw laws).as_ref ticked.owed
  refine ⟨fun full rst => TcpLayerTakeGeneral.of_run mem (.kept clock decode segment keep
    (.gone selected tick noMatch (TcpLayerCookie.cookie_overflow_no_key mem _ _ _ _ _ (TcpLayerCookie.key_after_tick mem (TcpLayerCookie.key_after_clock mem noKey clock) tick)) view (TcpLayerHas.has_eq seg.flags arrive.RST) full rst)), ?_⟩
  intro refuse ends reply after endsEq replyEq owe
  refine TcpLayerTakeGeneral.of_run mem (.kept clock decode segment keep
    (.goneClosed selected tick noMatch (TcpLayerCookie.cookie_overflow_no_key mem _ _ _ _ _ (TcpLayerCookie.key_after_tick mem (TcpLayerCookie.key_after_clock mem noKey clock) tick)) view (TcpLayerHas.has_eq seg.flags arrive.RST) ?_ endsEq replyEq owe))
  rintro ⟨full, rst⟩
  rcases refuse with space | set
  · exact space full
  · rw [rst] at set
    cases set

/-- A reset after expiry takes the closed-port path regardless of ring
space, at any cookie key: `cookie_overflow` answers nothing to a reset
(`cookie_overflow_none_of_rst`). It queues nothing and preserves the
underlying queue view. -/
theorem take_general_after_tick_no_match_rst_spec
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s clocked ticked : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool) (now eff : U64)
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
      Tcp.take_general mem s net bytes syns ce now = ok (.Closed, { ticked with owed := owed' }) := by
  obtain ⟨present, echo, stamp⟩ := stampMarks_exists seg
  obtain ⟨rfl, rfl⟩ := stampMarks_eq stamp
  obtain ⟨ends, endsRun⟩ : ∃ ends,
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends := by
    cases net <;> exact ⟨_, rfl⟩
  have resetRun : arrive.reset_for seg = ok .None :=
    TcpEffect.reset_for_rst (bne_iff_ne.mp rst)
  obtain ⟨_, counted, -⟩ := (TcpLayerFindFor.find_for_effect ticked net _ _ none).mp noMatch
  have quiet := TcpLayerCookieCongr.cookie_overflow_none_of_rst laws.rows counted net decoded seg eff
    0#u32 rst
  refine ⟨ticked.owed, rfl, ?_⟩
  refine TcpLayerTakeGeneral.of_run mem (.kept clock decode segment keep
    (.goneClosed selected tick noMatch quiet ((owedLaw laws).as_ref ticked.owed)
      (TcpLayerHas.has_eq seg.flags arrive.RST) ?_ endsRun resetRun
      ((TcpEffect.owe_with_ts_effect mem ticked ends _ _ _ _ _ _ ticked).mpr (.none rfl))))
  rintro ⟨-, clear⟩
  rw [rst] at clear
  cases clear

#print axioms take_general_after_tick_no_match_rst_spec
#print axioms take_general_after_tick_no_match_spec
#print axioms find_after_tick_spec

end TcpLayerTopHandshakeSynRecvTake
