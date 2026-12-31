import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.Take.Predicted.Decode
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Arrive.PawsRejectsFieldsTotal
import TcpLayer.Effect.Tcp.SynIgnored
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.ConfirmQuietOf

/-! # `Tcp::take`'s folded-checksum branch from the host (`TcpLayerTopDataTakePredictedHost`)

`Tcp::take` (crates/layers/tcp/src/lib.rs) takes a header-predicted branch for an
ESTABLISHED row: it reads the header words itself, copies the payload into
the ring's free room while it folds the octets into the checksum, and writes
the row only when the checksum checks. Every other segment goes to
`takeGeneral`, which decodes the octets, ticks the row and hands the
segment to `Conn::arrive_open`.

* `tick_row_for_take_lag`: `tick_row_for_take` on an ESTABLISHED row with
  no timer due at the call's clock and no TIME-WAIT expiry pending moves the
  row's clock to the call's and writes it back.
* `take_general_open_run`: what `takeGeneral` answers for a decoded
  segment that selects such a row and that `arrive_open_with` hands to
  `arrive_open` comes from `arrive_open`'s run on the row at the call's
  clock: with no reply, the row it answers is written back and the host owes
  reports when the row does.
* `predicted_options_true`: when the predicted path's option step keeps a segment, the
  decoder's Timestamps are the predicted path's, there are no SACK blocks, PAWS
  keeps it and Timestamps are present when agreed.
* `PredictedRow`, `predictedRow_of_slot`: what both paths read of an ESTABLISHED row,
  from `RowsInv` and `NotBeforeInv.time_wait_only`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataTakePredictedHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec)

variable {M Bf Rn Rw Ow : Type}

/-- `tick_row_for_take` on an ESTABLISHED row with no timer due at `now1`
and no TIME-WAIT expiry pending: the row, its clock moved to `now1` when it
was behind, is written back, and the host owes reports and negative advice
when the row does. -/
theorem tick_row_for_take_lag
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row : conn.Conn Bf Rn) (now1 : U64)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (hest : row.state = .Established)
    (hquiet : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = false)
    (hfar : row.tw_at_far = false) :
    ∃ rows2, Tcp.tick_row_for_take mem s at_ now1 =
        ok (false, { s with
          rows := rows2
          reports_owed := s.reports_owed || row.reports.pending
          advice_owed := s.advice_owed || row.retrans.negative_advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows2 =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows2 at_ =
        ok (some { row with now := if now1 > row.now then now1 else row.now }) ∧
      ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows2 j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  obtain ⟨o, back, hrow_r, hmut_r⟩ := laws.rows.1 s.rows at_
  rw [hrow] at hrow_r; obtain rfl := ok_inj hrow_r
  set c1 : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now }
  obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows at_ row back hmut_r c1
  refine ⟨back (some c1), ?_, hcnt, by rw [hread]; simp, fun j hj => by
    rw [hread j]; simp [hj]⟩
  have quiet : ¬ (row.incarnation.timers.wake ≤ now1 ∧ row.incarnation.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    change row.timers.wake ≤ now1 at due
    change row.timers.wake < seq.FAR at finite
    simp [due, finite] at hquiet
  have unsaturated : ¬ (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    intro reached
    have far : row.incarnation.tw_at_far = false := hfar
    rw [far] at reached
    cases reached.2
  have live : row.incarnation.state ≠ .Closed := by
    rw [show row.incarnation.state = .Established from hest]
    exact conn.State.noConfusion
  simpa only [Bool.or_comm] using
    TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem s at_ now1 row back hmut_r quiet unsaturated live

/-- `takeGeneral` on a decoded segment without SYN or SACK blocks that
selects an ESTABLISHED row with no timer due and no TIME-WAIT expiry pending,
at the host's clock, without a CE mark: its answer comes from `arrive_open`
on the row at the call's clock. With no reply, that row,
with `start_wait` run on it, is written back, the arrival is the row's, and the host owes reports when the row did or does,
and negative advice when the row did. -/
theorem take_general_open_run {mtu : U32}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s1 : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (traffic : U8)
    (unmarked : TcpEffect.ceOf traffic = false) (now1 : U64) (d : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (at_ : Usize) (row : conn.Conn Bf Rn) (arr : Arrived) (sg : Tcp M Bf Rn Rw Ow)
    (hclk : s1.clock = now1)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (hsg : arrive.seg_of d (Slice.len bytes) = ok seg)
    (hsyn : arrive.has seg.flags arrive.SYN = ok false)
    (hfind : Tcp.find_for mem s1 net d.fields.source_port d.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s1 at_ row) (hest : row.state = .Established)
    (hquiet : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = false)
    (hfar : row.tw_at_far = false)
    (hsack : d.options.sack_len = 0#u8)
    (htg : TcpEffect.takeGeneral mem s1 net bytes sy traffic now1 mtu = ok (arr, sg)) :
    ∃ rep X, arrive.Conn.arrive_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := if now1 > row.now then now1 else row.now } seg bytes = ok (rep, X) ∧
      (rep = .None → arr = .Row at_ ∧ ∃ rows2,
        sg = { s1 with
          rows := rows2
          reports_owed := s1.reports_owed || row.reports.pending || X.reports.pending
          advice_owed := s1.advice_owed || row.retrans.negative_advice_owed } ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows2 =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows2 at_ = ok (some (TcpEffect.waitedRow X)) ∧
        ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows2 j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j) := by
  have hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row) := by
    obtain ⟨-, -, -, h⟩ := hslot; exact h
  set c1 : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now } with hc1
  have hc1st : c1.state = .Established := hest
  obtain ⟨rows2, htick, hcnt2, hread2at, hread2⟩ :=
    tick_row_for_take_lag mem laws s1 at_ row now1 hrow hest hquiet hfar
  set s2 : Tcp M Bf Rn Rw Ow := { s1 with
    rows := rows2
    reports_owed := s1.reports_owed || row.reports.pending
    advice_owed := s1.advice_owed || row.retrans.negative_advice_owed } with hs2
  have hslot2 : SlotSome mem s2 at_ c1 := by
    obtain ⟨n, hn, hlt, -⟩ := hslot
    exact ⟨n, by show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows2 = ok n; rw [hcnt2]; exact hn,
      hlt, hread2at⟩
  have hwo := TcpLayerTopDataTick.row_would_owe_reset_open_data_spec mem s2 at_ c1 seg hslot2
    (by rw [hc1st]; trivial)
  obtain ⟨o3, back2, hrow_r, hmut_r⟩ := laws.rows.1 rows2 at_
  rw [hread2at] at hrow_r; obtain rfl := ok_inj hrow_r
  have hopening := TcpEffect.syn_would_owe_reset_quiet mem seg d.options.mss net mtu (host := s2) hread2at
      (by rw [show c1.incarnation.state = _ from hc1st]; exact conn.State.noConfusion)
    (by rw [show c1.incarnation.state = _ from hc1st]; exact conn.State.noConfusion)
  have hsc : Tcp.step_clock mem s1 now1 = ok (now1, s1) :=
    TcpLayerStepClock.step_clock_at_clock mem hclk
  have hign : syn_ignored seg.flags sy net = ok false := by
    simp only [TcpEffect.syn_ignored_eq]
    rw [hsyn, bind_ok]; rfl
  -- `arrive_row_with_mtu` hands the segment to `arrive_open`
  obtain ⟨ends, hends, -, -⟩ := TcpLayerTopDataTake.ends_of_spec net d.fields.source_port
    d.fields.destination_port
  have hrt : TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 now1 = ok c1 := by
    unfold TcpLayerTopDataGeneralRowWith.rowTick
    have hq1 : ((c1.timers.wake <= now1) && (c1.timers.wake < seq.FAR)) = false := hquiet
    have hng : ¬ (now1 > c1.now) := by
      show ¬ (now1 > (if now1 > row.now then now1 else row.now))
      by_cases h : now1 > row.now
      · simp only [h, ↓reduceIte]; exact Nat.lt_irrefl _
      · simp only [h, ↓reduceIte, not_false_eq_true]
    simp only [hq1, Bool.false_eq_true, ↓reduceIte, hng]
  have hrw : ∀ key micros, arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 key micros d seg bytes net
      d.fields.source_port d.fields.destination_port false (TcpEffect.rowSynOffer c1 seg) now1 mtu =
        TcpEffect.thenWaits (arrive.Conn.arrive_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c1 seg bytes) := by
    intro key micros
    rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec _ _ _ _ c1 c1 key d seg bytes
      net _ _ false (TcpEffect.rowSynOffer c1 seg) now1 hrt (Or.inr (Or.inl hc1st)),
      TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec _ _ _ _ c1 d seg bytes false (TcpEffect.rowSynOffer c1 seg)
        (by rw [show c1.incarnation.state = .Established from hc1st]; exact conn.State.noConfusion)
        (Or.inl (by
          rw [show c1.incarnation.state = .Established from hc1st]
          exact conn.State.noConfusion))]
    simp [hsack]
  -- read the run of `takeGeneral`
  have hmut2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ =
      ok (some c1, back2) := hmut_r
  have selectedHandoff := TcpEffect.time_wait_handoff_non_tw_eq mem s2 at_ net
    d.fields.source_port d.fields.destination_port seg d.options.mss mtu c1 hread2at
    (by rw [show c1.incarnation.state = .Established from hc1st]; exact conn.State.noConfusion)
  clear_value s2
  cases TcpLayerTakeGeneral.to_run mem htg with
  | dropped clock decode => cases ok_inj (hdec.symm.trans decode)
  | ignored clock decode segOf ignore =>
    cases ok_inj (hdec.symm.trans decode)
    cases ok_inj (hsg.symm.trans segOf)
    cases ok_inj (hign.symm.trans ignore)
  | kept clock decode segOf keep found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hsc.symm.trans clock))
    cases ok_inj (hdec.symm.trans decode)
    cases ok_inj (hsg.symm.trans segOf)
    cases found with
    | untaken find => cases ok_inj (hfind.symm.trans find)
    | closed find => cases ok_inj (hfind.symm.trans find)
    | cookie find => cases ok_inj (hfind.symm.trans find)
    | goneCookie find tick =>
      cases ok_inj (hfind.symm.trans find)
      cases (Prod.mk.inj (ok_inj (htick.symm.trans tick))).1
    | gone find tick =>
      cases ok_inj (hfind.symm.trans find)
      cases (Prod.mk.inj (ok_inj (htick.symm.trans tick))).1
    | goneClosed find tick =>
      cases ok_inj (hfind.symm.trans find)
      cases (Prod.mk.inj (ok_inj (htick.symm.trans tick))).1
    | moved find tick =>
      cases ok_inj (hfind.symm.trans find)
      cases (Prod.mk.inj (ok_inj (htick.symm.trans tick))).1
    | row find tick confirm atRow =>
      cases ok_inj (hfind.symm.trans find)
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj (htick.symm.trans tick))
      obtain rfl := ok_inj ((TcpLayerCookieQuiet.open_cookie_listener_quiet mem (by obtain ⟨_, _, _, r⟩ := hslot2; exact r)
        (TcpLayerCookieQuiet.quiet_of_state (by
          rw [show c1.incarnation.state = .Established from hc1st]; exact conn.State.noConfusion))).symm.trans confirm)
      cases atRow with
      | refused handoff _ _ wouldReset =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj (selectedHandoff.symm.trans handoff))
        cases ok_inj (hwo.symm.trans wouldReset)
      | refusedSyn handoff _ _ _ wouldReset =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj (selectedHandoff.symm.trans handoff))
        cases ok_inj (hopening.symm.trans wouldReset)
      | taken handoff _ _ hand arrive =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (selectedHandoff.symm.trans handoff))
        cases hand <;> try contradiction
        cases arrive with
        | vacant slot => cases (Prod.mk.inj (ok_inj (hmut2.symm.trans slot))).1
        | @live r0 row1 row2 back reply tos hop tsVal owed slot arrived settle fields owe =>
          obtain ⟨h1, rfl⟩ := Prod.mk.inj (ok_inj (hmut2.symm.trans slot))
          cases h1
          have notListening : c1.incarnation.state ≠ .Listen := fun listens => nomatch hc1st.symm.trans listens
          obtain rfl := ok_inj ((TcpEffect.settle_taken_syn_same (.inl notListening)).symm.trans settle)
          rw [unmarked, hrw] at arrived
          obtain ⟨X, opened, rfl⟩ := TcpEffect.thenWaits_inv arrived
          refine ⟨reply, X, opened, fun hnone => ?_⟩
          subst hnone
          cases owe with
          | reset replied _ _ => exact absurd rfl replied
          | none _ =>
            obtain ⟨hc3, hrd3⟩ := laws.rows.2.1 rows2 at_ c1 back2 hmut_r (TcpEffect.waitedRow X)
            refine ⟨rfl, back2 (some (TcpEffect.waitedRow X)), ?_, hc3.trans hcnt2, by rw [hrd3]; simp,
              fun j hj => by rw [hrd3 j]; simp only [hj, ↓reduceIte]; exact hread2 j hj⟩
            cases hp : X.reports.pending <;>
              simp only [hp, Bool.false_eq_true, ↓reduceIte, hs2, Bool.or_false, Bool.or_true]

/-- The predicted path's option step, when it keeps the segment: the decoder's
Timestamps are the predicted path's, there are no SACK blocks, PAWS keeps the
segment, and Timestamps are present when agreed. -/
theorem predicted_options_true (mem : memory.Memory M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (row : conn.Conn Bf Rn) (i3 : U32) (flags : U8) (a : conn.Agreed) (opt_sum : U64)
    (stamps : Option (U32 × U32))
    (hdo_cases : UScalar.cast .Usize i3 = 5#usize ∨ UScalar.cast .Usize i3 = 8#usize)
    (hdo : (UScalar.cast .Usize i3).val = bytes.val[12]!.val / 16)
    (hblock : (if UScalar.cast .Usize i3 = 8#usize then do
        let o0 ← be32 bytes 20#usize
        let o11 ← be32 bytes 24#usize
        let o2 ← be32 bytes 28#usize
        let i18 ← lift (core.convert.num.FromU64U32.from o0)
        let i19 ← lift (core.convert.num.FromU64U32.from o11)
        let i20 ← i18 + i19
        let i21 ← lift (core.convert.num.FromU64U32.from o2)
        let sum ← i20 + i21
        let (ok_ts, ts) ←
          if o0 = 16844810#u32 then ok (true, some (o11, o2))
          else do
            let i22 ← o0 >>> 16#i32
            let i23 ← lift (UScalar.cast .U16 o2)
            if (i22 = 2058#u32) && (i23 = 0#u16) then do
              let i24 ← o0 <<< 16#i32
              let i25 ← o11 >>> 16#i32
              let i26 ← lift (i24 ||| i25)
              let i27 ← o11 <<< 16#i32
              let i28 ← o2 >>> 16#i32
              let i29 ← lift (i27 ||| i28)
              ok (true, some (i26, i29))
            else ok (false, none)
        let b4 ← arrive.Conn.paws_rejects_fields
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row flags ts
        let (b5, i22, o3) ←
          if ok_ts
          then do
            let b6 ← if b4 then ok false else ok true
            ok (b6, sum, ts)
          else ok (false, sum, ts)
        ok (row.agreed, b5, i22, o3)
      else do
        let (s1, b4) ←
          match row.agreed.stamps with
          | conn.Stamps.Off => ok (conn.Stamps.Off, true)
          | conn.Stamps.On => ok (conn.Stamps.On, false)
        ok ({ row.agreed with stamps := s1 }, b4, 0#u64, none)) = ok (a, true, opt_sum, stamps)) :
    (match d.options.timestamps with
      | none => none
      | some t => some (t.value, t.echo)) = stamps ∧
    d.options.sack_len = 0#u8 ∧
    arrive.Conn.paws_rejects_fields mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row flags stamps = ok false ∧
    (stamps.isSome = true ∨ row.agreed.stamps = .Off) := by
  have hlift : ∀ {α : Type} (x : α), lift x = ok x := fun _ => rfl
  by_cases h8 : UScalar.cast .Usize i3 = 8#usize
  · have hdo8 : bytes.val[12]!.val / 16 = 8 := by rw [← hdo, h8]; rfl
    simp only [h8, ↓reduceIte] at hblock
    obtain ⟨o0, ho0, hblock⟩ := bind_ok_inv hblock
    obtain ⟨o11, ho11, hblock⟩ := bind_ok_inv hblock
    obtain ⟨o2, ho2, hblock⟩ := bind_ok_inv hblock
    simp only [hlift, bind_ok] at hblock
    obtain ⟨i20, -, hblock⟩ := bind_ok_inv hblock
    obtain ⟨sum, -, hblock⟩ := bind_ok_inv hblock
    obtain ⟨⟨ok_ts, ts⟩, hots, hblock⟩ := bind_ok_inv hblock
    simp only [uncurry_apply_pair] at hblock
    obtain ⟨b4, hb4, hblock⟩ := bind_ok_inv hblock
    obtain ⟨⟨b5, i22, o3⟩, hb5, hblock⟩ := bind_ok_inv hblock
    simp only [uncurry_apply_pair] at hblock
    obtain ⟨-, hb5t, -, rfl⟩ : a = row.agreed ∧ b5 = true ∧ i22 = opt_sum ∧ o3 = stamps := by
      have := ok_inj hblock; simp only [Prod.mk.injEq] at this
      exact ⟨this.1.symm, this.2.1, this.2.2.1, this.2.2.2⟩
    subst hb5t
    have hts_ok : ok_ts = true ∧ b4 = false ∧ o3 = ts := by
      cases ok_ts <;> cases b4 <;> simp at hb5
      exact ⟨rfl, rfl, hb5.2.symm⟩
    obtain ⟨rfl, rfl, rfl⟩ := hts_ok
    by_cases hc0 : o0 = 16844810#u32
    · simp only [hc0, ↓reduceIte] at hots
      obtain ⟨-, hts⟩ := Prod.mk.inj (ok_inj hots)
      subst hts
      obtain ⟨hm, hsl⟩ := TcpLayerTopDataTakePredictedDecode.predicted_options_nop_nop_ts net bytes d hdec hdo8
        o0 o11 o2 ho0 ho11 ho2 hc0
      exact ⟨hm, hsl, hb4, Or.inl rfl⟩
    · simp only [hc0, ↓reduceIte] at hots
      obtain ⟨i22', hi22, hots⟩ := bind_ok_inv hots
      split at hots
      · rename_i hc
        obtain ⟨i24, hi24, hots⟩ := bind_ok_inv hots
        obtain ⟨i25, hi25, hots⟩ := bind_ok_inv hots
        obtain ⟨i27, hi27, hots⟩ := bind_ok_inv hots
        obtain ⟨i28, hi28, hots⟩ := bind_ok_inv hots
        obtain ⟨-, hts⟩ := Prod.mk.inj (ok_inj hots)
        subst hts
        obtain ⟨hm, hsl⟩ := TcpLayerTopDataTakePredictedDecode.predicted_options_ts_eol_eol net bytes d hdec hdo8
          o0 o11 o2 i22' i24 i25 i27 i28 ho0 ho11 ho2 hi22 hc hi24 hi25 hi27 hi28
        exact ⟨hm, hsl, hb4, Or.inl rfl⟩
      · obtain ⟨h1, -⟩ := Prod.mk.inj (ok_inj hots); cases h1
  · have hdo5 : bytes.val[12]!.val / 16 = 5 := by
      rcases hdo_cases with h5 | h8'
      · rw [← hdo, h5]; rfl
      · exact absurd h8' h8
    simp only [h8, ↓reduceIte] at hblock
    obtain ⟨⟨st, b4⟩, hm, hblock⟩ := bind_ok_inv hblock
    simp only [uncurry_apply_pair] at hblock
    have hb := ok_inj hblock
    simp only [Prod.mk.injEq] at hb
    obtain ⟨-, hb4, -, hst⟩ := hb
    subst hb4 hst
    cases hsa : row.agreed.stamps with
    | On => rw [hsa] at hm; cases (Prod.mk.inj (ok_inj hm)).2
    | Off =>
      obtain ⟨hnone, hsl⟩ := TcpLayerTopDataTakePredictedDecode.predicted_options_none net bytes d hdec hdo5
      refine ⟨by rw [hnone], hsl, ?_, Or.inr rfl⟩
      exact TcpLayerPaws.paws_rejects_fields_off _ _ _ _ _ _ _ hsa

/-- What the predicted path and `arrive_open` read of an ESTABLISHED row, all from
the host invariant (`predictedRow_of_slot`). -/
structure PredictedRow {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (row : conn.Conn Bf Rn) : Prop where
  rx_wf : RingWf (bufLaw laws) row.recv_buffer
  tx_wf : RingWf (bufLaw laws) row.send_buffer
  sacked : TcpLayerSackInv.RunsInv (runsLaw laws) row.sacked (row.send.una.val + 1) row.send.max.val
  cold : ColdMaskSound row
  tw_far : row.tw_at_far = false
  iss_lo : seq.CYCLE.val ≤ row.send.iss.val
  iss_una : row.send.iss.val ≤ row.send.una.val
  una_max : row.send.una.val ≤ row.send.max.val
  max_lim : row.send.max.val < seq.LIMIT.val
  flight : row.send.max.val - row.send.una.val ≤ 1073741826
  send_shift : row.agreed.send_shift.val ≤ 14
  next_lim : row.recv.next.val < seq.LIMIT.val
  cong : CongestionWf row.congestion row.cc.cubic
  rtt_v : (RttProofs.config row.rtt_config).Valid
  rtt_b : (RttProofs.tcp row.rtt).Bounded
  tx_cache : TxChecksumAndMtuOk row
  /-- The flight table (`RowSlotWfWith.flight`). -/
  table : FlightSlotWf (runsLaw laws) row.flight row.send.iss row.send.una row.send.max
    row.send_buffer.len

theorem predictedRow_of_slot {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (hslot : SlotSome mem s i row)
    (hest : row.state = .Established) : PredictedRow laws row := by
  have hft : HasFourTuple row.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf i row hslot
  have hrx := hwf.recv_ring
  have htx := hwf.send_ring
  have hsack := hwf.sack_board
  have hY := hwf.connected
  obtain ⟨hiss_lo, hiss_una, huna_nxt, hnxt_max, hmax_lim, hflight, -, -, hsh, -,
    -, -, hnxt_edge, -, -, hedge_lim, hrtt_v, hrtt_b, -, -, -, -, -, -, htx_ok, hcong, -⟩ := hY hft
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  exact
    { rx_wf := hrx
      tx_wf := htx
      sacked := hsack
      cold := hRows.cold_mask_sound i row hslot
      tw_far := (hNB.time_wait_only i row hslot (by simp [ClosingTimerInactive, hest])).2
      iss_lo := hiss_lo
      iss_una := hiss_una
      una_max := by omega
      max_lim := hmax_lim
      flight := span_of_room hflight
      send_shift := hsh
      next_lim := by omega
      cong := hcong
      rtt_v := hrtt_v
      rtt_b := hrtt_b
      tx_cache := htx_ok
      table := hwf.flight }

end TcpLayerTopDataTakePredictedHost

#print axioms TcpLayerTopDataTakePredictedHost.tick_row_for_take_lag
#print axioms TcpLayerTopDataTakePredictedHost.take_general_open_run
#print axioms TcpLayerTopDataTakePredictedHost.predicted_options_true
#print axioms TcpLayerTopDataTakePredictedHost.predictedRow_of_slot
