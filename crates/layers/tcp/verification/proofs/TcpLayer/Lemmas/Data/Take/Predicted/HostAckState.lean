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
import TcpLayer.Lemmas.Cookie.ConfirmQuiet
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
import TcpLayer.Lemmas.Data.General.Predicted.Spec
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Arrive.ArriveOpenWith
import TcpLayer.Effect.Arrive.ArriveOpenGeneral
import TcpLayer.Lemmas.Handshake.SynRecv.KeepsAwaited.GeneralKeepsAwaited
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec

/-! # `takeGeneral` on a pure ACK for a row outside ESTABLISHED (`TcpLayerTopDataTakePredictedHostAckState`)

`Tcp::take_predicted_state_ack` (crates/layers/tcp/src/lib.rs) takes a pure ACK on a row
in SYN-RECEIVED, FIN-WAIT-1, CLOSE-WAIT, CLOSING or LAST-ACK. The general
path (`takeGeneral`) decodes the octets, ticks the row and hands the segment
through `arrive_row_with_mtu` and `arrive_open_with` to `arrive_open_general`.

* `tick_row_for_take_live`: `tick_row_for_take` on a row not CLOSED with no
  timer due at the call's clock and no TIME-WAIT expiry pending moves the
  row's clock to the call's and writes it back.
* `arrive_row_with_ack_state`: on such a row (after its tick), a segment with
  neither SYN nor RST, no SACK blocks and no CE mark reaches
  `arrive_open_general`; a SYN-RECEIVED row awaiting a crossed SYN,ACK keeps
  waiting (`generalKeepsAwaited`), so `crossing_syn_ack` changes nothing.
* `take_general_ack_state_run`: what `takeGeneral` answers for a decoded
  ACK past SND.UNA that selects such a row comes from `arrive_open_general`
  on the row at the call's clock: with no reply, the row it answers,
  with `start_wait` run on it, is written back and the host owes reports when the row did or does.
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

namespace TcpLayerTopDataTakePredictedHostAckState

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec)

/-- The states `take_predicted_state_ack` predicts a pure ACK in. -/
def AckState (st : conn.State) : Prop :=
  st = .SynReceived ∨ st = .FinWait1 ∨ st = .CloseWait ∨ st = .Closing ∨ st = .LastAck

section row
variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- In these states `arrive_row_with_mtu` hands a segment to `arrive_open_with`,
and none is ESTABLISHED, TIME-WAIT, CLOSED, LISTEN or SYN-SENT. -/
theorem ackState_facts {st : conn.State} (h : AckState st) :
    TcpLayerTopDataGeneralRowWith.OpenWithState st ∧ st ≠ .Established ∧ st ≠ .TimeWait ∧
      st ≠ .Closed ∧ st ≠ .Listen ∧ st ≠ .SynSent := by
  unfold TcpLayerTopDataGeneralRowWith.OpenWithState
  rcases h with e | e | e | e | e <;> subst e <;> simp

/-- `arrive_row_with_mtu` on a row in one of these states (after its tick), for a
segment with neither SYN nor RST, no SACK blocks and no CE mark, answers what
`arrive_open_general` answers on the ticked row, once `start_wait` ran on it. -/
theorem arrive_row_with_ack_state {mtu : U32} (row c1 next : conn.Conn B E) (key : Std.Array U8 32#usize) {micros : Std.U64}
    (d : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (twOffers : Bool) (now : U64)
    (rep : arrive.Reply)
    (htick : TcpLayerTopDataGeneralRowWith.rowTick bR bM eR eM row now = ok c1)
    (hst : AckState c1.incarnation.state) (hsack : d.options.sack_len = 0#u8)
    (hsyn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = false)
    (hrst : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst = false)
    (hrw : arrive_row_with_mtu bR bM eR eM row key micros d seg bytes net sp dp false twOffers now mtu = ok (rep, next)) :
    ∃ X, arrive.Conn.arrive_open_general bR bM eR eM c1 seg bytes = ok (rep, X) ∧
      next = TcpEffect.waitedRow X := by
  obtain ⟨hopen, hne, htw, -, -, -⟩ := ackState_facts hst
  rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec _ _ _ _ row c1 key d seg bytes net sp dp
    false twOffers now htick hopen] at hrw
  obtain ⟨X, hrw, same⟩ := TcpEffect.thenWaits_inv hrw
  refine ⟨X, ?_, same⟩
  have fresh := TcpLayerTopDataArriveAck.arrive_time_wait_syn_freshness_ne bR bM eR eM c1 seg twOffers htw
  obtain ⟨cb, hcb⟩ : ∃ cb, arrive.Conn.crossing_awaited bR bM eR eM c1 = ok cb :=
    ⟨_, TcpEffect.crossing_awaited_read bR bM eR eM c1⟩
  rw [TcpEffect.arrive_open_with_open_eq bR bM eR eM c1 d seg bytes false twOffers fresh rfl hcb] at hrw
  have hopt : TcpEffect.withOptions c1 d seg false = false := by
    unfold TcpEffect.withOptions
    rw [hsack]
    simp
  rw [hopt] at hrw
  simp only [Bool.false_eq_true, ↓reduceIte] at hrw
  rw [TcpEffect.arrive_open_eq_general_of_not_established bR bM eR eM c1 seg bytes hne] at hrw
  obtain ⟨⟨reply, row1⟩, hgen, hrw⟩ := bind_ok_inv hrw
  rw [hgen]
  cases cb
  · simp only [Bool.false_eq_true, ↓reduceIte] at hrw
    exact congrArg ok (ok_inj hrw)
  · simp only [↓reduceIte] at hrw
    rw [TcpEffect.crossing_awaited_read] at hcb
    have hsr : c1.incarnation.state = .SynReceived ∧ c1.incarnation.send_cold.crossing = .Awaited := by
      cases hs : c1.incarnation.state <;> cases hc : c1.incarnation.send_cold.crossing <;>
        simp only [hs, hc] at hcb <;> first | exact ⟨rfl, rfl⟩ | cases ok_inj hcb
    have hgen' := hgen
    rw [TcpEffect.arrive_open_general_eq] at hgen'
    have unmarked := TcpLayerTopHandshakeSynRecvKeepsAwaited.generalKeepsAwaited bR bM eR eM c1 row1 seg
      bytes _ _ false reply hsr.1 (by rw [hsr.2]; nofun)
      (fun _ checks => ⟨fun _ => hsyn, TcpEffect.OpenReads.synEnds_of_no_syn c1
        ((TcpLayerArrive.ok_inj (checks.readSyn.symm.trans (TcpLayerArrive.has_syn _))).trans hsyn)⟩) hrst hgen'
    obtain ⟨row2, hcs, hrw⟩ := bind_ok_inv hrw
    rw [TcpLayerArrive.crossing_syn_ack_inactive bR bM eR eM row1 seg unmarked] at hcs
    obtain rfl := ok_inj hcs
    exact congrArg ok (ok_inj hrw)

end row

variable {M Bf Rn Rw Ow : Type}
variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- `tick_row_for_take` on a row not CLOSED with no timer due at `now1` and
no TIME-WAIT expiry pending: the row, its clock moved to `now1` when it was
behind, is written back, and the host owes reports and negative advice when
the row does. -/
theorem tick_row_for_take_live
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row : conn.Conn Bf Rn) (now1 : U64)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (hlive : row.incarnation.state ≠ .Closed)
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
  simpa only [Bool.or_comm] using
    TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem s at_ now1 row back hmut_r quiet
      unsaturated hlive

/-- `takeGeneral` on a decoded segment with neither SYN nor RST, an ACK past
SND.UNA and no SACK blocks, that selects a row in SYN-RECEIVED, FIN-WAIT-1,
CLOSE-WAIT, CLOSING or LAST-ACK with no timer due and no TIME-WAIT expiry
pending, at the host's clock, without a CE mark: its answer comes from
`arrive_open_general` on the row at the call's clock. With no reply, that row,
with `start_wait` run on it, is written back, the arrival is the row's, and the host owes reports when the
row did or does, and negative advice when the row did. -/
theorem take_general_ack_state_run {mtu : U32}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s1 : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (traffic : U8)
    (unmarked : TcpEffect.ceOf traffic = false) (now1 : U64) (d : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (at_ : Usize) (row : conn.Conn Bf Rn) (ack : U64) (arr : Arrived) (sg : Tcp M Bf Rn Rw Ow)
    (hclk : s1.clock = now1)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (hsg : arrive.seg_of d (Slice.len bytes) = ok seg)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hlu : seq.lift_seq row.incarnation.send.una seg.ack = ok ack)
    (hlt : row.incarnation.send.una < ack)
    (hfind : Tcp.find_for mem s1 net d.fields.source_port d.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s1 at_ row) (hst : AckState row.incarnation.state)
    (hquiet : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = false)
    (hfar : row.tw_at_far = false)
    (hsack : d.options.sack_len = 0#u8)
    (htg : TcpEffect.takeGeneral mem s1 net bytes sy traffic now1 mtu = ok (arr, sg)) :
    ∃ rep X, arrive.Conn.arrive_open_general mem.coreconvertAsRefSelf_BufferSliceU8Inst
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
  obtain ⟨hsyn, hrstb, -, -, -, -, hackb⟩ := TcpLayerTopDataGeneralPredictedSpec.pred_has seg.flags hflg
  obtain ⟨-, hsyn0, hrst0, -⟩ := TcpLayerArrive.predicted_flags_bits seg.flags hflg
  set c1 : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now } with hc1
  have hc1st : AckState c1.incarnation.state := hst
  obtain ⟨-, hne, htw, hcl, hli, hss⟩ := ackState_facts hst
  obtain ⟨rows2, htick, hcnt2, hread2at, hread2⟩ :=
    tick_row_for_take_live mem laws s1 at_ row now1 hrow hcl hquiet hfar
  set s2 : Tcp M Bf Rn Rw Ow := { s1 with
    rows := rows2
    reports_owed := s1.reports_owed || row.reports.pending
    advice_owed := s1.advice_owed || row.retrans.negative_advice_owed } with hs2
  have hwo : Tcp.row_would_owe_reset mem s2 at_ seg = ok false := by
    by_cases hsr : row.incarnation.state = .SynReceived
    · obtain ⟨low, hlow⟩ : ∃ low, seq.sub0 c1.incarnation.send.una c1.incarnation.send.max_window = ok low :=
        ⟨_, TcpEffect.sub0_eq _ _⟩
      have run := TcpLayerRowWouldOweReset.of_run mem (s := s2) (.synReceived (row := c1) hread2at hrstb hsr hackb hlu hlow)
      rw [run]
      unfold TcpLayerRowWouldOweReset.synReceivedAcceptable
      have : ¬ (ack ≤ c1.incarnation.send.una) := by
        intro h; change ack ≤ row.incarnation.send.una at h
        have := (uscalar_le_iff _ _).mp h; have := (uscalar_lt_iff _ _).mp hlt; omega
      simp [this]
    · exact TcpLayerRowWouldOweReset.synchronized_eq mem (s := s2) hread2at hcl hli hss hsr
  obtain ⟨o3, back2, hrow_r, hmut_r⟩ := laws.rows.1 rows2 at_
  rw [hread2at] at hrow_r; obtain rfl := ok_inj hrow_r
  have hopening := TcpEffect.syn_would_owe_reset_quiet mem seg d.options.mss net mtu (host := s2) hread2at hss hli
  have hsc : Tcp.step_clock mem s1 now1 = ok (now1, s1) :=
    TcpLayerStepClock.step_clock_at_clock mem hclk
  have hign : syn_ignored seg.flags sy net = ok false := by
    simp only [TcpEffect.syn_ignored_eq]
    rw [hsyn, bind_ok]; rfl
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
  have hrw : ∀ key micros twOffers rep next, arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 key micros d seg bytes net
      d.fields.source_port d.fields.destination_port false twOffers now1 mtu = ok (rep, next) →
      ∃ X, arrive.Conn.arrive_open_general mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c1 seg bytes = ok (rep, X) ∧
        next = TcpEffect.waitedRow X :=
    fun key _ twOffers rep next h => arrive_row_with_ack_state _ _ _ _ c1 c1 next key d seg bytes net _ _ twOffers
      now1 rep hrt hc1st hsack hsyn0 hrst0 h
  have hmut2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ =
      ok (some c1, back2) := hmut_r
  have selectedHandoff := TcpEffect.time_wait_handoff_non_tw_eq mem s2 at_ net
    d.fields.source_port d.fields.destination_port seg d.options.mss mtu c1 hread2at htw
  have hread2s : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ =
      ok (some c1) := hread2at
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
    | gone find tick =>
      cases ok_inj (hfind.symm.trans find)
      cases (Prod.mk.inj (ok_inj (htick.symm.trans tick))).1
    | goneClosed find tick =>
      cases ok_inj (hfind.symm.trans find)
      cases (Prod.mk.inj (ok_inj (htick.symm.trans tick))).1
    | cookie find => cases ok_inj (hfind.symm.trans find)
    | goneCookie find tick =>
      cases ok_inj (hfind.symm.trans find)
      cases (Prod.mk.inj (ok_inj (htick.symm.trans tick))).1
    | moved find tick =>
      cases ok_inj (hfind.symm.trans find)
      cases (Prod.mk.inj (ok_inj (htick.symm.trans tick))).1
    | row find tick confirm atRow =>
      cases ok_inj (hfind.symm.trans find)
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj (htick.symm.trans tick))
      -- a row in these states seats no cookie connection, whatever the key (RFC 4987 §3.6)
      rw [TcpLayerCookieQuiet.open_cookie_listener_quiet mem hread2s
        (TcpLayerCookieQuiet.quiet_of_state (show c1.incarnation.state ≠ .Listen from hli))] at confirm
      obtain rfl := ok_inj confirm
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
          obtain rfl := ok_inj ((TcpEffect.settle_taken_syn_same (.inl hli)).symm.trans settle)
          rw [unmarked] at arrived
          obtain ⟨X, opened, rfl⟩ := hrw _ _ _ _ _ arrived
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

/-- What the pure-ACK branch and the general path read of a row in one of
these states, all from the host invariant (`ackStateRow_of_slot`). -/
structure AckStateRow (row : conn.Conn Bf Rn) : Prop where
  next_lo : 4294967296 ≤ row.incarnation.recv.next.val
  next_lim : row.incarnation.recv.next.val < seq.LIMIT.val
  wnd : row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ 1073741824
  iss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val
  una_max : row.incarnation.send.una.val ≤ row.incarnation.send.max.val
  max_lim : row.incarnation.send.max.val < seq.LIMIT.val
  send_shift : row.incarnation.agreed.send_shift.val ≤ 14

theorem ackStateRow_of_slot {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (hslot : SlotSome mem s i row)
    (hst : AckState row.incarnation.state) : AckStateRow row := by
  have hft : HasFourTuple row.state := by
    rcases hst with e | e | e | e | e <;> (change row.incarnation.state = _ at e) <;>
      (show HasFourTuple row.incarnation.state) <;> rw [e] <;> trivial
  have hY := hRows.connected hslot hft
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have h1 : seq.CYCLE.val ≤ row.incarnation.recv.irs.val := hY.irs_min
  have h2 : row.incarnation.recv.irs.val ≤ row.incarnation.recv.next.val := hY.irs_le_next
  have h3 : row.incarnation.recv.next.val ≤ row.incarnation.recv.edge.val := hY.next_le_edge
  have h4 : row.incarnation.recv.edge.val < seq.LIMIT.val - 1 := hY.edge_lt_limit
  have h5 : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := hY.una_le_next
  have h6 : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := hY.next_le_max
  exact
    { next_lo := by omega
      next_lim := by omega
      wnd := hY.window_limit
      iss_una := hY.iss_le_una
      una_max := by omega
      max_lim := hY.max_lt_limit
      send_shift := hY.send_shift_le }

end TcpLayerTopDataTakePredictedHostAckState

#print axioms TcpLayerTopDataTakePredictedHostAckState.take_general_ack_state_run
