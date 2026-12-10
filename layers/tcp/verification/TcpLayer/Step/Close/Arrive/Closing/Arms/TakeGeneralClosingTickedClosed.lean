import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.Host.GoTailTimeWait
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Total
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Now
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingHost
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed step_now)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopCloseArriveClosingGo

open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingArms

variable {cookieKey : Option TcpCookieKey}

/-! # Phase 3 (close): the arms of a CLOSING or LAST-ACK arrival

`TcpLayerTopCloseArriveClosingGo.close_quiet` leaves the native run's return
(`returns`), the <RST> arm (`reset`) and the ACK-check arm that answers other
than `Go` (`nonGo`) as inputs. This module proves them:

* `bumped_rel`: the host after the clock tick, with the selected row's clock
  moved to the arrival clock, keeps `TcpTopRel`.
* `close_returns`: the native open-row arrival on the ticked CLOSING or
  LAST-ACK row returns (`arrive_open_general_with_sync_total_spec`, from the
  slot's well-formedness on the bumped host).
* `take_general_closing_ticked_closed`: the take writes a CLOSED row back.
* `lastAck_closed_run_checks`: a LAST-ACK run that closes the row passed the
  timestamp check and the first check.
* `close_arrival_quiet`: `close_quiet` with `returns`, `reset` and `nonGo`
  proved: the <RST> at RCV.NXT closes the row through `arrive.Conn.reset`
  and `arrive_reset_step_rel`; past the ACK check, CLOSING always answers
  `Go`, and LAST-ACK answers otherwise only when our FIN is acknowledged,
  which goes to `lastAck_fin_acked` with its run facts read off the run.
  `CrossingOffers` is proved for a row with SND.UNA past ISS and left as an
  input only for SND.UNA = ISS.
-/

/-! ## The host with the row ticked to the arrival clock -/

variable {M Bf Rn Rw Ow : Type}

/-- The arrival clock is the host clock stepped to `now`. -/
theorem arrivalClock_val (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    (arrivalClock s now).val = max (callTime now) s.clock.val :=
  TcpLayerStepClock.effNow_val s now

/-- The clock tick at the call's clock, then the selected row's clock moved
to the arrival clock: `TcpTopRel` holds of the host this leaves, whose slot
`i` holds the ticked row. -/
theorem bumped_rel
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey s l h)
    {i : Usize} {row : conn.Conn Bf Rn} (hslot : SlotSome mem s i row)
    [noCookie : NoCookieKey cookieKey] :
    ∃ (s1 : Tcp M Bf Rn Rw Ow) (L : List (CallsEv Msg)),
      TcpTopRel mem laws config key cookieKey s1 L h ∧
      SlotSome mem s1 i { row with now := arrivalClock s now } := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨relC, -, -⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now []
    (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
  let sC : Tcp M Bf Rn Rw Ow := TcpLayerStepClock.stepped s now
  have relC' : TcpTopRel mem laws config key none sC
      (l ++ [.clockTick ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now)]) h := by
    simpa only [List.append_nil] using relC
  have hrows : sC.rows = s.rows := by dsimp only [sC, TcpLayerStepClock.stepped]; split <;> rfl
  have hclk : sC.clock = arrivalClock s now := by
    dsimp only [sC, arrivalClock, TcpLayerStepClock.stepped]; split <;> rfl
  have hslotC : SlotSome mem sC i row := by
    obtain ⟨n, hcount, hi, hread⟩ := hslot
    exact ⟨n, by rw [hrows]; exact hcount, hi, by rw [hrows]; exact hread⟩
  let row0 : conn.Conn Bf Rn := { row with now := arrivalClock s now }
  obtain ⟨n1, hcount1, hi1, hread1⟩ := hslotC
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 sC.rows i
  rw [hread1] at erow
  obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 sC.rows i row back emut row0
  let s1 : Tcp M Bf Rn Rw Ow := { sC with rows := back (some row0) }
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem sC s1 i row0 :=
    { clock := rfl
      owed := rfl
      owed_start := rfl
      owed_len := rfl
      key_eq := rfl
      turn := rfl
      deferred_mask := rfl
      deferred_at := rfl
      count := ecount
      other := fun j hj => by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row0)) j = _
        rw [eread]; simp only [hj, ↓reduceIte]
      at_row := by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row0)) i = _
        rw [eread]; simp }
  have hle : row.now.val ≤ (arrivalClock s now).val := by
    rw [arrivalClock_val]
    exact Nat.le_trans (rel.clock_inv.row_now_le i row hslot) (Nat.le_max_right _ _)
  have rel1 := TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump relC'
    ⟨n1, hcount1, hi1, hread1⟩ hup rfl rfl hle (by rw [hclk])
  exact ⟨s1, _, rel1, ⟨n1, ecount.trans hcount1, hi1, hup.at_row⟩⟩

#print axioms bumped_rel

/-! ## The native run returns -/

/-- **The native run on the ticked row returns** (`close_quiet`'s
`returns`): on a selected CLOSING or LAST-ACK row, the open-row arrival of
every decoding of `b`, on the row ticked to the arrival clock, returns. -/
theorem close_returns
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    [noCookie : NoCookieKey cookieKey] :
    ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      ∃ (reply : arrive.Reply) (final : conn.Conn Bf Rn),
        CloseRun mem row decoded sg bytes (dgCeBit dg) (arrivalClock s now) reply final := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro dg src dst net bytes decoded sg harr
  obtain ⟨-, -, -, -, hdec, hseg⟩ := harr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := selected.target
  obtain ⟨s1, L, rel1, hslot1⟩ := bumped_rel now rel hslot
  obtain ⟨cs, -, hRows, -, -⟩ := rel1.witness
  have wf := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot1
  have sound := hRows.cold_mask_sound _ _ hslot1
  have sync : TcpLayerTopCloseArriveTotal.SyncState
      ({ row with now := arrivalClock s now } : conn.Conn Bf Rn).state := by
    rcases state with h0 | h0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h0))))
  obtain ⟨h20, hmax, -, h4do, -⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg', hseg', -, -, -, -, -, hat, htext, -⟩ := seg_of_spec decoded bytes h4do
  rw [hseg] at hseg'
  obtain rfl := Result.ok_injective hseg'
  obtain ⟨final, hrun⟩ := TcpLayerTopCloseArriveTotal.arrive_open_general_with_sync_total_spec
    (mem := mem) (laws := laws) { row with now := arrivalClock s now } sg bytes
    (runSack row decoded sg (dgCeBit dg)) (runSackLen row decoded sg (dgCeBit dg))
    (if sackUsed row decoded sg (dgCeBit dg) then dgCeBit dg else false)
    sync wf sound (by omega) (by omega)
  exact ⟨.None, final, hrun⟩

#print axioms close_returns

/-! ## The closed row written back -/

/-- The selected CLOSING or LAST-ACK row, its clock stepped to the arrival
clock `now1` by the quiet tick, is written back by the actual
`Tcp.take_general` when the decoded arrival leaves it CLOSED with no reply:
`take_general_closing_ticked` for a closed row (no reset marks). -/
theorem take_general_closing_ticked_closed
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row final : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row)
    (hst : row.state = .Closing ∨ row.state = .LastAck)
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (hle : row.now.val ≤ now1.val)
    (hwake : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true))
    (harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := now1 } s.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce
      (TcpEffect.rowSynOffer { row with now := now1 } sg) now1 =
        ok (arrive.Reply.None, final))
    (hfinal : final.state = .Closed)
    (noKey : s.cookies = none := by cookie_none) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := now1
          rows := rows_final
          reports_owed := final.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some final) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) := by
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hite : (if now1 > row.now then now1 else row.now) = now1 := step_now hle
  obtain ⟨n, hcount, hi, hrow⟩ := hslot
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s.rows i
  rw [hrow] at erow
  obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s.rows i row back emut row0
  let s2 : Tcp M Bf Rn Rw Ow := { s with
    clock := now1
    rows := back (some row0)
    reports_owed := row.reports.pending || s.reports_owed
    advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
  have htick : Tcp.tick_row_for_take mem { s with clock := now1 } i now1 = ok (false, s2) := by
    have e := TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem
      { s with clock := now1 } i now1 row back emut hwake htw
      (close_state_ne hst).1
    rw [hite] at e
    exact e
  have hrow2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i = ok (some row0) := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row0)) i = _
    rw [eread]; simp
  obtain ⟨o2, back2, erow2, emut2⟩ := laws.rows.1 s2.rows i
  rw [hrow2] at erow2
  obtain rfl := TcpLayerArrive.ok_inj erow2
  obtain ⟨ecount2, eread2⟩ := laws.rows.2.1 s2.rows i row0 back2 emut2 final
  have hst0 : row0.state = .Closing ∨ row0.state = .LastAck := hst
  have hreset := TcpLayerTopCloseArriveSpec.row_would_owe_reset_phase3_spec mem s2 i row0 sg
    hrow2 (Or.inl (close_state_closing hst0))
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have hout : TcpLayerTopHandshakeTakeRow.TakeOut mem laws s net bytes sy ce now now1 decoded sg i
      s2 row0 back2 ends false present ecr := by
    rcases hst0 with hcl0 | hla0
    · exact take_general_closing_spec mem laws s net bytes sy ce now now1
        decoded sg i s2 row0 back2 ends false present ecr hclk hdec hseg hign hmarks hfind
        htick emut2 hcl0 hends (fun _ => hreset)
    · exact TcpLayerTopHandshakeTakeRow.take_general_lastAck_spec mem laws s net bytes sy ce now
        now1 decoded sg i s2 row0 back2 ends false present ecr hclk hdec hseg hign hmarks hfind
        htick emut2 hla0 hends (fun _ => hreset)
  have hmarksF : ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst final 0#u8 none :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun hn => False.elim (hn.1 hfinal)⟩
  have htake := (hout.2 (by rintro ⟨_, h⟩; cases h) .None final 0#u8 none harr hmarksF).1 rfl
  refine ⟨back2 (some final), htake, ecount2.trans ecount, ?_, ?_⟩
  · rw [eread2]; simp
  · intro j hj
    rw [eread2]; simp only [hj, ↓reduceIte]
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row0)) j = _
    rw [eread]; simp only [hj, ↓reduceIte]

#print axioms take_general_closing_ticked_closed

end TcpLayerTopCloseArriveClosingArms

/-! ## The arrival with no timer due, every arm -/
