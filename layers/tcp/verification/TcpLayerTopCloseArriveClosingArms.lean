import TcpLayerTopCloseArriveClosingGo
import TcpLayerTopCloseArriveTotal
import TcpLayerTopDataArriveRst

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
open TcpLayerTopDataGeneralDefs

open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingArms

/-! ## The host with the row ticked to the arrival clock -/

/-- The arrival clock is the host clock stepped to `now`. -/
theorem arrivalClock_val {M Bf Rn Rw Ow : Type} (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    (arrivalClock s now).val = max now.val s.clock.val := by
  unfold arrivalClock
  by_cases hgt : now > s.clock
  · have : s.clock.val < now.val := hgt; simp only [hgt, ↓reduceIte]; omega
  · have : ¬ (s.clock.val < now.val) := hgt; simp only [hgt, ↓reduceIte]; omega

/-- The clock tick at the call's clock, then the selected row's clock moved
to the arrival clock: `TcpTopRel` holds of the host this leaves, whose slot
`i` holds the ticked row. -/
theorem bumped_rel {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} (hslot : SlotSome mem s i row) :
    ∃ (s1 : Tcp M Bf Rn Rw Ow) (L : List (CallsEv Msg)),
      TcpTopRel mem laws config key s1 L h ∧
      SlotSome mem s1 i { row with now := arrivalClock s now } := by
  obtain ⟨relC, -, -⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now []
    (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
  let sC : Tcp M Bf Rn Rw Ow := if now > s.clock then { s with clock := now } else s
  have relC' : TcpTopRel mem laws config key sC
      (l ++ [.clockTick ((tcpHostForm config.receive_bytes key).clock l now)]) h := by
    simpa only [List.append_nil] using relC
  have hrows : sC.rows = s.rows := by dsimp only [sC]; split <;> rfl
  have hclk : sC.clock = arrivalClock s now := by
    dsimp only [sC, arrivalClock]; split <;> rfl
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
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ecount,
      fun j hj => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) j = _
        rw [eread]; simp only [hj, ↓reduceIte],
      by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) i = _
        rw [eread]; simp⟩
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
theorem close_returns {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck) :
    ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      ∃ (reply : arrive.Reply) (final : conn.Conn Bf Rn),
        CloseRun mem row decoded sg bytes (dgCeBit dg) (arrivalClock s now) reply final := by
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

/-! ## Facts about the native run -/

/-- Every decoding of `b` is the same one. -/
theorem decodedArrival_unique {b : Bl}
    {dg dg' : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst src' dst' : fictionet_core.addresses.Address}
    {net net' : fictionet_proto_tcp.segment.Network} {bytes bytes' : Slice U8}
    {decoded decoded' : fictionet_proto_tcp.segment.Decoded} {sg sg' : arrive.Seg}
    (h1 : DecodedArrival b dg src dst net bytes decoded sg)
    (h2 : DecodedArrival b dg' src' dst' net' bytes' decoded' sg') :
    dg = dg' ∧ src = src' ∧ dst = dst' ∧ net = net' ∧ bytes = bytes' ∧ decoded = decoded' ∧
      sg = sg' := by
  obtain ⟨⟨p1, hb1⟩, ha1, hn1, hby1, hd1, hs1⟩ := h1
  obtain ⟨⟨p2, hb2⟩, ha2, hn2, hby2, hd2, hs2⟩ := h2
  rw [hb1] at hb2
  injection hb2 with hu
  injection hu with _ hdg
  subst hdg
  rw [ha1] at ha2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ha2)
  rw [hn1] at hn2
  obtain rfl := Option.some.inj (Result.ok_injective hn2)
  rw [hby1] at hby2
  obtain rfl := Result.ok_injective hby2
  rw [hd1] at hd2
  have hdd := Result.ok_injective hd2
  injection hdd with hdd
  subst hdd
  rw [hs1] at hs2
  obtain rfl := Result.ok_injective hs2
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms decodedArrival_unique

/-- Marking a crossed SYN,ACK leaves a LAST-ACK row unchanged. -/
theorem crossing_syn_ack_arrived_lastAck {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c d : conn.Conn B E) (sg : arrive.Seg) (hst : c.incarnation.state = .LastAck)
    (h : arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c sg = ok d) :
    d = c := by
  have inactive : c.incarnation.state ≠ .SynReceived := by
    rw [hst]
    exact conn.State.noConfusion
  rw [TcpLayerArrive.crossing_arrived_inactive iR iM eR eM c sg (.inl inactive)] at h
  exact (Result.ok_injective h).symm

#print axioms crossing_syn_ack_arrived_lastAck

/-- A native open-row run on a LAST-ACK row that leaves the row CLOSED passed
the timestamp check and the first check: every early drop leaves the row in
LAST-ACK. -/
theorem lastAck_closed_run_checks {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (hst : c.state = .LastAck)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hclosed : c'.state = .Closed)
    (hlim : c.recv.next.val < seq.LIMIT.val) (htext : sg.text.val ≤ 65535) :
    TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
      TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg := by
  have inactive : c.state ≠ .SynReceived := by
    rw [hst]
    exact conn.State.noConfusion
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl inactive)
  have hne : c'.state ≠ c.state := by rw [hclosed, hst]; intro h0; cases h0
  have hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false := by
    cases hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg
    · rfl
    · have e := (TcpLayerTopDataGeneralOpenBranch.aogw_missing iR iM eR eM c sg bytes sack sack_len
        ce reply c' h hr hunsent hm).2
      have e2 := congrArg (fun x : conn.Conn B E => x.state) e
      exact (hne e2).elim
  refine ⟨hm, ?_⟩
  obtain ⟨L, W, isAcc, ls, hL, hW, hacc, hls, hpaws, hfail⟩ :=
    TcpLayerTopDataGeneralOpenBranch.aogw_checks iR iM eR eM c sg bytes sack sack_len ce reply c' h hr hunsent hm
  have hp : TcpLayerTopDataGeneralOpenBranch.pawsRejects c sg = false := by
    cases hp : TcpLayerTopDataGeneralOpenBranch.pawsRejects c sg
    · rfl
    · have e := (hpaws hp).2
      have e2 := congrArg (fun x : conn.Conn B E => x.state) e
      exact (hne e2).elim
  refine ⟨hp, fun L' W' isAcc' ls' hL' hW' hacc' hls' => ?_⟩
  rw [hL] at hL'
  obtain rfl := Result.ok_injective hL'
  rw [hW] at hW'
  obtain rfl := Result.ok_injective hW'
  rw [hacc] at hacc'
  obtain rfl := Result.ok_injective hacc'
  rw [hls] at hls'
  obtain rfl := Result.ok_injective hls'
  cases hia : isAcc
  · cases hz : TcpLayerTopDataGeneralOpenBranch.zeroWindowAllow c sg W ls
    · exfalso
      obtain ⟨-, crossed, hcrossed, htwa⟩ := hfail hp hia hz
      have hcr : crossed.incarnation.state = c.incarnation.state ∧
          crossed.incarnation.recv.next = c.incarnation.recv.next := by
        split at hcrossed
        · have e := crossing_syn_ack_arrived_lastAck iR iM eR eM
            { c with owes := true, incarnation.ack_owed := true } crossed sg hst hcrossed
          rw [e]
          exact ⟨rfl, rfl⟩
        · rw [← Result.ok_injective hcrossed]
          exact ⟨rfl, rfl⟩
      obtain ⟨c'', htw', -, hnf⟩ := TcpLayerTopCloseArriveSpec.time_wait_again_spec iR iM eR eM crossed
        sg.flags sg.seq sg.text (by rw [hcr.2]; exact hlim) htext
      rw [htwa] at htw'
      obtain rfl := Result.ok_injective htw'
      have e := hnf (fun hf => by
        have h1 := hf.1
        rw [hcr.1] at h1
        have h2 : c.state = .TimeWait := h1
        rw [hst] at h2
        cases h2)
      exact hne (by rw [e]; exact hcr.1)
    · exact Or.inr rfl
  · exact Or.inl rfl

#print axioms lastAck_closed_run_checks

/-! ## The closed row written back -/

/-- The selected CLOSING or LAST-ACK row, its clock stepped to the arrival
clock `now1` by the quiet tick, is written back by the actual
`Tcp.take_general` when the decoded arrival leaves it CLOSED with no reply:
`take_general_closing_ticked` for a closed row (no reset marks). -/
theorem take_general_closing_ticked_closed {M Bf Rn Rw Ow : Type}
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
      decoded.fields.source_port decoded.fields.destination_port ce now1 =
        ok (arrive.Reply.None, final))
    (hfinal : final.state = .Closed) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := now1
          rows := rows_final
          reports_owed := final.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some final) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) := by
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
  have hrow2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i = ok (some row0) := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) i = _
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
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) j = _
    rw [eread]; simp only [hj, ↓reduceIte]

#print axioms take_general_closing_ticked_closed

/-! ## The arrival with no timer due, every arm -/

/-- **A CLOSING or LAST-ACK arrival with no timer due** (RFC 9293
§3.10.7.4): `close_quiet` with its arms proved. The host steps its clock and
ticks the row; the shared classifier reads the native run on the ticked row
(which returns, `close_returns`):

* a dropped segment, with or without an ACK owed: the row written back by the
  actual take;
* an <RST> at RCV.NXT (second check, CLOSING / LAST-ACK: "If the RST bit is
  set, then enter the CLOSED state, delete the TCB, and return"): the row
  `arrive.Conn.reset` closes, written back by the actual take, and the
  aborted report queued (`arrive_reset_step_rel`);
* past the ACK check with `Go`: through `CloseGoStep`;
* past the ACK check with another answer: in range, CLOSING always answers
  `Go`, and LAST-ACK answers otherwise only when the ACK acknowledges our FIN
  (fifth check, LAST-ACK: "If our FIN is now acknowledged, delete the TCB,
  enter the CLOSED state, and return"), which is `lastAck_fin_acked` with its
  run facts read off the actual run.

Named inputs: `CloseGoStep`; `CrossingOffers` only for a row with SND.UNA =
ISS (`offers`; with SND.UNA past ISS the log is established); no crossing
SYN,ACK for a SYN (`crossing`); the challenge-ACK reads (`challenge`); and,
on LAST-ACK, the endpoint log of the ACK of our FIN (`log`, the input of
`lastAck_fin_acked`). -/
theorem close_arrival_quiet {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (go : CloseGoStep)
    (offers : row.send.una = row.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (crossing : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      ∀ x : Rx, x.seg.header.flags.syn = true → crossingSynAck inc.proto x = false)
    (challenge : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (log : row.state = .LastAck → ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧ x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧ x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE) :
    ArriveObl mem laws config key s l h now b := by
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (close_state_closing state)⟩
  refine TcpLayerTopCloseArrivalRoute.arrive_close_transport now b rel hphase3 fun unicast => ?_
  let now1 : U64 := arrivalClock s now
  let t : Nat := (tcpHostForm config.receive_bytes key).clock l now
  have hnow1_eq : now1.val = max now.val s.clock.val := by
    dsimp only [now1, arrivalClock]
    by_cases hgt : now > s.clock
    · have : s.clock.val < now.val := hgt; simp only [hgt, ↓reduceIte]; omega
    · have : ¬ (s.clock.val < now.val) := hgt; simp only [hgt, ↓reduceIte]; omega
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_t : now1.val = t := by
    show now1.val = (tcpHostForm config.receive_bytes key).clock l now
    unfold Machines.Rfc.clock; rw [← rel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
    hign, hfind, hslot, hfin_eq⟩ := selected.target
  obtain ⟨_, _, -, -, hNb0, -, -⟩ := selected.active
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, -, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have htext : sg.text.val ≤ 65535 := by omega
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := by rcases state with h | h <;> rw [h] <;> trivial
  -- the take path
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (close_state_closing state)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows' }
  -- the clock tick
  obtain ⟨relC, atC, onC⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now []
    (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
  let L : List (CallsEv Msg) := l ++ [.clockTick t]
  have hobs : TcpObsEq mem s1 (if now > s.clock then { s with clock := now } else s) := by
    have hrows : (if now > s.clock then { s with clock := now } else s).rows = s.rows := by
      split <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [s1, now1, arrivalClock]
      by_cases hgt : now > s.clock <;> simp only [hgt, ↓reduceIte]
    · rw [hrows]; exact hsame.1
    · intro j; rw [hrows]; exact hsame.2 j
  have rel1 : TcpTopRel mem laws config key s1 L h :=
    tcpTopRel_of_obsEq hobs (by simpa only [List.append_nil] using relC)
  have hL : (tcpHostForm config.receive_bytes key).clock L now1 = t := by
    have latestClock : (tcpHostForm config.receive_bytes key).latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at
        (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
    unfold Machines.Rfc.clock
    rw [latestClock]
    omega
  -- the ticked row
  have hle : row.now.val ≤ now1.val :=
    Nat.le_trans (rel.clock_inv.row_now_le i row hslot) hclk_le
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hslot1 : SlotSome mem s1 i row := by
    obtain ⟨n, hcount, hi, hread⟩ := hslot
    exact ⟨n, hsame.1.trans hcount, hi, (hsame.2 i).trans hread⟩
  obtain ⟨n1, hcount1, hi1, hread1⟩ := hslot1
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s1.rows i
  rw [hread1] at erow
  obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s1.rows i row back emut row0
  let s1b : Tcp M Bf Rn Rw Ow := { s1 with rows := back (some row0) }
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 s1b i row0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ecount,
      fun j hj => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) j = _
        rw [eread]; simp only [hj, ↓reduceIte],
      by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) i = _
        rw [eread]; simp⟩
  have rel1b : TcpTopRel mem laws config key s1b L h :=
    TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump rel1 ⟨n1, hcount1, hi1, hread1⟩ hup rfl rfl
      hle (le_refl _)
  have hslot1b : SlotSome mem s1b i row0 :=
    ⟨n1, ecount.trans hcount1, hi1, hup.at_row⟩
  -- the record of the ticked row
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := rel1b.witness
  have h4t0 : HasFourTuple row0.state := h4t
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, hmatch, _⟩ := (hRows.slot_wf i row0 hslot1b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t0
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs (slotRecordId i row0) = init ++ [inc] := by
    cases h0 : cs (slotRecordId i row0) with
    | nil => rw [h0] at hlast; simp at hlast
    | cons a rest =>
      rw [h0] at hlast
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hlast
      obtain rfl := Option.some.inj hlast
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  have hst6 : row0.state = .Established ∨ row0.state = .FinWait1 ∨ row0.state = .FinWait2 ∨
      row0.state = .CloseWait ∨ row0.state = .Closing ∨ row0.state = .LastAck :=
    by rcases state with h | h
       · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
       · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto := by
    by_cases hu : row.send.una = row.send.iss
    · exact offers hu L _ inc hmatch
    · obtain ⟨_, hiss_una, hun, hnm, _⟩ :=
        (hRows.slot_wf i row0 hslot1b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t0
      have hiss_lt_una : row0.send.iss.val < row0.send.una.val := by
        rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
        · exact hlt
        · exact absurd (UScalar.eq_of_val_eq heq.symm) hu
      have hst0 : row0.state = .Closing ∨ row0.state = .LastAck := state
      have hph : phase inc.agreed inc.proto = .synchronized := by
        rw [hmatch.phase_eq]; rcases hst0 with h0 | h0 <;> simp [rowPhase, h0]
      have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
      have hsynack := (hmatch.snd_sync h4t0 (by omega)).2.2.2.1
      have hest : established inc.agreed inc.proto = true := by
        unfold established; rw [hpeer, hsynack]; simp [hiss_lt_una]
      intro hne; rw [hest] at hne; cases hne
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot1b hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot1b hst6
      hlast hmatch hco)
  -- addresses and ports
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := hmatch.pair_eq h4t0
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  -- the segment the host form reads
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  -- the segment facts the classifier reads
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv || (segSpec.header.flags.syn && _)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false := by
    intro x _
    cases hs : x.seg.header.flags.syn with
    | true => exact crossing L _ inc hmatch x hs
    | false => exact crossingSynAck_false_of_no_syn inc.proto x hs
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hce' : (if sackUsed row decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc
    change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  -- the actual run of the ticked row
  have htick : TcpLayerTopDataGeneralRowWith.rowTick
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 now1 = ok row0 := by
    have hng : ¬ (now1 > row0.now) := Nat.lt_irrefl _
    have hwake0 : ¬ (row0.timers.wake ≤ now1 ∧ row0.timers.wake < seq.FAR) := quiet
    simp only [TcpLayerTopDataGeneralRowWith.rowTick, hng, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, hwake0]
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  have hrow := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 row0 s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) now1 ends htick
    (by rcases state with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 decoded sg bytes ends (dgCeBit dg) now1
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row0 sg
      (close_state_ne state).2.1)
    (Or.inl (close_state_ne state).2.2.1)
    (by
      change row.state ≠ .SynReceived
      rcases state with st | st <;> rw [st] <;> exact conn.State.noConfusion)
  dsimp only at hroute
  -- the take
  have hclk1 : Tcp.step_clock mem s1 now1 = ok (now1, { s1 with clock := now1 }) := by
    unfold Tcp.step_clock
    have hng : ¬ (now1 > s1.clock) := Nat.lt_irrefl _
    simp only [hng, ↓reduceIte]
    rfl
  have hfind1 : Tcp.find_for mem { s1 with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem s { s1 with clock := now1 } net _ _ hsame.1 hsame.2 _ hfind
  have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) := by
    rw [(hNb0.time_wait_only i row hslot (close_state_ne state).2.1).2]
    exact fun h => Bool.false_ne_true h.2
  have hadvice : (row.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    cases he : s.advice_owed with
    | false => rw [rel.host_queue.advice_owed_sound he i row hslot]; rfl
    | true => exact Bool.or_true _
  have harrive_of : ∀ (after : Tcp M Bf Rn Rw Ow),
      Tcp.take_general mem s1 net bytes sy (dgCeBit dg) now1 = ok (.Row i, after) →
      (tcpTakes mem).arrive s now b = ok (.Done, after) := by
    intro after htake
    rw [hb_eq]
    exact takes_arrive_of_take_with_ce mem s after now proto dg haddr hnet hbytes hsy hce
      (htwc.trans htake) (unicast _ _ _ _ _ hb_eq haddr hnet)
  -- the run and its classification
  obtain ⟨reply, final, hrun⟩ := close_returns now b rel selected state dg src dst net bytes decoded sg harrival
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 s.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
        ok (reply, final) := by
    rw [hrow, hroute]; exact hrun
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val)
    arv hsr rfl hrecv hdisc hnc hce' hrun
  have hnow0 : row0.now.val = (tcpHostForm config.receive_bytes key).clock L now1 := by
    rw [hL]; exact hnow1_t
  cases outcome with
  | reset hnone hrecvR hseq hrst =>
    subst hnone
    -- the native reset of the ticked row (RFC 9293 §3.10.7.4, second check,
    -- CLOSING / LAST-ACK: "enter the CLOSED state, delete the TCB, and return")
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg bytes _ _ _ _ final hrun hrst'
    have hns : row0.incarnation.state ≠ conn.State.SynReceived := by
      rcases state with h0 | h0 <;> (show row.state ≠ _; rw [h0]; intro hh; cases hh)
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg.seq hns env.next_lim env.wnd_le
    rw [hres] at hres'
    obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = row0.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = TcpLayerTopDataGeneralRx.rxRcvNxt row0 := hseq
      rw [hsr.seq, TcpLayerTopDataGeneralRx.rxRcvNxt, TcpLayerArrive.ofNat32_eq,
        Nat.mod_eq_of_lt hsq] at e
      exact e
    have hpos_v : pos.val = row0.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec row0.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp
      obtain rfl := TcpLayerArrive.ok_inj hp
      rw [hpv]
      exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    -- the take writes the closed row back
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_ticked_closed mem laws
      s1 net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩
      state hclk1 hle quiet htw harr rfl
    -- the host step
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx row0 now1.val (tcpOcts bytes.val) arv .reset false
      rs.queued none
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨hlim, hint, hcnt⟩ := challenge L _ inc hmatch
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hlim hint hcnt (fun ht => absurd ht Bool.false_ne_true)
    have hwf := hRows.slot_wf i row0 hslot1b
    have hnr : row0.reset = conn.Reset.None := hRows.live_no_reset i row0 hslot1b (close_state_ne state).1
    let afterR : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := true || (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := now1) (b := b) (rep := .aborted) (crep := .Aborted)
      rel1b hR hRows hNb hDue hslot1b h4t0 (close_state_ne state).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl hnow0 hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨i, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by change now1.val = max now1.val now1.val; rw [Nat.max_self])
      rfl rfl rfl rfl rfl rfl hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row0.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => rel1b.host_queue.advice_owed_sound hadv i row0 hslot1b)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf.2.2.2.2.2.2.2.2.2.1 rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.1) (TcpLayerTopCloseHelpers.ringWf_clear hwf.2.1)
      rfl rfl rfl rfl rfl rfl hdef0 hsound (le_refl _)
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL] at hR1 hAt hOT
    let ev1 : CallsEv Msg :=
      .host (.conn (slotRecordId i row0) ⟨some inc.pair, none, .entry (.received xR m)⟩)
    let ev2 : CallsEv Msg :=
      .queueReport (slotRecordId i row0) t .aborted
    refine ⟨.Done, afterR, harrive_of afterR htake, trivial, Or.inl ⟨[.clockTick t] ++ [ev1, ev2], ?_, ?_,
      ?_, (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using hR1 :
        TcpTopRel mem laws config key afterR (l ++ ([.clockTick t] ++ [ev1, ev2])) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · exact hAt event inStep at' time
    · intro recover
      simpa only [L, List.append_assoc] using hOT (onC recover)
  | nonProc act ceHon throttled hnone hact hrecvN hrowN hece hreply hthrottle =>
    subst hnone
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_ticked mem laws s1 net
      bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩ state hclk1
      hle quiet htw harr ⟨(close_state_ne state).1, (close_state_ne state).2.2.2⟩
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle row0 now1.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨hlim, hint, hcnt⟩ := challenge L _ inc hmatch
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hlim hint hcnt (fun ht => (hthrottle ht).2.2)
    have hon_of : row.agreed.stamps = conn.Stamps.On →
        TcpLayerTopDataGeneralRx.rxTsOn row0 = true := by
      intro hst
      show (match row.agreed.stamps with | .On => true | .Off => false) = true
      rw [hst]
    have hnss : row0.state ≠ .SynSent := fun h0 => by
      rcases state with h1 | h1 <;> (have h2 := h1.symm.trans h0; cases h2)
    have hts' : (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).agreed.stamps =
        conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ∧
          tc.lastRecordMs =
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).now.val -
              (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv_cold.ts_recent_at.val) ∧
          (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ≤
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv.next.val ∧
          (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv.edge.val -
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto row0
        (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t0 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔
        (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).ecn.ece_owed = true := by
      show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx]
      have hece2 : ece = (row.ecn.ece_owed || ceHon) := hece
      have hbeq : (act == .process) = false := by simpa using hne
      cases ceHon with
      | true => simp [hece2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
        rw [hece2, Bool.or_false]
        exact (hmatch.ecn_sync h4t0).2.2.2.1
    have hrep : ((TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
        (row.reports.pending || s.reports_owed)) = s.reports_owed := by
      show (row.reports.pending || (row.reports.pending || s.reports_owed)) = s.reports_owed
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : s.reports_owed with
        | true => rfl
        | false =>
          have := rel.host_queue.reports_owed_sound hro i row hslot
          rw [hp] at this; cases this
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (x := xN) (m := m)
      (s' := { s1 with
        clock := now1
        rows := rows_final
        reports_owed := (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
          (row.reports.pending || s1.reports_owed)
        advice_owed := row.retrans.negative_advice_owed || s1.advice_owed })
      (now := now1) (b := b)
      rel1b hR hRows hNb hDue hslot1b h4t0 (close_state_ne state).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hnow0 hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, TcpLayerTopDataGeneralRx.openRxWithThrottle,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨i, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by change now1.val = max now1.val now1.val; rw [Nat.max_self])
      rfl rfl rfl rfl rfl hrep hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      hrowN.challenge_le (Nat.le_refl _) (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
    obtain ⟨hR1, hAt, hOT⟩ := H
    let evN : CallsEv Msg :=
      .host (.conn (slotRecordId i row0) ⟨some inc.pair, none, .entry (.received xN m)⟩)
    let afterN : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
        (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    refine ⟨.Done, afterN, harrive_of afterN htake, trivial, Or.inl ⟨[.clockTick t] ++ [evN], ?_, ?_, ?_,
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using hR1 :
        TcpTopRel mem laws config key afterN (l ++ ([.clockTick t] ++ [evN])) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · rw [hL] at hAt
        exact hAt event inStep at' time
    · intro recover
      rw [hL] at hOT
      simpa only [L, List.append_assoc] using hOT (onC recover)
  | ackStage hverd hflags hact hstep _ =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, hnotgo, hgo_reply⟩ := hstep
    by_cases hstepGo : step = .Go
    · subst hstepGo
      have hnone := hgo_reply rfl
      subst hnone
      -- the processed row written back, and the Go machinery's output for it
      obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 s1b.rows i
      rw [hup.at_row] at erow'
      obtain rfl := TcpLayerArrive.ok_inj erow'
      obtain ⟨ecount', eread'⟩ := laws.rows.2.1 s1b.rows i row0 back' emut' final
      let s' : Tcp M Bf Rn Rw Ow := { s1b with
        rows := back' (some final)
        reports_owed := final.reports.pending || (row.reports.pending || s1.reports_owed)
        advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
      have hrep' : s'.reports_owed =
          (s1b.reports_owed || row0.reports.pending || final.reports.pending) := by
        change (final.reports.pending || (row.reports.pending || s.reports_owed)) =
          (s.reports_owed || row.reports.pending || final.reports.pending)
        cases final.reports.pending <;> cases row.reports.pending <;> cases s.reports_owed <;> rfl
      have hadv' : s'.advice_owed = s1b.advice_owed := hadvice
      have hclk' : s'.clock.val = (tcpHostForm config.receive_bytes key).clock L now1 := by
        rw [hL]; exact hnow1_t
      have hcnt' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1b.rows := ecount'
      have hother' : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1b.rows j := by
        intro j hj
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) j = _
        rw [eread']; simp only [hj, ↓reduceIte]
      have hat' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i = ok (some final) := by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) i = _
        rw [eread']; simp
      obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ := go (m := m) rel1b hR hRows hNb hDue hslot1b
        state hcs_eq hmatch env hnow0 hrecv hdec hseg rfl hrep hdisc hnc hce' hnet_pair hloc_a.symm
        hloc_port hrem_port (fun hr => absurd hr (by simp [arv, dgArrival]))
        hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hnd hact
        hgo hrun hclk' rfl rfl rfl rfl rfl hrep' hadv' rfl rfl hcnt' hother' hat'
      -- the host step
      have hb : tcpReading.below (downs h) (.record b) =
          .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
            ((TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process
              ceHon q samp).input m)) := by
        rw [hb_eq]
        exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
      obtain ⟨relS, atS, onS⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out rel1b hR
        hRows hNb hDue hslot1b h4t0 hcs_eq hmatch hb hout
        (by change now1.val = max now1.val now1.val; rw [Nat.max_self]) rfl rfl rfl rfl rfl hrep'
        hadv' rfl rfl hcnt' hother' hat'
      -- the take writes the same row back
      obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_ticked mem laws s1
        net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩
        state hclk1 hle quiet htw harr ⟨hout.not_closed, hout.not_listen⟩
      let after : Tcp M Bf Rn Rw Ow := { s1 with
        clock := now1
        rows := rows_final
        reports_owed := final.reports.pending || (row.reports.pending || s1.reports_owed)
        advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
      have hobs' : TcpObsEq mem after s' := by
        refine ⟨rfl, ?_, ?_⟩
        · rw [hcount, hcnt', ecount]
        · intro j
          by_cases hj : j = i
          · subst hj; rw [hrowF, hat']
          · rw [hotherF j hj, hother' j hj, hup.other j hj]
      let es : List (CallsEv Msg) := procEv (slotRecordId i row0) inc.pair
        (TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q
          samp) m :: rest
      have relA : TcpTopRel mem laws config key after (L ++ es) (h ++ [.below b]) :=
        tcpTopRel_of_obsEq hobs' relS
      refine ⟨.Done, after, harrive_of after htake, trivial, Or.inl ⟨[.clockTick t] ++ es, ?_, ?_, ?_,
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩
      · exact (by simpa only [L, List.append_assoc] using relA :
          TcpTopRel mem laws config key after (l ++ ([.clockTick t] ++ es)) (h ++ [.below b]))
      · intro event member at' time
        rcases List.mem_append.mp member with inClock | inStep
        · exact atC event inClock at' time
        · rw [hL] at atS
          exact atS event inStep at' time
      · intro recover
        rw [hL] at onS
        simpa only [L, List.append_assoc] using onS (onC recover)
    · -- the ACK check answered other than `Go`: on LAST-ACK, the ACK of our FIN
      have hU2 : row0.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
      have flight : row0.send.max.val - row0.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
      obtain ⟨ack', step', c2', hgo', hlift', -, inside⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) (runsLaw laws) row0 sg (runSack row decoded sg (dgCeBit dg))
          (runSackLen row decoded sg (dgCeBit dg)) env.state env.cold env.send_buf env.sacked env.iss_lo
          (Nat.lt_of_le_of_lt env.iss_le_una hU2) env.iss_le_una env.una_le_max (le_of_lt env.max_lim) hU2
          env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded flight
      rw [hgo] at hgo'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hgo')
      rw [hlift] at hlift'
      obtain rfl := Result.ok_injective hlift'
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, after⟩ := inside ⟨hlo, hhi⟩
      by_cases finished : (match row0.send.fin with
        | .Sent at' => decide ((if row0.send.una.val < ack.val then ack.val else row0.send.una.val) > at'.val)
        | _ => false) = true
      · rcases state with hcl | hla
        · exact absurd ((after.2 finished).2.1 hcl).1 hstepGo
        · have hclosed := (after.2 finished).2.2.1 hla
          have hfinal : final = { c2 with owes := c2.ack_owed || c2.owes } := (hnotgo hstepGo).2
          have hfinal_st : final.state = .Closed := by rw [hfinal]; exact hclosed.2.1
          have hrst_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by
            rw [← hfl]; exact hflags.1
          have hsyn_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := by
            rw [← hfl]; exact hflags.2.1
          have hack_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by
            rw [← hfl]; exact hflags.2.2
          obtain ⟨hmiss, hpass⟩ := lastAck_closed_run_checks
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            row0 sg bytes _ _ _ reply final hla hrun hrst_f hfinal_st env.next_lim htext
          have hfin_at : ∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧
              at'.val < (if row.send.una.val < ack.val then ack.val else row.send.una.val) := by
            have hfa : (match row.send.fin with
                | .Sent at' =>
                  decide ((if row.send.una.val < ack.val then ack.val else row.send.una.val) > at'.val)
                | _ => false) = true := finished
            cases hf : row.send.fin with
            | Sent at' => rw [hf] at hfa; exact ⟨at', rfl, of_decide_eq_true hfa⟩
            | None => rw [hf] at hfa; simp at hfa
            | Queued => rw [hf] at hfa; simp at hfa
          refine TcpLayerTopCloseArriveClosingLastAck.lastAck_fin_acked now b rel selected hla quiet ?_
            (log hla)
          intro dg' src' dst' net' bytes' decoded' sg' harr'
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := decodedArrival_unique harrival harr'
          exact ⟨hrst_f, hmiss, hpass, hsyn_f, hack_f, ack, reply, final, hlift, ⟨hlo, hhi⟩, hfin_at,
            hrun⟩
      · exact absurd (after.1 (Bool.eq_false_iff.mpr finished)).1 hstepGo

#print axioms close_arrival_quiet

/-- `close_arrival_quiet` on a CLOSING row. -/
theorem closing_arrival_quiet {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (go : CloseGoStep)
    (offers : row.send.una = row.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (crossing : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      ∀ x : Rx, x.seg.header.flags.syn = true → crossingSynAck inc.proto x = false)
    (challenge : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val) :
    ArriveObl mem laws config key s l h now b :=
  close_arrival_quiet now b rel selected (.inl state) quiet go offers crossing challenge
    (fun hla => absurd (state.symm.trans hla) (by intro h0; cases h0))

#print axioms closing_arrival_quiet

end TcpLayerTopCloseArriveClosingArms
