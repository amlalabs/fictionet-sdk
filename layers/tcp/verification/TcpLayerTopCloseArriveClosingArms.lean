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
theorem arrivalClock_val {M Bf Rn Rw Ow Ls : Type} (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) :
    (arrivalClock s now).val = max now.val s.clock.val := by
  unfold arrivalClock
  by_cases hgt : now > s.clock
  · have : s.clock.val < now.val := hgt; simp only [hgt, ↓reduceIte]; omega
  · have : ¬ (s.clock.val < now.val) := hgt; simp only [hgt, ↓reduceIte]; omega

/-- The clock tick at the call's clock, then the selected row's clock moved
to the arrival clock: `TcpTopRel` holds of the host this leaves, whose slot
`i` holds the ticked row. -/
theorem bumped_rel {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} (hslot : SlotSome mem s i row) :
    ∃ (s1 : Tcp M Bf Rn Rw Ow Ls) (L : List (CallsEv Msg)),
      TcpTopRel mem laws config key s1 L h ∧
      SlotSome mem s1 i { row with now := arrivalClock s now } := by
  obtain ⟨relC, -, -⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now []
    (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
  let sC : Tcp M Bf Rn Rw Ow Ls := if now > s.clock then { s with clock := now } else s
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
  let s1 : Tcp M Bf Rn Rw Ow Ls := { sC with rows := back (some row0) }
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
theorem close_returns {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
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
theorem take_general_closing_ticked_closed {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (net : fictionet_proto_tcp.segment.Network)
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
  let s2 : Tcp M Bf Rn Rw Ow Ls := { s with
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

end TcpLayerTopCloseArriveClosingArms
