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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Handshake.Conn.Rst.Slots
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec

/-! # Phase 1 (`Handshake`): `RowsInv` after a bad ACK and its queued reset

`rowsInv_after`: across a `ConnRstStep` (the row in slot `at_` keeps every
field but `owes`, its record's last log `inc` becomes `inc2`, the one new
call-layer event adds only non-OPEN host events of that record), `RowsInv`
holds for the host, the logs and the event list after the step, given the
host's reading of the new logs (`hR'`) and the clock invariant after the step
(`hclk'`). Every other slot keeps its clauses; the changed slot keeps them from
before the step, with `RowMatchesInc` of `inc2` from the step.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralProcEvs TcpLayerTopDataRelOnTime
open TcpLayerTopHandshakeConnRstSlots

set_option autoImplicit false
set_option linter.unusedVariables false

namespace TcpLayerTopHandshakeConnRstRows

open TcpLayerArrive (ok_inj)

/-- A log that has not ended does not hand its record back to LISTEN. -/
theorem nextStart_ne_listen (c : Inc Msg) (hend : ended c.proto = false) :
    nextStart c.toConn ≠ .listen := by
  intro next
  cases last : c.proto.getLast? with
  | none => simp [nextStart, last] at next
  | some event =>
    cases event with
    | received received =>
      have action : received.d.action = .toListen := by
        by_contra other
        by_cases reopen : received.d.action = .reopen <;>
          simp [nextStart, last, other, reopen] at next
      obtain ⟨pre, shape⟩ := List.getLast?_eq_some_iff.mp last
      have live := hend
      rw [shape] at live
      unfold ended at live
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.any_append] at live
      simp [action] at live
    | closed time cause =>
      obtain ⟨pre, shape⟩ := List.getLast?_eq_some_iff.mp last
      have live := hend
      rw [shape, TcpLayerTopHandshakeReclaim.ended_snoc_closed] at live
      cases live
    | _ => simp [nextStart, last] at next

variable {M Bf Rn Rw Ow : Type}

theorem rowsInv_after {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {ev : CallsEv Msg} {tq : Nat} {at_ : Usize} {row : conn.Conn Bf Rn} {ow : Bool}
    {init : List (Inc Msg)} {inc inc2 : Inc Msg}
    (H : ConnRstStep mem laws s s' cs cs' l ev tq at_ row ow init inc inc2)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs')
    (hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ [ev])) :
    RowsInv mem laws config key s' cs' (l ++ [ev]) := by
  set nm := slotRecordId at_ row with hnm_def
  have hft := ft H
  have hinc_mem : inc ∈ cs nm := by rw [H.cs_nm]; simp
  have hrec_nm := hR.1 nm H.match0.in_names
  have hreop_clean' : ∀ nm0 ∈ names (toHostLog (l ++ [ev])), ∀ inc0 ∈ cs' nm0,
      ∀ y m0, (inc0.start = .reopened ∧
        inc0.carried.getLast? = some (.entry (.received y m0))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro nm0 hnm0 inc0 hinc0 y m0 hcar
    have hnm_l := (names_after H nm0).mp hnm0
    by_cases heq : nm0 = nm
    · subst heq
      rw [H.cs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hp | rfl
      · exact hRows.reopen_no_syn_data _ hnm_l inc0 (by rw [H.cs_nm]; exact List.mem_append_left _ hp)
          y m0 hcar
      · exact hRows.reopen_no_syn_data _ hnm_l inc hinc_mem y m0 (by rw [← H.start_eq, ← H.carried_eq]; exact hcar)
    · rw [H.cs'_other nm0 heq] at hinc0
      exact hRows.reopen_no_syn_data _ hnm_l inc0 hinc0 y m0 hcar
  have listenClean : ∀ nm0 ∈ names (toHostLog (l ++ [ev])), ∀ inc0 ∈ cs' nm0,
      nextStart inc0.toConn = .listen → proj (entries (startPrefix inc0.agreed inc0.log)) = [] := by
    intro nm0 named inc0 member next
    have oldNamed := (names_after H nm0).mp named
    by_cases same : nm0 = nm
    · subst nm0
      rw [H.cs'_nm, List.mem_append, List.mem_singleton] at member
      rcases member with previous | rfl
      · exact hRows.listen_start_clean nm oldNamed inc0
          (by rw [H.cs_nm]; exact List.mem_append_left _ previous) next
      · exact False.elim (nextStart_ne_listen _ H.match'.not_ended next)
    · rw [H.cs'_other nm0 same] at member
      exact hRows.listen_start_clean nm0 oldNamed inc0 member next
  refine
    { count_ok := ?_, gen_mono := ?_, cold_mask_sound := ?_, live_no_reset := ?_,
      live_no_close_report := ?_, est_fin_none := ?_, est_recv_fin := ?_, rx_shift_eq := ?_, retrans_limits_wf := ?_,
      syn_una_iss_sync := ?_, ts_offset_sync := ?_, receive_shift_sync := ?_,
      pre_sync_clean := ?_, send_max_le_buf := ?_, reopen_no_syn_data := hreop_clean',
      listen_start_clean := listenClean, all_syns_ws := ?_, slot_wf := ?_,
      closed_inc_ended := ?_, unique_tcb := ?_, unique_listen := ?_, reopen_saved_sync := ?_ }
  · obtain ⟨n, hc, hle⟩ := hRows.count_ok; exact ⟨n, by rw [H.count]; exact hc, hle⟩
  · intro i r0 g hs0 hnm
    have hnm_l := (names_after H _).mp hnm
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hRows.gen_mono i row g H.slot hnm_l
    · exact hRows.gen_mono i r0 g hs hnm_l
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hRows.cold_mask_sound i row H.slot
    · exact hRows.cold_mask_sound i r0 hs
  · intro i r0 hs0 hne0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hRows.live_no_reset i row H.slot hne0
    · exact hRows.live_no_reset i r0 hs hne0
  · intro i r0 hs0 hne0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hRows.live_no_close_report i row H.slot hne0
    · exact hRows.live_no_close_report i r0 hs hne0
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hRows.est_fin_none i row H.slot
    · exact hRows.est_fin_none i r0 hs
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hRows.est_recv_fin i row H.slot
    · exact hRows.est_recv_fin i r0 hs
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hRows.rx_shift_eq i row H.slot
    · exact hRows.rx_shift_eq i r0 hs
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hRows.retrans_limits_wf i row H.slot
    · exact hRows.retrans_limits_wf i r0 hs
  · intro i r0 hs0 hft0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hRows.syn_una_iss_sync i row H.slot hft0
    · exact hRows.syn_una_iss_sync i r0 hs hft0
  · intro i r0 hs0 hft0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hRows.ts_offset_sync i row H.slot hft0
    · exact hRows.ts_offset_sync i r0 hs hft0
  · intro i r0 hs0 hft0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hRows.receive_shift_sync i row H.slot hft0
    · exact hRows.receive_shift_sync i r0 hs hft0
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hRows.pre_sync_clean i row H.slot
    · exact hRows.pre_sync_clean i r0 hs
  · intro i r0 hs0 hft0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hRows.send_max_le_buf i row H.slot hft0
    · exact hRows.send_max_le_buf i r0 hs hft0
  · intro nm0 hnm0 inc0 hinc0 hcr
    have hnm_l := (names_after H nm0).mp hnm0
    by_cases heq : nm0 = nm
    · subst heq
      rw [H.cs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hp | rfl
      · exact hRows.all_syns_ws _ hnm_l inc0 (by rw [H.cs_nm]; exact List.mem_append_left _ hp) hcr
      · exact H.syns hcr
    · rw [H.cs'_other nm0 heq] at hinc0
      exact hRows.all_syns_ws _ hnm_l inc0 hinc0 hcr
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨hne_i, hs⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, -, -, hft0⟩ :=
        hRows.slot_wf i row H.slot
      refine { (hRows.slot_wf i row H.slot) with
          closed := fun hc => (not_closed H hc).elim
          listener := fun hl => (not_listen H hl).elim
          connected := fun _ => ?_ }
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
        f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, -, -, -, hg⟩ := hft0 hft
      exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
        f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, inc2, getLast_at H,
        rowMatchesInc_owes ow H.match', hg⟩
    · have hwf := hRows.slot_wf i r0 hs
      have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) :=
        H.cs'_other _ (other_id_ne i r0 hne_i)
      have hli := hwf.listener
      have hft0 := hwf.connected
      refine { hwf with
          listener := fun hl => ?_
          connected := fun hf => ?_ }
      · obtain ⟨hwk, inc0, hgl, hm0, hg⟩ := hli hl
        exact ⟨hwk, inc0, by rw [hcs_eq]; exact hgl, match_other H i r0 inc0 hne_i hm0, hg⟩
      · obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
          f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, inc0, hgl, hm0, hg⟩ := hft0 hf
        exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
          f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, inc0, by rw [hcs_eq]; exact hgl,
          match_other H i r0 inc0 hne_i hm0, hg⟩
  · intro nm0 hnm0 inc0 hinc0 hno
    have hnm_l := (names_after H nm0).mp hnm0
    have hinc_l : inc0 ∈ cs nm0 := by
      by_cases heq : nm0 = nm
      · subst heq
        rw [H.cs'_nm, List.mem_append, List.mem_singleton] at hinc0
        rcases hinc0 with hp | rfl
        · rw [H.cs_nm]; exact List.mem_append_left _ hp
        · exact absurd ⟨at_, { row with owes := ow }, slot_at H, fun hc => not_closed H hc, rfl,
            rowMatchesInc_owes ow H.match'⟩ hno
      · rw [H.cs'_other nm0 heq] at hinc0; exact hinc0
    have hno_l : ¬ ActiveRowOwns mem laws s l nm0 inc0 := by
      rintro ⟨i, r0, hs, hne0, hnm_i, hm0⟩
      by_cases hi : i = at_
      · subst i
        obtain ⟨_, _, _, hr1⟩ := hs; obtain ⟨_, _, _, hr0⟩ := H.slot
        rw [hr0] at hr1; have hr_eq := Option.some.inj (ok_inj hr1); subst hr_eq
        have hnm_eq : nm0 = nm := hnm_i.symm
        subst hnm_eq
        rw [H.cs'_nm, List.mem_append, List.mem_singleton] at hinc0
        rcases hinc0 with hp | rfl
        · have hlk := hrec_nm.2.1; rw [H.cs_nm] at hlk
          have hend_t := linked_init_ended hlk inc0 hp
          rw [hm0.not_ended] at hend_t; cases hend_t
        · exact hno ⟨at_, { row with owes := ow }, slot_at H, fun hc => not_closed H hc, rfl,
            rowMatchesInc_owes ow H.match'⟩
      · exact hno ⟨i, r0, ((slot_before H i r0 hs).resolve_left (fun h0 => hi h0.1)).2,
          hne0, hnm_i, by rw [← hnm_i]; exact match_other H i r0 inc0 hi (hnm_i ▸ hm0)⟩
    obtain ⟨hend, hunt, _⟩ := hRows.closed_inc_ended nm0 hnm_l inc0 hinc_l hno_l
    exact ⟨hend, hunt, closed_inc_ended_timed_of_rowsInv hclk' hR' hreop_clean' listenClean hnm0 hinc0 hend⟩
  · intro i j r1 r2 hne_ij hs1 hs2 hf1 hf2
    rcases slot_after H i r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
    · rcases slot_after H j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
      · exact absurd rfl hne_ij
      · exact hRows.unique_tcb i j row r2 hne_ij H.slot h2 hf1 hf2
    · rcases slot_after H j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
      · exact hRows.unique_tcb i j r1 row hne_ij h1 H.slot hf1 hf2
      · exact hRows.unique_tcb i j r1 r2 hne_ij h1 h2 hf1 hf2
  · intro i j r1 r2 hne_ij hs1 hs2 hl1 hl2
    rcases slot_after H i r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
    · exact (not_listen H hl1).elim
    · rcases slot_after H j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
      · exact (not_listen H hl2).elim
      · exact hRows.unique_listen i j r1 r2 hne_ij h1 h2 hl1 hl2
  · intro i r0 inc0 hact_i hftw
    rcases active_after H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨hne_i, hact0⟩
    · obtain ⟨state, start, saved, pre, prev, savedRow, oldHistory, body, bodySeat⟩ :=
        hRows.reopen_saved_sync i row inc (active_before H) hftw
      have hinit : init = pre ++ [prev] := by
        have h0 : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by
          rw [← H.cs_nm, oldHistory]; simp
        exact List.append_cancel_right h0
      refine ⟨state, H.start_eq.trans start, saved, pre, prev, savedRow, ?_, ?_, by reopen_seat bodySeat⟩
      · show cs' (slotRecordId i row) = pre ++ [prev, inc0]
        rw [H.cs'_nm, hinit]; simp
      · unfold TcpLayerTopTimersTickSlot.ReopenBody at body ⊢
        dsimp only at body ⊢
        rw [H.pair_eq]
        repeat (refine ⟨body.1, ?_⟩; replace body := body.2)
        obtain ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl, _⟩ :=
          H.match'.settings_sync
        exact ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl,
          body.2.2.2.2.2.2.2.2.2⟩
    · obtain ⟨state, start, saved, pre, prev, savedRow, oldHistory, body, bodySeat⟩ :=
        hRows.reopen_saved_sync i r0 inc0 hact0 hftw
      exact ⟨state, start, saved, pre, prev, savedRow,
        by rw [H.cs'_other _ (other_id_ne i r0 hne_i)]; exact oldHistory, body, bodySeat⟩

end TcpLayerTopHandshakeConnRstRows
