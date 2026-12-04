import TcpLayer.Lemmas.Data.General.Proc.Host
import TcpLayer.Lemmas.Data.General.Go.TakesText
import TcpLayer.Lemmas.Data.General.Classify.Run
import TcpLayer.Lemmas.Data.General.OpenBranch
import TcpLayer.Lemmas.Data.General.Go.Text.Open
import TcpLayer.Lemmas.Data.General.Go.Text.Recv
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.Arrive.Ack
import TcpLayer.Lemmas.Data.Proc.Burst
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.User.Helpers
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Handshake.Reclaim
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Data.Arrive.Prep
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Specs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Handshake.StatusSet.RowStep
import TcpLayer.Lemmas.Calls
import TcpLayer.Lemmas.Close.Arrive.Untaken
import TcpLayer.Lemmas.Data.General.Go.Text.Zero
import TcpLayer.Lemmas.Data.General.Go.Text.Bounds
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Close.Arrive.PeerFin.GoRow.Walk
/-! # TcpLayerTopDataGeneralGo: the Timestamps frame through the text stage (tsKeep) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

namespace TcpLayerTopDataGeneralGo

section TextTsFrame

open TcpLayerArrive (ok_inj bind_ok_inv)

variable {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The Timestamps receive state the text stage keeps: when TS.Recent was
recorded, TS.Recent itself and Last.ACK.sent (RFC 7323 section 4.3). -/
abbrev tsKeep (c : conn.Conn B E) :=
  (c.recv_cold.ts_recent_at, c.ts_recent, c.last_ack_sent)

private theorem refresh_ts_at {c c' : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') :
    tsKeep c' = tsKeep c ∧ c'.reopen = c.reopen := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM c c' h
  exact ⟨rfl, rfl⟩

private theorem arm_idle_ts_at {c c' : conn.Conn B E} (h : alive.Conn.arm_idle iR iM eR eM c = ok c') :
    tsKeep c' = tsKeep c ∧ c'.reopen = c.reopen := by
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h]; exact ⟨rfl, rfl⟩

theorem note_urgent_ts_at {c c' : conn.Conn B E} {seg : arrive.Seg} {base : U64}
    (h : arrive.Conn.note_urgent iR iM eR eM c seg base = ok c') :
    tsKeep c' = tsKeep c ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      have h2 := refresh_ts_at iR iM eR eM h
      exact ⟨h2.1, h2.2⟩
    · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl⟩

private theorem write_uncovered_ts_at {c c' : conn.Conn B E} {pos : U64} {data : Slice U8}
    (h : arrive.Conn.write_uncovered iR iM eR eM c pos data = ok c') :
    tsKeep c' = tsKeep c ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.write_uncovered at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl⟩

private theorem record_sack_recent_ts_at {c c' : conn.Conn B E} {s e : U64}
    (h : arrive.Conn.record_sack_recent iR iM eR eM c s e = ok c') :
    tsKeep c' = tsKeep c ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.record_sack_recent at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl⟩

private theorem hold_early_ts_at {c c' : conn.Conn B E} {at_ text : Usize} {bytes : Slice U8}
    {pos : U64}
    (h : arrive.Conn.hold_early iR iM eR eM c at_ text bytes pos = ok c') :
    tsKeep c' = tsKeep c ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.hold_early at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  iterate 2 (obtain ⟨_, -, h⟩ := bind_ok_inv h)
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨o, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases o with
      | none => rw [← ok_inj h]; exact ⟨rfl, rfl⟩
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        have h1 := record_sack_recent_ts_at iR iM eR eM hc1
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        have h2 := refresh_ts_at iR iM eR eM h
        exact ⟨h2.1.trans (by rw [h1.1]), h2.2.trans (by rw [h1.2])⟩
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      have h1 := write_uncovered_ts_at iR iM eR eM hc1
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨incarnation, recoveryExit, settings, owes, changed, now, bound, reset, generation, reports,
          reopen, sacked, sendBuffer, recvBuffer, early, added⟩, hadded, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have fields : (incarnation.recv_cold.ts_recent_at, incarnation.ts_recent,
          incarnation.last_ack_sent) = tsKeep c1 ∧ reopen = c1.reopen := by
        split at hadded
        · obtain ⟨evicted, hevicted, hadded⟩ := bind_ok_inv hadded
          obtain ⟨⟨_, _⟩, -, hadded⟩ := bind_ok_inv hadded
          simp only [uncurry_apply_pair] at hadded
          unfold arrive.Conn.evict_highest_run at hevicted
          iterate 3 (obtain ⟨_, -, hevicted⟩ := bind_ok_inv hevicted)
          split at hevicted <;> cases ok_inj hevicted <;> cases ok_inj hadded <;> exact ⟨rfl, rfl⟩
        · cases ok_inj hadded
          exact ⟨rfl, rfl⟩
      cases added with
      | none =>
        rw [← ok_inj h]
        exact ⟨fields.1.trans h1.1, fields.2.trans h1.2⟩
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        have h2 := record_sack_recent_ts_at iR iM eR eM hc2
        have h3 := refresh_ts_at iR iM eR eM h
        exact ⟨h3.1.trans (h2.1.trans (fields.1.trans h1.1)),
          h3.2.trans (h2.2.trans (fields.2.trans h1.2))⟩

private theorem text_taken_ts_at {c c' : conn.Conn B E}
    (h : arrive.Conn.text_taken iR iM eR eM c = ok c') :
    tsKeep c' = tsKeep c ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.text_taken at h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · unfold arrive.Conn.text_taken_delayed at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
    · split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        unfold conn.Conn.set_ack at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        rw [← ok_inj h]; exact ⟨rfl, rfl⟩
      · rw [← ok_inj h]; exact ⟨rfl, rfl⟩

theorem arrive_fin_ts_at {c c' : conn.Conn B E}
    (h : arrive.Conn.arrive_fin iR iM eR eM c = ok c') :
    tsKeep c' = tsKeep c ∧
      c'.reopen.from_tw = c.reopen.from_tw := by
  have hetw : ∀ (x y : conn.Conn B E) (t : U64), conn.Conn.enter_time_wait iR iM eR eM x t = ok y →
      tsKeep y = tsKeep x ∧ y.reopen.from_tw = x.reopen.from_tw := by
    intro x y t hx
    unfold conn.Conn.enter_time_wait at hx
    obtain ⟨_, -, hx⟩ := bind_ok_inv hx
    simp only [lift, bind_ok] at hx
    obtain ⟨_, -, hx⟩ := bind_ok_inv hx
    obtain ⟨_, -, hx⟩ := bind_ok_inv hx
    rw [← ok_inj hx]; exact ⟨rfl, rfl⟩
  unfold arrive.Conn.arrive_fin at h
  split at h
  · obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      have h1 := hetw _ c1 _ hc1
      rw [← ok_inj h]; exact h1
    · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    obtain ⟨_, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ hc1
    rw [hm] at h
    cases hst : c.state <;> simp only [hst] at h
    all_goals first
      | (rw [← ok_inj h]; exact ⟨rfl, rfl⟩)
      | (have h1 := hetw _ c' _ h; exact h1)
      | (obtain ⟨_, -, h⟩ := bind_ok_inv h
         split at h
         · have h1 := arm_idle_ts_at iR iM eR eM h; exact ⟨h1.1, by rw [h1.2]⟩
         · rw [← ok_inj h]; exact ⟨rfl, rfl⟩)
      | (obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
         simp only [uncurry_apply_pair] at h
         split at h
         · have h1 := hetw _ c' _ h; exact h1
         · obtain ⟨_, -, h⟩ := bind_ok_inv h
           split at h
           · have h1 := arm_idle_ts_at iR iM eR eM h; exact ⟨h1.1, by rw [h1.2]⟩
           · rw [← ok_inj h]; exact ⟨rfl, rfl⟩)

private theorem join_early_held_ts_at {c c' : conn.Conn B E}
    (h : arrive.Conn.join_early_held iR iM eR eM c = ok c') :
    tsKeep c' = tsKeep c := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨row, hrow, h⟩ := bind_ok_inv h
  have previous : tsKeep row = tsKeep c := by
    split at hrow
    · simp only [lift, bind_ok] at hrow
      iterate 2 (obtain ⟨_, -, hrow⟩ := bind_ok_inv hrow)
      exact (refresh_ts_at iR iM eR eM hrow).1
    · rw [← ok_inj hrow]
  split at h
  · exact (arrive_fin_ts_at iR iM eR eM h).1.trans previous
  · rw [← ok_inj h]; exact previous

theorem take_text_ts_at {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    {pos : U64} {w : Bool}
    (h : arrive.Conn.take_text iR iM eR eM c seg bytes pos = ok (w, c')) :
    tsKeep c' = tsKeep c := by
  unfold arrive.Conn.take_text at h
  split at h
  · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    have h1 := hold_early_ts_at iR iM eR eM hc1
    rw [← (Prod.mk.inj (ok_inj h)).2]; exact h1.1
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2]
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨c1, _⟩, hc1, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have h1 : tsKeep c1 = tsKeep c := by
        split at hc1
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨_, _⟩, -, hc1⟩ := bind_ok_inv hc1
          simp only [uncurry_apply_pair] at hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          rw [← (Prod.mk.inj (ok_inj hc1)).1]
        · iterate 4 (obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1)
          obtain ⟨c2, hc2, hc1⟩ := bind_ok_inv hc1
          have h2 := write_uncovered_ts_at iR iM eR eM hc2
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c3, hc3, hc1⟩ := bind_ok_inv hc1
          have h3 : tsKeep c3 = tsKeep c2 := by
            split at hc3
            · rw [← ok_inj hc3]
            · have joined := join_early_held_ts_at iR iM eR eM hc3
              exact joined
          rw [← (Prod.mk.inj (ok_inj hc1)).1]
          exact h3.trans h2.1
      obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
      have h2 := text_taken_ts_at iR iM eR eM hc2
      rw [← (Prod.mk.inj (ok_inj h)).2]
      exact h2.1.trans h1

private theorem arrive_text_tsKeep {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c') :
    (c'.state = .TimeWait ∨ c'.state = .Closed) ∨ tsKeep c' = tsKeep c := by
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have h1 : tsKeep c1 = tsKeep c := by
    split at hc1
    · exact (note_urgent_ts_at iR iM eR eM hc1).1
    · rw [← ok_inj hc1]
  obtain ⟨⟨c2, _⟩, hc2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have h2 : tsKeep c2 = tsKeep c1 := by
    split at hc2
    · obtain ⟨_, -, hc2⟩ := bind_ok_inv hc2
      split at hc2
      · obtain ⟨⟨_, c3⟩, hc3, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        have h3 := take_text_ts_at iR iM eR eM hc3
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact h3
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]
    · split at hc2
      · obtain ⟨⟨_, _⟩, -, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        rw [← (Prod.mk.inj (ok_inj hc2)).1]
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  have h3 : tsKeep c3 = tsKeep c2 := by
    split at hc3
    · split at hc3
      · exact (arrive_fin_ts_at iR iM eR eM hc3).1
      · rw [← ok_inj hc3]
    · split at hc3
      · obtain ⟨_, -, hc3⟩ := bind_ok_inv hc3
        rcases TcpLayerTier1.hold_fin_cases iR iM eR eM _ _ _ hc3 with eq | ⟨_, _, eq, _, _⟩ |
          ⟨_, _, -, eq, _⟩ <;> rw [eq]
      · rw [← ok_inj hc3]
  split at h
  · unfold arrive.Conn.reset at h
    obtain ⟨⟨state, synReceived⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair, TcpLayerTier1.reopen_has_saved_eq, bind_ok] at h
    split at h
    · rename_i restoring
      simp only [Bool.and_eq_true] at restoring
      obtain ⟨saved, selected⟩ := Option.isSome_iff_exists.mp restoring.2
      have restored := TcpLayerTier1.restore_time_wait_at_state iR iM eR eM
        { c3 with incarnation.state := state } c' c3.now saved selected h
      left
      change c'.incarnation.state = .TimeWait ∨ c'.incarnation.state = .Closed
      rw [restored]
      unfold TcpLayerTier1.restoredTimeWaitState
      split <;> simp
    · right
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
      have h4 : tsKeep c4 = tsKeep c3 := by
        split at hc4
        · obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨listening, hListen, hc4⟩ := bind_ok_inv hc4
          have hListenTs : tsKeep listening = tsKeep c3 := by
            unfold arrive.Conn.listen_again at hListen
            obtain ⟨_, -, hListen⟩ := bind_ok_inv hListen
            obtain ⟨_, -, hListen⟩ := bind_ok_inv hListen
            obtain ⟨_, -, hListen⟩ := bind_ok_inv hListen
            simp only [lift, bind_ok] at hListen
            rw [← ok_inj hListen]
          split at hc4
          · simp only [lift, bind_ok] at hc4
            rw [← ok_inj hc4]
            exact hListenTs
          · rw [← ok_inj hc4]
            exact hListenTs
        · obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨c_cl, hc_cl, hc4⟩ := bind_ok_inv hc4
          have hcl : tsKeep c_cl = tsKeep c3 := by
            unfold arrive.Conn.close_row at hc_cl
            obtain ⟨_, -, hc_cl⟩ := bind_ok_inv hc_cl
            simp only [lift, bind_ok] at hc_cl
            obtain ⟨⟨_, _⟩, -, hc_cl⟩ := bind_ok_inv hc_cl
            rw [← ok_inj hc_cl]
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          rw [← ok_inj hc4]; exact hcl
      obtain ⟨c5, hc5, h⟩ := bind_ok_inv h
      have h5 := refresh_ts_at iR iM eR eM hc5
      rw [← ok_inj h]
      exact h5.1.trans (h4.trans (h3.trans (h2.trans h1)))
  · right; rw [← ok_inj h]; exact h3.trans (h2.trans h1)

private theorem arrive_text_tsKeep_synced {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c')
    (hgood : TcpLayerTopCloseArrivePeerFinGoRow.Synced c.state = true) : tsKeep c' = tsKeep c := by
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨s0, _⟩, hst0, h⟩ := bind_ok_inv h
  have hs0 : s0 = c.incarnation.state := by
    cases hx : c.incarnation.state <;> simp only [hx] at hst0 <;>
      exact (Prod.mk.inj (ok_inj hst0)).1.symm
  subst hs0
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have h1 : tsKeep c1 = tsKeep c ∧ (TcpLayerTopCloseArrivePeerFinGoRow.Synced c.state = true → TcpLayerTopCloseArrivePeerFinGoRow.Synced c1.state = true) := by
    split at hc1
    · exact ⟨(note_urgent_ts_at iR iM eR eM hc1).1, (TcpLayerTopCloseArrivePeerFinGoRow.note_urgent_host iR iM eR eM hc1).2⟩
    · rw [← ok_inj hc1]; exact ⟨rfl, id⟩
  obtain ⟨⟨c2, _⟩, hc2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have h2 : tsKeep c2 = tsKeep c1 ∧ (TcpLayerTopCloseArrivePeerFinGoRow.Synced c1.state = true → TcpLayerTopCloseArrivePeerFinGoRow.Synced c2.state = true) := by
    split at hc2
    · obtain ⟨_, -, hc2⟩ := bind_ok_inv hc2
      split at hc2
      · obtain ⟨⟨_, c3⟩, hc3, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        have h3 := take_text_ts_at iR iM eR eM hc3
        have g3 := (TcpLayerTopCloseArrivePeerFinGoRow.take_text_host iR iM eR eM hc3).live
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨h3, g3⟩
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨rfl, id⟩
    · split at hc2
      · obtain ⟨⟨_, _⟩, -, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨rfl, id⟩
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨rfl, id⟩
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  have h3 : tsKeep c3 = tsKeep c2 ∧ (TcpLayerTopCloseArrivePeerFinGoRow.Synced c2.state = true → TcpLayerTopCloseArrivePeerFinGoRow.Synced c3.state = true) := by
    split at hc3
    · split at hc3
      · exact ⟨(arrive_fin_ts_at iR iM eR eM hc3).1, (TcpLayerTopCloseArrivePeerFinGoRow.arrive_fin_host iR iM eR eM hc3).live⟩
      · rw [← ok_inj hc3]; exact ⟨rfl, id⟩
    · split at hc3
      · obtain ⟨_, -, hc3⟩ := bind_ok_inv hc3
        rcases TcpLayerTier1.hold_fin_cases iR iM eR eM _ _ _ hc3 with eq | ⟨_, _, eq, _, _⟩ |
          ⟨_, _, -, eq, _⟩ <;> rw [eq] <;> exact ⟨rfl, id⟩
      · rw [← ok_inj hc3]; exact ⟨rfl, id⟩
  have live3 : TcpLayerTopCloseArrivePeerFinGoRow.Synced c3.state = true := h3.2 (h2.2 (h1.2 hgood))
  split at h
  · unfold arrive.Conn.reset at h
    obtain ⟨⟨state, synReceived⟩, hsr, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair, TcpLayerTier1.reopen_has_saved_eq, bind_ok] at h
    split at h
    · rename_i restoring
      exfalso
      have hns : c3.incarnation.state ≠ .SynReceived := (TcpLayerTopCloseArrivePeerFinGoRow.synced_ne live3).2.2
      have hsr0 : synReceived = false := by
        cases hx : c3.incarnation.state <;> simp only [hx] at hsr <;>
          first | exact (Prod.mk.inj (ok_inj hsr)).2.symm | exact absurd hx hns
      simp [hsr0] at restoring
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
      have h4 : tsKeep c4 = tsKeep c3 := by
        split at hc4
        · obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨listening, hListen, hc4⟩ := bind_ok_inv hc4
          have hListenTs : tsKeep listening = tsKeep c3 := by
            unfold arrive.Conn.listen_again at hListen
            obtain ⟨_, -, hListen⟩ := bind_ok_inv hListen
            obtain ⟨_, -, hListen⟩ := bind_ok_inv hListen
            obtain ⟨_, -, hListen⟩ := bind_ok_inv hListen
            simp only [lift, bind_ok] at hListen
            rw [← ok_inj hListen]
          split at hc4
          · simp only [lift, bind_ok] at hc4
            rw [← ok_inj hc4]
            exact hListenTs
          · rw [← ok_inj hc4]
            exact hListenTs
        · obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨c_cl, hc_cl, hc4⟩ := bind_ok_inv hc4
          have hcl : tsKeep c_cl = tsKeep c3 := by
            unfold arrive.Conn.close_row at hc_cl
            obtain ⟨_, -, hc_cl⟩ := bind_ok_inv hc_cl
            simp only [lift, bind_ok] at hc_cl
            obtain ⟨⟨_, _⟩, -, hc_cl⟩ := bind_ok_inv hc_cl
            rw [← ok_inj hc_cl]
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          rw [← ok_inj hc4]; exact hcl
      obtain ⟨c5, hc5, h⟩ := bind_ok_inv h
      have h5 := refresh_ts_at iR iM eR eM hc5
      rw [← ok_inj h]
      exact h5.1.trans (h4.trans (h3.1.trans (h2.1.trans h1.1)))
  · rw [← ok_inj h]; exact h3.1.trans (h2.1.trans h1.1)

/-- `arrive_text` from a synchronized row (ESTABLISHED through TIME-WAIT) keeps the Timestamps
receive state: the row before the closing RCV.NXT check stays synchronized, so `reset` never
takes its restore-TIME-WAIT branch (which needs SYN-RECEIVED), and its other branches keep the
fields as the rest of the text stage does. -/
theorem arrive_text_ts_at_synced {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c')
    (hgood : TcpLayerTopCloseArrivePeerFinGoRow.Synced c.state = true) :
    c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧
      c'.ts_recent = c.ts_recent ∧ c'.last_ack_sent = c.last_ack_sent := by
  have h' := arrive_text_tsKeep_synced iR iM eR eM h hgood
  have hp := Prod.mk.inj h'
  have hq := Prod.mk.inj hp.2
  exact ⟨hp.1, hq.1, hq.2⟩

/-- `arrive_text` keeps the Timestamps receive state (when TS.Recent was
recorded, TS.Recent and Last.ACK.sent) on a row that remains open.
A reset of a reopened connection restores the saved timestamps and leaves
the row in TIME-WAIT or closes it if the saved deadline expired. -/
theorem arrive_text_ts_at {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c') :
    (c'.state = .TimeWait ∨ c'.state = .Closed) ∨
      (c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧
      c'.ts_recent = c.ts_recent ∧ c'.last_ack_sent = c.last_ack_sent) := by
  rcases arrive_text_tsKeep iR iM eR eM h with h' | h'
  · exact Or.inl h'
  · have hp := Prod.mk.inj h'
    have hq := Prod.mk.inj hp.2
    exact Or.inr ⟨hp.1, hq.1, hq.2⟩

end TextTsFrame

end TcpLayerTopDataGeneralGo
