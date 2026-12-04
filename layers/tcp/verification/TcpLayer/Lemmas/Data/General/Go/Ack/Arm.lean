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
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.Idle
/-! # TcpLayerTopDataGeneralGo: AckKeep through the text stage and the reset paths -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

namespace TcpLayerTopDataGeneralGo

section TextArm

open TcpLayerArrive (ok_inj bind_ok_inv)

variable {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What the steps of `arrive_text` other than `text_taken` keep of the
delayed-ACK bookkeeping: the timers, the count of segments not yet
acknowledged, the clock, the delay and the state. -/
structure AckKeep (c c' : conn.Conn B E) : Prop where
  timers : c'.timers = c.timers
  unacknowledged : c'.recv.unacknowledged = c.recv.unacknowledged
  now : c'.now = c.now
  ack_delay_ms : c'.ack_delay_ms = c.ack_delay_ms
  state : c'.state = c.state

omit iR iM eR eM in

theorem AckKeep.refl (c : conn.Conn B E) : AckKeep c c := ⟨rfl, rfl, rfl, rfl, rfl⟩

omit iR iM eR eM in

theorem AckKeep.trans {c1 c2 c3 : conn.Conn B E} (h1 : AckKeep c1 c2) (h2 : AckKeep c2 c3) :
    AckKeep c1 c3 where
  timers := h2.timers.trans h1.timers
  unacknowledged := h2.unacknowledged.trans h1.unacknowledged
  now := h2.now.trans h1.now
  ack_delay_ms := h2.ack_delay_ms.trans h1.ack_delay_ms
  state := h2.state.trans h1.state

theorem refresh_ack {c c' : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') :
    AckKeep c c' ∧ c'.ack_owed = c.ack_owed ∧ c'.recv.next = c.recv.next := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM c c' h
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem note_urgent_ack {c c' : conn.Conn B E} {seg : arrive.Seg} {base : U64}
    (h : arrive.Conn.note_urgent iR iM eR eM c seg base = ok c') :
    AckKeep c c' ∧ c'.ack_owed = c.ack_owed ∧ c'.recv.next = c.recv.next := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨h1, h2, h3⟩ := refresh_ack iR iM eR eM h
      exact ⟨⟨h1.1, h1.2, h1.3, h1.4, h1.5⟩, h2, h3⟩
    · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem write_uncovered_ack {c c' : conn.Conn B E} {pos : U64} {data : Slice U8}
    (h : arrive.Conn.write_uncovered iR iM eR eM c pos data = ok c') :
    AckKeep c c' ∧ c'.ack_owed = c.ack_owed := by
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
    rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem record_sack_recent_ack {c c' : conn.Conn B E} {s e : U64}
    (h : arrive.Conn.record_sack_recent iR iM eR eM c s e = ok c') :
    AckKeep c c' ∧ c'.ack_owed = c.ack_owed ∧ c'.recv.next = c.recv.next := by
  unfold arrive.Conn.record_sack_recent at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem hold_early_ack {c c' : conn.Conn B E} {at_ text : Usize} {bytes : Slice U8}
    {pos : U64}
    (h : arrive.Conn.hold_early iR iM eR eM c at_ text bytes pos = ok c') :
    AckKeep c c' ∧ c'.ack_owed = true ∧ c'.recv.next = c.recv.next := by
  unfold arrive.Conn.hold_early at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  iterate 2 (obtain ⟨_, -, h⟩ := bind_ok_inv h)
  split at h
  · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨o, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases o with
      | none => rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        have h1 := record_sack_recent_ack iR iM eR eM hc1
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        have h2 := refresh_ack iR iM eR eM h
        exact ⟨⟨h2.1.1.trans h1.1.1, h2.1.2.trans h1.1.2, h2.1.3.trans h1.1.3, h2.1.4.trans h1.1.4,
          h2.1.5.trans h1.1.5⟩, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      have h1 := write_uncovered_ack iR iM eR eM hc1
      have hn1 : c1.recv.next = c.recv.next :=
        (TcpLayerArrive.write_uncovered_frame iR iM eR eM _ c1 _ _ hc1).1
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨incarnation, recoveryExit, settings, owes, changed, now, bound, reset, generation, reports,
          reopen, sacked, sendBuffer, recvBuffer, early, added⟩, hadded, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have fields : incarnation.timers = c1.timers ∧
          incarnation.recv.unacknowledged = c1.recv.unacknowledged ∧ now = c1.now ∧
          settings.ack_delay_ms = c1.ack_delay_ms ∧ incarnation.state = c1.state ∧
          incarnation.ack_owed = c1.ack_owed ∧ incarnation.recv.next = c1.recv.next := by
        split at hadded
        · obtain ⟨evicted, hevicted, hadded⟩ := bind_ok_inv hadded
          obtain ⟨⟨_, _⟩, -, hadded⟩ := bind_ok_inv hadded
          simp only [uncurry_apply_pair] at hadded
          unfold arrive.Conn.evict_highest_run at hevicted
          iterate 3 (obtain ⟨_, -, hevicted⟩ := bind_ok_inv hevicted)
          split at hevicted <;> cases ok_inj hevicted <;> cases ok_inj hadded <;>
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases ok_inj hadded
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := h1
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fields
      cases added with
      | none =>
        rw [← ok_inj h]
        exact ⟨⟨f1.trans a1, f2.trans a2, f3.trans a3, f4.trans a4, f5.trans a5⟩,
          f6.trans a6, f7.trans hn1⟩
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        obtain ⟨⟨b1, b2, b3, b4, b5⟩, b6, b7⟩ := record_sack_recent_ack iR iM eR eM hc2
        obtain ⟨⟨d1, d2, d3, d4, d5⟩, d6, d7⟩ := refresh_ack iR iM eR eM h
        exact ⟨⟨d1.trans (b1.trans (f1.trans a1)), d2.trans (b2.trans (f2.trans a2)),
          d3.trans (b3.trans (f3.trans a3)), d4.trans (b4.trans (f4.trans a4)),
          d5.trans (b5.trans (f5.trans a5))⟩, d6.trans (b6.trans (f6.trans a6)),
          d7.trans (b7.trans (f7.trans hn1))⟩

private theorem reached_loop_nondecrease (rows : Slice assemble.Run) (len : Usize) :
    ∀ (fuel : Nat) (cur : U64) (gone : Usize) (last : U64) (used : Usize),
      len.val - gone.val ≤ fuel →
      assemble.reached_loop rows len cur gone = ok (last, used) → cur.val ≤ last.val := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur gone last used remaining run
    have done : ¬ gone < len := fun before => by
      have : gone.val < len.val := before
      omega
    unfold assemble.reached_loop at run
    simp only [done, ↓reduceIte] at run
    rw [← (Prod.mk.inj (ok_inj run)).1]
  | succ fuel ih =>
    intro cur gone last used remaining run
    unfold assemble.reached_loop at run
    split at run
    · rename_i before
      obtain ⟨row, -, run⟩ := bind_ok_inv run
      split at run
      · rw [← (Prod.mk.inj (ok_inj run)).1]
      · obtain ⟨next, hn, run⟩ := bind_ok_inv run
        obtain ⟨gone', hg, run⟩ := bind_ok_inv run
        have step : cur.val ≤ next.val := by
          split at hn
          · rename_i greater
            rw [← ok_inj hn]
            exact Nat.le_of_lt greater
          · rw [← ok_inj hn]
        have more : len.val - gone'.val ≤ fuel := by
          have := TcpLayerArrive.add_ok gone 1#usize gone' hg
          have : (1#usize).val = 1 := rfl
          have : gone.val < len.val := before
          omega
        exact step.trans (ih next gone' last used more run)
    · rw [← (Prod.mk.inj (ok_inj run)).1]

private theorem reached_nondecrease {runs runs' : assemble.Runs E} {next last : U64}
    (run : assemble.Runs.reached eR eM runs next = ok (last, runs')) : next.val ≤ last.val := by
  unfold assemble.Runs.reached at run
  obtain ⟨⟨_, _⟩, -, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨⟨cursor, _⟩, _⟩, hcursor, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  rw [← (Prod.mk.inj (ok_inj run)).1]
  unfold assemble.reached at hcursor
  obtain ⟨⟨last', used⟩, hlp, hcursor⟩ := bind_ok_inv hcursor
  simp only [uncurry_apply_pair] at hcursor
  obtain ⟨⟨_, _⟩, -, hcursor⟩ := bind_ok_inv hcursor
  simp only [uncurry_apply_pair] at hcursor
  rw [← (Prod.mk.inj (Prod.mk.inj (ok_inj hcursor)).1).1]
  exact reached_loop_nondecrease _ _ _ _ _ last' used (Nat.le_refl _) hlp

/-- `join_early_held` and the delayed ACK: it owes an ACK and keeps the ACK bookkeeping, unless the
held runs reach the kept FIN (`KeptFin`), which `arrive_fin` takes and leaves the state
(`TcpLayerTopCloseArriveTextSpec.arrive_fin_fresh`); `stay` excludes that join: no FIN kept, or the
row (open, before the peer's FIN, edge within `LIMIT`) keeps its state. -/
theorem join_early_held_ack {c c' : conn.Conn B E}
    (h : arrive.Conn.join_early_held iR iM eR eM c = ok c')
    (stay : ¬ TcpLayerArrive.KeptFin c ∨
      ((c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) ∧ c.recv.fin = false ∧
        c.recv.edge.val ≤ seq.LIMIT.val ∧ c'.state = c.state)) :
    AckKeep c c' ∧ c'.ack_owed = true := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨last, runs⟩, hr, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨row, hrow, h⟩ := bind_ok_inv h
  have fields : AckKeep c row ∧ row.ack_owed = true ∧
      row.recv_cold.early_fin = c.recv_cold.early_fin ∧ row.recv.edge = c.recv.edge ∧
      row.recv.fin = c.recv.fin ∧ row.recv.next.val ≤ last.val := by
    split at hrow
    · simp only [lift, bind_ok] at hrow
      iterate 2 (obtain ⟨_, -, hrow⟩ := bind_ok_inv hrow)
      obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ row hrow
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
    · rw [← ok_inj hrow]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, reached_nondecrease eR eM hr⟩
  split at h
  · rename_i detected
    simp only [Bool.and_eq_true, decide_eq_true_eq, fields.2.2.1, fields.2.2.2.1] at detected
    have marker : last = c.incarnation.recv_cold.early_fin := detected.1
    have edge : last.val < c.incarnation.recv.edge.val := detected.2
    rcases stay with noKept | ⟨open_, fresh, edgeLim, same⟩
    · rw [marker] at edge
      exact False.elim (noKept ⟨by rw [← marker]; exact reached_nondecrease eR eM hr, edge⟩)
    · have rowState := fields.1.state
      have bound : row.recv.next.val < seq.LIMIT.val :=
        Nat.lt_of_le_of_lt fields.2.2.2.2.2 (Nat.lt_of_lt_of_le edge edgeLim)
      have moved := (TcpLayerTopCloseArriveTextSpec.arrive_fin_fresh iR iM eR eM
        (by rw [rowState]; exact open_) (fields.2.2.2.2.1.trans fresh) bound h).2.2
      exact False.elim (moved (same.trans rowState.symm))
  · rw [← ok_inj h]
    exact ⟨fields.1, fields.2.1⟩

/-- `text_taken` (RFC 9293 section 3.8.6.3, RFC 5681 section 4.2): it counts
the segment, owes an ACK now when the delay is zero or a segment was already
unacknowledged, else arms the delayed-ACK timer at `now + ack_delay_ms`
(capped below FAR) when it is not running. -/
theorem text_taken_arm {c d : conn.Conn B E}
    (h : arrive.Conn.text_taken iR iM eR eM c = ok d) :
    d.now = c.now ∧ d.ack_delay_ms = c.ack_delay_ms ∧ d.state = c.state ∧
    d.recv.next = c.recv.next ∧
    (c.ack_owed = true → d.ack_owed = true) ∧
    (d.timers.ack = c.timers.ack ∨
      (c.timers.ack = seq.FAR ∧ d.timers.ack ≠ seq.FAR ∧
        d.timers.ack.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
    0 < d.recv.unacknowledged.val ∧
    (0 < c.recv.unacknowledged.val → d.ack_owed = true) ∧
    (d.ack_owed = true ∨ d.timers.ack ≠ seq.FAR) := by
  obtain ⟨ao, unack, ackT, w, hd, hun, hao, hdue, -, hnew⟩ :=
    TcpLayerTopHandshakeSynRecvSpecs.text_taken_spec iR iM eR eM c
  have himm : 0 < c.recv.unacknowledged.val → d.ack_owed = true := by
    intro hpos
    unfold arrive.Conn.text_taken at h
    simp only [lift, bind_ok] at h
    split at h
    · rw [← ok_inj h]
    · rename_i hcond
      exfalso
      apply hcond
      have hv := sat_add_u8_val c.recv.unacknowledged 1#u8
      have h1 : (1#u8).val = 1 := rfl
      have hmax : U8.max = 255 := by scalar_tac
      have hge : core.num.U8.saturating_add c.recv.unacknowledged 1#u8 >= 2#u8 := by
        show (2#u8).val ≤ (core.num.U8.saturating_add c.recv.unacknowledged 1#u8).val
        rw [hv, h1, hmax]
        have h2 : (2#u8).val = 2 := rfl
        rw [h2]; omega
      simp [hge]
  rw [h] at hd
  obtain rfl := ok_inj hd
  refine ⟨rfl, rfl, rfl, rfl, hao, ?_, ?_, himm, ?_⟩
  · by_cases hq : ackT = c.timers.ack
    · exact Or.inl hq
    · exact Or.inr (hnew hq)
  · show 0 < unack.val
    rw [hun]
    have : U8.max = 255 := by scalar_tac
    omega
  · rcases hdue with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1

/-- `take_text` and the delayed ACK: it keeps the clock, the delay and the
state; an ACK owed stays owed; the delayed-ACK timer stays or, when it was
not running, is armed at `now + ack_delay_ms`; a running timer still has an
unacknowledged segment; and when RCV.NXT moves, an ACK is owed or the timer
was armed (`text_taken`, or `join_early_held`, or `hold_early`). `hU` is
`RowMatchesInc.ack_timer_unacked` of the row it starts from. -/
theorem take_text_arm {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    {pos : U64} {w : Bool}
    (stay : ¬ TcpLayerArrive.KeptFin c ∨
      ((c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) ∧ c.recv.fin = false ∧
        c.recv.edge.val ≤ seq.LIMIT.val ∧ c'.state = c.state))
    (hU : c.timers.ack ≠ seq.FAR → 0 < c.recv.unacknowledged.val)
    (h : arrive.Conn.take_text iR iM eR eM c seg bytes pos = ok (w, c')) :
    c'.now = c.now ∧ c'.ack_delay_ms = c.ack_delay_ms ∧ c'.state = c.state ∧
    (c.ack_owed = true → c'.ack_owed = true) ∧
    (c'.timers.ack = c.timers.ack ∨
      (c.timers.ack = seq.FAR ∧ c'.timers.ack ≠ seq.FAR ∧
        c'.timers.ack.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
    (c'.timers.ack ≠ seq.FAR → 0 < c'.recv.unacknowledged.val) ∧
    (c'.recv.next ≠ c.recv.next → c'.ack_owed = true ∨ c'.timers.ack ≠ c.timers.ack) := by
  unfold arrive.Conn.take_text at h
  split at h
  · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7⟩ := hold_early_ack iR iM eR eM hc1
    rw [← (Prod.mk.inj (ok_inj h)).2]
    refine ⟨a3, a4, a5, fun _ => a6, Or.inl (by rw [a1]), ?_, fun hn => absurd a7 hn⟩
    intro hne; rw [a2]; rw [a1] at hne; exact hU hne
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2]
      exact ⟨rfl, rfl, rfl, fun _ => rfl, Or.inl rfl, hU, fun hn => absurd rfl hn⟩
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨c1, _⟩, hc1, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨c2', hc2', h'⟩ := bind_ok_inv h
      have takenState : c'.state = c1.state := by
        rw [← (Prod.mk.inj (ok_inj h')).2]
        exact (text_taken_arm iR iM eR eM hc2').2.2.1
      have h1 : AckKeep c c1 ∧ (c.ack_owed = true → c1.ack_owed = true) := by
        split at hc1
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨_, _⟩, -, hc1⟩ := bind_ok_inv hc1
          simp only [uncurry_apply_pair] at hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, id⟩
        · iterate 4 (obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1)
          obtain ⟨c2, hc2, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := write_uncovered_ack iR iM eR eM hc2
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨next, hnext, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c3, hc3, hc1⟩ := bind_ok_inv hc1
          have h3 : AckKeep c c3 ∧ (c.ack_owed = true → c3.ack_owed = true) := by
            split at hc3
            · rw [← ok_inj hc3]
              exact ⟨⟨a1, a2, a3, a4, a5⟩, fun hh => by rw [← hh]; exact a6⟩
            · have frame := TcpLayerArrive.write_uncovered_frame iR iM eR eM _ c2 _ _ hc2
              have cold := TcpLayerArrive.write_uncovered_recv_cold iR iM eR eM _ c2 _ _ hc2
              have nextLower : c.recv.next.val ≤ next.val := by
                have sum := TcpLayerArrive.add_ok _ _ _ hnext
                change next.val = c2.recv.next.val + _ at sum
                have cursor : c2.recv.next = c.recv.next := frame.1
                rw [cursor] at sum
                omega
              have c1eq : c1 = c3 := by
                rw [← (Prod.mk.inj (ok_inj hc1)).1]
              have stay2 : ¬ TcpLayerArrive.KeptFin { c2 with incarnation.recv.next := next } ∨
                  (({ c2 with incarnation.recv.next := next } : conn.Conn B E).state = .Established ∨
                    ({ c2 with incarnation.recv.next := next } : conn.Conn B E).state = .FinWait1 ∨
                    ({ c2 with incarnation.recv.next := next } : conn.Conn B E).state = .FinWait2) ∧
                  ({ c2 with incarnation.recv.next := next } : conn.Conn B E).recv.fin = false ∧
                  ({ c2 with incarnation.recv.next := next } : conn.Conn B E).recv.edge.val ≤
                    seq.LIMIT.val ∧
                  c3.state = ({ c2 with incarnation.recv.next := next } : conn.Conn B E).state := by
                have edge : c2.recv.edge = c.recv.edge := frame.2.2.2.1
                have state2 : c2.state = c.state := frame.2.2.2.2
                have fin2 : c2.recv.fin = c.recv.fin := frame.2.2.1
                rcases stay with noKept | ⟨open_, fresh, edgeLim, same⟩
                · refine Or.inl ?_
                  rintro ⟨lower, upper⟩
                  apply noKept
                  change c2.recv_cold = c.recv_cold at cold
                  change next.val ≤ c2.recv_cold.early_fin.val at lower
                  change c2.recv_cold.early_fin.val < c2.recv.edge.val at upper
                  rw [cold] at lower
                  rw [cold, edge] at upper
                  exact ⟨nextLower.trans lower, upper⟩
                · refine Or.inr ⟨?_, ?_, ?_, ?_⟩
                  · show c2.state = _ ∨ c2.state = _ ∨ c2.state = _
                    rw [state2]; exact open_
                  · show c2.recv.fin = false
                    rw [fin2]; exact fresh
                  · show c2.recv.edge.val ≤ _
                    rw [edge]; exact edgeLim
                  · show c3.state = c2.state
                    rw [state2, ← c1eq, ← takenState]; exact same
              obtain ⟨joined, owed⟩ := join_early_held_ack iR iM eR eM hc3 stay2
              exact ⟨AckKeep.trans ⟨a1, a2, a3, a4, a5⟩ ⟨joined.1, joined.2, joined.3, joined.4, joined.5⟩, fun _ => owed⟩
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact h3
      rw [← (Prod.mk.inj (ok_inj h')).2]
      obtain ⟨t1, t2, t3, -, t5, t6, t7, t8, t9⟩ := text_taken_arm iR iM eR eM hc2'
      obtain ⟨⟨k1, k2, k3, k4, k5⟩, k6⟩ := h1
      have ek : c1.timers.ack = c.timers.ack := by rw [k1]
      refine ⟨t1.trans k3, t2.trans k4, t3.trans k5, fun hh => t5 (k6 hh), ?_,
        fun _ => t7, ?_⟩
      · rcases t6 with e | ⟨e1, e2, e3⟩
        · exact Or.inl (e.trans ek)
        · refine Or.inr ⟨by rw [← ek]; exact e1, e2, ?_⟩
          rw [e3]; show min (c1.now.val + c1.ack_delay_ms.val) _ = _; rw [k3, k4]
      · intro _
        by_cases hf : c.timers.ack = seq.FAR
        · rcases t9 with e | e
          · exact Or.inl e
          · exact Or.inr (by rw [hf]; exact e)
        · exact Or.inl (t8 (by show 0 < c1.recv.unacknowledged.val; rw [k2]; exact hU hf))

/-- `reset` on a row outside SYN-RECEIVED closes it (RFC 9293 section
3.10.7.4: the connection is aborted; no saved TIME-WAIT and no LISTEN to
return to). `reset` reads the state only to tell SYN-RECEIVED apart. -/
theorem reset_closed_of_ne {c d : conn.Conn B E} (hst : c.state ≠ .SynReceived)
    (h : arrive.Conn.reset iR iM eR eM c = ok d) : d.state = .Closed := by
  have hst' : c.incarnation.state ≠ .SynReceived := hst
  have e := TcpLayerArrive.reset_state iR iM eR eM c d h
  change d.incarnation.state = .Closed
  rw [e]
  unfold TcpLayerArrive.resetStateAfter
  split
  · exfalso; apply hst'; assumption
  · exfalso; apply hst'; assumption
  · rfl

/-- `reset` on an ESTABLISHED row closes it (`reset_closed_of_ne`). -/
theorem reset_closed {c d : conn.Conn B E} (hst : c.state = .Established)
    (h : arrive.Conn.reset iR iM eR eM c = ok d) : d.state = .Closed :=
  reset_closed_of_ne iR iM eR eM (by rw [hst]; intro h; cases h) h

/-- `reset` leaves no row ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2: CLOSED, LISTEN or a restored
TIME-WAIT (`TcpLayerArrive.resetStateAfter`). -/
theorem reset_not_open {c d : conn.Conn B E} (h : arrive.Conn.reset iR iM eR eM c = ok d) :
    ¬ (d.state = .Established ∨ d.state = .FinWait1 ∨ d.state = .FinWait2) := by
  have e := TcpLayerArrive.reset_state iR iM eR eM c d h
  have notOpen : ∀ st : conn.State, (st = .Closed ∨ st = .Listen ∨ st = .TimeWait) →
      ¬ (st = .Established ∨ st = .FinWait1 ∨ st = .FinWait2) := by
    rintro st (rfl | rfl | rfl) (h0 | h0 | h0) <;> cases h0
  have restored : ∀ o : Option conn.Incarnation,
      (o.map (fun saved => TcpLayerTier1.restoredTimeWaitState saved c.now)).getD .Closed = .Closed ∨
      (o.map (fun saved => TcpLayerTier1.restoredTimeWaitState saved c.now)).getD .Closed =
        .Listen ∨
      (o.map (fun saved => TcpLayerTier1.restoredTimeWaitState saved c.now)).getD .Closed =
        .TimeWait := by
    intro o
    cases o with
    | none => exact Or.inl rfl
    | some sv =>
      simp only [Option.map_some, Option.getD_some]
      unfold TcpLayerTier1.restoredTimeWaitState
      split
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
  change ¬ (d.incarnation.state = _ ∨ d.incarnation.state = _ ∨ d.incarnation.state = _)
  rw [e]
  apply notOpen
  unfold TcpLayerArrive.resetStateAfter
  dsimp only
  split
  · split
    · exact restored _
    · exact Or.inr (Or.inl rfl)
  · split
    · exact restored _
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- `arrive_text` and the delayed ACK on a row in a state that takes text
(ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2: `arrive_text`'s state match) and a
segment without FIN that does not close the row: the facts of `take_text_arm`
(`note_urgent` and the text stage's other branches keep the bookkeeping;
an ACK owed stays owed). -/
theorem arrive_text_arm_open {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (stay : ¬ TcpLayerArrive.KeptFin c ∨
      (c.recv.fin = false ∧ c.recv.edge.val ≤ seq.LIMIT.val ∧ c'.state = c.state))
    (hfinF : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = false)
    (hU : c.timers.ack ≠ seq.FAR → 0 < c.recv.unacknowledged.val)
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c')
    (hst' : c'.state ≠ .Closed) :
    c'.now = c.now ∧ c'.ack_delay_ms = c.ack_delay_ms ∧
    (c.ack_owed = true → c'.ack_owed = true) ∧
    (c'.timers.ack = c.timers.ack ∨
      (c.timers.ack = seq.FAR ∧ c'.timers.ack ≠ seq.FAR ∧
        c'.timers.ack.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
    (c'.timers.ack ≠ seq.FAR → 0 < c'.recv.unacknowledged.val) ∧
    (c'.recv.next ≠ c.recv.next → c'.ack_owed = true ∨ c'.timers.ack ≠ c.timers.ack) := by
  have hne : c.state ≠ .SynReceived := by
    rcases hst with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨s0, tt⟩, hsb, h⟩ := bind_ok_inv h
  obtain ⟨rfl, rfl⟩ : s0 = c.incarnation.state ∧ tt = true := by
    rcases hst with e | e | e <;> change c.incarnation.state = _ at e <;> rw [e] at hsb <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsb) <;> exact ⟨e.symm, rfl⟩
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have h1 : AckKeep c c1 ∧ c1.ack_owed = c.ack_owed ∧ c1.recv.next = c.recv.next := by
    split at hc1
    · obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7⟩ := note_urgent_ack iR iM eR eM hc1
      exact ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7⟩
    · rw [← ok_inj hc1]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, k6, k7⟩ := h1
  have k1' : c1.timers.ack = c.timers.ack := by rw [k1]
  have hU1 : c1.timers.ack ≠ seq.FAR → 0 < c1.recv.unacknowledged.val := by
    rw [k1', k2]; exact hU
  have noStage : ¬ TcpLayerArrive.KeptFin c → ¬ TcpLayerArrive.KeptFin c1 := by
    intro noKept
    split at hc1
    · have edge := (TcpLayerArrive.note_urgent_frame iR iM eR eM _ c1 _ _ hc1).2.1
      have marker := TcpLayerArrive.note_urgent_early_fin iR iM eR eM _ c1 _ _ hc1
      unfold TcpLayerArrive.KeptFin at *
      change c1.incarnation.recv.next = c.incarnation.recv.next at k7
      rw [k7, edge, marker]
      exact noKept
    · rw [← ok_inj hc1]
      exact noKept
  obtain ⟨⟨c2, _⟩, hc2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  -- The row the text stage leaves is the row `arrive_text` returns, or `reset` of it.
  have tailState : c'.state = c2.state ∨
      ¬ (c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .FinWait2) := by
    obtain ⟨bf, hbf, h⟩ := bind_ok_inv h
    rw [TcpLayerArrive.has_fin, hfinF] at hbf
    obtain rfl := ok_inj hbf
    obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hc3
    obtain rfl := ok_inj hc3
    split at h
    · exact Or.inr (reset_not_open iR iM eR eM h)
    · rw [← ok_inj h]; exact Or.inl rfl
  have k8 : c1.recv.fin = c.recv.fin ∧ c1.recv.edge = c.recv.edge := by
    split at hc1
    · have frame := TcpLayerArrive.note_urgent_frame iR iM eR eM _ c1 _ _ hc1
      exact ⟨frame.2.2.2.2.1, frame.2.1⟩
    · rw [← ok_inj hc1]; exact ⟨rfl, rfl⟩
  have stage1 : ¬ TcpLayerArrive.KeptFin c1 ∨
      ((c1.state = .Established ∨ c1.state = .FinWait1 ∨ c1.state = .FinWait2) ∧ c1.recv.fin = false ∧
        c1.recv.edge.val ≤ seq.LIMIT.val ∧ c2.state = c1.state) := by
    rcases stay with noKept | ⟨fresh, edgeLim, same⟩
    · exact Or.inl (noStage noKept)
    · refine Or.inr ⟨by rw [k5]; exact hst, by rw [k8.1]; exact fresh,
        by rw [k8.2]; exact edgeLim, ?_⟩
      rcases tailState with e | e
      · rw [← e, same, k5]
      · exact absurd (by rw [same]; exact hst) e
  have h2 : c2.now = c1.now ∧ c2.ack_delay_ms = c1.ack_delay_ms ∧
      (c1.ack_owed = true → c2.ack_owed = true) ∧
      (c2.timers.ack = c1.timers.ack ∨
        (c1.timers.ack = seq.FAR ∧ c2.timers.ack ≠ seq.FAR ∧
          c2.timers.ack.val = min (c1.now.val + c1.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
      (c2.timers.ack ≠ seq.FAR → 0 < c2.recv.unacknowledged.val) ∧
      (c2.recv.next ≠ c1.recv.next → c2.ack_owed = true ∨ c2.timers.ack ≠ c1.timers.ack) ∧
      c2.state = c1.state := by
    split at hc2
    · obtain ⟨_, -, hc2⟩ := bind_ok_inv hc2
      split at hc2
      · obtain ⟨⟨_, c3⟩, hc3, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := take_text_arm iR iM eR eM (by
          rcases stage1 with n | ⟨a, b, d, e⟩
          · exact Or.inl n
          · exact Or.inr ⟨a, b, d, by rw [(Prod.mk.inj (ok_inj hc2)).1]; exact e⟩) hU1 hc3
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨t1, t2, t4, t5, t6, t7, t3⟩
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]
        exact ⟨rfl, rfl, id, Or.inl rfl, hU1, fun hn => absurd rfl hn, rfl⟩
    · split at hc2
      · obtain ⟨⟨b2, _⟩, hb, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        have hmono : c1.ack_owed = true → b2 = true := by
          intro ha
          split at hb
          · obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hb); exact ha
          · obtain ⟨_, -, hb⟩ := bind_ok_inv hb
            obtain ⟨b5, hb5, hb⟩ := bind_ok_inv hb
            obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hb)
            split at hb5
            · exact (ok_inj hb5).symm
            · rw [← ok_inj hb5]; exact ha
        rw [← (Prod.mk.inj (ok_inj hc2)).1]
        exact ⟨rfl, rfl, hmono, Or.inl rfl, hU1, fun hn => absurd rfl hn, rfl⟩
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]
        exact ⟨rfl, rfl, id, Or.inl rfl, hU1, fun hn => absurd rfl hn, rfl⟩
  have h2st : c2.state = c1.state := h2.2.2.2.2.2.2
  obtain ⟨bf, hbf, h⟩ := bind_ok_inv h
  rw [TcpLayerArrive.has_fin, hfinF] at hbf
  obtain rfl := ok_inj hbf
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hc3
  obtain rfl := ok_inj hc3
  split at h
  · exfalso
    exact hst' (reset_closed_of_ne iR iM eR eM (by rw [h2st, k5]; exact hne) h)
  · rw [← ok_inj h]
    obtain ⟨t1, t2, t3, t4, t5, t6, -⟩ := h2
    refine ⟨t1.trans k3, t2.trans k4, fun hh => t3 (by rw [k6]; exact hh), ?_, t5, ?_⟩
    · rcases t4 with e | ⟨e1, e2, e3⟩
      · exact Or.inl (e.trans k1')
      · exact Or.inr ⟨by rw [← k1']; exact e1, e2, by rw [e3, k3, k4]⟩
    · intro hn
      rcases t6 (by rw [k7]; exact hn) with e | e
      · exact Or.inl e
      · exact Or.inr (by rw [← k1']; exact e)

/-- `arrive_text_arm_open` on an ESTABLISHED row that the run leaves
ESTABLISHED. -/
theorem arrive_text_arm {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (hst : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (stay : ¬ TcpLayerArrive.KeptFin c ∨ (c.recv.fin = false ∧ c.recv.edge.val ≤ seq.LIMIT.val))
    (hfinF : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = false)
    (hU : c.timers.ack ≠ seq.FAR → 0 < c.recv.unacknowledged.val)
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c')
    (hst' : c'.state = c.state) :
    c'.now = c.now ∧ c'.ack_delay_ms = c.ack_delay_ms ∧
    (c.ack_owed = true → c'.ack_owed = true) ∧
    (c'.timers.ack = c.timers.ack ∨
      (c.timers.ack = seq.FAR ∧ c'.timers.ack ≠ seq.FAR ∧
        c'.timers.ack.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
    (c'.timers.ack ≠ seq.FAR → 0 < c'.recv.unacknowledged.val) ∧
    (c'.recv.next ≠ c.recv.next → c'.ack_owed = true ∨ c'.timers.ack ≠ c.timers.ack) :=
  arrive_text_arm_open iR iM eR eM hst
    (stay.imp id (fun ⟨fresh, edgeLim⟩ => ⟨fresh, edgeLim, hst'⟩)) hfinF hU h
    (by rw [hst']; rcases hst with e | e | e <;> rw [e] <;> intro hh <;> cases hh)

end TextArm

end TcpLayerTopDataGeneralGo
