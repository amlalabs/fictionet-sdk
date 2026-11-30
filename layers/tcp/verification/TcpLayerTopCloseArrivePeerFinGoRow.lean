import TcpLayerTopCloseArrivePeerFin
import TcpLayerTopDataGeneralOpenBranch
import TcpLayerTopCloseArriveAckSyncSpecSync
import TcpLayerTopCloseArriveTextSpecHoldFinMask
import TcpLayerTopCloseArriveSpec
import TcpLayerTopDataGeneralClassify
import TcpLayerTier1
import TcpLayerArrive

/-! # The processed row of a peer `<FIN>` on an open data row: host fields (`TcpLayerTopCloseArrivePeerFinGoRow`)

RFC 9293 section 3.10.7.4. On an ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 or
CLOSE-WAIT row whose ACK check (`arrive_ack_with`) answered `Go`, the rest of
`arrive_open_general_with` runs `arrive_text`, which takes the text, holds or
takes the FIN (`arrive_fin`: CLOSE-WAIT, CLOSING or TIME-WAIT), and resets the
row only when RCV.NXT reaches `seq.LIMIT`. This module reads, from the
translated code, the fields of the processed row `c'` that
`TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs` names besides `ProcRowOk`:
its generation, ends, clock, negative-advice flag and deferred cold-mask bit
are the old row's, and its state is neither CLOSED nor LISTEN.

* `HostStep`: `TextHostFrame` plus "a synchronized state stays synchronized"
  (`Synced`: ESTABLISHED through TIME-WAIT) plus "the queued reports are kept".
* One `HostStep` lemma per callee of `arrive_text`, each a walk through the
  translated body: `refresh_host`, `arm_idle_host`, `enter_time_wait_host`,
  `write_uncovered_host`, `record_sack_recent_host`,
  `hold_early_host`, `text_taken_host`, `arrive_fin_host`,
  `join_early_held_host`, `take_text_host`; `note_urgent_host` (the urgent
  report) keeps the host fields and the state only.
* `arrive_text_host`: `arrive_text` from a synchronized row keeps the host
  fields and a synchronized state, given that the final RCV.NXT is below
  `seq.LIMIT` (then the closing `reset` did not run: `reset` keeps RCV.NXT);
  its reports are `note_urgent`'s on an URG segment that it takes, the input
  row's otherwise.
* `peerFin_go_host`: the whole run past the ACK check, through the ACK stage
  (`arrive_ack_with_sync_total_spec`) and `aogw_ack_with_text`.
* `peerFin_go_row_fields`: the same, stated as `PeerFinGoInputs` states its
  host conjuncts.

Named inputs of `peerFin_go_host`: the checks before the ACK stage passed
(`missingStamp c sg = false`, `ChecksPass`), and the processed row's RCV.NXT
is below `seq.LIMIT` (a `slot_wf` clause of `ProcRowOk`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveTextSpec (TextHostFrame)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopCloseArrivePeerFinGoRow

open TcpLayerArrive (ok_inj bind_ok_inv)

/-- The synchronized states after the handshake: ESTABLISHED through TIME-WAIT. -/
def Synced : conn.State → Bool
  | .Established | .FinWait1 | .FinWait2 | .CloseWait | .Closing | .LastAck | .TimeWait => true
  | _ => false

theorem synced_ne {s : conn.State} (h : Synced s = true) :
    s ≠ .Closed ∧ s ≠ .Listen ∧ s ≠ .SynReceived := by
  cases s <;> simp_all [Synced]

theorem synced_of_open {s : conn.State} (h : IsOpenDataState s) : Synced s = true := by
  cases s <;> simp_all [IsOpenDataState, Synced]

/-- A step that keeps the host fields, a synchronized state and the queued reports. -/
structure HostStep {B E : Type} (c d : conn.Conn B E) : Prop where
  host : TextHostFrame c d
  live : Synced c.state = true → Synced d.state = true
  reports : d.reports = c.reports

theorem HostStep.trans {B E : Type} {a b c : conn.Conn B E}
    (first : HostStep a b) (second : HostStep b c) : HostStep a c :=
  ⟨first.host.trans second.host, fun g => second.live (first.live g),
    second.reports.trans first.reports⟩

/-- A step from a row `x` read back to a row `c` with the same host fields. -/
theorem HostStep.back {B E : Type} {c x d : conn.Conn B E} (h : HostStep x d)
    (hx : TextHostFrame c x) (hs : Synced c.state = true → Synced x.state = true)
    (hr : x.reports = c.reports := by rfl) :
    HostStep c d :=
  ⟨hx.trans h.host, fun g => h.live (hs g), h.reports.trans hr⟩

/-- A step whose result is synchronized whatever its input. -/
theorem HostStep.ending {B E : Type} {c x d : conn.Conn B E} (h : HostStep x d)
    (hd : Synced d.state = true) (hx : TextHostFrame c x)
    (hr : x.reports = c.reports := by rfl) : HostStep c d :=
  ⟨hx.trans h.host, fun _ => hd, h.reports.trans hr⟩

section Walk

variable {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem refresh_host {c c' : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') : HostStep c c' := by
  obtain ⟨cm, run, deferred, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM c
  rw [run] at h
  obtain rfl := ok_inj h
  exact ⟨⟨rfl, rfl, rfl, rfl, deferred⟩, fun g => g, rfl⟩

theorem arm_idle_host {c c' : conn.Conn B E}
    (h : alive.Conn.arm_idle iR iM eR eM c = ok c') : HostStep c c' := by
  have hs := (TcpLayerArrive.arm_idle_frame iR iM eR eM c c' h).2.1
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  iterate 6 (obtain ⟨_, -, h⟩ := bind_ok_inv h)
  obtain rfl := ok_inj h
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => (congrArg Synced hs).trans g, rfl⟩

theorem enter_time_wait_host {c c' : conn.Conn B E} {t : U64}
    (h : conn.Conn.enter_time_wait iR iM eR eM c t = ok c') :
    HostStep c c' ∧ Synced c'.state = true := by
  obtain ⟨tm, run, -⟩ := TcpLayerTopCloseArriveSpec.enter_time_wait_spec iR iM eR eM c t
  rw [run] at h
  obtain rfl := ok_inj h
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl, rfl⟩, rfl⟩

/-- `note_urgent` keeps the host fields and the state; it is the one callee of
`arrive_text` that may queue a report (the urgent one), so it is not a `HostStep`. -/
theorem note_urgent_host {c c' : conn.Conn B E} {seg : arrive.Seg} {base : U64}
    (h : arrive.Conn.note_urgent iR iM eR eM c seg base = ok c') :
    TextHostFrame c c' ∧ (Synced c.state = true → Synced c'.state = true) := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      have h1 := refresh_host iR iM eR eM h
      refine ⟨TcpLayerTopCloseArriveTextSpec.TextHostFrame.trans ?_ h1.host, h1.live⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
  · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩

theorem write_uncovered_host {c c' : conn.Conn B E} {pos : U64} {data : Slice U8}
    (h : arrive.Conn.write_uncovered iR iM eR eM c pos data = ok c') : HostStep c c' := by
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
    rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩
  · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩

theorem record_sack_recent_host {c c' : conn.Conn B E} {s e : U64}
    (h : arrive.Conn.record_sack_recent iR iM eR eM c s e = ok c') : HostStep c c' := by
  unfold arrive.Conn.record_sack_recent at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩

theorem hold_early_host {c c' : conn.Conn B E} {at_ text : Usize} {bytes : Slice U8}
    {pos : U64}
    (h : arrive.Conn.hold_early iR iM eR eM c at_ text bytes pos = ok c') : HostStep c c' := by
  unfold arrive.Conn.hold_early at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  iterate 2 (obtain ⟨_, -, h⟩ := bind_ok_inv h)
  split at h
  · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨o, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases o with
      | none => rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        have h1 := record_sack_recent_host iR iM eR eM hc1
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        have h2 := refresh_host iR iM eR eM h
        have h1' : HostStep c c1 := by
          refine HostStep.back h1 ?_ ?_
          · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          · exact fun g => g
        refine h1'.trans (HostStep.back h2 ?_ ?_)
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · exact fun g => g
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      have h1 := write_uncovered_host iR iM eR eM hc1
      have h1' : HostStep c c1 := by
        refine HostStep.back h1 ?_ ?_
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · exact fun g => g
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨incarnation, recoveryExit, settings, owes, changed, now, bound, reset, generation, reports,
          reopen, sacked, sendBuffer, recvBuffer, early, added⟩, hadded, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have fields : generation = c1.generation ∧ incarnation.ends = c1.ends ∧ now = c1.now ∧
          incarnation.retrans.negative_advice_owed = c1.retrans.negative_advice_owed ∧
          (incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
            (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          incarnation.state = c1.state ∧ reports = c1.reports := by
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
      obtain ⟨fGen, fEnds, fNow, fAdvice, fDeferred, fState, fReports⟩ := fields
      cases added with
      | none =>
        rw [← ok_inj h]
        refine h1'.trans ⟨⟨fGen, fEnds, fNow, fAdvice, fDeferred⟩, ?_, fReports⟩
        exact fun g => (congrArg Synced fState).trans g
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        have h2 := record_sack_recent_host iR iM eR eM hc2
        have h3 := refresh_host iR iM eR eM h
        refine h1'.trans (HostStep.back (h2.trans h3) ?_ ?_ ?_)
        · exact ⟨fGen, fEnds, fNow, fAdvice, fDeferred⟩
        · exact fun g => (congrArg Synced fState).trans g
        · exact fReports

theorem text_taken_host {c c' : conn.Conn B E}
    (h : arrive.Conn.text_taken iR iM eR eM c = ok c') : HostStep c c' := by
  unfold arrive.Conn.text_taken at h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩
  · unfold arrive.Conn.text_taken_delayed at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩
    · split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        unfold conn.Conn.set_ack at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩
      · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩

/-- The idle re-arm after a state change in `arrive_fin`: `idle_on`, then
`arm_idle` when the idle timers are on. -/
theorem idle_arm_host {x c' : conn.Conn B E}
    (h : (do
      let b ← alive.Conn.idle_on iR iM eR eM x
      if b then alive.Conn.arm_idle iR iM eR eM x else ok x) = ok c')
    (hx : Synced x.state = true) : HostStep x c' ∧ Synced c'.state = true := by
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · have h2 := arm_idle_host iR iM eR eM h
    have hs := (TcpLayerArrive.arm_idle_frame iR iM eR eM _ _ h).2.1
    exact ⟨h2, (congrArg Synced hs).trans hx⟩
  · rw [← ok_inj h]; exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩, hx⟩

theorem arrive_fin_host {c c' : conn.Conn B E}
    (h : arrive.Conn.arrive_fin iR iM eR eM c = ok c') : HostStep c c' := by
  unfold arrive.Conn.arrive_fin at h
  split at h
  · obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
    have hs : s = c.incarnation.state := by
      cases hx : c.incarnation.state <;> simp only [hx] at hsb <;>
        exact (Prod.mk.inj (ok_inj hsb)).1.symm
    subst hs
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      obtain ⟨h1, g1⟩ := enter_time_wait_host iR iM eR eM hc1
      rw [← ok_inj h]
      refine (HostStep.ending h1 g1 ?_).trans ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    have h1 : HostStep c c1 := by
      refine HostStep.back (refresh_host iR iM eR eM hc1) ?_ ?_
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact fun g => g
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ hc1
    cases hst : c.state <;> simp only [hst] at h
    · rw [← ok_inj h]
      exact ⟨h1.host.trans ⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => absurd g (by rw [hst]; decide), h1.reports⟩
    · rw [← ok_inj h]
      exact ⟨h1.host.trans ⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => absurd g (by rw [hst]; decide), h1.reports⟩
    · rw [← ok_inj h]
      exact ⟨h1.host.trans ⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => absurd g (by rw [hst]; decide), h1.reports⟩
    · obtain ⟨h2, g2⟩ := idle_arm_host iR iM eR eM h rfl
      refine h1.trans (HostStep.ending h2 g2 ?_)
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨h2, g2⟩ := idle_arm_host iR iM eR eM h rfl
      refine h1.trans (HostStep.ending h2 g2 ?_)
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      split at h
      · obtain ⟨h2, g2⟩ := enter_time_wait_host iR iM eR eM h
        refine h1.trans (HostStep.ending h2 g2 ?_)
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨h2, g2⟩ := idle_arm_host iR iM eR eM h rfl
        refine h1.trans (HostStep.ending h2 g2 ?_)
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨h2, g2⟩ := enter_time_wait_host iR iM eR eM h
      refine h1.trans (HostStep.ending h2 g2 ?_)
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj h]; exact h1.trans ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl, rfl⟩
    · rw [← ok_inj h]; exact h1.trans ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl, rfl⟩
    · rw [← ok_inj h]; exact h1.trans ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl, rfl⟩
    · rw [← ok_inj h]; exact h1.trans ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl, rfl⟩

theorem join_early_held_host {c c' : conn.Conn B E}
    (h : arrive.Conn.join_early_held iR iM eR eM c = ok c') : HostStep c c' := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨row, hrow, h⟩ := bind_ok_inv h
  have previous : HostStep c row := by
    split at hrow
    · simp only [lift, bind_ok] at hrow
      iterate 2 (obtain ⟨_, -, hrow⟩ := bind_ok_inv hrow)
      refine HostStep.back (refresh_host iR iM eR eM hrow) ?_ ?_
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact fun g => g
    · rw [← ok_inj hrow]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩
  split at h
  · exact previous.trans (arrive_fin_host iR iM eR eM h)
  · rw [← ok_inj h]; exact previous

theorem take_text_host {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    {pos : U64} {w : Bool}
    (h : arrive.Conn.take_text iR iM eR eM c seg bytes pos = ok (w, c')) : HostStep c c' := by
  unfold arrive.Conn.take_text at h
  split at h
  · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    have h1 := hold_early_host iR iM eR eM hc1
    rw [← (Prod.mk.inj (ok_inj h)).2]; exact h1
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨c1, _⟩, hc1, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have h1 : HostStep c c1 := by
        split at hc1
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨_, _⟩, -, hc1⟩ := bind_ok_inv hc1
          simp only [uncurry_apply_pair] at hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩
        · iterate 4 (obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1)
          obtain ⟨c2, hc2, hc1⟩ := bind_ok_inv hc1
          have h2 := write_uncovered_host iR iM eR eM hc2
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c3, hc3, hc1⟩ := bind_ok_inv hc1
          have h3 : HostStep c2 c3 := by
            split at hc3
            · rw [← ok_inj hc3]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩
            · refine HostStep.back (join_early_held_host iR iM eR eM hc3) ?_ ?_
              · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
              · exact fun g => g
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact h2.trans h3
      obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
      have h2 := text_taken_host iR iM eR eM hc2
      rw [← (Prod.mk.inj (ok_inj h)).2]
      refine h1.trans (HostStep.back h2 ?_ ?_)
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact fun g => g

/-- **`arrive_text` keeps the host fields** of a synchronized row, and its
state synchronized, when the final RCV.NXT is below `seq.LIMIT` (the closing
`reset`, which keeps RCV.NXT, did not run). Its reports are the ones
`note_urgent` leaves on an URG segment in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2
before the peer's FIN (RFC 9293 section 3.10.7.4, sixth check), and the input
row's otherwise: every other callee keeps them (`HostStep.reports`). -/
theorem arrive_text_host {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c')
    (hgood : Synced c.state = true) (hlim : c'.recv.next.val < seq.LIMIT.val) :
    TextHostFrame c c' ∧ Synced c'.state = true ∧
      ((TcpProtoSpec.Flags.ofNat seg.flags.val).urg = true → c.recv.fin = false →
        (c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) →
        ∃ c1, arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next = ok c1 ∧
          c'.reports = c1.reports) ∧
      ((TcpProtoSpec.Flags.ofNat seg.flags.val).urg = false → c'.reports = c.reports) := by
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨s, tk⟩, hst, h⟩ := bind_ok_inv h
  have htk : (c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) →
      tk = true := by
    intro hopen
    rcases hopen with e | e | e
    · have e' : c.incarnation.state = .Established := e
      simp only [e'] at hst
      exact (Prod.mk.inj (ok_inj hst)).2.symm
    · have e' : c.incarnation.state = .FinWait1 := e
      simp only [e'] at hst
      exact (Prod.mk.inj (ok_inj hst)).2.symm
    · have e' : c.incarnation.state = .FinWait2 := e
      simp only [e'] at hst
      exact (Prod.mk.inj (ok_inj hst)).2.symm
  have hs : s = c.incarnation.state := by
    cases hx : c.incarnation.state <;> simp only [hx] at hst <;>
      exact (Prod.mk.inj (ok_inj hst)).1.symm
  subst hs
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  rw [TcpLayerArrive.has_urg] at hb1
  obtain rfl := ok_inj hb1
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  -- `note_urgent` runs on an URG segment in a state that takes text, before the peer's FIN.
  have h1 : TextHostFrame c c1 ∧ (Synced c.state = true → Synced c1.state = true) ∧
      ((TcpProtoSpec.Flags.ofNat seg.flags.val).urg = true → c.recv.fin = false →
        (c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) →
        arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next = ok c1) ∧
      ((TcpProtoSpec.Flags.ofNat seg.flags.val).urg = false → c1.reports = c.reports) := by
    split at hc1
    · rename_i hcond
      have hc1' : arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next = ok c1 := hc1
      obtain ⟨nh, ns⟩ := note_urgent_host iR iM eR eM hc1'
      refine ⟨nh, ns, fun _ _ _ => hc1', fun hu => ?_⟩
      exfalso
      rw [hu] at hcond
      simp at hcond
    · rename_i hcond
      rw [← ok_inj hc1]
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, fun hu hf hopen => ?_, fun _ => rfl⟩
      exfalso
      have hf' : c.incarnation.recv.fin = false := hf
      rw [hu, hf', htk hopen] at hcond
      simp at hcond
  obtain ⟨⟨c2, _⟩, hc2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have h2 : HostStep c1 c2 := by
    split at hc2
    · obtain ⟨_, -, hc2⟩ := bind_ok_inv hc2
      split at hc2
      · obtain ⟨⟨_, c3⟩, hc3, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        have h3 := take_text_host iR iM eR eM hc3
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact h3
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩
    · split at hc2
      · obtain ⟨⟨_, _⟩, -, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  have h3 : HostStep c2 c3 := by
    split at hc3
    · split at hc3
      · exact arrive_fin_host iR iM eR eM hc3
      · rw [← ok_inj hc3]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩
    · split at hc3
      · obtain ⟨_, -, hc3⟩ := bind_ok_inv hc3
        obtain ⟨-, deferred⟩ := TcpLayerTopCloseArriveTextSpec.hold_fin_mask iR iM eR eM _ _ _ hc3
        obtain ⟨_, _, _, _, eq⟩ := TcpLayerTier1.hold_fin_frame iR iM eR eM _ _ _ hc3
        rw [eq] at deferred ⊢
        exact ⟨⟨rfl, rfl, rfl, rfl, deferred⟩, fun g => g, rfl⟩
      · rw [← ok_inj hc3]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g, rfl⟩
  have h23 := h2.trans h3
  have live3 : Synced c3.state = true := h23.live (h1.2.1 hgood)
  split at h
  · rename_i hge
    exfalso
    have hns : c3.incarnation.state ≠ .SynReceived := (synced_ne live3).2.2
    have e := TcpLayerArrive.reset_next iR iM eR eM c3 c' hns h
    have hge' : seq.LIMIT.val ≤ c3.recv.next.val := hge
    have e' : c'.recv.next.val = c3.recv.next.val := congrArg UScalar.val e
    omega
  · rw [← ok_inj h]
    exact ⟨h1.1.trans h23.host, live3,
      fun hu hf hopen => ⟨c1, h1.2.2.1 hu hf hopen, h23.reports⟩,
      fun hu => h23.reports.trans (h1.2.2.2 hu)⟩

/-- **The reports `arrive_text` leaves** on an ESTABLISHED, FIN-WAIT-1 or
FIN-WAIT-2 row before the peer's FIN, with or without <FIN> in the segment
(RFC 9293 section 3.10.7.4, sixth check: "If the URG bit is set, RCV.UP <-
max(RCV.UP,SEG.UP), and signal the user that the remote side has urgent data
if the urgent pointer (RCV.UP) is in advance of the data consumed"): when
`note_urgent` signals (`urgentNotify`), the urgent report is queued with the
remaining count RCV.UP less the octets consumed
(`arrive_note_urgent_exact_spec`); otherwise the row's reports are kept
(`arrive_text_host`). The final RCV.NXT is below `seq.LIMIT`, so the closing
`reset` did not run. -/
theorem arrive_text_reports {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c')
    (hlim : c'.recv.next.val < seq.LIMIT.val) (hfin : c.recv.fin = false)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hcap : c.recv_buffer.len.val ≤ Usize.max / 2) (hbase : c.recv.next.val < 2 ^ 62) :
    (TcpLayerTopDataGeneralGoTextUrg.urgentNotify c seg = true →
      c'.reports =
        { c.reports with
          urgent := true
          urgent_remaining := c'.reports.urgent_remaining
          pending := true } ∧
      c'.reports.urgent_remaining.val =
        max c.recv.urgent.val
          (TcpLayerAcceptable.lifted c.recv.next.val ((seg.seq.val + seg.urgent.val) % 4294967296)) -
          (c.recv.next.val - c.recv_buffer.len.val)) ∧
    (TcpLayerTopDataGeneralGoTextUrg.urgentNotify c seg = false → c'.reports = c.reports) := by
  have hgood : Synced c.state = true := by
    rcases hopen with e | e | e <;> simp [e, Synced]
  obtain ⟨-, -, textUrg, textQuiet⟩ := arrive_text_host iR iM eR eM h hgood hlim
  have urgFlag : ((seg.flags &&& arrive.URG) != 0#u8) = (Flags.ofNat seg.flags.val).urg :=
    TcpLayerTopDataGeneralGoTextUrg.bne_zero_eq_flag (TcpLayerArrive.has_urg seg.flags)
  cases hu : (Flags.ofNat seg.flags.val).urg with
  | false =>
    have hnf : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c seg = false := by
      simp only [TcpLayerTopDataGeneralGoTextUrg.urgentNotify, urgFlag, hu, Bool.false_and]
    exact ⟨fun h0 => (by rw [hnf] at h0; cases h0), fun _ => textQuiet hu⟩
  | true =>
    obtain ⟨c1, hc1, out1⟩ := textUrg hu hfin hopen
    obtain ⟨c1', hc1', -, -, -, -, hrep_t, hrep_f⟩ :=
      TcpLayerTopDataRunsMem.arrive_note_urgent_exact_spec iR iM eR eM c seg c.recv.next hcap hbase
    obtain rfl := ok_inj (hc1.symm.trans hc1')
    have key : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c seg =
        (decide (c.recv.next.val - (c.recv_buffer.len.val +
            if c.recv.fin = true then 1 else 0) <
          TcpLayerAcceptable.lifted c.recv.next.val ((seg.seq.val + seg.urgent.val) % 4294967296)) &&
        (!c.recv_cold.urgent_signaled ||
          decide (c.recv.urgent.val <
            TcpLayerAcceptable.lifted c.recv.next.val
              ((seg.seq.val + seg.urgent.val) % 4294967296)))) := by
      rw [hfin]
      simp only [TcpLayerTopDataGeneralGoTextUrg.urgentNotify, urgFlag, hu, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    refine ⟨fun ht => ?_, fun hf => ?_⟩
    · rw [key] at ht
      rw [out1]
      refine ⟨(hrep_t ht).1, ?_⟩
      rw [(hrep_t ht).2, hfin]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    · rw [key] at hf
      rw [out1, hrep_f hf]

end Walk

/-- **The run's urgent report against its reports** (`urgentReport c c' sg`,
`some n` exactly when `note_urgent` signalled): from the reports the text
stage leaves (`arrive_text_reports`), a report `some n` is `UrgentSet` and
`none` keeps the row's reports. -/
theorem urgentReport_reports {B E : Type} {c c' : conn.Conn B E} {sg : arrive.Seg}
    (hset : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = true →
      c'.reports =
        { c.reports with
          urgent := true
          urgent_remaining := c'.reports.urgent_remaining
          pending := true })
    (hkeep : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = false → c'.reports = c.reports) :
    (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none → c'.reports = c.reports) ∧
    (∀ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n →
      TcpLayerTopDataGeneralGo.UrgentSet c c' n) := by
  refine ⟨fun h0 => ?_, fun n h0 => ?_⟩
  · unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport at h0
    cases hn : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · exact hkeep hn
    · rw [hn] at h0; simp at h0
  · unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport at h0
    cases hn : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · rw [hn] at h0; simp at h0
    · rw [hn] at h0
      simp at h0
      subst h0
      have e := hset hn
      unfold TcpLayerTopDataGeneralGo.UrgentSet
      exact ⟨(congrArg conn.Reports.pending e).trans rfl,
        (congrArg conn.Reports.close e).trans rfl, (congrArg conn.Reports.icmp e).trans rfl,
        (congrArg conn.Reports.r1 e).trans rfl, (congrArg conn.Reports.abandoned e).trans rfl,
        (congrArg conn.Reports.urgent e).trans rfl, rfl⟩

#print axioms arrive_text_reports
#print axioms urgentReport_reports

/-- **The host fields of the processed row of a peer `<FIN>` past the ACK check**
on an open data row (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT): the ACK
stage (`arrive_ack_with` answered `Go`, so the ACK was in range) keeps them and
leaves an open state or FIN-WAIT-2; `arrive_text` keeps them; the state after it
is synchronized, so neither CLOSED nor LISTEN. -/
theorem peerFin_go_host {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (hopen : IsOpenDataState c.state)
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, c2))
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce =
      ok (arrive.Reply.None, c'))
    (bounded : c'.recv.next.val < seq.LIMIT.val) :
    TextHostFrame c c' ∧ c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧
      (c.recv_buffer.len.val ≤ Usize.max / 2 → c.recv.fin = false →
        (c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) →
        (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none → c'.reports = c.reports) ∧
        (∀ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n →
          TcpLayerTopDataGeneralGo.UrgentSet c c' n) ∧
        (TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = true →
          c'.reports.urgent_remaining.val =
            max c.recv.urgent.val
              (TcpLayerAcceptable.lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) -
              (c.recv.next.val - c.recv_buffer.len.val))) := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
  obtain ⟨ack, step, post, ackRun, lifted, outside, inside⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sackLen env.state env.cold env.send_buf env.sacked env.iss_lo
      (env.iss_le_una.trans_lt (env.una_le_max.trans_lt env.max_lim))
      env.iss_le_una env.una_le_max env.max_lim.le (env.una_le_max.trans_lt env.max_lim)
      env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded flight
  rw [go] at ackRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ackRun)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have bad := (outside (by omega)).1
    cases bad
  obtain ⟨_, ackDeferred, _, _, _, _, _, _, _, _, _, _, _, _, ackRecv, ackNow, ackEnds,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ackGeneration,
    _, _, _, ackCold, _, _, _, _, _, _, ackAdvice,
    _, _, _, _, _, _, _, _, _, after⟩ := inside hrange
  have notClosing : c.state ≠ .Closing := by
    intro hc; rw [hc] at hopen; exact hopen
  have notLastAck : c.state ≠ .LastAck := by
    intro hc; rw [hc] at hopen; exact hopen
  have state2 : c2.state = c.state ∨ c2.state = .FinWait2 := by
    dsimp only at after
    cases fin : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false)
    · exact Or.inl (after.1 fin).2.1
    · obtain ⟨wait, -, -, other⟩ := after.2 fin
      by_cases fw1 : c.state = .FinWait1
      · exact Or.inr (wait fw1).2.1
      · exact Or.inl (other fw1 notClosing notLastAck).2.1
  -- The ACK stage keeps the reports (RFC 9293 section 3.10.7.4: the fifth check queues none).
  have rep2 : c2.reports = c.reports := by
    dsimp only at after
    cases fin : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false)
    · exact (after.1 fin).2.2.2.2.1
    · obtain ⟨wait, -, -, other⟩ := after.2 fin
      by_cases fw1 : c.state = .FinWait1
      · exact (wait fw1).2.2.2.2.2.1
      · exact (other fw1 notClosing notLastAck).2.2.2.2.1
  have storage := TcpLayerArrive.arrive_ack_with_go_receive_storage iR iM eR eM c c2 sg sack sackLen go
  have good2 : Synced c2.state = true := by
    rcases state2 with e | e
    · rw [e]; exact synced_of_open hopen
    · rw [e]; try rfl
  have ackDef : (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [ackDeferred]
    have hncl : c2.state ≠ .Closed := (synced_ne good2).1
    cases h2s : c2.state with
    | Closed => exact absurd h2s hncl
    | _ => rfl
  have ackHost : TextHostFrame c c2 := ⟨ackGeneration, ackEnds, ackNow, ackAdvice, ackDef⟩
  have notSyn : c.state ≠ .SynReceived := (TcpLayerTopCloseArrivePeerFin.open_data_state_ne hopen).2.2.2.1
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl notSyn)
  obtain ⟨step', post', ackRun', -, tail⟩ :=
    TcpLayerTopDataGeneralOpenBranch.aogw_ack_with_text iR iM eR eM c sg bytes sack sackLen ce
      .None c' c run noRst hunsent stamp checks ⟨noSyn, rfl⟩ hasAck
  rw [go] at ackRun'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ackRun')
  obtain ⟨-, -, input, output, textRun, -, -, -, entered, finalState, -, finalRecv, -, -,
    finalFields, finalHost, -, -, -⟩ := tail rfl
  obtain ⟨-, -, -, inRecv, inputState, inBuf, -, inFields, inputHost, -, -⟩ :=
    entered (by rw [ackRecv]; exact env.next_lim)
  have outBound : output.recv.next.val < seq.LIMIT.val := by rw [← finalRecv]; exact bounded
  have goodIn : Synced input.state = true := by rw [inputState]; exact good2
  obtain ⟨textHost, goodOut, -, -⟩ := arrive_text_host iR iM eR eM textRun goodIn outBound
  have goodFinal : Synced c'.state = true := by rw [finalState]; exact goodOut
  obtain ⟨ncl, nls, -⟩ := synced_ne goodFinal
  -- The reports (RFC 9293 section 3.10.7.4, sixth check): the text stage's input keeps the
  -- row's receiving side, receive buffer, urgent signal and reports, the final row keeps the
  -- text stage's reports (`arrive_text_reports`).
  have reports : c.recv_buffer.len.val ≤ Usize.max / 2 → c.recv.fin = false →
      (c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) →
      (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none → c'.reports = c.reports) ∧
      (∀ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n →
        TcpLayerTopDataGeneralGo.UrgentSet c c' n) ∧
      (TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = true →
        c'.reports.urgent_remaining.val =
          max c.recv.urgent.val
            (TcpLayerAcceptable.lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) -
            (c.recv.next.val - c.recv_buffer.len.val)) := by
    intro hcap hfin hst
    have inRecvC : input.recv = c.recv := inRecv.trans ackRecv
    have inBufC : input.recv_buffer = c.recv_buffer := inBuf.trans storage.1
    have inRep : input.reports = c.reports := (congrArg Prod.snd inFields).trans rep2
    have inSig : input.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled :=
      (congrArg (fun z => z.1.2.1) inFields).trans (congrArg conn.RecvCold.urgent_signaled ackCold)
    have outRep : c'.reports = output.reports := congrArg Prod.snd finalFields
    have inOpen : input.state = .Established ∨ input.state = .FinWait1 ∨
        input.state = .FinWait2 := by
      rw [inputState]
      rcases state2 with e | e
      · rw [e]; exact hst
      · exact Or.inr (Or.inr e)
    have notifyEq : TcpLayerTopDataGeneralGoTextUrg.urgentNotify input sg =
        TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg := by
      simp only [TcpLayerTopDataGeneralGoTextUrg.urgentNotify, inRecvC, inBufC, inSig]
    have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
    obtain ⟨textSet, textKeep⟩ := arrive_text_reports iR iM eR eM textRun outBound
      (by rw [inRecvC]; exact hfin) inOpen (by rw [inBufC]; exact hcap)
      (by rw [inRecvC]; have h := env.next_lim; rw [limit] at h; exact h)
    rw [notifyEq, inRecvC, inBufC, inRep, ← outRep] at textSet
    rw [notifyEq, inRep, ← outRep] at textKeep
    obtain ⟨hnone, hsome⟩ := urgentReport_reports (fun ht => (textSet ht).1) textKeep
    exact ⟨hnone, hsome, fun ht => (textSet ht).2⟩
  exact ⟨((ackHost.trans inputHost).trans textHost).trans finalHost, ncl, nls, reports⟩

#print axioms peerFin_go_host

/-- **The host conjuncts of `PeerFinGoInputs`** for the processed row `c'`, as the
binder states them: generation, ends, not CLOSED, not LISTEN, clock, the
deferred cold-mask bit, and the negative-advice flag. -/
theorem peerFin_go_row_fields {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (hopen : IsOpenDataState c.state)
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, c2))
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce =
      ok (arrive.Reply.None, c'))
    (bounded : c'.recv.next.val < seq.LIMIT.val) :
    c'.generation = c.generation ∧ c'.ends = c.ends ∧
      c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now = c.now ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed := by
  obtain ⟨host, ncl, nls, -⟩ := peerFin_go_host lwB lwE env hopen noRst stamp checks noSyn hasAck
    go run bounded
  exact ⟨host.generation, host.ends, ncl, nls, host.clock, host.deferred, host.advice⟩

#print axioms peerFin_go_row_fields

end TcpLayerTopCloseArrivePeerFinGoRow
