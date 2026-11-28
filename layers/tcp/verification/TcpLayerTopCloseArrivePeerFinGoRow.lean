import TcpLayerTopCloseArrivePeerFin
import TcpLayerTopDataGeneralOpenBranch
import TcpLayerTopCloseArriveAckSyncSpec
import TcpLayerTopCloseArriveTextSpec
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
  (`Synced`: ESTABLISHED through TIME-WAIT).
* One `HostStep` lemma per callee of `arrive_text`, each a walk through the
  translated body: `refresh_host`, `arm_idle_host`, `enter_time_wait_host`,
  `note_urgent_host`, `write_uncovered_host`, `record_sack_recent_host`,
  `hold_early_host`, `text_taken_host`, `arrive_fin_host`,
  `join_early_held_host`, `take_text_host`.
* `arrive_text_host`: `arrive_text` from a synchronized row keeps the host
  fields and a synchronized state, given that the final RCV.NXT is below
  `seq.LIMIT` (then the closing `reset` did not run: `reset` keeps RCV.NXT).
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

/-- A step that keeps the host fields and a synchronized state. -/
structure HostStep {B E : Type} (c d : conn.Conn B E) : Prop where
  host : TextHostFrame c d
  live : Synced c.state = true → Synced d.state = true

theorem HostStep.trans {B E : Type} {a b c : conn.Conn B E}
    (first : HostStep a b) (second : HostStep b c) : HostStep a c :=
  ⟨first.host.trans second.host, fun g => second.live (first.live g)⟩

/-- A step from a row `x` read back to a row `c` with the same host fields. -/
theorem HostStep.back {B E : Type} {c x d : conn.Conn B E} (h : HostStep x d)
    (hx : TextHostFrame c x) (hs : Synced c.state = true → Synced x.state = true) :
    HostStep c d :=
  ⟨hx.trans h.host, fun g => h.live (hs g)⟩

/-- A step whose result is synchronized whatever its input. -/
theorem HostStep.ending {B E : Type} {c x d : conn.Conn B E} (h : HostStep x d)
    (hd : Synced d.state = true) (hx : TextHostFrame c x) : HostStep c d :=
  ⟨hx.trans h.host, fun _ => hd⟩

section Walk

variable {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem refresh_host {c c' : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') : HostStep c c' := by
  obtain ⟨cm, run, deferred, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM c
  rw [run] at h
  obtain rfl := ok_inj h
  exact ⟨⟨rfl, rfl, rfl, rfl, deferred⟩, fun g => g⟩

theorem arm_idle_host {c c' : conn.Conn B E}
    (h : alive.Conn.arm_idle iR iM eR eM c = ok c') : HostStep c c' := by
  have hs := (TcpLayerArrive.arm_idle_frame iR iM eR eM c c' h).2.1
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  iterate 6 (obtain ⟨_, -, h⟩ := bind_ok_inv h)
  obtain rfl := ok_inj h
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => (congrArg Synced hs).trans g⟩

theorem enter_time_wait_host {c c' : conn.Conn B E} {t : U64}
    (h : conn.Conn.enter_time_wait iR iM eR eM c t = ok c') :
    HostStep c c' ∧ Synced c'.state = true := by
  obtain ⟨tm, run, -⟩ := TcpLayerTopCloseArriveSpec.enter_time_wait_spec iR iM eR eM c t
  rw [run] at h
  obtain rfl := ok_inj h
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩, rfl⟩

theorem note_urgent_host {c c' : conn.Conn B E} {seg : arrive.Seg} {base : U64}
    (h : arrive.Conn.note_urgent iR iM eR eM c seg base = ok c') : HostStep c c' := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      refine HostStep.back (refresh_host iR iM eR eM h) ?_ ?_
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact fun g => g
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
    rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
  · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩

theorem record_sack_recent_host {c c' : conn.Conn B E} {s e : U64}
    (h : arrive.Conn.record_sack_recent iR iM eR eM c s e = ok c') : HostStep c c' := by
  unfold arrive.Conn.record_sack_recent at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩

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
  · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨o, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases o with
      | none => rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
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
      obtain ⟨⟨incarnation, settings, owes, changed, now, bound, reset, generation, reports,
          reopen, sacked, sendBuffer, recvBuffer, early, added⟩, hadded, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have fields : generation = c1.generation ∧ incarnation.ends = c1.ends ∧ now = c1.now ∧
          incarnation.retrans.negative_advice_owed = c1.retrans.negative_advice_owed ∧
          (incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
            (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          incarnation.state = c1.state := by
        split at hadded
        · obtain ⟨evicted, hevicted, hadded⟩ := bind_ok_inv hadded
          obtain ⟨⟨_, _⟩, -, hadded⟩ := bind_ok_inv hadded
          simp only [uncurry_apply_pair] at hadded
          unfold arrive.Conn.evict_highest_run at hevicted
          iterate 3 (obtain ⟨_, -, hevicted⟩ := bind_ok_inv hevicted)
          split at hevicted <;> cases ok_inj hevicted <;> cases ok_inj hadded <;>
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases ok_inj hadded
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨fGen, fEnds, fNow, fAdvice, fDeferred, fState⟩ := fields
      cases added with
      | none =>
        rw [← ok_inj h]
        refine h1'.trans ⟨⟨fGen, fEnds, fNow, fAdvice, fDeferred⟩, ?_⟩
        exact fun g => (congrArg Synced fState).trans g
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        have h2 := record_sack_recent_host iR iM eR eM hc2
        have h3 := refresh_host iR iM eR eM h
        refine h1'.trans (HostStep.back (h2.trans h3) ?_ ?_)
        · exact ⟨fGen, fEnds, fNow, fAdvice, fDeferred⟩
        · exact fun g => (congrArg Synced fState).trans g

theorem text_taken_host {c c' : conn.Conn B E}
    (h : arrive.Conn.text_taken iR iM eR eM c = ok c') : HostStep c c' := by
  unfold arrive.Conn.text_taken at h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
  · unfold arrive.Conn.text_taken_delayed at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
    · split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        unfold conn.Conn.set_ack at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
      · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩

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
  · rw [← ok_inj h]; exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩, hx⟩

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
      refine (HostStep.ending h1 g1 ?_).trans ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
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
      exact ⟨h1.host.trans ⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => absurd g (by rw [hst]; decide)⟩
    · rw [← ok_inj h]
      exact ⟨h1.host.trans ⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => absurd g (by rw [hst]; decide)⟩
    · rw [← ok_inj h]
      exact ⟨h1.host.trans ⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => absurd g (by rw [hst]; decide)⟩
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
    · rw [← ok_inj h]; exact h1.trans ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
    · rw [← ok_inj h]; exact h1.trans ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
    · rw [← ok_inj h]; exact h1.trans ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
    · rw [← ok_inj h]; exact h1.trans ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩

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
    · rw [← ok_inj hrow]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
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
    · rw [← (Prod.mk.inj (ok_inj h)).2]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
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
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
        · iterate 4 (obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1)
          obtain ⟨c2, hc2, hc1⟩ := bind_ok_inv hc1
          have h2 := write_uncovered_host iR iM eR eM hc2
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c3, hc3, hc1⟩ := bind_ok_inv hc1
          have h3 : HostStep c2 c3 := by
            split at hc3
            · rw [← ok_inj hc3]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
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
`reset`, which keeps RCV.NXT, did not run). -/
theorem arrive_text_host {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c')
    (hgood : Synced c.state = true) (hlim : c'.recv.next.val < seq.LIMIT.val) :
    TextHostFrame c c' ∧ Synced c'.state = true := by
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨s, tk⟩, hst, h⟩ := bind_ok_inv h
  have hs : s = c.incarnation.state := by
    cases hx : c.incarnation.state <;> simp only [hx] at hst <;>
      exact (Prod.mk.inj (ok_inj hst)).1.symm
  subst hs
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have h1 : HostStep c c1 := by
    split at hc1
    · refine HostStep.back (note_urgent_host iR iM eR eM hc1) ?_ ?_
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact fun g => g
    · rw [← ok_inj hc1]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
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
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
    · split at hc2
      · obtain ⟨⟨_, _⟩, -, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  have h3 : HostStep c2 c3 := by
    split at hc3
    · split at hc3
      · exact arrive_fin_host iR iM eR eM hc3
      · rw [← ok_inj hc3]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
    · split at hc3
      · obtain ⟨_, -, hc3⟩ := bind_ok_inv hc3
        rcases TcpLayerTier1.hold_fin_cases iR iM eR eM _ _ _ hc3 with eq | ⟨_, eq, _, _⟩ <;>
          rw [eq] <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
      · rw [← ok_inj hc3]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => g⟩
  have h13 := (h1.trans h2).trans h3
  split at h
  · rename_i hge
    exfalso
    have hns : c3.incarnation.state ≠ .SynReceived := (synced_ne (h13.live hgood)).2.2
    have e := TcpLayerArrive.reset_next iR iM eR eM c3 c' hns h
    have hge' : seq.LIMIT.val ≤ c3.recv.next.val := hge
    have e' : c'.recv.next.val = c3.recv.next.val := congrArg UScalar.val e
    omega
  · rw [← ok_inj h]
    exact ⟨h13.host, h13.live hgood⟩

end Walk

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
    TextHostFrame c c' ∧ c'.state ≠ .Closed ∧ c'.state ≠ .Listen := by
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
    _, _, _, _, _, _, _, _, _, _, ackAdvice,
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
  obtain ⟨-, -, input, output, textRun, -, -, -, entered, finalState, -, finalRecv, -, -, -,
    finalHost, -, -, -⟩ := tail rfl
  obtain ⟨-, -, -, -, inputState, -, -, -, inputHost, -, -⟩ :=
    entered (by rw [ackRecv]; exact env.next_lim)
  have outBound : output.recv.next.val < seq.LIMIT.val := by rw [← finalRecv]; exact bounded
  have goodIn : Synced input.state = true := by rw [inputState]; exact good2
  obtain ⟨textHost, goodOut⟩ := arrive_text_host iR iM eR eM textRun goodIn outBound
  have goodFinal : Synced c'.state = true := by rw [finalState]; exact goodOut
  obtain ⟨ncl, nls, -⟩ := synced_ne goodFinal
  exact ⟨((ackHost.trans inputHost).trans textHost).trans finalHost, ncl, nls⟩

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
  obtain ⟨host, ncl, nls⟩ := peerFin_go_host lwB lwE env hopen noRst stamp checks noSyn hasAck
    go run bounded
  exact ⟨host.generation, host.ends, ncl, nls, host.clock, host.deferred, host.advice⟩

#print axioms peerFin_go_row_fields

end TcpLayerTopCloseArrivePeerFinGoRow
