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
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec

/-! # TcpLayerTopDataGeneralGoSendAgreed: `arrive_text` keeps the send state and the agreement

The text stage (`arrive_text`: `note_urgent`, `take_text` with its early-text bookkeeping,
`arrive_fin` and the final `LIMIT` check) never writes the send state or the agreed options; on a
row that stays live it ends as it began on both (`arrive_text_send_agreed`). The walk mirrors the
Timestamps frame (`TcpLayerTopDataGeneralGoTsFrame`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerTopDataGeneralGoSendAgreed

section Frame

open TcpLayerArrive (ok_inj bind_ok_inv)

variable {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The send state, the agreed options and the state. -/
private abbrev saFull (c : conn.Conn B E) :=
  (c.incarnation.send, c.incarnation.agreed, c.incarnation.state)

private theorem refresh_sa {c c' : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') :
    saFull c' = saFull c ∧ c'.reopen = c.reopen := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM c c' h
  exact ⟨rfl, rfl⟩

private theorem arm_idle_sa {c c' : conn.Conn B E} (h : alive.Conn.arm_idle iR iM eR eM c = ok c') :
    saFull c' = saFull c ∧ c'.reopen = c.reopen := by
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨s0, _⟩, hs0, h⟩ := bind_ok_inv h
  have hse : s0 = c.incarnation.state := by
    cases hx : c.incarnation.state <;> simp only [hx] at hs0 <;>
      exact (Prod.mk.inj (ok_inj hs0)).1.symm
  subst hse
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h]; exact ⟨rfl, rfl⟩

private theorem note_urgent_sa {c c' : conn.Conn B E} {seg : arrive.Seg} {base : U64}
    (h : arrive.Conn.note_urgent iR iM eR eM c seg base = ok c') :
    saFull c' = saFull c ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      have h2 := refresh_sa iR iM eR eM h
      exact ⟨h2.1, h2.2⟩
    · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl⟩

private theorem write_uncovered_sa {c c' : conn.Conn B E} {pos : U64} {data : Slice U8}
    (h : arrive.Conn.write_uncovered iR iM eR eM c pos data = ok c') :
    saFull c' = saFull c ∧ c'.reopen = c.reopen := by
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

private theorem record_sack_recent_sa {c c' : conn.Conn B E} {s e : U64}
    (h : arrive.Conn.record_sack_recent iR iM eR eM c s e = ok c') :
    saFull c' = saFull c ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.record_sack_recent at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl⟩

private theorem hold_early_sa {c c' : conn.Conn B E} {at_ text : Usize} {bytes : Slice U8}
    {pos : U64}
    (h : arrive.Conn.hold_early iR iM eR eM c at_ text bytes pos = ok c') :
    saFull c' = saFull c ∧ c'.reopen = c.reopen := by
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
        have h1 := record_sack_recent_sa iR iM eR eM hc1
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        have h2 := refresh_sa iR iM eR eM h
        exact ⟨h2.1.trans (by rw [h1.1]), h2.2.trans (by rw [h1.2])⟩
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      have h1 := write_uncovered_sa iR iM eR eM hc1
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨incarnation, recoveryExit, settings, owes, changed, now, bound, reset, generation, reports,
          reopen, sacked, sendBuffer, recvBuffer, early, added⟩, hadded, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have fields : (incarnation.send, incarnation.agreed, incarnation.state) = saFull c1 ∧ reopen = c1.reopen := by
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
        have h2 := record_sack_recent_sa iR iM eR eM hc2
        have h3 := refresh_sa iR iM eR eM h
        exact ⟨h3.1.trans (h2.1.trans (fields.1.trans h1.1)),
          h3.2.trans (h2.2.trans (fields.2.trans h1.2))⟩

private theorem text_taken_sa {c c' : conn.Conn B E}
    (h : arrive.Conn.text_taken iR iM eR eM c = ok c') :
    saFull c' = saFull c ∧ c'.reopen = c.reopen := by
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

/-- The send state and the agreement kept, and no step into SYN-RECEIVED. -/
private abbrev SA (c d : conn.Conn B E) : Prop :=
  (d.incarnation.send, d.incarnation.agreed) = (c.incarnation.send, c.incarnation.agreed) ∧
    (c.incarnation.state ≠ .SynReceived → d.incarnation.state ≠ .SynReceived)

private theorem SA.of_full {c d : conn.Conn B E} (h : saFull d = saFull c) : SA c d := by
  have e := Prod.mk.inj h
  have e2 := Prod.mk.inj e.2
  refine ⟨?_, fun hne => ?_⟩
  · rw [e.1, e2.1]
  · rw [e2.2]; exact hne

private theorem SA.trans {a b c : conn.Conn B E} (h1 : SA a b) (h2 : SA b c) : SA a c :=
  ⟨h2.1.trans h1.1, fun hne => h2.2 (h1.2 hne)⟩

private theorem SA.refl (c : conn.Conn B E) : SA c c := ⟨rfl, fun hne => hne⟩

private theorem arrive_fin_sa {c c' : conn.Conn B E}
    (h : arrive.Conn.arrive_fin iR iM eR eM c = ok c') : SA c c' := by
  have hetw : ∀ (x y : conn.Conn B E) (t : U64), conn.Conn.enter_time_wait iR iM eR eM x t = ok y →
      (y.incarnation.send, y.incarnation.agreed) = (x.incarnation.send, x.incarnation.agreed) ∧
        y.incarnation.state = .TimeWait := by
    intro x y t hx
    unfold conn.Conn.enter_time_wait at hx
    obtain ⟨_, -, hx⟩ := bind_ok_inv hx
    simp only [lift, bind_ok] at hx
    obtain ⟨_, -, hx⟩ := bind_ok_inv hx
    obtain ⟨_, -, hx⟩ := bind_ok_inv hx
    rw [← ok_inj hx]; exact ⟨rfl, rfl⟩
  unfold arrive.Conn.arrive_fin at h
  split at h
  · obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have hs : s = c.incarnation.state := by
      cases hx : c.incarnation.state <;> simp only [hx] at hsb <;>
        exact (Prod.mk.inj (ok_inj hsb)).1.symm
    subst hs
    split at h
    · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      obtain ⟨k, st⟩ := hetw _ c1 _ hc1
      rw [← ok_inj h]
      refine ⟨k, fun _ => ?_⟩
      show c1.incarnation.state ≠ _
      rw [st]; intro e; cases e
    · rw [← ok_inj h]; exact ⟨rfl, fun hne => hne⟩
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    obtain ⟨_, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ hc1
    rw [hm] at h
    cases hst : c.state <;> (try simp only [hst] at h)
    case FinWait1 =>
      obtain ⟨⟨f, _⟩, hf, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have hfe : f = c.incarnation.send.fin := by
        revert hf
        cases hx : c.incarnation.send.fin <;> intro hf <;> simp only [hx] at hf <;>
          exact (Prod.mk.inj (ok_inj hf)).1.symm
      subst hfe
      split at h
      · have h1 := hetw _ c' _ h; exact ⟨h1.1, fun _ => by rw [h1.2]; intro e; cases e⟩
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        split at h
        · have a := SA.of_full (arm_idle_sa iR iM eR eM h).1
          exact ⟨a.1, fun _ => a.2 (by intro e; cases e)⟩
        · rw [← ok_inj h]; exact ⟨rfl, fun _ e => by cases e⟩
    all_goals first
      | (rw [← ok_inj h]; exact ⟨rfl, fun hne => hne⟩)
      | (rw [← ok_inj h]; exact ⟨rfl, fun _ e => by cases e⟩)
      | (have h1 := hetw _ c' _ h; exact ⟨h1.1, fun _ => by rw [h1.2]; intro e; cases e⟩)
      | (obtain ⟨_, -, h⟩ := bind_ok_inv h
         split at h
         · (have a := SA.of_full (arm_idle_sa iR iM eR eM h).1; exact ⟨a.1, fun _ => a.2 (by intro e; cases e)⟩)
         · rw [← ok_inj h]; first | exact ⟨rfl, fun hne => hne⟩ | exact ⟨rfl, fun _ e => by cases e⟩)
      | (obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
         simp only [uncurry_apply_pair] at h
         split at h
         · have h1 := hetw _ c' _ h; exact ⟨h1.1, fun _ => by rw [h1.2]; intro e; cases e⟩
         · obtain ⟨_, -, h⟩ := bind_ok_inv h
           split at h
           · (have a := SA.of_full (arm_idle_sa iR iM eR eM h).1; exact ⟨a.1, fun _ => a.2 (by intro e; cases e)⟩)
           · rw [← ok_inj h]; exact ⟨rfl, fun _ e => by cases e⟩)

private theorem join_early_held_sa {c c' : conn.Conn B E}
    (h : arrive.Conn.join_early_held iR iM eR eM c = ok c') : SA c c' := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨row, hrow, h⟩ := bind_ok_inv h
  have previous : SA c row := by
    split at hrow
    · simp only [lift, bind_ok] at hrow
      iterate 2 (obtain ⟨_, -, hrow⟩ := bind_ok_inv hrow)
      exact SA.of_full (refresh_sa iR iM eR eM hrow).1
    · rw [← ok_inj hrow]; exact SA.refl _
  split at h
  · exact previous.trans (arrive_fin_sa iR iM eR eM h)
  · rw [← ok_inj h]; exact previous

private theorem take_text_sa {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    {pos : U64} {w : Bool}
    (h : arrive.Conn.take_text iR iM eR eM c seg bytes pos = ok (w, c')) : SA c c' := by
  unfold arrive.Conn.take_text at h
  split at h
  · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    have h1 := hold_early_sa iR iM eR eM hc1
    rw [← (Prod.mk.inj (ok_inj h)).2]; exact SA.of_full h1.1
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2]; exact SA.refl _
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨c1, _⟩, hc1, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have h1 : SA c c1 := by
        split at hc1
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨_, _⟩, -, hc1⟩ := bind_ok_inv hc1
          simp only [uncurry_apply_pair] at hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact SA.refl _
        · iterate 4 (obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1)
          obtain ⟨c2, hc2, hc1⟩ := bind_ok_inv hc1
          have h2 := write_uncovered_sa iR iM eR eM hc2
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c3, hc3, hc1⟩ := bind_ok_inv hc1
          have h3 : SA c2 c3 := by
            split at hc3
            · rw [← ok_inj hc3]; exact SA.refl _
            · have joined := join_early_held_sa iR iM eR eM hc3
              exact ⟨joined.1, fun hne => joined.2 hne⟩
          rw [← (Prod.mk.inj (ok_inj hc1)).1]
          exact (SA.of_full h2.1).trans h3
      obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
      have h2 := text_taken_sa iR iM eR eM hc2
      rw [← (Prod.mk.inj (ok_inj h)).2]
      exact h1.trans (SA.of_full h2.1)

private theorem resetStateAfter_ne {y : conn.Conn B E}
    (h : y.incarnation.state ≠ .SynReceived) : TcpLayerArrive.resetStateAfter y = .Closed := by
  unfold TcpLayerArrive.resetStateAfter
  split
  · exact absurd ‹_› h
  · exact absurd ‹_› h
  · rfl

/-- **`arrive_text` keeps the send state and the agreed options** on a row that is not in
SYN-RECEIVED and is not closed afterwards: its steps never write either, and the closing
`reset` (RCV.NXT at `seq.LIMIT`) closes a row that is not in SYN-RECEIVED. -/
theorem arrive_text_send_agreed {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c')
    (hns : c.incarnation.state ≠ .SynReceived) (hlive : c'.incarnation.state ≠ .Closed) :
    c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.agreed = c.incarnation.agreed := by
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨s0, _⟩, hs0, h⟩ := bind_ok_inv h
  have hs : s0 = c.incarnation.state := by
    cases hx : c.incarnation.state <;> simp only [hx] at hs0 <;>
      exact (Prod.mk.inj (ok_inj hs0)).1.symm
  subst hs
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have h1 : SA c c1 := by
    split at hc1
    · exact SA.of_full (note_urgent_sa iR iM eR eM hc1).1
    · rw [← ok_inj hc1]; exact SA.refl _
  obtain ⟨⟨c2, _⟩, hc2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have h2 : SA c1 c2 := by
    split at hc2
    · obtain ⟨_, -, hc2⟩ := bind_ok_inv hc2
      split at hc2
      · obtain ⟨⟨_, c3⟩, hc3, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        have h3 := take_text_sa iR iM eR eM hc3
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact h3
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact SA.refl _
    · split at hc2
      · obtain ⟨⟨_, _⟩, -, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact SA.refl _
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact SA.refl _
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  have h3 : SA c2 c3 := by
    split at hc3
    · split at hc3
      · exact arrive_fin_sa iR iM eR eM hc3
      · rw [← ok_inj hc3]; exact SA.refl _
    · split at hc3
      · obtain ⟨_, -, hc3⟩ := bind_ok_inv hc3
        rcases TcpLayerTier1.hold_fin_cases iR iM eR eM _ _ _ hc3 with eq | ⟨_, _, eq, _, _⟩ |
          ⟨_, _, -, eq, _⟩ <;> rw [eq] <;> exact SA.refl _
      · rw [← ok_inj hc3]; exact SA.refl _
  have h13 := (h1.trans h2).trans h3
  split at h
  · exfalso
    have st := TcpLayerArrive.reset_state iR iM eR eM c3 c' h
    rw [resetStateAfter_ne (h13.2 hns)] at st
    exact hlive st
  · rw [← ok_inj h]
    have e := Prod.mk.inj h13.1
    exact ⟨e.1, e.2⟩

#print axioms arrive_text_send_agreed

end Frame

end TcpLayerTopDataGeneralGoSendAgreed
