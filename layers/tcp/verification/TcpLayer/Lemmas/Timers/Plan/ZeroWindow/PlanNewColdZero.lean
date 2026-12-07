import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.Fits
import TcpLayer.Effect.Output.SendableUnsent
import TcpLayer.Effect.Output.SendableCounted
import TcpLayer.Effect.Output.PlanAgain
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.PlanLimitedTransmit
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub0_val)
open TcpLayerTopTimersPlan (first_hole_total)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersPlanZeroWindow

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # Text planned into a zero send window (`TcpLayerTopTimersPlanZeroWindow`)

RFC 9293 section 3.8.6.1: while the send window is zero the sender sends no
data except the zero-window probe. `plan_zero_window` reads this off the
native planner: on a row whose send window is zero (and with SND.UNA <=
SND.NXT), every segment `output.Conn.plan` returns with text carries exactly
one octet, at SND.NXT, and only once the persist timer has run out
(`seq.reached persist now`). The other planners give it no text:

* the retransmission planners `plan_first` and `plan_lost` clamp the text to
  the room before SND.UNA + SND.WND, which is zero from any start at or past
  SND.UNA;
* `plan_limited_transmit` clamps to the window and plans nothing;
* `sendable_unsent`, `sendable_counted` and `fits` take nothing past
  SND.UNA + SND.WND = SND.UNA <= SND.NXT;
* the SYN, FIN, keep-alive and acknowledgment segments carry no text.

`plan_zero_window_probe` adds the named input `PersistRewound` (the persist
timer is reached only with SND.NXT = SND.UNA, the `RowReads` clause
`persist_rewound`): the octet is then the one at SND.UNA.
-/

/-- What a plan on a zero-window row may send: a segment with text carries one
octet at SND.NXT, planned once the persist timer has run out or, as the
retransmission timer's probe (`plan_first`), with SND.NXT = SND.UNA. A persist probe goes only
with SND.MAX = SND.UNA. -/
def ZeroWinOk (row : conn.Conn B E) (p : output.Planned) : Prop :=
  ∀ pl, p = output.Planned.Segment pl → 0 < pl.text.val →
    pl.text.val = 1 ∧ pl.seq = row.incarnation.send.next ∧
    ((seq.reached row.incarnation.timers.persist row.now = ok true ∧
        row.incarnation.send.max = row.incarnation.send.una) ∨
      row.incarnation.send.next = row.incarnation.send.una)

theorem zero_text_absurd {q : output.Plan} (hq : q.text = 0#u64)
    (hpos : 0 < q.text.val) : False := by
  rw [hq] at hpos
  exact absurd hpos (by decide)

private theorem zero_val_absurd {v : U64} (hv : v.val = 0) (hpos : v > 0#u64) : False := by
  have h : (0#u64).val < v.val := hpos
  have z : (0#u64).val = 0 := by decide
  omega

/-- `ZeroWinOk` reads only SND.NXT, the persist timer and the clock. -/
theorem ZeroWinOk.of_same {r row : conn.Conn B E} {p : output.Planned} (h : ZeroWinOk r p)
    (hn : r.incarnation.send.next = row.incarnation.send.next)
    (hu : r.incarnation.send.una = row.incarnation.send.una)
    (ht : r.incarnation.timers.persist = row.incarnation.timers.persist)
    (hnow : r.now = row.now)
    (hm : r.incarnation.send.max = row.incarnation.send.max) : ZeroWinOk row p := by
  intro pl hpl hpos
  obtain ⟨a, b, c⟩ := h pl hpl hpos
  exact ⟨a, b.trans hn, c.imp (fun c => ⟨by rw [← ht, ← hnow]; exact c.1, by rw [← hm, ← hu]; exact c.2⟩)
    (fun c => hn ▸ hu ▸ c)⟩

/-! ## The text helpers -/

theorem fits_zero {row : conn.Conn B E} {u mss v : U64}
    (h : output.Conn.fits iR iM eR eM row u mss = ok v)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : v.val = 0 := by
  cases (TcpEffect.fits_effect iR iM eR eM row u mss v).mp h with
  | mk win_ok edge_ok room_ok unsent_ok mss_ok =>
    have e1 := TcpEffect.min64_val win_ok
    have e2 := add_ok _ _ _ edge_ok
    have e3 := sub0_val room_ok
    have e4 := TcpEffect.min64_val unsent_ok
    have e5 := TcpEffect.min64_val mss_ok
    omega

theorem sendable_unsent_zero {row : conn.Conn B E} {u mss v : U64}
    (h : output.Conn.sendable_unsent iR iM eR eM row u mss = ok v)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : v.val = 0 := by
  match (TcpEffect.sendable_unsent_effect iR iM eR eM row u mss v).mp h with
  | .fast (fast_guard := hguard) (cwnd_ok := cwnd_ok) (mss_ok := mss_ok) .. =>
    unfold TcpEffect.sendableFastGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    have hu : u.val ≤ row.incarnation.send.window.val := hguard.2
    have e1 := TcpEffect.min64_val cwnd_ok
    have e2 := TcpEffect.min64_val mss_ok
    omega
  | .allowed (win_ok := win_ok) (edge_ok := edge_ok) (usable_ok := usable_ok)
      (both_ok := both_ok) (mss_ok := mss_ok) .. =>
    have e1 := TcpEffect.min64_val win_ok
    have e2 := add_ok _ _ _ edge_ok
    have e3 := sub0_val usable_ok
    have e4 := TcpEffect.min64_val both_ok
    have e5 := TcpEffect.min64_val mss_ok
    omega
  | .held .. => rfl

theorem sendable_counted_zero {row : conn.Conn B E} {u mss v : U64}
    (h : output.Conn.sendable_counted iR iM eR eM row u mss = ok v)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : v.val = 0 := by
  cases (TcpEffect.sendable_counted_effect iR iM eR eM row u mss v).mp h with
  | capped text_ok _ _ _ _ min_ok =>
    have t0 := sendable_unsent_zero text_ok hw hun
    have e := TcpEffect.min64_val min_ok
    omega
  | uncapped text_ok _ _ _ =>
    exact sendable_unsent_zero text_ok hw hun

theorem plan_ack_text {row : conn.Conn B E} {o : Option output.Plan}
    (h : output.Conn.plan_ack iR iM eR eM row = ok o) :
    ∀ q, o = some q → q.text = 0#u64 := by
  intro q hq
  subst hq
  obtain rfl := TcpEffect.plan_ack_some _ _ _ _ h
  rfl

theorem plan_syn_text {row : conn.Conn B E} {flags : U8} {o : Option output.Plan}
    (h : output.Conn.plan_syn iR iM eR eM row flags = ok o) :
    ∀ q, o = some q → q.text = 0#u64 := by
  cases (TcpEffect.plan_syn_effect _ _ _ _ _ _ _).mp h with
  | syn _ =>
    intro q hq
    cases hq
    rfl
  | ack _ h =>
    exact plan_ack_text h

/-- `segment_or_nothing` of an option whose plans carry no text. -/
theorem seg_or_nothing_zero {row : conn.Conn B E} {o : Option output.Plan}
    {p : output.Planned} (h : output.segment_or_nothing o = ok p)
    (ho : ∀ q, o = some q → q.text = 0#u64) : ZeroWinOk row p := by
  intro pl hpl hpos
  cases o with
  | none =>
    rw [TcpEffect.segment_or_nothing_eq] at h
    rw [← ok_inj h] at hpl
    cases hpl
  | some q =>
    rw [TcpEffect.segment_or_nothing_eq] at h
    rw [← ok_inj h] at hpl
    cases hpl
    exact (zero_text_absurd (ho _ rfl) hpos).elim

theorem plan_again_text {row : conn.Conn B E} {start text : U64} {p : output.Plan}
    (h : output.Conn.plan_again iR iM eR eM row start text = ok p) :
    p.text = text ∧ p.seq = start := by
  have hf := TcpEffect.plan_again_fields iR iM eR eM h
  exact ⟨hf.right, hf.left⟩

/-! ## The retransmission planners -/

theorem plan_first_zero (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E}
    {o : Option output.Plan}
    (h : output.Conn.plan_first iR iM eR eM row = ok o)
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0) :
    ∀ q, o = some q → q.text.val = 0 ∨ (q.text.val = 1 ∧ q.seq = row.incarnation.send.next ∧
      row.incarnation.send.next = row.incarnation.send.una ∧ row.incarnation.send.una < row.incarnation.send.max) := by
  have go : ∀ out, TcpEffect.PlanFirstRun iR iM eR eM row out → out = o →
      ∀ q, o = some q → q.text.val = 0 ∨ (q.text.val = 1 ∧ q.seq = row.incarnation.send.next ∧
        row.incarnation.send.next = row.incarnation.send.una ∧
        row.incarnation.send.una < row.incarnation.send.max) := by
    intro out run heq q hq
    subst heq
    match run with
    | .probe (probe := hc) .. =>
      cases hq
      unfold TcpEffect.planFirstZeroWinProbe at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨_, hnu⟩, hum⟩, _⟩, _⟩, _⟩ := hc
      exact Or.inr ⟨rfl, hnu.symm, hnu, hum⟩
    | .dropped .. => cases hq
    | .planned (hStart := hStart) (hEnd := hEnd) (start := start)
        (rxt_ok := _) (from_ok := hfrm) (hole_ok := hhole) (span := hspan)
        (room_ok := hroom) (min1_ok := _) (min2_ok := hmin2) (again_ok := hagain) .. =>
      cases hq
      have hst : row.incarnation.send.una.val ≤ start.val := by
        cases hspan with
        | hole has_hole _ _ _ _ =>
          unfold TcpEffect.planFirstHasHole at has_hole
          simp only [Bool.and_eq_true, decide_eq_true_eq] at has_hole
          have hlt : hStart.val < hEnd.val := has_hole.right
          obtain ⟨hs', he', hhole', hhb⟩ :=
            first_hole_total eR eM lwE row.sacked _ row.incarnation.send.max hlen
          rw [hhole'] at hhole
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hhole)
          have hge := (hhb hlt).left
          have hfrmv := TcpEffect.max64_val hfrm
          omega
        | no_hole _ _ _ => exact le_refl _
      have e1 : (core.num.U64.saturating_add row.incarnation.send.una
          row.incarnation.send.window).val ≤ row.incarnation.send.una.val := by
        rw [core.num.U64.saturating_add_val_eq]
        have := Nat.min_le_right (UScalar.max .U64)
          (row.incarnation.send.una.val + row.incarnation.send.window.val)
        omega
      have e2 := sub0_val hroom
      have e3 := TcpEffect.min64_val hmin2
      obtain ⟨hpt, -⟩ := plan_again_text hagain
      left
      rw [hpt]
      omega
  exact go o ((TcpEffect.plan_first_effect iR iM eR eM row o).mp h) rfl

theorem plan_lost_zero (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E}
    {o : Option output.Plan}
    (h : output.Conn.plan_lost iR iM eR eM row = ok o)
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0) :
    ∀ q, o = some q → q.text.val = 0 := by
  have go : ∀ out, TcpEffect.PlanLostRun iR iM eR eM row out → out = o →
      ∀ q, o = some q → q.text.val = 0 := by
    intro out run heq q hq
    subst heq
    match run with
    | .no_hole .. | .blocked .. => cases hq
    | .planned (hStart := hStart) (hEnd := hEnd) (from_ok := hfrm) (edge_ok := _) (hole_ok := hhole)
        (has_hole := hc) (room_ok := hroom) (text_ok := htext) (plan_ok := hp) .. =>
      cases hq
      have hlt : hStart.val < hEnd.val := Nat.lt_of_not_le hc
      obtain ⟨hs', he', hhole', hhb⟩ := first_hole_total eR eM lwE row.sacked _ _ hlen
      rw [hhole'] at hhole
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hhole)
      have hge := (hhb hlt).left
      have hfrmv := TcpEffect.max64_val hfrm
      have e1 : (core.num.U64.saturating_add row.incarnation.send.una
          row.incarnation.send.window).val ≤ row.incarnation.send.una.val := by
        rw [core.num.U64.saturating_add_val_eq]
        have := Nat.min_le_right (UScalar.max .U64)
          (row.incarnation.send.una.val + row.incarnation.send.window.val)
        omega
      have e2 := sub0_val hroom
      have e3 := TcpEffect.min64_val htext
      obtain ⟨hpt, -⟩ := plan_again_text hp
      rw [hpt]
      omega
  exact go o ((TcpEffect.plan_lost_effect iR iM eR eM row o).mp h) rfl

theorem plan_resend_zero (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E}
    {o : Option output.Plan}
    (h : output.Conn.plan_resend iR iM eR eM row = ok o)
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0) :
    ∀ q, o = some q → q.text.val = 0 ∨ (q.text.val = 1 ∧ q.seq = row.incarnation.send.next ∧
      row.incarnation.send.next = row.incarnation.send.una ∧ row.incarnation.send.una < row.incarnation.send.max) := by
  cases (TcpEffect.plan_resend_effect iR iM eR eM row o).mp h with
  | lost _ hl => exact fun q hq => Or.inl (plan_lost_zero lwE hl hlen hw q hq)
  | first _ hf => exact plan_first_zero (iR := iR) (iM := iM) lwE hf hlen hw

theorem plan_limited_transmit_none {row : conn.Conn B E} {u : U64} {o : Option output.Plan}
    (h : output.Conn.plan_limited_transmit iR iM eR eM row u = ok o)
    (hw : row.incarnation.send.window.val = 0) : o = none := by
  have go : ∀ out, TcpEffect.PlanLimitedTransmitRun iR iM eR eM row u out → out = o →
      o = none := by
    intro out run heq
    match run with
    | .skipped .. | .blocked .. => exact heq.symm
    | .planned (text := text) (room := room)
        (limit_ok := hlimit) (room_ok := hroom) (not_blocked := hc) .. =>
      exfalso
      have e1 := TcpEffect.min64_val hlimit
      have e2 := sub0_val hroom
      unfold TcpEffect.planLimitedTransmitBlocked at hc
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc
      obtain ⟨h1, h2⟩ := hc
      have h2' : ¬ (room.val < text.val) := h2
      have z : (0#u64).val = 0 := by decide
      exact absurd (UScalar.eq_of_val_eq (by omega) : text = 0#u64) h1
  exact go o ((TcpEffect.plan_limited_transmit_effect iR iM eR eM row u o).mp h) rfl

/-! ## The new-text planners -/

theorem plan_new_text_zero {r0 : conn.Conn B E} {u text : U64} {p : output.Planned}
    (h : output.Conn.plan_new_text iR iM eR eM r0 u text = ok p)
    (htext : text.val = 0)
    (hw : r0.incarnation.send.window.val = 0)
    (hun : r0.incarnation.send.una.val ≤ r0.incarnation.send.next.val) : ZeroWinOk r0 p := by
  have go : ∀ out, TcpEffect.PlanNewTextRun iR iM eR eM r0 u text out → out = p →
      ZeroWinOk r0 p := by
    intro out run heq pl hpl hpos
    subst heq
    match run with
    | .segment .. =>
      cases hpl
      exact absurd hpos (by dsimp only; omega)
    | .persist (fits := fits) (persist_ok := hb) (persist_guard := hc) (fits_ok := hfits) .. =>
      have hf0 := fits_zero hfits hw hun
      by_cases hgt : fits > 0#u64
      · exact (zero_val_absurd hf0 hgt).elim
      · cases hpl
        rw [ite_eq_right (fun h => absurd h hgt)]
        unfold TcpEffect.planNewTextPersistGuard at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨hbt, hmu⟩, _⟩, _⟩ := hc
        exact ⟨rfl, rfl, Or.inl ⟨by rw [hb, hbt], hmu⟩⟩
    | .keep_alive .. =>
      cases hpl
      exact (zero_text_absurd rfl hpos).elim
    | .ack (ack_ok := ho) .. =>
      cases hpl
      exact (zero_text_absurd (plan_ack_text ho _ rfl) hpos).elim
    | .no_ack .. =>
      by_cases hu : u > 0#u64
      · simp only [hu, ↓reduceIte] at hpl; cases hpl
      · simp only [hu, ↓reduceIte] at hpl; cases hpl
  exact go p ((TcpEffect.plan_new_text_effect iR iM eR eM r0 u text p).mp h) rfl

theorem plan_ecn_hold_zero {row : conn.Conn B E} {u : U64} {p : output.Planned}
    (h : output.Conn.plan_ecn_hold iR iM eR eM row u = ok p)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : ZeroWinOk row p := by
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨tsr, -, h⟩ := bind_ok_inv h
  obtain ⟨rr, -, h⟩ := bind_ok_inv h
  intro pl hpl hpos
  split at h
  · obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have i0 := sendable_unsent_zero hi hw hun
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    have e1 := TcpEffect.min64_val hi1
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    have e2 := TcpEffect.min64_val htext
    have t0 : text.val = 0 := by omega
    split at h
    · rename_i hgt
      exact (zero_val_absurd t0 hgt).elim
    · obtain ⟨b, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        rw [← ok_inj h] at hpl
        cases hpl
        exact (zero_text_absurd rfl hpos).elim
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, -, h⟩ := bind_ok_inv h
          rw [← ok_inj h] at hpl
          cases hpl
          exact (zero_text_absurd rfl hpos).elim
        · obtain ⟨o, ho, h⟩ := bind_ok_inv h
          have hack := plan_ack_text ho
          cases o with
          | none =>
            have h' : (if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing) =
                ok p := h
            split at h'
            · rw [← ok_inj h'] at hpl
              cases hpl
            · rw [← ok_inj h'] at hpl
              cases hpl
          | some q =>
            have h' : ok (output.Planned.Segment q) = ok p := h
            rw [← ok_inj h'] at hpl
            cases hpl
            exact (zero_text_absurd (hack _ rfl) hpos).elim
  · obtain ⟨b, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      rw [← ok_inj h] at hpl
      cases hpl
      exact (zero_text_absurd rfl hpos).elim
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        rw [← ok_inj h] at hpl
        cases hpl
        exact (zero_text_absurd rfl hpos).elim
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h
        have hack := plan_ack_text ho
        cases o with
        | none =>
          have h' : (if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing) =
              ok p := h
          split at h'
          · rw [← ok_inj h'] at hpl
            cases hpl
          · rw [← ok_inj h'] at hpl
            cases hpl
        | some q =>
          have h' : ok (output.Planned.Segment q) = ok p := h
          rw [← ok_inj h'] at hpl
          cases hpl
          exact (zero_text_absurd (hack _ rfl) hpos).elim

theorem plan_new_tx_zero {row : conn.Conn B E} {u : U64} {counted : Bool} {p : output.Planned}
    (h : output.Conn.plan_new_tx iR iM eR eM row u counted = ok p)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : ZeroWinOk row p := by
  have text_zero_of : ∀ {mss tsRoom text : U64},
      TcpEffect.PlanNewTxText iR iM eR eM row u counted mss tsRoom text → text.val = 0 := by
    intro mss tsRoom text htr
    match htr with
    | .no_room .. => decide
    | .direct (sendable := sendable) (sendable_ok := hsd) (raw_ok := hraw) .. =>
      have sd0 : sendable.val = 0 := by
        split at hsd
        · exact sendable_counted_zero hsd hw hun
        · exact sendable_unsent_zero hsd hw hun
      have e1 := TcpEffect.min64_val hraw
      omega
    | .sack_cwnd_full .. => decide
    | .sack_capped (sendable := sendable) (sendable_ok := hsd) (raw_ok := hraw) (capped_ok := hcap) .. =>
      have sd0 : sendable.val = 0 := by
        split at hsd
        · exact sendable_counted_zero hsd hw hun
        · exact sendable_unsent_zero hsd hw hun
      have e1 := TcpEffect.min64_val hraw
      have e2 := TcpEffect.min64_val hcap
      omega
  have tail_zero_of : ∀ {mss tsRoom : U64} {epHolds : Bool} {out : output.Planned},
      TcpEffect.PlanNewTxTail iR iM eR eM row u mss tsRoom epHolds out → ZeroWinOk row out := by
    intro mss tsRoom epHolds out htail pl hpl hpos
    match htail with
    | .persist_probe (fits := fits) (persist_ok := hb1) (persist_guard := hc) (fits_ok := hi)
        (min_ok := hfits) .. =>
      have f0 := fits_zero hi hw hun
      have e5 := TcpEffect.min64_val hfits
      have hf0 : fits.val = 0 := by omega
      by_cases hgt : fits > 0#u64
      · exact (zero_val_absurd hf0 hgt).elim
      · cases hpl
        rw [ite_eq_right (fun h => absurd h hgt)]
        unfold TcpEffect.planNewTxPersistGuard at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨_, hbt⟩, hmu⟩, _⟩, _⟩, _⟩ := hc
        exact ⟨rfl, rfl, Or.inl ⟨by rw [hb1, hbt], hmu⟩⟩
    | .keep_alive .. =>
      cases hpl
      exact (zero_text_absurd rfl hpos).elim
    | .ack (ack_ok := ho) .. =>
      cases hpl
      exact (zero_text_absurd (plan_ack_text ho _ rfl) hpos).elim
    | .no_ack .. =>
      by_cases hu : u > 0#u64
      · simp only [hu, ↓reduceIte] at hpl; cases hpl
      · simp only [hu, ↓reduceIte] at hpl; cases hpl
  have go : ∀ out, TcpEffect.PlanNewTxRun iR iM eR eM row u counted out → out = p →
      ZeroWinOk row p := by
    intro out run heq
    subst heq
    match run with
    | .ecn_hold _ hecn => exact plan_ecn_hold_zero hecn hw hun
    | .send (text_run := htr) .. =>
      intro pl hpl hpos
      cases hpl
      have t0 := text_zero_of htr
      exact absurd hpos (by dsimp only; omega)
    | .zero_text (tail_run := htail) .. => exact tail_zero_of htail
    | .held_by_ep (tail_run := htail) .. => exact tail_zero_of htail
  exact go p ((TcpEffect.plan_new_tx_effect iR iM eR eM row u counted p).mp h) rfl

theorem plan_new_initial_zero {row : conn.Conn B E} {u : U64} {p : output.Planned}
    (h : output.Conn.plan_new_initial iR iM eR eM row u = ok p)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : ZeroWinOk row p := by
  match (TcpEffect.plan_new_initial_effect iR iM eR eM row u p).mp h with
  | .cold_tx (tx_ok := htx) .. => exact plan_new_tx_zero htx hw hun
  | .hot_pos (counted_ok := hc) (text_ok := ht) .. =>
    exact plan_new_text_zero ht (sendable_counted_zero hc hw hun) hw hun
  | .hot_zero (text_ok := ht) .. =>
    exact plan_new_text_zero ht (by decide) hw hun

theorem plan_new_cold_zero {row : conn.Conn B E} {u : U64} {p : output.Planned}
    (h : output.Conn.plan_new_cold iR iM eR eM row u = ok p)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : ZeroWinOk row p := by
  cases (TcpEffect.plan_new_cold_effect iR iM eR eM row u p).mp h with
  | limited_transmit hlt => exact absurd (plan_limited_transmit_none hlt hw) (by intro e; cases e)
  | initial _ _ hinit => exact plan_new_initial_zero hinit hw hun
  | tx _ _ htx => exact plan_new_tx_zero htx hw hun

theorem plan_syn_received_zero {row : conn.Conn B E} {p : output.Planned}
    (h : output.Conn.plan_syn_received iR iM eR eM row = ok p) : ZeroWinOk row p := by
  intro pl hpl hpos
  cases (TcpEffect.plan_syn_received_effect iR iM eR eM row _).mp h with
  | syn _ ho h => exact seg_or_nothing_zero (row := row) h (plan_syn_text ho) pl hpl hpos
  | fin _ _ _ =>
    cases hpl
    exact (zero_text_absurd rfl hpos).elim
  | ack _ _ ho h => exact seg_or_nothing_zero (row := row) h (plan_ack_text ho) pl hpl hpos

end TcpLayerTopTimersPlanZeroWindow
