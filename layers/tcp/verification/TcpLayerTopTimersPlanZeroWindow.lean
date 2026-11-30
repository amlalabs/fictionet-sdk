import TcpLayerTopTimersPlan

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok min64_val max64_val sub0_val)
open TcpLayerTopTimersPlan (first_hole_total)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersPlanZeroWindow

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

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

private theorem zero_text_absurd {q : output.Plan} (hq : q.text = 0#u64)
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
  unfold output.Conn.fits at h
  obtain ⟨w, hw1, h⟩ := bind_ok_inv h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨room, hroom, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have e1 := min64_val hw1
  have e2 := add_ok _ _ _ hi
  have e3 := sub0_val hroom
  have e4 := min64_val hi1
  have e5 := min64_val h
  omega

theorem sendable_unsent_zero {row : conn.Conn B E} {u mss v : U64}
    (h : output.Conn.sendable_unsent iR iM eR eM row u mss = ok v)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : v.val = 0 := by
  unfold output.Conn.sendable_unsent at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hu : u.val ≤ row.incarnation.send.window.val := hc.2
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have e1 := min64_val hi
    have e2 := min64_val h
    omega
  · obtain ⟨w, hw1, h⟩ := bind_ok_inv h
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    obtain ⟨us, hus, h⟩ := bind_ok_inv h
    obtain ⟨bt, hbt, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    have e1 := min64_val hw1
    have e2 := add_ok _ _ _ hi
    have e3 := sub0_val hus
    have e4 := min64_val hbt
    split at h
    · have e5 := min64_val h
      omega
    · rw [← ok_inj h]
      decide

theorem sendable_counted_zero {row : conn.Conn B E} {u mss v : U64}
    (h : output.Conn.sendable_counted iR iM eR eM row u mss = ok v)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : v.val = 0 := by
  unfold output.Conn.sendable_counted at h
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  have t0 := sendable_unsent_zero ht hw hun
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    have e := min64_val h
    omega
  · rw [← ok_inj h]
    exact t0

theorem plan_ack_text {row : conn.Conn B E} {o : Option output.Plan}
    (h : output.Conn.plan_ack iR iM eR eM row = ok o) :
    ∀ q, o = some q → q.text = 0#u64 := by
  unfold output.Conn.plan_ack at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  intro q hq
  split at h
  · rw [← ok_inj h] at hq
    cases hq
    rfl
  · rw [← ok_inj h] at hq
    cases hq

theorem plan_syn_text {row : conn.Conn B E} {flags : U8} {o : Option output.Plan}
    (h : output.Conn.plan_syn iR iM eR eM row flags = ok o) :
    ∀ q, o = some q → q.text = 0#u64 := by
  unfold output.Conn.plan_syn at h
  split at h
  · intro q hq
    rw [← ok_inj h] at hq
    cases hq
    rfl
  · exact plan_ack_text h

/-- `segment_or_nothing` of an option whose plans carry no text. -/
private theorem seg_or_nothing_zero {row : conn.Conn B E} {o : Option output.Plan}
    {p : output.Planned} (h : output.segment_or_nothing o = ok p)
    (ho : ∀ q, o = some q → q.text = 0#u64) : ZeroWinOk row p := by
  intro pl hpl hpos
  cases o with
  | none =>
    simp only [output.segment_or_nothing] at h
    rw [← ok_inj h] at hpl
    cases hpl
  | some q =>
    simp only [output.segment_or_nothing] at h
    rw [← ok_inj h] at hpl
    cases hpl
    exact (zero_text_absurd (ho _ rfl) hpos).elim

theorem plan_again_text {row : conn.Conn B E} {start text : U64} {p : output.Plan}
    (h : output.Conn.plan_again iR iM eR eM row start text = ok p) :
    p.text = text ∧ p.seq = start := by
  unfold output.Conn.plan_again at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact ⟨rfl, rfl⟩
  · rw [← ok_inj h]
    exact ⟨rfl, rfl⟩

private theorem sat_add_zero_le {a w i : U64} (hw : w.val = 0)
    (h : lift (core.num.U64.saturating_add a w) = ok i) : i.val ≤ a.val := by
  simp only [lift] at h
  rw [← ok_inj h, core.num.U64.saturating_add_val_eq]
  have := Nat.min_le_right (UScalar.max .U64) (a.val + w.val)
  omega

/-! ## The retransmission planners -/

theorem plan_first_zero (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E}
    {o : Option output.Plan}
    (h : output.Conn.plan_first iR iM eR eM row = ok o)
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0) :
    ∀ q, o = some q → q.text.val = 0 ∨ (q.text.val = 1 ∧ q.seq = row.incarnation.send.next ∧
      row.incarnation.send.next = row.incarnation.send.una ∧ row.incarnation.send.una < row.incarnation.send.max) := by
  unfold output.Conn.plan_first at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · rename_i hc
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    intro q hq
    rw [← ok_inj h] at hq
    cases hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨_, hnu⟩, hum⟩, _⟩, _⟩, _⟩ := hc
    exact Or.inr ⟨rfl, hnu.symm, hnu, hum⟩
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨frm, hfrm, h⟩ := bind_ok_inv h
  obtain ⟨⟨hs, he⟩, hhole, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨hs', he', hhole', hhb⟩ := first_hole_total eR eM lwE row.sacked frm row.incarnation.send.max hlen
  rw [hhole'] at hhole
  have e := Prod.mk.inj (ok_inj hhole)
  have hhb2 : hs.val < he.val → frm.val ≤ hs.val := fun hl => by
    have := hhb (by rw [e.1, e.2]; exact hl)
    rw [← e.1]
    exact this.1
  have hfrmv := max64_val hfrm
  obtain ⟨⟨st, av⟩, hsa, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hst : row.incarnation.send.una.val ≤ st.val := by
    split at hsa
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hlt : hs.val < he.val := hc.2
      have hge := hhb2 hlt
      obtain ⟨_, -, hsa⟩ := bind_ok_inv hsa
      obtain ⟨_, -, hsa⟩ := bind_ok_inv hsa
      obtain ⟨_, -, hsa⟩ := bind_ok_inv hsa
      obtain ⟨_, -, hsa⟩ := bind_ok_inv hsa
      obtain ⟨_, -, hsa⟩ := bind_ok_inv hsa
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hsa)
      omega
    · obtain ⟨_, -, hsa⟩ := bind_ok_inv hsa
      obtain ⟨_, -, hsa⟩ := bind_ok_inv hsa
      obtain ⟨_, -, hsa⟩ := bind_ok_inv hsa
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hsa)
      exact le_refl _
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have e1 := sat_add_zero_le hw hi1
  obtain ⟨room, hroom, h⟩ := bind_ok_inv h
  have e2 := sub0_val hroom
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  have e3 := min64_val hi4
  obtain ⟨p, hp, h⟩ := bind_ok_inv h
  obtain ⟨hpt, -⟩ := plan_again_text hp
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  intro q hq
  split at h
  · rw [← ok_inj h] at hq
    cases hq
  · rw [← ok_inj h] at hq
    cases hq
    left
    rw [hpt]
    omega

theorem plan_lost_zero (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E}
    {o : Option output.Plan}
    (h : output.Conn.plan_lost iR iM eR eM row = ok o)
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0) :
    ∀ q, o = some q → q.text.val = 0 := by
  unfold output.Conn.plan_lost at h
  obtain ⟨frm, hfrm, h⟩ := bind_ok_inv h
  obtain ⟨edge, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨hs, he⟩, hhole, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨hs', he', hhole', hhb⟩ := first_hole_total eR eM lwE row.sacked frm edge hlen
  rw [hhole'] at hhole
  have e := Prod.mk.inj (ok_inj hhole)
  have hhb2 : hs.val < he.val → frm.val ≤ hs.val := fun hl => by
    have := hhb (by rw [e.1, e.2]; exact hl)
    rw [← e.1]
    exact this.1
  have hfrmv := max64_val hfrm
  intro q hq
  split at h
  · rw [← ok_inj h] at hq
    cases hq
  · rename_i hc
    have hlt : hs.val < he.val := by
      have : ¬ (he.val ≤ hs.val) := hc
      omega
    have hge := hhb2 hlt
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    have e1 := sat_add_zero_le hw hi2
    obtain ⟨room, hroom, h⟩ := bind_ok_inv h
    have e2 := sub0_val hroom
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    have e3 := min64_val htext
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h] at hq
      cases hq
    · obtain ⟨p, hp, h⟩ := bind_ok_inv h
      obtain ⟨hpt, -⟩ := plan_again_text hp
      rw [← ok_inj h] at hq
      cases hq
      rw [hpt]
      omega

theorem plan_resend_zero (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E}
    {o : Option output.Plan}
    (h : output.Conn.plan_resend iR iM eR eM row = ok o)
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0) :
    ∀ q, o = some q → q.text.val = 0 ∨ (q.text.val = 1 ∧ q.seq = row.incarnation.send.next ∧
      row.incarnation.send.next = row.incarnation.send.una ∧ row.incarnation.send.una < row.incarnation.send.max) := by
  unfold output.Conn.plan_resend at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · exact fun q hq => Or.inl (plan_lost_zero lwE h hlen hw q hq)
  · exact plan_first_zero (iR := iR) (iM := iM) lwE h hlen hw

theorem plan_limited_transmit_none {row : conn.Conn B E} {u : U64} {o : Option output.Plan}
    (h : output.Conn.plan_limited_transmit iR iM eR eM row u = ok o)
    (hw : row.incarnation.send.window.val = 0) : o = none := by
  unfold output.Conn.plan_limited_transmit at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · exact (ok_inj h).symm
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨text, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨limit, hlimit, h⟩ := bind_ok_inv h
    have e1 := min64_val hlimit
    obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
    have e2 := sub0_val hi5
    split at h
    · exact (ok_inj h).symm
    · rename_i hc
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
      obtain ⟨h1, h2⟩ := hc
      have h2' : ¬ (i5.val < text.val) := h2
      have z : (0#u64).val = 0 := by decide
      exact absurd (UScalar.eq_of_val_eq (by omega) : text = 0#u64) h1

/-! ## The new-text planners -/

theorem plan_new_text_zero {r0 : conn.Conn B E} {u text : U64} {p : output.Planned}
    (h : output.Conn.plan_new_text iR iM eR eM r0 u text = ok p)
    (htext : text.val = 0)
    (hw : r0.incarnation.send.window.val = 0)
    (hun : r0.incarnation.send.una.val ≤ r0.incarnation.send.next.val) : ZeroWinOk r0 p := by
  unfold output.Conn.plan_new_text at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  intro pl hpl hpos
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      rw [← ok_inj h] at hpl
      cases hpl
      exact absurd hpos (by dsimp only; omega)
    · rw [← ok_inj h] at hpl
      cases hpl
      exact absurd hpos (by dsimp only; omega)
  · obtain ⟨b, hb, h⟩ := bind_ok_inv h
    split at h
    · rename_i hc
      have hbt : b = true := by
        simp only [Bool.and_eq_true] at hc
        exact hc.1.1.1
      obtain ⟨fits, hfits, h⟩ := bind_ok_inv h
      have hf0 := fits_zero hfits hw hun
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · rename_i hgt
        exact (zero_val_absurd hf0 hgt).elim
      · rw [← ok_inj h] at hpl
        cases hpl
        refine ⟨rfl, rfl, Or.inl ⟨by rw [hb, hbt], ?_⟩⟩
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        exact hc.1.1.2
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
    have e1 := min64_val hi1
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    have e2 := min64_val htext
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
  unfold output.Conn.plan_new_tx at h
  split at h
  · exact plan_ecn_hold_zero h hw hun
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    intro pl hpl hpos
    split at h
    · obtain ⟨⟨s, _, text⟩, hst, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have hs_text : s = row.incarnation.send ∧ text.val = 0 := by
        split at hst
        · obtain ⟨sendable, hsd, hst⟩ := bind_ok_inv hst
          have sd0 : sendable.val = 0 := by
            split at hsd
            · exact sendable_counted_zero hsd hw hun
            · exact sendable_unsent_zero hsd hw hun
          obtain ⟨raw, hraw, hst⟩ := bind_ok_inv hst
          have e1 := min64_val hraw
          obtain ⟨⟨_, _⟩, -, hst⟩ := bind_ok_inv hst
          simp only [uncurry_apply_pair] at hst
          obtain ⟨⟨s1, i⟩, hs1, hst⟩ := bind_ok_inv hst
          simp only [uncurry_apply_pair] at hst
          have hsi : s1 = row.incarnation.send ∧ i.val = 0 := by
            split at hs1
            · obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
              obtain ⟨i3, hi3, hs1⟩ := bind_ok_inv hs1
              have i30 : i3.val = 0 := by
                split at hi3
                · rw [← ok_inj hi3]
                  decide
                · have e2 := min64_val hi3
                  omega
              have e2 := Prod.mk.inj (ok_inj hs1)
              exact ⟨e2.1.symm, by rw [← e2.2]; exact i30⟩
            · have e2 := Prod.mk.inj (ok_inj hs1)
              exact ⟨e2.1.symm, by rw [← e2.2]; omega⟩
          have e3 := Prod.mk.inj (ok_inj hst)
          have e4 := Prod.mk.inj e3.2
          exact ⟨e3.1.symm.trans hsi.1, by rw [← e4.2]; exact hsi.2⟩
        · have e3 := Prod.mk.inj (ok_inj hst)
          have e4 := Prod.mk.inj e3.2
          exact ⟨e3.1.symm, by rw [← e4.2]; decide⟩
      obtain ⟨rfl, t0⟩ := hs_text
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, -, h⟩ := bind_ok_inv h
          rw [← ok_inj h] at hpl
          cases hpl
          exact absurd hpos (by dsimp only; omega)
        · rw [← ok_inj h] at hpl
          cases hpl
          exact absurd hpos (by dsimp only; omega)
      · obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
        split at h
        · rename_i hc
          have hbt : b1 = true := by
            simp only [Bool.and_eq_true] at hc
            exact hc.1.1.1.1.2
          obtain ⟨i, hi, h⟩ := bind_ok_inv h
          have f0 := fits_zero hi hw hun
          obtain ⟨fits, hfits, h⟩ := bind_ok_inv h
          have e5 := min64_val hfits
          have hf0 : fits.val = 0 := by omega
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          split at h
          · rename_i hgt
            exact (zero_val_absurd hf0 hgt).elim
          · rw [← ok_inj h] at hpl
            cases hpl
            refine ⟨rfl, rfl, Or.inl ⟨by rw [hb1, hbt], ?_⟩⟩
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            exact hc.1.1.1.2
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
    · obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
      split at h
      · rename_i hc
        have hbt : b1 = true := by
          simp only [Bool.and_eq_true] at hc
          exact hc.1.1.1.1.2
        obtain ⟨i, hi, h⟩ := bind_ok_inv h
        have f0 := fits_zero hi hw hun
        obtain ⟨fits, hfits, h⟩ := bind_ok_inv h
        have e5 := min64_val hfits
        have hf0 : fits.val = 0 := by omega
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        split at h
        · rename_i hgt
          exact (zero_val_absurd hf0 hgt).elim
        · rw [← ok_inj h] at hpl
          cases hpl
          refine ⟨rfl, rfl, Or.inl ⟨by rw [hb1, hbt], ?_⟩⟩
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          exact hc.1.1.1.2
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

theorem plan_new_initial_zero {row : conn.Conn B E} {u : U64} {p : output.Planned}
    (h : output.Conn.plan_new_initial iR iM eR eM row u = ok p)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : ZeroWinOk row p := by
  unfold output.Conn.plan_new_initial at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · exact plan_new_tx_zero h hw hun
  · obtain ⟨⟨_, text⟩, ht, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have t0 : text.val = 0 := by
      split at ht
      · obtain ⟨t1, ht1, ht⟩ := bind_ok_inv ht
        have t10 := sendable_counted_zero ht1 hw hun
        have e := Prod.mk.inj (ok_inj ht)
        rw [← e.2]
        exact t10
      · have e := Prod.mk.inj (ok_inj ht)
        rw [← e.2]
        decide
    exact (plan_new_text_zero h t0 hw hun).of_same rfl rfl rfl rfl rfl

theorem plan_new_cold_zero {row : conn.Conn B E} {u : U64} {p : output.Planned}
    (h : output.Conn.plan_new_cold iR iM eR eM row u = ok p)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : ZeroWinOk row p := by
  unfold output.Conn.plan_new_cold at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  obtain rfl := plan_limited_transmit_none ho hw
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · exact plan_new_initial_zero h hw hun
  · exact plan_new_tx_zero h hw hun

theorem plan_new_zero {row : conn.Conn B E} {p : output.Planned}
    (h : output.Conn.plan_new iR iM eR eM row = ok p)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : ZeroWinOk row p := by
  unfold output.Conn.plan_new at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      exact seg_or_nothing_zero h (plan_ack_text ho)
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · exact (plan_new_cold_zero h hw hun).of_same rfl rfl rfl rfl rfl
      · obtain ⟨⟨_, text⟩, ht, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        have t0 : text.val = 0 := by
          split at ht
          · obtain ⟨t1, ht1, ht⟩ := bind_ok_inv ht
            have t10 := sendable_unsent_zero ht1 hw hun
            have e := Prod.mk.inj (ok_inj ht)
            rw [← e.2]
            exact t10
          · have e := Prod.mk.inj (ok_inj ht)
            rw [← e.2]
            decide
        exact (plan_new_text_zero h t0 hw hun).of_same rfl rfl rfl rfl rfl
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · exact plan_new_cold_zero h hw hun
    · obtain ⟨⟨_, text⟩, ht, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have t0 : text.val = 0 := by
        split at ht
        · obtain ⟨t1, ht1, ht⟩ := bind_ok_inv ht
          have t10 := sendable_unsent_zero ht1 hw hun
          have e := Prod.mk.inj (ok_inj ht)
          rw [← e.2]
          exact t10
        · have e := Prod.mk.inj (ok_inj ht)
          rw [← e.2]
          decide
      exact (plan_new_text_zero h t0 hw hun).of_same rfl rfl rfl rfl rfl

/-! ## The planner -/

theorem plan_owed_zero (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E} {p : output.Planned}
    (h : output.Conn.plan_owed iR iM eR eM row = ok p)
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : ZeroWinOk row p := by
  unfold output.Conn.plan_owed at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  have hr := plan_resend_zero lwE ho hlen hw
  cases o with
  | none =>
    have h' : output.Conn.plan_new iR iM eR eM row = ok p := h
    exact plan_new_zero h' hw hun
  | some q =>
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    intro pl hpl hpos
    split at h
    · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
      have hack := plan_ack_text ho1
      cases o1 with
      | none =>
        have h' : ok output.Planned.Held = ok p := h
        rw [← ok_inj h'] at hpl
        cases hpl
      | some a =>
        have h' : ok (output.Planned.Segment a) = ok p := h
        rw [← ok_inj h'] at hpl
        cases hpl
        exact (zero_text_absurd (hack _ rfl) hpos).elim
    · rw [← ok_inj h] at hpl
      cases hpl
      rcases hr _ rfl with q0 | ⟨q1, qs, qn, _⟩
      · omega
      · exact ⟨q1, qs, Or.inr qn⟩

theorem plan_open_zero (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E} {p : output.Planned}
    (h : output.Conn.plan_open iR iM eR eM row = ok p)
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : ZeroWinOk row p := by
  unfold output.Conn.plan_open at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    exact seg_or_nothing_zero h (plan_syn_text ho)
  · obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · exact (plan_new_zero h hw hun).of_same rfl rfl rfl rfl rfl
    · exact (plan_owed_zero lwE h hlen hw hun).of_same rfl rfl rfl rfl rfl

theorem plan_syn_received_zero {row : conn.Conn B E} {p : output.Planned}
    (h : output.Conn.plan_syn_received iR iM eR eM row = ok p) : ZeroWinOk row p := by
  unfold output.Conn.plan_syn_received at h
  intro pl hpl hpos
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    exact seg_or_nothing_zero (row := row) h (plan_syn_text ho) pl hpl hpos
  · obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        rw [← ok_inj h] at hpl
        cases hpl
        exact (zero_text_absurd rfl hpos).elim
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h
        exact seg_or_nothing_zero (row := row) h (plan_ack_text ho) pl hpl hpos
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      exact seg_or_nothing_zero (row := row) h (plan_ack_text ho) pl hpl hpos

/-- **Text planned into a zero send window** (RFC 9293 section 3.8.6.1). On a
row whose send window is zero, with SND.UNA <= SND.NXT and the SACK
scoreboard's length within its storage, every segment `output.Conn.plan`
returns with text carries one octet at SND.NXT, and only once the persist
timer has run out. -/
theorem plan_zero_window (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E}
    {p : output.Planned}
    (h : output.Conn.plan iR iM eR eM row = ok p)
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : ZeroWinOk row p := by
  unfold output.Conn.plan at h
  split at h
  all_goals first
    | exact plan_open_zero lwE h hlen hw hun
    | exact plan_syn_received_zero h
    | (obtain ⟨o, ho, h⟩ := bind_ok_inv h; first | exact seg_or_nothing_zero h (plan_ack_text ho) | exact seg_or_nothing_zero h (plan_syn_text ho))

#print axioms plan_zero_window

/-- **The zero-window probe at SND.UNA.** With the named input that the
persist timer is reached only with SND.NXT = SND.UNA (the body of the
`RowReads` clause `persist_rewound` on a row with a four-tuple), every text
segment planned into a zero send window is one octet at SND.UNA: the
zero-window probe of RFC 9293 section 3.8.6.1. -/
theorem plan_zero_window_probe (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E}
    {p : output.Planned}
    (h : output.Conn.plan iR iM eR eM row = ok p)
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (hrewound : row.incarnation.timers.persist.val ≤ row.now.val →
      row.incarnation.send.next = row.incarnation.send.una) :
    ∀ pl, p = output.Planned.Segment pl → 0 < pl.text.val →
      pl.text.val = 1 ∧ pl.seq = row.incarnation.send.una := by
  intro pl hpl hpos
  obtain ⟨h1, h2, ⟨h3, -⟩ | h3⟩ := plan_zero_window lwE h hlen hw hun pl hpl hpos
  · obtain ⟨r, hr, hriff⟩ := TcpLayerTopTimersPlan.reached_exists row.incarnation.timers.persist row.now
    rw [h3] at hr
    have hreach := hriff.mp (ok_inj hr).symm
    exact ⟨h1, h2.trans (hrewound hreach.1)⟩
  · exact ⟨h1, h2.trans h3⟩

#print axioms plan_zero_window_probe

/-- **The zero-window probe at SND.UNA, from the planner alone.** On a row whose send window is
zero, with SND.UNA <= SND.NXT <= SND.MAX, every text segment `output.Conn.plan` returns is one
octet at SND.UNA: a persist probe goes only with SND.MAX = SND.UNA, and the retransmission
timer's probe with SND.NXT = SND.UNA (RFC 9293 section 3.8.6.1). -/
theorem plan_zero_window_una (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E}
    {pl : output.Plan}
    (h : output.Conn.plan iR iM eR eM row = ok (.Segment pl))
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (hnm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hpos : 0 < pl.text.val) :
    pl.text.val = 1 ∧ pl.seq = row.incarnation.send.una := by
  obtain ⟨h1, h2, ⟨-, hmu⟩ | h3⟩ := plan_zero_window lwE h hlen hw hun pl rfl hpos
  · refine ⟨h1, h2.trans (UScalar.eq_of_val_eq ?_)⟩
    have := congrArg UScalar.val hmu
    omega
  · exact ⟨h1, h2.trans h3⟩

#print axioms plan_zero_window_una

end TcpLayerTopTimersPlanZeroWindow
