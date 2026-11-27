import FictionetEngineDns
import Queue
import DnsEngineRetry
import DnsEngineTakeReplyRetry
import DnsProtoSpec
import DnsResolver

/-! # A server fault: `removeServer` and `consumeAttempt`, one spec per function

RFC 1035 7.2: "If a resolver gets a server error or other bizarre response
from a name server, it should remove it from SLIST, and may wish to schedule
an immediate transmission to the next candidate server address."

* `removed_spec`: server `j` is removed when bit `j` of the row's mask is set;
* `others_live_spec`: whether a server other than `k` is still live;
* `others_tried_total`, `leave_round_spec`: the round bookkeeping;
* `remove_server_spec`: with another live server, bit `k` is set, the row is
  due now with no preferred server, and one unit of work is spent; without
  one, the lookup ends (`finish` with `NoServers`);
* `consume_attempt_spec`: the answered transmission leaves the row;
* `live`, `live_remove`: the live server list as `rfc/dns` reads it, and
  setting bit `k` takes exactly server `k` out of it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineTakeReplyFault

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Std.Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-- Server `j` of row `p` is removed: bit `j` of its mask. -/
theorem removed_spec {S A : Std.Usize} (p : Pending S A) (j : Std.Usize) :
    lookup.removed p j = ok (decide (j.val < 64 ∧ p.removed.val / 2 ^ j.val % 2 = 1)) := by
  unfold lookup.removed
  by_cases hj : j >= 64#usize
  · have : ¬ (j.val < 64) := by scalar_tac
    simp [hj, this]
  · have hjv : j.val < 64 := by scalar_tac
    obtain ⟨z, hz, hzv, -⟩ := ok_of_spec
      (UScalar.ShiftRight_spec (x := p.removed) (y := j) (by scalar_tac))
    have hand : (z &&& 1#u64).val = p.removed.val / 2 ^ j.val % 2 := by
      rw [UScalar.val_and, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, hzv,
        Nat.shiftRight_eq_div_pow]
    simp only [hj, ↓reduceIte, hz, lift, bind_ok, bind_tc_ok]
    rcases Nat.mod_two_eq_zero_or_one (p.removed.val / 2 ^ j.val) with h | h
    · have hne : ¬ (z &&& 1#u64 = 1#u64) := fun he => by
        have := congrArg UScalar.val he
        rw [hand, h] at this
        simp at this
      simp [hne, h]
    · have he : z &&& 1#u64 = 1#u64 := UScalar.eq_of_val_eq (by rw [hand, h]; rfl)
      simp [he, h, hjv]

/-- The live servers among the first `count` of row `p` other than `k`. -/
theorem others_live_loop_spec {S A : Std.Usize} (p : Pending S A) (k count : Std.Usize) :
    ∀ (n : Nat) (other : Std.Usize), count.val - other.val = n →
      ∃ b, lookup.others_live_loop p.request p.current p.attempts p.attempt_count p.removed
          p.round p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.server_next p.remaining
          p.tcp p.edns p.udp_size p.middle_size_tried p.preferred k count other = ok b ∧
        (b = true ↔ ∃ j, other.val ≤ j ∧ j < count.val ∧ j ≠ k.val ∧
          ¬ (j < 64 ∧ p.removed.val / 2 ^ j % 2 = 1)) := by
  intro n
  induction n with
  | zero =>
    intro other hn
    have hge : ¬ (other < count) := by scalar_tac
    refine ⟨false, by unfold lookup.others_live_loop; simp [hge], ?_⟩
    constructor
    · intro h; cases h
    · rintro ⟨j, h1, h2, -⟩; omega
  | succ n ih =>
    intro other hn
    have hlt : other < count := by scalar_tac
    obtain ⟨o1, ho1, ho1v⟩ := usize_add_ok other 1#usize (by scalar_tac)
    obtain ⟨b, hb, hbiff⟩ := ih o1 (by simp at ho1v; omega)
    have hrm := removed_spec p other
    by_cases hk : other = k
    · refine ⟨b, ?_, ?_⟩
      · unfold lookup.others_live_loop
        have hne : (other != k) = false := by simp [hk]
        simp only [hlt, ↓reduceIte, hne, Bool.false_eq_true, ho1, bind_ok, bind_tc_ok, hb]
      · rw [hbiff]
        constructor
        · rintro ⟨j, h1, h2, h3, h4⟩; exact ⟨j, by simp at ho1v; omega, h2, h3, h4⟩
        · rintro ⟨j, h1, h2, h3, h4⟩
          refine ⟨j, ?_, h2, h3, h4⟩
          have : j ≠ other.val := by rw [hk]; exact h3
          simp at ho1v; omega
    · have hne : (other != k) = true := by simp [bne_iff_ne, hk]
      by_cases hr : other.val < 64 ∧ p.removed.val / 2 ^ other.val % 2 = 1
      · refine ⟨b, ?_, ?_⟩
        · unfold lookup.others_live_loop
          simp only [hlt, ↓reduceIte, hne, hrm, decide_eq_true hr, ho1, bind_ok, bind_tc_ok, hb]
        · rw [hbiff]
          constructor
          · rintro ⟨j, h1, h2, h3, h4⟩; exact ⟨j, by simp at ho1v; omega, h2, h3, h4⟩
          · rintro ⟨j, h1, h2, h3, h4⟩
            refine ⟨j, ?_, h2, h3, h4⟩
            have : j ≠ other.val := fun he => by rw [he] at h4; exact h4 hr
            simp at ho1v; omega
      · refine ⟨true, ?_, ?_⟩
        · unfold lookup.others_live_loop
          simp only [hlt, ↓reduceIte, hne, hrm, decide_eq_false hr, Bool.false_eq_true, bind_ok, bind_tc_ok]
        · refine ⟨fun _ => ⟨other.val, le_refl _, by scalar_tac, fun h => hk ?_, hr⟩, fun _ => rfl⟩
          exact UScalar.eq_of_val_eq h

/-- `others_live`: whether a server of the lookup other than `k` is not removed. -/
theorem others_live_spec {S A : Std.Usize} (p : Pending S A) (k : Std.Usize) :
    ∃ b, lookup.others_live p k = ok b ∧
      (b = true ↔ ∃ j, j < (if p.request.server_count < S then p.request.server_count else S).val ∧
        j ≠ k.val ∧ ¬ (j < 64 ∧ p.removed.val / 2 ^ j % 2 = 1)) := by
  have hcnt : lookup.server_count p.request =
      ok (if p.request.server_count < S then p.request.server_count else S) := by
    unfold lookup.server_count; split <;> rfl
  obtain ⟨b, hb, hbiff⟩ := others_live_loop_spec p k
    (if p.request.server_count < S then p.request.server_count else S) _ 0#usize rfl
  refine ⟨b, ?_, ?_⟩
  · unfold lookup.others_live
    simp only [hcnt, bind_ok, bind_tc_ok]
    exact hb
  · rw [hbiff]
    constructor
    · rintro ⟨j, -, h2, h3, h4⟩; exact ⟨j, h2, h3, h4⟩
    · rintro ⟨j, h2, h3, h4⟩; exact ⟨j, by simp, h2, h3, h4⟩

/-- `round_place` always ends. -/
theorem round_place_loop_total {S A : Std.Usize} (p : Pending S A) (k : Std.Usize) :
    ∀ (n : Nat) (at_ : Std.Usize), p.round_count.val - at_.val = n →
      ∃ r, lookup.round_place_loop p k at_ = ok r := by
  intro n
  induction n with
  | zero =>
    intro at_ hn
    have hge : ¬ (at_ < p.round_count) := by scalar_tac
    exact ⟨p.round_count, by unfold lookup.round_place_loop; simp only [hge, ↓reduceIte]⟩
  | succ n ih =>
    intro at_ hn
    have hlt : at_ < p.round_count := by scalar_tac
    obtain ⟨a1, ha1, ha1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
    obtain ⟨r, hr⟩ := ih a1 (by simp at ha1v; omega)
    by_cases hS : at_ < S
    · have hl : at_.val < p.round.val.length := by rw [p.round.property]; scalar_tac
      have hidx : Array.index_usize p.round at_ = ok (p.round.val[at_.val]'hl) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl]
      by_cases he : UScalar.cast .Usize (p.round.val[at_.val]'hl) = k
      · exact ⟨at_, by unfold lookup.round_place_loop; simp [hlt, hS, hidx, lift, he]⟩
      · exact ⟨r, by unfold lookup.round_place_loop; simp [hlt, hS, hidx, lift, he, ha1, hr]⟩
    · exact ⟨r, by unfold lookup.round_place_loop; simp [hlt, hS, ha1, hr]⟩

/-- `others_tried` always ends. -/
theorem others_tried_total {S A : Std.Usize} (p : Pending S A) (k : Std.Usize) :
    ∃ b, lookup.others_tried p k = ok b := by
  have hcnt : lookup.server_count p.request =
      ok (if p.request.server_count < S then p.request.server_count else S) := by
    unfold lookup.server_count; split <;> rfl
  have hin : ∀ j, ∃ b, lookup.in_round p j = ok b := by
    intro j
    obtain ⟨r, hr⟩ := round_place_loop_total p j p.round_count.val 0#usize (by simp)
    exact ⟨decide (r < p.round_count), by unfold lookup.in_round lookup.round_place; simp only [hr, bind_ok, bind_tc_ok]⟩
  have hloop : ∀ (count : Std.Usize) (n : Nat) (other : Std.Usize), count.val - other.val = n →
      ∃ b, lookup.others_tried_loop p.request p.current p.attempts p.attempt_count p.removed
        p.round p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.server_next p.remaining
        p.tcp p.edns p.udp_size p.middle_size_tried p.preferred k count other = ok b := by
    intro count n
    induction n with
    | zero =>
      intro other hn
      have hge : ¬ (other < count) := by scalar_tac
      exact ⟨true, by unfold lookup.others_tried_loop; simp [hge]⟩
    | succ n ih =>
      intro other hn
      have hlt : other < count := by scalar_tac
      obtain ⟨o1, ho1, ho1v⟩ := usize_add_ok other 1#usize (by scalar_tac)
      obtain ⟨b, hb⟩ := ih o1 (by simp at ho1v; omega)
      have hrm := removed_spec p other
      obtain ⟨bi, hbi⟩ := hin other
      by_cases hk : other = k
      · have hne : (other != k) = false := by simp [hk]
        exact ⟨b, by unfold lookup.others_tried_loop; simp only [hlt, ↓reduceIte, hne,
          Bool.false_eq_true, ho1, bind_ok, bind_tc_ok, hb]⟩
      · have hne : (other != k) = true := by simp [bne_iff_ne, hk]
        by_cases hr : other.val < 64 ∧ p.removed.val / 2 ^ other.val % 2 = 1
        · exact ⟨b, by unfold lookup.others_tried_loop; simp only [hlt, ↓reduceIte, hne, hrm,
            decide_eq_true hr, ho1, bind_ok, bind_tc_ok, hb]⟩
        · cases bi with
          | true =>
            exact ⟨b, by unfold lookup.others_tried_loop; simp only [hlt, ↓reduceIte, hne, hrm,
              decide_eq_false hr, Bool.false_eq_true, hbi, bind_ok, bind_tc_ok, Bool.not_false,
              ho1, hb]⟩
          | false =>
            exact ⟨false, by unfold lookup.others_tried_loop; simp only [hlt, ↓reduceIte, hne,
              hrm, decide_eq_false hr, Bool.false_eq_true, hbi, bind_ok, bind_tc_ok,
              Bool.not_false]⟩
  obtain ⟨b, hb⟩ := hloop _ _ 0#usize rfl
  exact ⟨b, by unfold lookup.others_tried; simp only [hcnt, bind_ok, bind_tc_ok]; exact hb⟩

/-- `leave_round_loop` always ends, for a round within its array. -/
theorem leave_round_loop_total {S : Std.Usize} (count : Std.Usize) (hc : count.val ≤ S.val) :
    ∀ (n : Nat) (a : Array Std.U8 S) (at_ : Std.Usize), count.val - at_.val = n →
      at_.val < count.val → ∃ r, lookup.leave_round_loop a count at_ = ok r := by
  intro n
  induction n with
  | zero => intro a at_ hn hat; omega
  | succ n ih =>
    intro a at_ hn hat
    obtain ⟨i, hi, hiv⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
    by_cases hlt : i < count
    · have hl : i.val < a.val.length := by rw [a.property]; scalar_tac
      have hidx : Array.index_usize a i = ok (a.val[i.val]'hl) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl]
      obtain ⟨a1, ha1, -⟩ := ok_of_spec (Array.update_spec a at_ (a.val[i.val]'hl) (by scalar_tac))
      obtain ⟨r, hr⟩ := ih a1 i (by simp at hiv; omega) (by scalar_tac)
      exact ⟨r, by unfold lookup.leave_round_loop
                   simp only [hi, hlt, ↓reduceIte, hidx, ha1, hr, bind_ok, bind_tc_ok]⟩
    · exact ⟨a, by unfold lookup.leave_round_loop; simp only [hi, hlt, ↓reduceIte, bind_ok,
        bind_tc_ok]⟩

/-- `leave_round` changes only the round. -/
theorem leave_round_spec {S A : Std.Usize} (p : Pending S A) (k : Std.Usize)
    (hrc : p.round_count.val ≤ S.val) :
    ∃ round rc, lookup.leave_round p k = ok { p with round := round, round_count := rc } := by
  obtain ⟨place, hplace⟩ := round_place_loop_total p k p.round_count.val 0#usize (by simp)
  unfold lookup.leave_round lookup.round_place
  simp only [hplace, bind_ok, bind_tc_ok]
  by_cases hlt : place < p.round_count
  · obtain ⟨a, ha⟩ := leave_round_loop_total p.round_count hrc _ p.round place rfl (by scalar_tac)
    obtain ⟨rc, hrc', -⟩ := ok_of_spec
      (UScalar.sub_spec (x := p.round_count) (y := 1#usize) (by scalar_tac))
    exact ⟨a, rc, by simp only [hlt, ↓reduceIte, ha, hrc', bind_ok, bind_tc_ok]⟩
  · exact ⟨p.round, p.round_count, by simp only [hlt, ↓reduceIte]; try rfl⟩

/-- `removeServer` of server `k` for the lookup at position `at_` in slot
`slot` (RFC 1035 7.2): with another live server, bit `k` is set in the mask,
only the round changes besides, the row is due now with no preferred server,
and one unit of work is spent; with none, the lookup ends with `NoServers`. -/
theorem remove_server_spec {L S A C Q P X : Std.Usize} (self : Dns L S A C Q P X)
    (at_ slot k : Std.Usize) (p : Pending S A)
    (hrow : self.lookups.rows.val[slot.val]? = some p) (hk : k.val < 64)
    (hrc : p.round_count.val ≤ S.val)
    (hcred : 0 < p.remaining.val → 2 ≤ self.client_credits.val) :
    ((∃ j, j < (if p.request.server_count < S then p.request.server_count else S).val ∧
        j ≠ k.val ∧ ¬ (j < 64 ∧ p.removed.val / 2 ^ j % 2 = 1)) →
      ∃ mask round rc rem cred, retry.Dns.remove_server self at_ slot k =
        ok { self with
              client_credits := cred,
              lookups := { self.lookups with
                rows := Aeneas.Std.Array.set self.lookups.rows slot
                  { p with
                    removed := mask, round := round, round_count := rc, next := self.now,
                    preferred := none, remaining := rem } } } ∧
        mask.val = p.removed.val ||| 2 ^ k.val ∧
        (0 < p.remaining.val → rem.val = p.remaining.val - 1 ∧
          cred.val = self.client_credits.val - 2) ∧
        (p.remaining.val = 0 → rem = p.remaining ∧ cred = self.client_credits)) ∧
    ((¬ ∃ j, j < (if p.request.server_count < S then p.request.server_count else S).val ∧
        j ≠ k.val ∧ ¬ (j < 64 ∧ p.removed.val / 2 ^ j % 2 = 1)) →
      retry.Dns.remove_server self at_ slot k = tick.Dns.finish self at_ Failure.NoServers) := by
  obtain ⟨hsl, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
  obtain ⟨b, hb, hbiff⟩ := others_live_spec p k
  refine ⟨fun hex => ?_, fun hnot => ?_⟩
  · have hbt : b = true := hbiff.mpr hex
    obtain ⟨tried, htried⟩ := others_tried_total p k
    obtain ⟨sh, hsh, hshv, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_spec (x := 1#u64) (y := k) (UScalar.size .U64) (by scalar_tac) rfl)
    have hshval : sh.val = 2 ^ k.val := by
      rw [hshv, show (1#u64).val = 1 from rfl, Nat.one_shiftLeft]
      have hsz : UScalar.size .U64 = 2 ^ 64 := by rw [UScalar.size_def]; rfl
      rw [hsz]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)
    have hrc1 : ({ p with removed := p.removed ||| sh } : Pending S A).round_count.val ≤ S.val := hrc
    obtain ⟨round, rc, hlr⟩ := leave_round_spec { p with removed := p.removed ||| sh } k hrc1
    let row2 : Pending S A := if tried then
        { ({ p with removed := p.removed ||| sh } : Pending S A) with
          round := round, round_count := 0#usize }
      else { ({ p with removed := p.removed ||| sh } : Pending S A) with
          round := round, round_count := rc }
    let row3 : Pending S A := { row2 with next := self.now, preferred := none }
    have hrow3 := DnsEngineTakeReplyRetry.set_get self.lookups.rows slot p row3 hrow
    let self3 : Dns L S A C Q P X :=
      { self with lookups := { self.lookups with
          rows := Aeneas.Std.Array.set self.lookups.rows slot row3 } }
    have hcred3 : 0 < row3.remaining.val → 2 ≤ self3.client_credits.val := by
      simp only [row3, row2, self3]; split <;> exact hcred
    obtain ⟨rem, cred, hsp, h1, h2⟩ := DnsEngineTakeReplyRetry.spend_spec self3 slot row3
      hrow3 hcred3
    have hrem3 : row3.remaining = p.remaining := by
      simp only [row3, row2]; split <;> rfl
    refine ⟨p.removed ||| sh, round, (if tried then 0#usize else rc), rem, cred, ?_,
      by rw [UScalar.val_or, hshval], by rw [← hrem3]; exact h1, by rw [← hrem3]; exact h2⟩
    have hL : retry.Dns.remove_server self at_ slot k =
        (do
          let row1 ← lookup.leave_round { p with removed := p.removed ||| sh } k
          let row2 ← if tried then ok { row1 with round_count := 0#usize } else ok row1
          retry.Dns.spend
            { self with lookups := { self.lookups with
                rows := Aeneas.Std.Array.set self.lookups.rows slot
                  { row2 with next := self.now, preferred := none } } } slot) := by
      unfold retry.Dns.remove_server
      simp only [hidx, bind_ok, bind_tc_ok, hb, hbt, ↓reduceIte, htried, Array.index_mut_usize,
        hsh, lift]
      rfl
    rw [hL, hlr]
    simp only [bind_ok, bind_tc_ok]
    by_cases ht : tried = true
    · simp only [ht, ↓reduceIte, bind_ok, bind_tc_ok]
      refine (congrArg (fun s => retry.Dns.spend s slot) ?_).trans (hsp.trans ?_)
      · simp only [self3, row3, row2, ht, ↓reduceIte]
        try rfl
      · simp only [self3, row3, row2, ht, ↓reduceIte, DnsEngineTakeReplyRetry.set_set]
        try rfl
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, bind_ok, bind_tc_ok]
      refine (congrArg (fun s => retry.Dns.spend s slot) ?_).trans (hsp.trans ?_)
      · simp only [self3, row3, row2, ht, Bool.false_eq_true, ↓reduceIte]
        try rfl
      · simp only [self3, row3, row2, ht, Bool.false_eq_true, ↓reduceIte,
          DnsEngineTakeReplyRetry.set_set]
        try rfl
  · have hbf : b = false := by
      cases hb' : b with
      | false => rfl
      | true => exact absurd (hbiff.mp hb') hnot
    unfold retry.Dns.remove_server
    simp only [hidx, bind_ok, bind_tc_ok, hb, hbf, Bool.false_eq_true, ↓reduceIte]

/-- `table::remove` always ends. -/
theorem remove_loop_total {T K : Type} {N : Std.Usize} (inst : table.Test K T) (test : K)
    (htot : ∀ x, ∃ b, inst.test test x = ok b) (count : Std.Usize) :
    ∀ (n : Nat) (rows : Array T N) (kept at_ : Std.Usize), kept.val ≤ at_.val →
      count.val - at_.val = n →
      ∃ r, table.remove_loop inst rows count test kept at_ = ok r := by
  intro n
  induction n with
  | zero =>
    intro rows kept at_ hka hn
    have hge : ¬ (at_ < count) := by scalar_tac
    exact ⟨(kept, rows), by unfold table.remove_loop; simp only [hge, ↓reduceIte]⟩
  | succ n ih =>
    intro rows kept at_ hka hn
    have hlt : at_ < count := by scalar_tac
    obtain ⟨a1, ha1, ha1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
    by_cases hN : at_ < N
    · have hl : at_.val < rows.val.length := by rw [rows.property]; scalar_tac
      have hidx : Array.index_usize rows at_ = ok (rows.val[at_.val]'hl) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl]
      obtain ⟨b, hb⟩ := htot (rows.val[at_.val]'hl)
      cases b with
      | true =>
        obtain ⟨r, hr⟩ := ih rows kept a1 (by simp at ha1v; omega) (by simp at ha1v; omega)
        exact ⟨r, by unfold table.remove_loop; simp [hlt, hN, hidx, hb, ha1, hr]⟩
      | false =>
        obtain ⟨rows1, hu, -⟩ := ok_of_spec
          (Array.update_spec rows kept (rows.val[at_.val]'hl) (by scalar_tac))
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok kept 1#usize (by scalar_tac)
        obtain ⟨r, hr⟩ := ih rows1 k1 a1 (by simp at ha1v hk1v; omega)
          (by simp at ha1v; omega)
        exact ⟨r, by unfold table.remove_loop; simp [hlt, hN, hidx, hb, hu, hk1, ha1, hr]⟩
    · obtain ⟨r, hr⟩ := ih rows kept a1 (by simp at ha1v; omega) (by simp at ha1v; omega)
      exact ⟨r, by unfold table.remove_loop; simp [hlt, hN, ha1, hr]⟩

/-- `consumeAttempt`: only the row's transmissions change. -/
theorem consume_attempt_spec {L S A C Q P X : Std.Usize} (self : Dns L S A C Q P X)
    (slot : Std.Usize) (route : Route) (id : Std.U16) (p : Pending S A)
    (hrow : self.lookups.rows.val[slot.val]? = some p) :
    ∃ cnt arr, retry.Dns.consume_attempt self slot route id =
      ok { self with
            lookups := { self.lookups with
              rows := Aeneas.Std.Array.set self.lookups.rows slot
                { p with attempts := arr, attempt_count := cnt } } } := by
  obtain ⟨-, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
  have htot : ∀ a : Attempt, ∃ b,
      table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt.test
        { route := route, id := id } a = ok b := by
    intro a
    unfold table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt.test
    by_cases hid : a.id = id
    · obtain ⟨b, hb⟩ := DnsEngineRetry.route_same_total a.route route
      exact ⟨b, by simp [hid, hb]⟩
    · exact ⟨false, by simp [bne_iff_ne, hid]⟩
  obtain ⟨⟨cnt, arr⟩, hr⟩ := remove_loop_total
    table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt { route := route, id := id }
    htot p.attempt_count _ p.attempts 0#usize 0#usize (by simp) rfl
  refine ⟨cnt, arr, ?_⟩
  have hmut : Array.index_mut_usize self.lookups.rows slot =
      ok (p, Aeneas.Std.Array.set self.lookups.rows slot) := by
    simp [Array.index_mut_usize, hidx]
  unfold retry.Dns.consume_attempt table.remove
  rw [hmut]
  simp only [bind_tc_ok, bind_ok]
  show (do
      let (i, a) ← table.remove_loop table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt
        p.attempts p.attempt_count { route := route, id := id } 0#usize 0#usize
      let a1 := Aeneas.Std.Array.set self.lookups.rows slot
        { p with attempts := a, attempt_count := i }
      ok { self with lookups := { self.lookups with rows := a1 } }) = _
  rw [hr]
  simp only [bind_tc_ok, bind_ok]

/-! ## The live server list after a server fault (RFC 1035 7.2)

The live servers of a lookup are its first `count` configured servers whose
bit in the `removed` mask is clear, as the endpoints `rfc/dns` reads. Setting
bit `k` takes exactly server `k` out: when the configured servers are
distinct, that is `Dns.Resolver.PruneRecommended`'s
`after = before.filter (· ≠ server)`. -/

local macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))

/-- The live servers of a mask `m` over the servers `sv`. -/
def live {S : Std.Usize} (sv : Array Endpoint S) (cnt m : Nat) : List Dns.Endpoint :=
  (List.range cnt).filterMap fun j =>
    if j < 64 ∧ m / 2 ^ j % 2 = 1 then none else (sv.val[j]?).map fun e => epOf(e)

theorem bit_or (m k j : Nat) (hk : k < 64) :
    ((j < 64 ∧ (m ||| 2 ^ k) / 2 ^ j % 2 = 1) ↔ ((j < 64 ∧ m / 2 ^ j % 2 = 1) ∨ j = k)) := by
  have hb : ∀ x i : Nat, (x / 2 ^ i % 2 = 1) ↔ x.testBit i = true := by
    intro x i
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp
  rw [hb, hb, Nat.testBit_or, Nat.testBit_two_pow]
  constructor
  · rintro ⟨hj, h⟩
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact Or.inl ⟨hj, h⟩
    · right; simpa [eq_comm] using h
  · rintro (⟨hj, h⟩ | h)
    · exact ⟨hj, by simp [h]⟩
    · subst h; exact ⟨hk, by simp⟩

/-- Setting bit `k` removes server `k` and no other: with distinct servers,
the new live list is the old one without server `k`. -/
theorem live_remove {S : Std.Usize} (sv : Array Endpoint S) (cnt m k : Nat) (hk : k < 64)
    (hks : k < S.val)
    (hdist : ∀ i j (hi : i < S.val) (hj : j < S.val), i < cnt → j < cnt →
      epOf(sv.val[i]'(by rw [sv.property]; exact hi)) =
        epOf(sv.val[j]'(by rw [sv.property]; exact hj)) → i = j)
    (hkc : k < cnt) :
    live sv cnt (m ||| 2 ^ k) =
      (live sv cnt m).filter (· ≠ epOf(sv.val[k]'(by rw [sv.property]; exact hks))) := by
  have hksl : k < sv.val.length := by rw [sv.property]; exact hks
  unfold live
  rw [List.filter_filterMap]
  apply List.filterMap_congr
  intro j hj
  rw [List.mem_range] at hj
  have hbit := bit_or m k j hk
  by_cases hjk : j = k
  · rw [hjk]
    have h1 : k < 64 ∧ (m ||| 2 ^ k) / 2 ^ k % 2 = 1 := (bit_or m k k hk).mpr (Or.inr rfl)
    simp only [h1, and_self, ↓reduceIte]
    by_cases hr : k < 64 ∧ m / 2 ^ k % 2 = 1
    · simp only [hr, and_self, ↓reduceIte, Option.filter_none]
    · have hr2 : ¬ (m / 2 ^ k % 2 = 1) := fun h => hr ⟨hk, h⟩
      simp only [true_and, hr2, ↓reduceIte, List.getElem?_eq_getElem hksl, Option.map_some,
        Option.filter_some, ne_eq, eq_self_iff_true, not_true_eq_false, decide_false,
        Bool.false_eq_true]
  · by_cases hr : j < 64 ∧ m / 2 ^ j % 2 = 1
    · have h1 : j < 64 ∧ (m ||| 2 ^ k) / 2 ^ j % 2 = 1 := hbit.mpr (Or.inl hr)
      simp only [h1, hr, and_self, ↓reduceIte, Option.filter_none]
    · have hnot : ¬ (j < 64 ∧ (m ||| 2 ^ k) / 2 ^ j % 2 = 1) := fun h => by
        rcases hbit.mp h with h | h
        · exact hr h
        · exact hjk h
      simp only [hnot, hr, ↓reduceIte]
      by_cases hjs : j < S.val
      · have hjsl : j < sv.val.length := by rw [sv.property]; exact hjs
        have hne : epOf(sv.val[j]'hjsl) ≠ epOf(sv.val[k]'hksl) :=
          fun h => hjk (hdist j k hjs hks hj hkc h)
        simp only [List.getElem?_eq_getElem hjsl, Option.map_some, Option.filter_some, ne_eq,
          hne, not_false_eq_true, decide_true, ↓reduceIte]
      · have hjn : sv.val.length ≤ j := by rw [sv.property]; omega
        simp only [List.getElem?_eq_none hjn, Option.map_none, Option.filter_none]


end DnsEngineTakeReplyFault
