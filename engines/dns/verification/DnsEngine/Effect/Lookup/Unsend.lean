import FictionetEngineDns
import DnsEngine.Effect.Slots.ShiftUp

/-! # `lookup::unsend`, the one place proofs read it

Board decision (lost-unsent TCP queries, option (a)): one TCP send to server
`server` that never went out leaves the lookup's TCP count and its log of
sends: the latest TCP send to it in the log (`latestTcp`) is taken out, the
later entries moving up one (`unsent`). Nothing changes for a server past the
table, or when there is no such send or no TCP send counted. `unsend_effect`
is the only proof that reads the loops `lookup.unsend_loop0` and
`lookup.unsend_loop1`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace DnsEffect.Lookup

variable {S A : Usize}

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

private theorem usize_succ (a b : Usize) (h : a.val < b.val) :
    ∃ c : Usize, a + 1#usize = ok c ∧ c.val = a.val + 1 := by
  obtain ⟨c, hc, hv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨c, hc, by simpa using hv⟩

private theorem usize_pred (a : Usize) (h : 0 < a.val) :
    ∃ c : Usize, a - 1#usize = ok c ∧ c.val = a.val - 1 := by
  obtain ⟨c, hc, hv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨c, hc, by simp at hv; omega⟩

/-- Entry `j` of the log is a TCP send to server `server`. -/
def tcpHit (log : List Sent) (server j : Nat) : Bool :=
  (log.getD j Sent.ZERO).tcp && decide ((log.getD j Sent.ZERO).server.val = server)

/-- The latest position below `at_` (and the table's size `bound`) whose entry
is a TCP send to `server`, or `count` when there is none. -/
def latestFrom (log : List Sent) (bound server count : Nat) : Nat → Nat
  | 0 => count
  | at_ + 1 => if at_ < bound ∧ tcpHit log server at_ = true then at_
      else latestFrom log bound server count at_

/-- The latest logged TCP send to `server`, or the log's count. -/
def latestTcp (p : Pending S A) (server : Nat) : Nat :=
  latestFrom p.sent.val A.val server p.sent_count.val p.sent_count.val

/-- The log without its entry at `latestTcp`, the later entries up one. -/
def unsent (p : Pending S A) (server : Nat) : Array Sent A :=
  Array.from (DnsEffect.Slots.shiftUp p.sent.val (latestTcp p server + 1) p.sent_count.val)
    (by rw [DnsEffect.Slots.shiftUp_length, p.sent.property])

theorem latestFrom_succ (log : List Sent) (bound server count k : Nat) :
    latestFrom log bound server count (k + 1) =
      if k < bound ∧ tcpHit log server k = true then k else latestFrom log bound server count k :=
  rfl

theorem latestFrom_lt (log : List Sent) (bound server count at_ : Nat) (h : at_ ≤ count) :
    latestFrom log bound server count at_ < count →
      latestFrom log bound server count at_ < at_ ∧
        latestFrom log bound server count at_ < bound ∧
          tcpHit log server (latestFrom log bound server count at_) = true := by
  induction at_ with
  | zero => intro h1; simp [latestFrom] at h1
  | succ k ih =>
    intro h1
    unfold latestFrom at h1 ⊢
    split
    · rename_i hk; exact ⟨by omega, hk.1, hk.2⟩
    · rename_i hk
      simp only [hk, ↓reduceIte] at h1
      obtain ⟨a, b, c⟩ := ih (by omega) h1
      exact ⟨by omega, b, c⟩

/-- Once found, the scan keeps its answer. -/
private theorem loop0_found (a : Array Sent A) (server count found : Usize) (hf : found ≠ count) :
    ∀ at_ : Usize, lookup.unsend_loop0 a server count found at_ = ok found := by
  intro at_
  unfold lookup.unsend_loop0
  by_cases hz : at_ > 0#usize
  · have hzv : 0 < at_.val := by scalar_tac
    obtain ⟨at1, hat1, hv⟩ := usize_pred at_ hzv
    simp only [hz, ↓reduceIte, hat1, bind_ok, hf, decide_false, Bool.and_false, Bool.false_eq_true]
    exact loop0_found a server count found hf at1
  · simp only [hz, ↓reduceIte]
termination_by at_ => at_.val
decreasing_by all_goals omega

private theorem loop0_spec (a : Array Sent A) (server count : Usize) (at_ : Usize)
    (h : at_.val ≤ count.val) :
    ∃ r, lookup.unsend_loop0 a server count count at_ = ok r ∧
      r.val = latestFrom a.val A.val server.val count.val at_.val := by
  unfold lookup.unsend_loop0
  have hal : a.val.length = A.val := a.property
  by_cases hz : at_ > 0#usize
  · have hzv : 0 < at_.val := by scalar_tac
    obtain ⟨at1, hat1, hv⟩ := usize_pred at_ hzv
    have hsucc : at_.val = at1.val + 1 := by omega
    simp only [hz, ↓reduceIte, hat1, bind_ok]
    by_cases hA : at1 < A
    · have hAv : at1.val < A.val := hA
      have hl : at1.val < a.val.length := by omega
      have hidx : Array.index_usize a at1 = ok (a.val[at1.val]'hl) := by
        simp [Array.index_usize, List.getElem?_eq_getElem hl]
      have hget : a.val.getD at1.val Sent.ZERO = a.val[at1.val]'hl := by
        simp [List.getD, List.getElem?_eq_getElem hl]
      have hcast : (UScalar.cast .Usize (a.val[at1.val]'hl).server).val =
          (a.val[at1.val]'hl).server.val := by scalar_tac
      simp only [hA, decide_true, Bool.true_and, ↓reduceIte, hidx, lift, bind_ok]
      by_cases hhit : tcpHit a.val server.val at1.val = true
      · have hc : ((a.val[at1.val]'hl).tcp && decide (UScalar.cast .Usize (a.val[at1.val]'hl).server = server)) = true := by
          unfold tcpHit at hhit; rw [hget] at hhit
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hhit ⊢
          exact ⟨hhit.1, UScalar.eq_of_val_eq (by rw [hcast, hhit.2])⟩
        have hne : at1 ≠ count := fun he => by rw [he] at hsucc; omega
        refine ⟨at1, by simp only [hc, ↓reduceIte]; exact loop0_found a server count at1 hne at1, ?_⟩
        rw [hsucc, latestFrom_succ]
        split
        · rfl
        · rename_i hh; exact absurd ⟨hAv, hhit⟩ hh
      · have hc : ((a.val[at1.val]'hl).tcp && decide (UScalar.cast .Usize (a.val[at1.val]'hl).server = server)) = false := by
          unfold tcpHit at hhit; rw [hget] at hhit
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Bool.and_eq_false_iff,
            decide_eq_false_iff_not] at hhit ⊢
          by_cases ht : (a.val[at1.val]'hl).tcp = true
          · right; intro he; exact hhit ht (by rw [← hcast, he])
          · left; simpa using ht
        obtain ⟨r, hr, hrv⟩ := loop0_spec a server count at1 (by omega)
        refine ⟨r, by simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hr, ?_⟩
        rw [hrv, hsucc, latestFrom_succ]
        split
        · rename_i hh; exact absurd hh.2 hhit
        · rfl
    · have hAv : A.val ≤ at1.val := Nat.le_of_not_lt hA
      have hd : decide (at1 < A) = false := decide_eq_false hA
      simp only [hd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨r, hr, hrv⟩ := loop0_spec a server count at1 (by omega)
      refine ⟨r, hr, ?_⟩
      rw [hrv, hsucc, latestFrom_succ]
      split
      · rename_i hh; omega
      · rfl
  · have hzv : at_.val = 0 := by scalar_tac
    refine ⟨count, by simp only [hz, ↓reduceIte], ?_⟩
    rw [hzv]; rfl
termination_by at_.val
decreasing_by all_goals omega

private theorem loop1_eq (o cur : Array Sent A) (count found i : Usize)
    (hfi : found.val ≤ i.val) (hic : i.val < count.val)
    (hcur : cur.val = DnsEffect.Slots.shiftUp o.val (found.val + 1) (i.val + 1)) :
    lookup.unsend_loop1 cur count i =
      ok (Array.from (DnsEffect.Slots.shiftUp o.val (found.val + 1) count.val)
        (by rw [DnsEffect.Slots.shiftUp_length, o.property])) := by
  unfold lookup.unsend_loop1
  have hol : o.val.length = A.val := o.property
  have hcl : cur.val.length = A.val := cur.property
  obtain ⟨i1, hi1, hv⟩ := usize_succ i count hic
  simp only [hi1, bind_ok]
  by_cases hc : i1 < count
  · have hcv : i1.val < count.val := hc
    simp only [hc, ↓reduceIte]
    by_cases hA : i1 < A
    · have hAv : i1.val < A.val := hA
      have hl : i1.val < cur.val.length := by omega
      have hio : i1.val < o.val.length := by omega
      have hread : cur.val[i1.val]'hl = o.val[i1.val]'hio := by
        have h1 := DnsEffect.Slots.shiftUp_getElem? o.val (found.val + 1) (i.val + 1) i1.val
        rw [← hcur] at h1
        simp only [show ¬ (found.val + 1 ≤ i1.val + 1 ∧ i1.val + 1 < i.val + 1 ∧
            i1.val + 1 < o.val.length) by omega, ↓reduceIte, List.getElem?_eq_getElem hl,
          List.getElem?_eq_getElem hio, Option.some.injEq] at h1
        exact h1
      have hidx : Array.index_usize cur i1 = ok (cur.val[i1.val]'hl) := by
        simp [Array.index_usize, List.getElem?_eq_getElem hl]
      obtain ⟨cur1, hu, hcur1⟩ := ok_of_spec (Array.update_spec cur i (cur.val[i1.val]'hl)
        (by scalar_tac))
      rw [hread] at hcur1
      simp only [hA, ↓reduceIte, hidx, bind_ok, hu]
      apply loop1_eq o cur1 count found i1 (by omega) hcv
      rw [hcur1, Array.set_val_eq]
      apply List.ext_getElem?; intro j
      rw [List.getElem?_set, hcur, DnsEffect.Slots.shiftUp_getElem?,
        DnsEffect.Slots.shiftUp_getElem?]
      by_cases hj : i.val = j
      · simp only [hj, ↓reduceIte, DnsEffect.Slots.shiftUp_length,
          show j < o.val.length by omega,
          show found.val + 1 ≤ j + 1 ∧ j + 1 < i1.val + 1 ∧ j + 1 < o.val.length by omega, and_self]
        simp [List.getElem?_eq_getElem hio, show j + 1 = i1.val by omega]
      · simp only [hj, ↓reduceIte]
        by_cases hcnd : found.val + 1 ≤ j + 1 ∧ j + 1 < i.val + 1 ∧ j + 1 < o.val.length
        · simp only [hcnd, and_self, ↓reduceIte,
            show found.val + 1 ≤ j + 1 ∧ j + 1 < i1.val + 1 ∧ j + 1 < o.val.length by omega]
        · simp only [hcnd, ↓reduceIte,
            show ¬ (found.val + 1 ≤ j + 1 ∧ j + 1 < i1.val + 1 ∧ j + 1 < o.val.length) by omega]
    · have hAv : A.val ≤ i1.val := by scalar_tac
      simp only [hA, ↓reduceIte, bind_ok]
      apply loop1_eq o cur count found i1 (by omega) hcv
      rw [hcur]
      apply List.ext_getElem?; intro j
      rw [DnsEffect.Slots.shiftUp_getElem?, DnsEffect.Slots.shiftUp_getElem?]
      by_cases hcnd : found.val + 1 ≤ j + 1 ∧ j + 1 < i.val + 1 ∧ j + 1 < o.val.length
      · simp only [hcnd, and_self, ↓reduceIte,
          show found.val + 1 ≤ j + 1 ∧ j + 1 < i1.val + 1 ∧ j + 1 < o.val.length by omega]
      · simp only [hcnd, ↓reduceIte,
          show ¬ (found.val + 1 ≤ j + 1 ∧ j + 1 < i1.val + 1 ∧ j + 1 < o.val.length) by omega]
  · simp only [hc, ↓reduceIte]
    congr 1
    rw [Array.eq_iff, hcur, Array.from_val, show i.val + 1 = count.val by scalar_tac]
termination_by count.val - i.val
decreasing_by all_goals omega

/-- What `unsend` does. -/
inductive Unsend (p : Pending S A) (server : Usize) : Pending S A → Prop
  | outside (h : S.val ≤ server.val) : Unsend p server p
  | keep {v : U32} (h : server.val < S.val) (read : Array.index_usize p.tcp_sends server = ok v)
      (miss : ¬ (latestTcp p server.val < p.sent_count.val ∧ 0 < v.val)) : Unsend p server p
  | drop {v n : U32} {c : Usize} (h : server.val < S.val)
      (read : Array.index_usize p.tcp_sends server = ok v)
      (found : latestTcp p server.val < p.sent_count.val) (counted : 0 < v.val)
      (less : v - 1#u32 = ok n) (dec : p.sent_count - 1#usize = ok c) :
      Unsend p server
        { p with
          sent := unsent p server.val
          sent_count := c
          tcp_sends := p.tcp_sends.set server n }

/-- The effect of `lookup::unsend`. -/
theorem unsend_effect (p p' : Pending S A) (server : Usize) :
    lookup.unsend p server = ok p' ↔ Unsend p server p' := by
  unfold lookup.unsend
  by_cases hs : server >= S
  · have hsv : S.val ≤ server.val := by scalar_tac
    simp only [hs, ↓reduceIte, ok.injEq]
    constructor
    · rintro rfl; exact .outside hsv
    · intro h; cases h with
      | outside _ => rfl
      | keep h _ _ => omega
      | drop h _ _ _ _ _ => omega
  · have hsv : server.val < S.val := by scalar_tac
    have htl : server.val < p.tcp_sends.val.length := by rw [p.tcp_sends.property]; exact hsv
    have hread : Array.index_usize p.tcp_sends server = ok (p.tcp_sends.val[server.val]'htl) := by
      simp [Array.index_usize, List.getElem?_eq_getElem htl]
    obtain ⟨f, hf, hfv⟩ := loop0_spec p.sent server p.sent_count p.sent_count (le_refl _)
    have hfv' : f.val = latestTcp p server.val := hfv
    simp only [hs, ↓reduceIte, hf, bind_ok, hread]
    by_cases hc : f < p.sent_count ∧ p.tcp_sends.val[server.val]'htl > 0#u32
    · have hcv : latestTcp p server.val < p.sent_count.val ∧ 0 < (p.tcp_sends.val[server.val]'htl).val := by
        rw [← hfv']; exact ⟨hc.1, hc.2⟩
      have hcond : (decide (f < p.sent_count) && decide (p.tcp_sends.val[server.val]'htl > 0#u32)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hc
      obtain ⟨n, hn, -⟩ := usize_pred p.sent_count (by omega)
      obtain ⟨m, hm, -⟩ := ok_of_spec (UScalar.sub_spec (x := p.tcp_sends.val[server.val]'htl)
        (y := 1#u32) (by scalar_tac))
      obtain ⟨a, ha, hav⟩ := ok_of_spec (Array.update_spec p.tcp_sends server m (by scalar_tac))
      have hloop := loop1_eq p.sent p.sent p.sent_count f f (le_refl _) hc.1
        (DnsEffect.Slots.shiftUp_of_le _ _ _ (le_refl _)).symm
      have hun : Array.from (DnsEffect.Slots.shiftUp p.sent.val (f.val + 1) p.sent_count.val)
          (by rw [DnsEffect.Slots.shiftUp_length, p.sent.property]) = unsent p server.val := by
        unfold unsent; rw [hfv']
      simp only [hcond, ↓reduceIte, hm, bind_ok, ha, hloop, hn, hav, hun]
      constructor
      · intro h; rw [ok.injEq] at h; subst h; exact .drop hsv hread hcv.1 hcv.2 hm hn
      · intro h; cases h with
        | outside h => omega
        | keep _ read miss => rw [hread, ok.injEq] at read; subst read; exact absurd hcv miss
        | drop _ read _ _ less dec =>
          rw [hread, ok.injEq] at read; subst read
          rw [hm, ok.injEq] at less; rw [hn, ok.injEq] at dec; subst less dec; rfl
    · have hcv : ¬ (latestTcp p server.val < p.sent_count.val ∧
          0 < (p.tcp_sends.val[server.val]'htl).val) := by
        rw [← hfv']; intro h; exact hc ⟨h.1, h.2⟩
      have hcond : (decide (f < p.sent_count) && decide (p.tcp_sends.val[server.val]'htl > 0#u32)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : f < p.sent_count
        · right; intro h2; exact hc ⟨h1, h2⟩
        · left; exact h1
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, ok.injEq]
      constructor
      · rintro rfl; exact .keep hsv hread hcv
      · intro h; cases h with
        | outside h => omega
        | keep _ _ _ => rfl
        | drop _ read found counted _ _ =>
          rw [hread, ok.injEq] at read; subst read; exact absurd ⟨found, counted⟩ hcv

/-! ## res-rest -/

/-- When `latestFrom` finds nothing below `count`, no position below `at_`
(and below `bound`) is a TCP send to `server`. -/
theorem latestFrom_none (log : List Sent) (bound server count at_ : Nat) (h : at_ ≤ count)
    (none : ¬ latestFrom log bound server count at_ < count) :
    ∀ k, k < at_ → k < bound → tcpHit log server k = false := by
  induction at_ with
  | zero => intro k hk; omega
  | succ a ih =>
    rw [latestFrom_succ] at none
    intro k hk hkb
    by_cases hit : a < bound ∧ tcpHit log server a = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hit)] at none; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hit)] at none
      by_cases hka : k < a
      · exact ih (by omega) none k hka hkb
      · have hk' : k = a := by omega
        subst hk'
        simpa [hkb] using hit

/-- The log after `unsent`, below the entry taken out: as it was. -/
theorem unsent_below (p : Pending S A) (server k : Nat) (hk : k < latestTcp p server) :
    (unsent p server).val[k]? = p.sent.val[k]? := by
  rw [unsent, Array.from_val]
  rw [DnsEffect.Slots.shiftUp_getElem?, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- The log after `unsent`, from the entry taken out to the count: each entry
the one after it. -/
theorem unsent_above (p : Pending S A) (server k : Nat) (hk : latestTcp p server ≤ k)
    (hkc : k + 1 < p.sent_count.val) (hkA : k + 1 < A.val) :
    (unsent p server).val[k]? = p.sent.val[k + 1]? := by
  rw [unsent, Array.from_val]
  rw [DnsEffect.Slots.shiftUp_getElem?, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, hkc, by rw [p.sent.property]; exact hkA⟩)]

end DnsEffect.Lookup
