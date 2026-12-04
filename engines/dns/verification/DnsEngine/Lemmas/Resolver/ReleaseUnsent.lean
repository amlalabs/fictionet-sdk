import DnsEngine.Lemmas.Resolver.TickHelpers

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverInv

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Usize}

/-! ## A TCP send that never went out (`release_unsent`) -/

theorem getElem_of_set_eq {α : Type _} {l l' : List α} {i : Nat} {x : α} (h : l' = l.set i x)
    (k : Nat) (hk : k < l'.length) (hk' : k < l.length) :
    l'[k] = if i = k then x else l[k] := by
  subst h; rw [List.getElem_set]

theorem usize_pred {x z : Usize} (h : x - 1#usize = ok z) : z.val + 1 = x.val := by
  have := UScalar.sub_equiv x 1#usize
  rw [h] at this
  simp at this
  omega

/-- Whether entry `k` of a record is a TCP send to `server`. -/
def TcpTo (a : Array Sent A) (server : Nat) (k : Nat) : Prop :=
  ∃ hk : k < A.val, (a.val[k]'(by rw [a.property]; exact hk)).tcp = true ∧
    (a.val[k]'(by rw [a.property]; exact hk)).server.val = server

/-- What `unsend_loop0` from `at_` finds: the found entry kept once found, a
TCP send to `server` when it found one, and none below `at_` when not. -/
def U0 (a : Array Sent A) (server count found at_ r : Usize) : Prop :=
  at_.val ≤ count.val →
    (found ≠ count → r = found) ∧
    (found = count → r.val < count.val → TcpTo a server.val r.val) ∧
    (found = count → ¬ r.val < count.val → ∀ k, k < at_.val → ¬ TcpTo a server.val k)

theorem unsend_loop0_spec (a : Array Sent A) (server count : Usize) :
    ∀ (found at_ : Usize), Ok (lookup.unsend_loop0 a server count found at_)
      (U0 a server count found at_) := by
  apply lookup.unsend_loop0.fixpoint_induct a server count
    (motive := fun f => ∀ found at_, Ok (f found at_) (U0 a server count found at_))
  · exact Ok.admissible2 (U0 a server count)
  · intro f ih found at_ r h hle
    dsimp only at h
    split at h
    · rename_i hpos
      ok_simp h
      obtain ⟨at1, hat1, h⟩ := h
      have ha1 := usize_pred hat1
      have hle1 : at1.val ≤ count.val := by omega
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hA, hfc⟩ := hc
        ok_simp h
        obtain ⟨sent, hsent, i, _hr25⟩ := h; obtain ⟨hi, h⟩ := _hr25
        obtain ⟨hsA, rfl⟩ := arr_index _ _ _ hsent
        split at h
        · rename_i hm
          have hne : at1 ≠ count := by intro he; rw [he] at ha1; omega
          obtain ⟨h1, -, -⟩ := ih at1 at1 r h hle1
          have hr := h1 hne
          subst hr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          refine ⟨fun hn => absurd hfc hn, fun _ _ => ⟨hsA, hm.1, ?_⟩,
            fun _ hrc => absurd (by scalar_tac) hrc⟩
          have := hm.2
          simp only [lift, ok_eq_ok] at hi
          subst hi
          rw [← this]
          scalar_tac
        · rename_i hm
          obtain ⟨h1, h2, h3⟩ := ih found at1 r h hle1
          refine ⟨h1, h2, fun hf hr k hk => ?_⟩
          by_cases hk1 : k < at1.val
          · exact h3 hf hr k hk1
          · have hk' : k = at1.val := by omega
            subst hk'
            rintro ⟨hkA, ht, hs⟩
            apply hm
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨ht, ?_⟩
            simp only [lift, ok_eq_ok] at hi
            subst hi
            apply UScalar.eq_of_val_eq
            rw [← hs]
            scalar_tac
      · rename_i hc
        obtain ⟨h1, h2, h3⟩ := ih found at1 r h hle1
        refine ⟨h1, h2, fun hf hr k hk => ?_⟩
        by_cases hk1 : k < at1.val
        · exact h3 hf hr k hk1
        · have hk' : k = at1.val := by omega
          subst hk'
          rintro ⟨hkA, -, -⟩
          apply hc
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by scalar_tac, hf⟩
    · rename_i hz
      rw [ok_eq_ok] at h; subst h
      refine ⟨fun _ => rfl, fun hf hr => by rw [hf] at hr; exact absurd hr (lt_irrefl _), ?_⟩
      intro _ _ k hk
      have : at_.val = 0 := by scalar_tac
      omega

/-- What `unsend_loop1` from `i` leaves: the entries below `i` as they were,
and each entry from `i` to the end the one after it. -/
def U1 (count : Usize) (a : Array Sent A) (i : Usize) (r : Array Sent A) : Prop :=
  count.val ≤ A.val →
    (∀ k (hk : k < A.val), k < i.val → r.val[k]'(by rw [r.property]; exact hk) =
      a.val[k]'(by rw [a.property]; exact hk)) ∧
    (∀ k (hk : k + 1 < A.val), i.val ≤ k → k + 1 < count.val →
      r.val[k]'(by rw [r.property]; omega) = a.val[k + 1]'(by rw [a.property]; exact hk))

theorem unsend_loop1_spec (count : Usize) :
    ∀ (a : Array Sent A) (i : Usize), Ok (lookup.unsend_loop1 a count i) (U1 count a i) := by
  apply lookup.unsend_loop1.fixpoint_induct count
    (motive := fun f => ∀ a i, Ok (f a i) (U1 count a i))
  · exact Ok.admissible2 (U1 count)
  · intro f ih a i r h hcA
    dsimp only at h
    ok_simp h
    obtain ⟨i1, hi1, h⟩ := h
    have hi1v := usize_succ hi1
    split at h
    · rename_i hlt
      ok_simp h
      obtain ⟨a1, ha1, h⟩ := h
      have hiA : i1.val < A.val := by scalar_tac
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show i1 < A by scalar_tac))] at ha1
      ok_simp ha1
      obtain ⟨x, hx, ha1⟩ := ha1
      obtain ⟨hxA, rfl⟩ := arr_index _ _ _ hx
      have hiA' : i.val < A.val := by omega
      have hset := arr_update _ _ _ _ hiA' ha1
      obtain ⟨h1, h2⟩ := ih a1 i1 r h hcA
      have ha1k : ∀ k (hk : k < A.val), a1.val[k]'(by rw [a1.property]; exact hk) =
          if i.val = k then a.val[i1.val]'(by rw [a.property]; exact hiA)
          else a.val[k]'(by rw [a.property]; exact hk) := by
        intro k hk
        exact getElem_of_set_eq hset k _ _
      refine ⟨fun k hk hki => ?_, fun k hk hik hkc => ?_⟩
      · rw [h1 k hk (by omega), ha1k k hk, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      · by_cases hke : k = i.val
        · subst hke
          rw [h1 _ (by omega) (by omega), ha1k _ (by omega), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
          simp only [hi1v]
        · rw [h2 k hk (by omega) hkc, ha1k (k + 1) hk, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    · rename_i hge
      rw [ok_eq_ok] at h; subst h
      refine ⟨fun k hk _ => rfl, fun k hk hik hkc => ?_⟩
      exfalso
      have : ¬ (i1.val < count.val) := by scalar_tac
      omega

theorem sendsIn_eraseIdx (l : List Sent) (f : Nat) (hf : f < l.length) (j : Nat) (tcp : Bool) :
    sendsIn (l.eraseIdx f) j tcp + (if l[f].server.val = j ∧ l[f].tcp = tcp then 1 else 0) =
      sendsIn l j tcp := by
  have hl : l = l.take f ++ l[f] :: l.drop (f + 1) := by
    conv => lhs; rw [← List.take_append_drop f l]
    rw [List.drop_eq_getElem_cons hf]
  rw [List.eraseIdx_eq_take_drop_succ]
  conv => rhs; rw [hl]
  unfold sendsIn
  simp only [List.filter_append, List.length_append, List.filter_cons]
  by_cases hc : l[f].server.val = j ∧ l[f].tcp = tcp
  · simp [hc]; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    have : ¬ ((l[f].server.val == j && l[f].tcp == tcp) = true) := by
      simp only [Bool.and_eq_true, beq_iff_eq]; exact hc
    simp only [this, Bool.false_eq_true, ↓reduceIte]; omega

/-- What `lookup::unsend` does to a row: nothing, or (for a server below `S`
with a TCP send recorded) its latest TCP send to that server leaves the
record and the server's TCP count goes down by one. -/
def Unsent (p p' : Pending S A) (server : Nat) : Prop :=
  (∃ sent sc ts, p' = { p with sent := sent, sent_count := sc, tcp_sends := ts }) ∧
  ∀ j (hj : j < S.val),
    (p'.tcp_sends.val[j]'(by rw [p'.tcp_sends.property]; exact hj)).val =
      (if j = server then (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val - 1
       else (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val)

theorem unsend_row {cfg : Config P X} (p : Pending S A) (server : Usize)
    (hrow : RowOk cfg p) (hA : cfg.work_limit.val ≤ A.val) :
    Ok (lookup.unsend p server) (fun p' => RowOk cfg p' ∧ Unsent p p' server.val) := by
  intro p' h
  have hc := hrow.count_ok
  have hscA : p.sent_count.val ≤ A.val := by have := hc.1; omega
  unfold lookup.unsend at h
  split at h
  · rename_i hge
    rw [ok_eq_ok] at h; subst h
    refine ⟨hrow, ⟨p.sent, p.sent_count, p.tcp_sends, rfl⟩, fun j hj => ?_⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by scalar_tac))]
  · rename_i hlt
    have hsS : server.val < S.val := by scalar_tac
    ok_simp h
    obtain ⟨found, hfound, i, _hr24⟩ := h; obtain ⟨hi, h⟩ := _hr24
    obtain ⟨hiS, rfl⟩ := arr_index _ _ _ hi
    obtain ⟨-, hf2, hf3⟩ := unsend_loop0_spec p.sent server p.sent_count p.sent_count
      p.sent_count found hfound (le_refl _)
    have hcnt := (hc.2 server.val).2 hsS
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hfc, hpos⟩ := hcond
      ok_simp h
      obtain ⟨i1, hi1, a, _hr22⟩ := h; obtain ⟨ha, a1, ha1, _hr23⟩ := _hr22
      obtain ⟨i2, hi2, rfl⟩ := _hr23
      have hi1v := u32_pred hi1
      have hi2v := usize_pred hi2
      have hav := arr_update _ _ _ _ hsS ha
      obtain ⟨hfA, hft, hfs⟩ := hf2 rfl (by scalar_tac)
      obtain ⟨hk1, hk2⟩ := unsend_loop1_spec p.sent_count p.sent found a1 ha1 hscA
      have hfc' : found.val < p.sent_count.val := by scalar_tac
      -- the new record is the old one without entry `found`
      have hrec : recordOf { p with sent := a1, sent_count := i2, tcp_sends := a } =
          (recordOf p).eraseIdx found.val := by
        unfold recordOf
        simp only
        apply List.ext_getElem
        · simp only [List.length_take, List.length_eraseIdx, a1.property, p.sent.property]
          split <;> omega
        · intro k hk1' hk2'
          simp only [List.length_take, a1.property] at hk1'
          rw [List.getElem_take, List.getElem_eraseIdx]
          split
          · rw [List.getElem_take]; exact hk1 k (by omega) (by omega)
          · rw [List.getElem_take]; exact hk2 k (by omega) (by omega) (by omega)
      have hflen : found.val < (recordOf p).length := by
        unfold recordOf; simp only [List.length_take, p.sent.property]; omega
      have hfe : (recordOf p)[found.val]'hflen = p.sent.val[found.val]'(by
          rw [p.sent.property]; exact hfA) := by
        simp only [recordOf, List.getElem_take]
      have hsd : ∀ j t, sendsIn (recordOf { p with sent := a1, sent_count := i2, tcp_sends := a }) j t +
          (if server.val = j ∧ true = t then 1 else 0) = sendsIn (recordOf p) j t := by
        intro j t
        rw [hrec, ← sendsIn_eraseIdx _ _ hflen j t, hfe, hft, hfs]
      have hts : ∀ j (hj : j < S.val), (a.val[j]'(by rw [a.property]; exact hj)).val =
          if j = server.val then
            (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val - 1
          else (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val := by
        intro j hj
        simp only [hav, List.getElem_set]
        split
        · rename_i he; subst he; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; omega
        · rename_i he; rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm he))]
      have hF : ∀ j, sendsIn (recordOf { p with sent := a1, sent_count := i2, tcp_sends := a }) j false =
          sendsIn (recordOf p) j false := fun j => by have := hsd j false; simpa using this
      have hT : ∀ j, sendsIn (recordOf { p with sent := a1, sent_count := i2, tcp_sends := a }) j true +
          (if server.val = j then 1 else 0) = sendsIn (recordOf p) j true :=
        fun j => by have := hsd j true; simpa using this
      have _hs21 := hrow; have r1 := _hs21.current; have r2 := _hs21.name_ok; have r3 := _hs21.not_axfr
      have r4 := _hs21.udp_size_le; obtain ⟨hw, hj⟩ := _hs21.count_ok
      refine ⟨{
        current := r1,
        name_ok := r2,
        not_axfr := r3,
        udp_size_le := r4,
        count_ok := ⟨by simp only; omega, fun j => ⟨⟨?_, ?_⟩, fun hjS => ⟨?_, ?_⟩⟩⟩ },
        ⟨a1, i2, a, rfl⟩, fun j hjS => hts j hjS⟩
      · rw [hF j]; exact (hj j).1.1
      · have := hT j; have := (hj j).1.2; omega
      · rw [hF j]; exact ((hj j).2 hjS).1
      · show _ = (a.val[j]'(by rw [a.property]; exact hjS)).val
        rw [hts j hjS]
        have h1 := hT j; have h2 := ((hj j).2 hjS).2
        by_cases he : j = server.val
        · subst he; simp only [↓reduceIte] at h1 ⊢; omega
        · simp only [Ne.symm he, he, ↓reduceIte] at h1 ⊢; omega
    · rename_i hcond
      rw [ok_eq_ok] at h; subst h
      refine ⟨hrow, ⟨p.sent, p.sent_count, p.tcp_sends, rfl⟩, fun j hj => ?_⟩
      split
      · rename_i he; subst he
        have h0 : (p.tcp_sends.val[server.val]'(by rw [p.tcp_sends.property]; exact hiS)).val = 0 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or] at hcond
          rcases hcond with hfc | hz
          · have hnone := hf3 rfl (by scalar_tac)
            rw [← hcnt.2]
            unfold sendsIn recordOf
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro e he
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
            simp only [List.length_take, p.sent.property] at hk
            have hkA : k < A.val := by omega
            rw [List.getElem_take]
            simp only [Bool.and_eq_true, beq_iff_eq]
            rintro ⟨hs, ht⟩
            exact hnone k (by omega) ⟨hkA, ht, hs⟩
          · scalar_tac
        omega
      · rfl

/-- The handle of a TCP query on connection `key`. -/
def onKey (key : U64) : Queued → Option U64
  | .Query h (.Tcp k) _ _ _ => if k = key then some h else none
  | _ => none

theorem tcp_query_on_eq (x : Queued) (key : U64) : Queued.tcp_query_on x key = ok (onKey key x) := by
  cases x with
  | Query h r id q opt =>
    cases r with
    | Udp l rm => unfold Queued.tcp_query_on Route.is_tcp onKey; simp
    | Tcp k =>
      unfold Queued.tcp_query_on Route.is_tcp onKey
      by_cases hk : k = key <;> simp [hk]
  | _ => rfl

/-- `Dns::unsend` writes only the lookups. -/
theorem unsend_lookups (t t' : Dns L S A C Q P X) (h : U64) (remote : Endpoint)
    (ht : Dns.unsend t h remote = ok t') : t' = { t with lookups := t'.lookups } := by
  unfold Dns.unsend at ht
  ok_simp ht
  obtain ⟨at_, -, ht⟩ := ht
  split at ht
  · ok_simp ht
    obtain ⟨slot, -, ht⟩ := ht
    split at ht
    · ok_simp ht
      obtain ⟨p, _, sv, _hr19⟩ := ht; obtain ⟨_, p1, back, _hr20⟩ := _hr19
      obtain ⟨-, p2, -, rfl⟩ := _hr20
      rfl
    · rw [ok_eq_ok] at ht; subst ht; rfl
  · rw [ok_eq_ok] at ht; subst ht; rfl

/-- One queued output through `release_unsent`: a TCP query on `key` gives its
lookup back the send (`Dns::unsend`), anything else changes nothing. -/
def Unsend1 (key : U64) (remote : Endpoint)
    (sl : slots.Slots (Pending S A) L) (x : Queued) (sl' : slots.Slots (Pending S A) L) : Prop :=
  match onKey key x with
  | none => sl' = sl
  | some h => ∃ t t' : Dns L S A C Q P X, t.lookups = sl ∧ Dns.unsend t h remote = ok t' ∧
      t'.lookups = sl'

include C Q P X in
/-- The queued outputs `xs` through `release_unsent`, in order. -/
def Unsends (key : U64) (remote : Endpoint) :
    slots.Slots (Pending S A) L → List Queued → slots.Slots (Pending S A) L → Prop
  | sl, [], sl' => sl' = sl
  | sl, x :: xs, sl' => ∃ sl1, Unsend1 (C := C) (Q := Q) (P := P) (X := X) key remote sl x sl1 ∧ Unsends key remote sl1 xs sl'

theorem drop_take_succ {α : Type _} (x : α) (rest : List α) (n : Nat) (hn : n ≤ rest.length) :
    (rest ++ [x]).drop n ++ (rest ++ [x]).take n = (x :: rest).drop (n + 1) ++ (x :: rest).take (n + 1) := by
  rw [List.drop_append_of_le_length hn, List.take_append_of_le_length hn]
  simp

/-- `release_unsent_loop`: the queue goes round `left` places, each output
taken through `Unsend1`; nothing else changes. -/
theorem release_unsent_loop_spec (key : U64) (remote : Endpoint) :
    ∀ (n : Nat) (i : U64) (i1 i2 : Usize) (i3 : U64) (o : Option (U16 × U16)) (o1 : Option U64)
      (q : fictionet_core.queue.Queue Queued Q) (c : Config P X)
      (sl : slots.Slots (Pending S A) L) (s1 : slots.Slots Rtt 1024#usize) (a : Array Connection C)
      (a1 : Array Open C) (left : Usize), left.val = n →
      ∀ xs, QueueProofs.Holds q xs → n ≤ xs.length → ∀ r,
        Dns.release_unsent_loop i i1 i2 i3 o o1 q c sl s1 a a1 key remote left = ok r →
        ∃ q' sl', r = (i, i1, i2, i3, o, o1, q', c, sl', s1, a, a1) ∧
          QueueProofs.Holds q' (xs.drop n ++ xs.take n) ∧ Unsends (C := C) (Q := Q) (P := P) (X := X) key remote sl (xs.take n) sl' := by
  intro n
  induction n with
  | zero =>
    intro i i1 i2 i3 o o1 q c sl s1 a a1 left hl xs hxs _ r h
    unfold Dns.release_unsent_loop at h
    have : ¬ (left > 0#usize) := by scalar_tac
    simp only [this, ↓reduceIte, ok_eq_ok] at h
    subst h
    exact ⟨q, sl, rfl, ⟨by simpa using hxs, rfl⟩⟩
  | succ n ih =>
    intro i i1 i2 i3 o o1 q c sl s1 a a1 left hl xs hxs hn r h
    unfold Dns.release_unsent_loop at h
    have hpos : left > 0#usize := by scalar_tac
    simp only [hpos, ↓reduceIte] at h
    obtain ⟨q1, hpop, hq1⟩ := QueueProofs.pop_spec q xs hxs
    ok_simp h
    obtain ⟨o2, q1x, hpop', h⟩ := h
    rw [hpop, ok_eq_ok, Prod.mk.injEq] at hpop'
    obtain ⟨rfl, rfl⟩ := hpop'
    cases xs with
    | nil => simp at hn
    | cons x rest =>
      simp only [List.head?_cons, List.tail_cons] at h hq1
      obtain ⟨i4, i5, i6, _hr15⟩ := h; obtain ⟨i7, o3, o4, _hr16⟩ := _hr15
      obtain ⟨q2, c1, s2, _hr17⟩ := _hr16; obtain ⟨s3, a2, a3, _hr18⟩ := _hr17
      obtain ⟨hstep, h⟩ := _hr18
      rw [tcp_query_on_eq] at hstep
      ok_simp hstep
      obtain ⟨o5, ho5, self, _hr13⟩ := hstep; obtain ⟨hself, r3, q3, _hr14⟩ := _hr13
      obtain ⟨hpush, hstep⟩ := _hr14
      subst ho5
      have hlen : rest.length < Q.val := by have := hxs.2.1; simp at this; omega
      obtain ⟨res, q3', hpush', hcase⟩ := QueueProofs.push_spec q1 rest hq1 x
      -- the state after the item: the lookups `Unsend1` gives, nothing else changed
      obtain ⟨sl1, hsl1, rfl⟩ : ∃ sl1, Unsend1 (C := C) (Q := Q) (P := P) (X := X) key remote sl x sl1 ∧
          self = Dns.mk i i1 i2 i3 o o1 q1 c sl1 s1 a a1 := by
        unfold Unsend1
        cases hk : onKey key x with
        | none =>
          rw [hk] at hself; rw [ok_eq_ok] at hself
          exact ⟨sl, rfl, hself.symm⟩
        | some hh =>
          rw [hk] at hself
          have he := unsend_lookups _ _ hh remote hself
          exact ⟨self.lookups, ⟨_, _, rfl, ⟨hself, rfl⟩⟩, by rw [he]⟩
      simp only at hpush hstep
      rw [hpush', ok_eq_ok, Prod.mk.injEq] at hpush
      obtain ⟨-, rfl⟩ := hpush
      have hq3 : QueueProofs.Holds q3' (rest ++ [x]) := by
        rcases hcase with ⟨-, -, h3⟩ | ⟨h3, -, -⟩
        · exact h3
        · omega
      simp only [Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl, _hr10⟩ := hstep; obtain ⟨rfl, rfl, rfl, _hr11⟩ := _hr10
      obtain ⟨rfl, rfl, rfl, _hr12⟩ := _hr11; obtain ⟨rfl, rfl, rfl⟩ := _hr12
      obtain ⟨left1, hleft1, h⟩ := h
      have hl1 : left1.val = n := by have := usize_pred hleft1; omega
      obtain ⟨q', sl', hr, _hr9⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ left1 hl1 (rest ++ [x]) hq3
        (by simp at hn ⊢; omega) r h
      obtain ⟨hq', hus⟩ := _hr9
      refine ⟨q', sl', hr, ⟨?_, ⟨sl1, hsl1, ?_⟩⟩⟩
      · rw [← drop_take_succ x rest n (by simp at hn; omega)]; exact hq'
      · rw [List.take_append_of_le_length (by simp at hn; omega)] at hus
        exact hus

/-- `release_unsent`: the queue holds what it held, and the lookups are the
ones its queued outputs give through `Unsend1`, from the connection's remote
end; with no such connection nothing changes. -/
theorem release_unsent_spec (s : Dns L S A C Q P X) (key : U64)
    (xs : List Queued) (hxs : QueueProofs.Holds s.output xs) (s' : Dns L S A C Q P X)
    (h : Dns.release_unsent s key = ok s') :
    (reply.connection_remote s.connections s.connection_count key = ok none ∧ s' = s) ∨
    ∃ remote sl q, reply.connection_remote s.connections s.connection_count key =
      ok (some remote) ∧ s' = { s with lookups := sl, output := q } ∧ QueueProofs.Holds q xs ∧
      Unsends (C := C) (Q := Q) (P := P) (X := X) key remote s.lookups xs sl := by
  unfold Dns.release_unsent at h
  ok_simp h
  obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => rw [ok_eq_ok] at h; exact Or.inl ⟨ho, h.symm⟩
  | some remote =>
    right
    ok_simp h
    obtain ⟨left, hleft, r0, _hr5⟩ := h; obtain ⟨r1, r2, r3, _hr6⟩ := _hr5
    obtain ⟨r4, r5, r6, _hr7⟩ := _hr6; obtain ⟨r7, r8, r9, _hr8⟩ := _hr7
    obtain ⟨r10, r11, hr, rfl⟩ := _hr8
    have hlv : left.val = xs.length := by
      unfold fictionet_core.queue.Queue.impl.len at hleft
      rw [ok_eq_ok] at hleft; subst hleft; exact hxs.1
    obtain ⟨q', sl', he, _hr4⟩ := release_unsent_loop_spec (C := C) key remote xs.length _ _ _ _ _
      _ _ _ _ _ _ _ left hlv xs hxs (le_refl _) _ hr
    obtain ⟨hq', hus⟩ := _hr4
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, _hr1⟩ := he; obtain ⟨rfl, rfl, rfl, _hr2⟩ := _hr1
    obtain ⟨rfl, rfl, rfl, _hr3⟩ := _hr2; obtain ⟨rfl, rfl, rfl⟩ := _hr3
    exact ⟨remote, _, _, ⟨ho, rfl, by simpa using hq', by simpa using hus⟩⟩


end DnsResolverInv
