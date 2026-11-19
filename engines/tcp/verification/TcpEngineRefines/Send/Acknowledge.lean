import TcpEngineRefines.Send.RingOps

/-! # An acknowledgment trims the retransmission queue

The Send fork's `SentRing::acknowledge` against `SentView`: an
acknowledgment of `ack` drops the entries it covers and trims the first
remaining one (RFC 9293 section 3.10.7.4, fifth step), which is the spec's
`(outstanding.filter (ack < end)).map (after ack)` (`SendReach.cut`, the
`outstanding` of `TcpSpec.ackAdvance`). The records of the dropped entries
leave with them; the trimmed entry keeps its end and so its record.

- `sent_length_spec`, `sent_end_spec`: `Sent::length` and `Sent::end`.
- `after_rel`: `Sent::after` is `TcpSpec.Sent.after` on the related entry.
- `chain_ends_le`: a chain's entries end at or below its high end.
- `view_pop`: the view of a ring whose oldest entry has left.
- `acknowledge_loop_spec`, `sent_acknowledge_spec`: the queue becomes
  `cut ack out` and the records those above `ack`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {SENT : Usize}

/-! ## One entry -/

/-- `Sent::length`, for an entry whose length fits. -/
theorem sent_length_spec (e : send.Sent) (h : sentLength e ≤ U64.max) :
    ∃ n, send.Sent.length e = ok n ∧ n.val = sentLength e := by
  unfold send.Sent.length
  obtain ⟨a, ha, hav⟩ : ∃ a : U64, (if e.syn then ok 1#u64 else ok 0#u64 : Result U64) = ok a ∧
      a.val = if e.syn then 1 else 0 := by
    rcases Bool.eq_false_or_eq_true e.syn with hs | hs <;> simp [hs]
  obtain ⟨b, hb, hbv⟩ : ∃ b : U64, (if e.fin then ok 1#u64 else ok 0#u64 : Result U64) = ok b ∧
      b.val = if e.fin then 1 else 0 := by
    rcases Bool.eq_false_or_eq_true e.fin with hs | hs <;> simp [hs]
  unfold sentLength at h
  obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := e.len) (y := a) (by rw [hav]; omega))
  obtain ⟨j, hj, hjv⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := i) (y := b) (by rw [hiv, hav, hbv]; omega))
  simp only [ha, hb, hi, hj, bind_ok]
  exact ⟨j, rfl, by rw [hjv, hiv, hav, hbv]; rfl⟩

/-- `Sent::end`, for an entry whose end fits. -/
theorem sent_end_spec (e : send.Sent) (h : sentEnd e ≤ U64.max) :
    ∃ n, send.Sent.end e = ok n ∧ n.val = sentEnd e := by
  unfold send.Sent.end
  obtain ⟨l, hl, hlv⟩ := sent_length_spec e (by unfold sentEnd at h; omega)
  obtain ⟨n, hn, hnv⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := e.start) (y := l) (by rw [hlv]; exact h))
  simp only [hl, hn, bind_ok]
  exact ⟨n, rfl, by rw [hnv, hlv]; rfl⟩

/-- An entry's end is its first text position, its text and its FIN. -/
theorem sentEnd_eq (x : send.Sent) :
    sentEnd x = textStart x + x.len.val + (if x.fin then 1 else 0) := by
  unfold sentEnd sentLength textStart
  rcases Bool.eq_false_or_eq_true x.syn with hs | hs <;>
    rcases Bool.eq_false_or_eq_true x.fin with hf | hf <;>
    simp only [hs, hf, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- Dropping `k` from a window of a list moves the window `k` on. -/
theorem drop_take_shift {α : Type} (l : List α) (a n k : Nat) :
    ((l.drop a).take n).drop k = (l.drop (a + k)).take (n - k) := by
  rw [List.drop_take, List.drop_drop]

/-- `Sent::after` is the spec's `Sent.after` (RFC 9293 section 3.10.7.4):
the entry less its acknowledged front, related to the same text. It keeps
the timestamp, and while the acknowledgment is below the entry's end, the
end too. -/
theorem after_rel {base : Int} {text : List UInt8} {e : send.Sent} {s : TcpSpec.Sent}
    (r : SentRel base text e s) (ack : U64) (h : sentEnd e ≤ U64.max) :
    ∃ e', send.Sent.after e ack = ok e' ∧ SentRel base text e' (s.after (ack.val : Int)) ∧
      e'.ts = e.ts ∧ (ack.val < sentEnd e → sentEnd e' = sentEnd e) := by
  unfold send.Sent.after
  obtain ⟨used, hu, huv⟩ := TableProofs.ok_of_spec (sub0_spec ack e.start)
  obtain ⟨en, hen, henv⟩ := sent_end_spec e h
  obtain ⟨ack1, ha1, ha1v⟩ : ∃ a : U64,
      (if e.start < ack then ok ack else ok e.start : Result U64) = ok a ∧
        a.val = max e.start.val ack.val := by
    by_cases hlt : e.start < ack
    · have : e.start.val < ack.val := hlt
      exact ⟨ack, by simp only [hlt, ↓reduceIte], by omega⟩
    · have : ¬ e.start.val < ack.val := hlt
      exact ⟨e.start, by simp only [hlt, ↓reduceIte], by omega⟩
  obtain ⟨one, h1, h1v⟩ : ∃ a : U64, (if e.syn then ok 1#u64 else ok 0#u64 : Result U64) = ok a ∧
      a.val = if e.syn then 1 else 0 := by
    rcases Bool.eq_false_or_eq_true e.syn with hs | hs <;> simp [hs]
  obtain ⟨dropped, hd, hdv⟩ := TableProofs.ok_of_spec (sub0_spec used one)
  obtain ⟨l1, hl1, hl1v⟩ := TableProofs.ok_of_spec (sub0_spec e.len dropped)
  simp only [hu, hen, ha1, h1, hd, hl1, bind_ok]
  have hst := r.start
  unfold spos at hst
  have husedz : decide (used = 0#u64) = decide (ack.val ≤ e.start.val) := by
    apply decide_eq_decide.mpr
    constructor
    · intro hz; have : used.val = 0 := by rw [hz]; rfl
      omega
    · intro hle; exact UScalar.eq_of_val_eq (by rw [huv]; simp; omega)
  have hk : dropped.val = (ack.val - e.start.val) - (if e.syn then 1 else 0) := by
    rw [hdv, huv, h1v]
  -- The first text position moves on by what is dropped.
  let e' : send.Sent := { e with start := ack1, len := l1, syn := e.syn && decide (used = 0#u64), fin := e.fin && decide (ack < en) }
  have hts : textStart e' = textStart e + dropped.val := by
    show ack1.val + (if (e.syn && decide (used = 0#u64)) then 1 else 0) =
      e.start.val + (if e.syn then 1 else 0) + dropped.val
    rw [ha1v, hk, husedz]
    rcases Bool.eq_false_or_eq_true e.syn with hs | hs <;>
      by_cases hz : ack.val ≤ e.start.val <;>
      simp only [hs, hz, decide_true, decide_false, Bool.and_true, Bool.and_false, ↓reduceIte,
        Bool.false_eq_true] <;> omega
  have hused : ((ack.val : Int) - s.start).toNat = ack.val - e.start.val := by omega
  have hsyn : s.syn = e.syn := r.syn.symm
  have hK : ((ack.val : Int) - s.start).toNat - (if s.syn then 1 else 0) = dropped.val := by
    rw [hused, hsyn, hk]
  have hret := r.retained
  refine ⟨_, rfl, ?_, rfl, fun hlt => ?_⟩
  · exact
      { start := by show (ack1.val : Int) = max s.start (ack.val : Int); rw [ha1v, ← hst]; omega
        syn := by
          show (e.syn && decide (used = 0#u64)) =
            (s.syn && decide ((((ack.val : Int) - s.start).toNat) = 0))
          rw [hsyn, hused, husedz]
          congr 1
          exact decide_eq_decide.mpr (by omega)
        fin := by
          show (e.fin && decide (ack < en)) =
            (s.fin && decide ((ack.val : Int) < s.start + s.length))
          rw [← r.fin, ← sentEnd_rel r]
          congr 1
          exact decide_eq_decide.mpr (by
            show ack.val < en.val ↔ _
            rw [henv]; omega)
        psh := r.psh
        len := by
          show l1.val = (s.data.drop (((ack.val : Int) - s.start).toNat -
            if s.syn then 1 else 0)).length
          rw [hl1v, List.length_drop, ← r.len, hK]
        data := by
          show s.data.drop (((ack.val : Int) - s.start).toNat - if s.syn then 1 else 0) =
            (text.drop (((textStart e' : Nat) : Int) - base).toNat).take l1.val
          rw [hK, r.data, hts, hl1v, drop_take_shift]
          congr 2
          omega
        retained := by
          show base ≤ ((textStart e' : Nat) : Int)
          rw [hts]; omega
        firstSentAt := r.firstSentAt
        sentAt := r.sentAt
        transmissions := r.transmissions
        timeoutSent := r.timeoutSent
        probe := r.probe
        probeMtu := r.probeMtu }
  · rw [sentEnd_eq, sentEnd_eq e, hts]
    have hfin : (e.fin && decide (ack < en)) = e.fin := by
      have : ack < en := by show ack.val < en.val; rw [henv]; exact hlt
      rw [decide_eq_true this, Bool.and_true]
    simp only [hfin]
    have he := sentEnd_eq e
    rw [hl1v]
    rcases Bool.eq_false_or_eq_true e.fin with hf | hf <;>
      simp only [hf, ↓reduceIte, Bool.false_eq_true] at he ⊢ <;>
      unfold textStart at he hk <;>
      rcases Bool.eq_false_or_eq_true e.syn with hs | hs <;>
      simp only [hs, ↓reduceIte, Bool.false_eq_true] at he hk ⊢ <;> omega


/-! ## The queue -/

/-- A value below 2^64 fits a `u64`. -/
theorem le_u64_max (n : Nat) (h : n < 2 ^ 64) : n ≤ U64.max := by scalar_tac

/-- A chain's entries end at or below its high end. -/
theorem chain_ends_le : ∀ (lo hi : Int) (l : List TcpSpec.Sent), TcpSpec.SendReach.Chain lo hi l →
    lo ≤ hi ∧ ∀ s ∈ l, s.start + (s.length : Int) ≤ hi
  | _, _, [], h => ⟨le_of_eq h, by simp⟩
  | lo, hi, s :: rest, ⟨hs, hp, tail⟩ => by
    obtain ⟨le, all⟩ := chain_ends_le (lo + s.length) hi rest tail
    refine ⟨by omega, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · subst h; omega
    · exact all x h

/-- Replacing the oldest entry in place. -/
theorem ringEntries_set_head (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (x : send.Sent) (t' : Usize) :
    ringEntries ({ entries := q.entries.set q.head x, head := q.head, len := q.len, text := t' } :
      send.SentRing SENT) = (ringEntries q).set 0 x := by
  have hs : q.entries.val.length = SENT.val := q.entries.property
  apply List.ext_getElem?
  intro k
  rw [ringEntries_getElem? ({ entries := q.entries.set q.head x, head := q.head, len := q.len, text := t' } : send.SentRing SENT) hl]
  show (if k < q.len.val then (q.entries.set q.head x).val[(q.head.val + k) % SENT.val]?
    else none) = _
  rw [Array.set_val_eq]
  cases k with
  | zero =>
    simp only [Nat.add_zero, Nat.mod_eq_of_lt hh]
    by_cases h0 : 0 < q.len.val
    · simp only [h0, ↓reduceIte]
      rw [List.getElem?_set_self (l := q.entries.val) (by rw [hs]; exact hh),
        List.getElem?_set_self (l := ringEntries q) (by rw [ringEntries_length q hl]; omega)]
    · simp only [h0, ↓reduceIte]
      rw [List.getElem?_eq_none (by rw [List.length_set, ringEntries_length q hl]; omega)]
  | succ k =>
    rw [List.getElem?_set_ne (l := ringEntries q) (by omega), ringEntries_getElem? q hl]
    by_cases hk : k + 1 < q.len.val
    · simp only [hk, ↓reduceIte]
      have hne : q.head.val ≠ (q.head.val + (k + 1)) % SENT.val := by
        rw [mod_lt_two _ _ (by omega)]; split_ifs <;> omega
      rw [List.getElem?_set_ne hne]
    · simp only [hk, ↓reduceIte]

/-- `acknowledge`'s loop: from a queue that is a chain ending below 2^64,
the ring holds `cut ack out` and the records above `ack`. -/
theorem acknowledge_loop_spec (base : Int) (text : List UInt8) (ack : U64) :
    ∀ (n : Nat) (q : send.SentRing SENT) (out : List TcpSpec.Sent)
      (live : List (UInt32 × TcpSpec.Tick × Int)) (lo hi : Int),
      q.len.val = n → SentView q base text out live → TcpSpec.SendReach.Chain lo hi out →
      hi < 2 ^ 64 →
      ∃ q' : send.SentRing SENT, send.SentRing.acknowledge_loop q ack =
          ok (q'.entries, q'.head, q'.len, q'.text) ∧
        SentView q' base text (TcpSpec.SendReach.cut (ack.val : Int) out)
          (live.filter fun h => decide ((ack.val : Int) < h.2.2)) := by
  intro n
  induction n with
  | zero =>
    intro q out live lo hi hn view _ _
    have hz : ringEntries q = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [ringEntries_length q view.len, hn]
    have hout : out = [] := by
      have hrel := view.entries
      rw [hz] at hrel
      cases hrel; rfl
    subst hout
    unfold send.SentRing.acknowledge_loop
    have : ¬ q.len > 0#usize := by intro h; have : 0 < q.len.val := h; omega
    simp only [this, ↓reduceIte]
    refine ⟨q, rfl, ?_⟩
    exact
      { head := view.head
        len := view.len
        entries := by rw [hz]; exact List.Forall₂.nil
        texts := view.texts
        stamps := by
          intro h
          rw [List.mem_filter, view.stamps h, hz]
          simp
        keyed := (view.keyed).sublist ((List.filter_sublist).map _) }
  | succ n ih =>
    intro q out live lo hi hn view chain hhi
    have pos : 0 < q.len.val := by omega
    obtain ⟨lt, hcons⟩ := ringEntries_cons q view.head pos
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries q.head lt)
    rw [← hxv] at hcons
    have hrel := view.entries
    rw [hcons] at hrel
    cases out with
    | nil => cases hrel
    | cons s rest =>
    cases hrel with
    | cons hr hrest =>
    have chain0 := chain
    obtain ⟨hs, hp, tail⟩ := chain0
    have hends := chain_ends_le _ _ _ chain
    have hendv := sentEnd_rel hr
    have hle : sentEnd x ≤ U64.max := by
      have := hends.2 s List.mem_cons_self
      exact le_u64_max _ (by omega)
    obtain ⟨n0, hn0, hn0v⟩ := texts_spec x
    have htext : q.text.val = n0.val + textCount (ringEntries q).tail := by
      rw [view.texts, show ((ringEntries q).filter fun e => 0 < e.len.val).length =
        textCount (ringEntries q) from rfl, hcons, textCount_cons, hn0v]; rfl
    obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := q.text) (y := n0) (by omega))
    obtain ⟨i2, hi2, hi2v⟩ := sent_end_spec x hle
    have hpos : q.len > 0#usize := pos
    unfold send.SentRing.acknowledge_loop
    simp only [hpos, ↓reduceIte, hx, hn0, hi1, hi2, bind_ok]
    by_cases hlt : ack < i2
    · -- The acknowledgment falls in the oldest entry: trim it.
      have hlt' : ack.val < sentEnd x := by rw [← hi2v]; exact hlt
      simp only [hlt, ↓reduceIte]
      obtain ⟨y, hy, hry, hyts, hyend⟩ := after_rel hr ack hle
      obtain ⟨n3, hn3, hn3v⟩ := texts_spec y
      have hlen := ringEntries_length q view.len
      have hcnt : textCount (ringEntries q).tail + n3.val ≤ q.len.val := by
        have := textCount_le (ringEntries q).tail
        rw [List.length_tail, hlen] at this
        have h1 : n3.val ≤ 1 := by rw [hn3v]; split <;> omega
        have h2 : (ringEntries q).tail.length + 1 = q.len.val := by
          rw [List.length_tail, hlen]; omega
        by_cases hy0 : 0 < y.len.val
        · omega
        · have : n3.val = 0 := by rw [hn3v]; simp [hy0]
          omega
      obtain ⟨i4, hi4, hi4v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := i1) (y := n3) (usize_add_le _ _ SENT (by
          have := view.len; rw [hi1v.1]; omega)))
      have hs' : q.entries.val.length = SENT.val := q.entries.property
      obtain ⟨a, ha, hav⟩ := TableProofs.ok_of_spec
        (Array.update_spec q.entries q.head y (by show q.head.val < q.entries.val.length; rw [hs']; exact view.head))
      simp only [hy, hn3, hi4, ha, bind_ok]
      let q' : send.SentRing SENT := { entries := a, head := q.head, len := q.len, text := i4 }
      have hring : ringEntries q' = y :: (ringEntries q).tail := by
        show ringEntries ({ entries := a, head := q.head, len := q.len, text := i4 } :
          send.SentRing SENT) = _
        rw [hav, ringEntries_set_head q view.head view.len y i4, hcons]
        rfl
      have hcut : TcpSpec.SendReach.cut (ack.val : Int) (s :: rest) =
          s.after (ack.val : Int) :: rest := by
        have keep : (ack.val : Int) < s.start + s.length := by omega
        have restCut := TcpSpec.SendReach.cut_above _ _ (ack.val : Int) rest tail (by omega)
        unfold TcpSpec.SendReach.cut at restCut ⊢
        simp only [List.filter_cons, decide_eq_true keep, ↓reduceIte, List.map_cons, restCut]
      refine ⟨q', rfl, ?_⟩
      rw [hcut]
      -- Every entry left ends above `ack`.
      have habove : ∀ z ∈ (ringEntries q).tail, (ack.val : Int) < sentEnd z := by
        intro z hz
        obtain ⟨b, hb, hzb⟩ := forall2_mem hrest hz
        have := (chain_ends _ _ _ tail).2 b hb
        rw [sentEnd_rel hzb]
        omega
      exact
        { head := view.head
          len := view.len
          entries := by rw [hring]; exact List.Forall₂.cons hry hrest
          texts := by
            show i4.val = textCount (ringEntries q')
            rw [hring, textCount_cons, hi4v, hi1v.1, hn3v]
            omega
          stamps := by
            intro h
            rw [List.mem_filter, decide_eq_true_iff, view.stamps h, hring, hcons]
            constructor
            · rintro ⟨⟨z, hz, v, sent, hts, rfl⟩, _⟩
              rcases List.mem_cons.mp hz with hze | hz
              · subst hze
                exact ⟨y, List.mem_cons_self, v, sent, by rw [hyts]; exact hts, by
                  rw [hyend hlt']⟩
              · exact ⟨z, List.mem_cons_of_mem _ hz, v, sent, hts, rfl⟩
            · rintro ⟨z, hz, v, sent, hts, rfl⟩
              rcases List.mem_cons.mp hz with hze | hz
              · subst hze
                refine ⟨⟨_, List.mem_cons_self, v, sent, by rw [← hyts]; exact hts, by
                  rw [hyend hlt']⟩, ?_⟩
                show (ack.val : Int) < ((sentEnd z : Nat) : Int)
                rw [hyend hlt']; exact_mod_cast hlt'
              · exact ⟨⟨z, List.mem_cons_of_mem _ hz, v, sent, hts, rfl⟩, habove z hz⟩
          keyed := (view.keyed).sublist ((List.filter_sublist).map _) }
    · -- The oldest entry is covered: it leaves, and the loop goes on.
      have hge : sentEnd x ≤ ack.val := by
        have : ¬ ack.val < i2.val := hlt
        omega
      simp only [hlt, ↓reduceIte]
      obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := q.head) (y := 1#usize) (usize_add_le _ _ SENT (by
          have := view.head; simp; omega)))
      have hi3' : i3.val = q.head.val + 1 := by simpa using hi3v
      obtain ⟨i4, h4, h4v⟩ : ∃ i4 : Usize, (if i3 < SENT then ok i3 else ok 0#usize) = ok i4 ∧
          i4.val = (q.head.val + 1) % SENT.val := by
        have := view.head
        by_cases h : i3 < SENT
        · have h' : i3.val < SENT.val := h
          exact ⟨i3, by simp only [h, ↓reduceIte], by rw [hi3', Nat.mod_eq_of_lt (by omega)]⟩
        · have h' : ¬ i3.val < SENT.val := h
          exact ⟨0#usize, by simp only [h, ↓reduceIte], by
            rw [show q.head.val + 1 = SENT.val by omega, Nat.mod_self]; rfl⟩
      obtain ⟨i5, hi5, hi5v⟩ := TableProofs.ok_of_spec
        (Usize.sub_spec (x := q.len) (y := 1#usize) (by simp; omega))
      have hi5' : i5.val = q.len.val - 1 := by simpa using hi5v.1
      simp only [hi3, h4, hi5, bind_ok]
      let q1 : send.SentRing SENT := { q with head := i4, len := i5, text := i1 }
      have hring1 : ringEntries q1 = (ringEntries q).tail :=
        ringEntries_pop q q1 view.len rfl h4v hi5'
      have nd := ends_nodup view chain
      obtain ⟨e', he', hr', v1⟩ := view_pop q q1 base text s rest live view nd
        (by show i4.val < SENT.val; rw [h4v]; have := view.head; exact Nat.mod_lt _ (by omega))
        (by show i5.val ≤ SENT.val; have := view.len; omega) hring1
        (by rw [hring1]; show i1.val = _; rw [hi1v.1]; omega)
      have hee : e' = x := by
        rw [hcons] at he'; simp only [List.head?_cons, Option.some.injEq] at he'; exact he'.symm
      subst hee
      obtain ⟨q', hq', v'⟩ := ih q1 rest _ (lo + s.length) hi (by show i5.val = n; omega) v1 tail hhi
      refine ⟨q', hq', ?_⟩
      have hcut : TcpSpec.SendReach.cut (ack.val : Int) (s :: rest) =
          TcpSpec.SendReach.cut (ack.val : Int) rest := by
        have drop_ : ¬ (ack.val : Int) < s.start + s.length := by
          rw [← hendv]; exact_mod_cast Nat.not_lt.mpr hge
        unfold TcpSpec.SendReach.cut
        simp only [List.filter_cons, decide_eq_false drop_, Bool.false_eq_true, ↓reduceIte]
      rw [hcut]
      rw [List.filter_filter] at v'
      have hp : (fun h : UInt32 × TcpSpec.Tick × Int =>
          (decide ((ack.val : Int) < h.2.2) && decide (h.2.2 ≠ (sentEnd e' : Int)))) =
          (fun h => decide ((ack.val : Int) < h.2.2)) := by
        funext h
        by_cases hh : (ack.val : Int) < h.2.2
        · have : h.2.2 ≠ (sentEnd e' : Int) := by
            intro heq; rw [heq] at hh; exact absurd hh (by exact_mod_cast Nat.not_lt.mpr hge)
          simp [hh, this]
        · simp [hh]
      rw [hp] at v'
      exact v'

/-- `SentRing::acknowledge ack` (RFC 9293 section 3.10.7.4, fifth step):
from a queue that is a chain ending below 2^64, the ring holds the spec's
`(outstanding.filter (ack < end)).map (after ack)` and the records whose
key is above `ack`. -/
theorem sent_acknowledge_spec (q : send.SentRing SENT) (base : Int) (text : List UInt8)
    (out : List TcpSpec.Sent) (live : List (UInt32 × TcpSpec.Tick × Int))
    (view : SentView q base text out live) {lo hi : Int}
    (chain : TcpSpec.SendReach.Chain lo hi out) (hhi : hi < 2 ^ 64) (ack : U64) :
    ∃ q', send.SentRing.acknowledge q ack = ok q' ∧
      SentView q' base text (TcpSpec.SendReach.cut (ack.val : Int) out)
        (live.filter fun h => decide ((ack.val : Int) < h.2.2)) := by
  obtain ⟨q', hq', v'⟩ := acknowledge_loop_spec base text ack q.len.val q out live lo hi rfl view
    chain hhi
  unfold send.SentRing.acknowledge
  simp only [hq', bind_ok]
  exact ⟨q', rfl, v'⟩

#print axioms sent_end_spec
#print axioms after_rel
#print axioms acknowledge_loop_spec
#print axioms sent_acknowledge_spec

end TcpEngineRefines
