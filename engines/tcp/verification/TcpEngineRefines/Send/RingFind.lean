import TcpEngineRefines.Send.Acknowledge

/-! # The retransmission queue's searches

The Send fork's `SentRing::sampled`, `SentRing::echoed` and
`SentRing::find_holding` against `SentView`: the two reads of an RTT sample
on a new acknowledgment, and the entry a sent segment's stamp goes on.

- `sampled_spec`: `sampled ack` is the spec's `outstanding.find?` of the
  first entry sent once and wholly covered by `ack` (`TcpSpec.takeSample`,
  RFC 6298 section 3: Karn's rule takes no sample from a retransmission).
- `echoed_spec`: `echoed echo now` answers whether some record above
  SND.UNA has timestamp `echo` and was recorded before `now`
  (`TcpSpec.takeTimestampSample`'s search of `tsHistory`, RFC 7323 section
  4.1); `echo_record_iff` carries the search across `SentView.stamps`.
- `find_holding_spec`: `find_holding p` is the place of the entry holding
  `p` (`TcpSpec.entryEnd`'s `find?`), at most one in a chained queue.
- `ends_le_max`: in a chain ending below 2^64 every entry ends below it,
  so `Sent::end` never overflows.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {SENT : Usize}

/-- Every entry of a chained queue ending below 2^64 ends below it. -/
theorem ends_le_max {q : send.SentRing SENT} {base : Int} {text : List UInt8}
    {out : List TcpSpec.Sent} {live : List (UInt32 × TcpSpec.Tick × Int)}
    (v : SentView q base text out live) {lo hi : Int}
    (chain : TcpSpec.SendReach.Chain lo hi out) (hhi : hi < 2 ^ 64) :
    ∀ e ∈ ringEntries q, sentEnd e ≤ U64.max := by
  intro e he
  obtain ⟨s, hs, hr⟩ := forall2_mem v.entries he
  have h1 := (chain_ends_le _ _ _ chain).2 s hs
  have h2 := sentEnd_rel hr
  exact le_u64_max _ (by omega)

/-! ## The sample of an original transmission -/

/-- An engine entry was sent once and is wholly covered by `ack`. -/
def coveredOnce (ack : Nat) (e : send.Sent) : Bool :=
  decide (e.transmissions.val = 1 ∧ sentEnd e ≤ ack)

/-- `sampled`'s loop from place `j` is `find?` of `coveredOnce` over the
entries from `j`. -/
theorem sampled_loop_spec (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (ends : ∀ e ∈ ringEntries q, sentEnd e ≤ U64.max) (ack : U64) :
    ∀ (d : Nat) (j : Usize), q.len.val - j.val = d → j.val ≤ q.len.val →
      send.SentRing.sampled_loop q ack j =
        ok (((ringEntries q).drop j.val).find? (coveredOnce ack.val)) := by
  intro d
  induction d with
  | zero =>
    intro j hd hle
    unfold send.SentRing.sampled_loop
    have : ¬ j < q.len := by intro h; have : j.val < q.len.val := h; omega
    simp only [this, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by rw [ringEntries_length q hl]; omega)]
    rfl
  | succ d ih =>
    intro j hd hle
    have hj : j.val < q.len.val := by omega
    have hlt : j < q.len := hj
    obtain ⟨i, hi, lt, he⟩ := entry_at q hh hl j hj
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries i lt)
    have drop := drop_at _ _ _ (hxv ▸ he)
    have hmem : x ∈ ringEntries q := by
      rw [hxv]; exact List.mem_of_getElem? he
    obtain ⟨en, hen, henv⟩ := sent_end_spec x (ends x hmem)
    unfold send.SentRing.sampled_loop
    simp only [hlt, ↓reduceIte, hi, hx, hen, bind_ok]
    by_cases hm : (x.transmissions = 1#u64 && en ≤ ack) = true
    · have hc : coveredOnce ack.val x = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
        simp only [coveredOnce, decide_eq_true_eq]
        exact ⟨by rw [hm.1]; rfl, by rw [← henv]; exact hm.2⟩
      simp only [hm, ↓reduceIte]
      rw [drop, List.find?_cons, hc]
    · have hc : coveredOnce ack.val x = false := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hm
        simp only [coveredOnce, decide_eq_false_iff_not, not_and]
        intro h1 h2
        exact hm (UScalar.eq_of_val_eq (by rw [h1]; rfl)) (by show en.val ≤ ack.val; omega)
      simp only [hm, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨j1, hj1, hj1v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := j) (y := 1#usize) (usize_add_le _ _ SENT (by simp; omega)))
      have j1v : j1.val = j.val + 1 := by rw [hj1v]; rfl
      simp only [hj1, bind_ok]
      rw [ih j1 (by omega) (by omega), drop, List.find?_cons, hc, j1v]

/-- An engine entry is covered once exactly when its spec entry is. -/
theorem coveredOnce_rel {base : Int} {text : List UInt8} {e : send.Sent} {s : TcpSpec.Sent}
    (r : SentRel base text e s) (ack : U64) :
    coveredOnce ack.val e =
      decide (s.transmissions = 1 ∧ s.start + s.length ≤ (ack.val : Int)) := by
  have h := sentEnd_rel r
  unfold coveredOnce
  rw [← r.transmissions]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, by rw [← h]; exact_mod_cast b⟩
  · rintro ⟨a, b⟩; exact ⟨a, by rw [← h] at b; exact_mod_cast b⟩

theorem forall2_find {α β : Type} {R : α → β → Prop} {p : α → Bool} {p' : β → Bool}
    (h : ∀ a b, R a b → p a = p' b) {l1 : List α} {l2 : List β} (r : List.Forall₂ R l1 l2) :
    Option.Rel R (l1.find? p) (l2.find? p') := by
  induction r with
  | nil => exact Option.Rel.none
  | cons hab _ ih =>
    rw [List.find?_cons, List.find?_cons, h _ _ hab]
    split
    · exact Option.Rel.some hab
    · exact ih

/-- RFC 6298 section 3 (`TcpSpec.takeSample`): `sampled ack` is the first
outstanding entry, oldest first, sent once and wholly covered by `ack`,
related to the spec's. -/
theorem sampled_spec {q : send.SentRing SENT} {base : Int} {text : List UInt8}
    {out : List TcpSpec.Sent} {live : List (UInt32 × TcpSpec.Tick × Int)}
    (v : SentView q base text out live) {lo hi : Int}
    (chain : TcpSpec.SendReach.Chain lo hi out) (hhi : hi < 2 ^ 64) (ack : U64) :
    ∃ o, send.SentRing.sampled q ack = ok o ∧
      Option.Rel (SentRel base text) o (out.find? fun s =>
        decide (s.transmissions = 1 ∧ s.start + s.length ≤ (ack.val : Int))) := by
  have hs := sampled_loop_spec q v.head v.len (ends_le_max v chain hhi) ack q.len.val 0#usize
    (by simp) (by simp)
  refine ⟨_, hs, ?_⟩
  rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]
  exact forall2_find (R := SentRel base text) (fun _ _ r => coveredOnce_rel r ack) v.entries

/-! ## The echoed timestamp -/

/-- An engine entry carries timestamp `echo`, recorded before `now`. -/
def echoes (echo : U32) (now : U64) (e : send.Sent) : Bool :=
  match e.ts with
  | none => false
  | some (value, at_) => decide (value = echo) && decide (at_.val < now.val)

/-- `echoed`'s loop from place `j` is `any` of `echoes` over the entries
from `j`. -/
theorem echoed_loop_spec (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (echo : U32) (now : U64) :
    ∀ (d : Nat) (j : Usize), q.len.val - j.val = d → j.val ≤ q.len.val →
      send.SentRing.echoed_loop q echo now j =
        ok (((ringEntries q).drop j.val).any (echoes echo now)) := by
  intro d
  induction d with
  | zero =>
    intro j hd hle
    unfold send.SentRing.echoed_loop
    have : ¬ j < q.len := by intro h; have : j.val < q.len.val := h; omega
    simp only [this, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by rw [ringEntries_length q hl]; omega)]
    rfl
  | succ d ih =>
    intro j hd hle
    have hj : j.val < q.len.val := by omega
    have hlt : j < q.len := hj
    obtain ⟨i, hi, lt, he⟩ := entry_at q hh hl j hj
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries i lt)
    have drop := drop_at _ _ _ (hxv ▸ he)
    obtain ⟨j1, hj1, hj1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := j) (y := 1#usize) (usize_add_le _ _ SENT (by simp; omega)))
    have j1v : j1.val = j.val + 1 := by rw [hj1v]; rfl
    have hrest := ih j1 (by omega) (by omega)
    rw [j1v] at hrest
    unfold send.SentRing.echoed_loop
    simp only [hlt, ↓reduceIte, hi, hx, bind_ok]
    rw [drop, List.any_cons]
    cases hts : x.ts with
    | none =>
      simp only [hj1, bind_ok, hrest]
      simp [echoes, hts]
    | some p =>
      obtain ⟨value, at_⟩ := p
      show (if (value = echo && at_ < now) then ok true else do
          let j1 ← j + 1#usize
          send.SentRing.echoed_loop q echo now j1) = _
      by_cases hm : (value = echo && at_ < now) = true
      · simp only [hm, ↓reduceIte]
        have he' : echoes echo now x = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          simp [echoes, hts, hm.1, show at_.val < now.val from hm.2]
        rw [he']; rfl
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, hj1, bind_ok, hrest]
        have he' : echoes echo now x = false := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hm
          simp only [echoes, hts, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases hv : value = echo
          · exact Or.inr (fun h => hm hv h)
          · exact Or.inl hv
        rw [he', Bool.false_or]

/-- RFC 7323 section 4: a record above SND.UNA with timestamp `echo`,
recorded before `now`, is an entry carrying that stamp (the review's
`echo_record_iff`, Astra 18:34 hint 4). -/
theorem echo_record_iff {q : send.SentRing SENT} {base : Int} {text : List UInt8}
    {xs : List TcpSpec.Sent} {live : List (UInt32 × TcpSpec.Tick × Int)}
    (v : SentView q base text xs live) (echo : U32) (now : U64) :
    (∃ h ∈ live, h.1 = seq echo ∧ h.2.1 < now.val) ↔
      ∃ e ∈ ringEntries q, ∃ atTime : U64, e.ts = some (echo, atTime) ∧ atTime.val < now.val := by
  constructor
  · rintro ⟨h, hh, eq, lt⟩
    obtain ⟨e, he, x, atTime, hx, rfl⟩ := (v.stamps h).mp hh
    have ex : x = echo := (seq_eq x echo).mp eq
    subst ex
    exact ⟨e, he, atTime, hx, lt⟩
  · rintro ⟨e, he, atTime, hx, lt⟩
    exact ⟨(seq echo, atTime.val, (sentEnd e : Int)),
      (v.stamps _).mpr ⟨e, he, echo, atTime, hx, rfl⟩, rfl, lt⟩

/-- `echoed echo now` answers whether a record above SND.UNA (the view's
`live`) has timestamp `echo` and was recorded before `now`. -/
theorem echoed_spec {q : send.SentRing SENT} {base : Int} {text : List UInt8}
    {xs : List TcpSpec.Sent} {live : List (UInt32 × TcpSpec.Tick × Int)}
    (v : SentView q base text xs live) (echo : U32) (now : U64) :
    ∃ b, send.SentRing.echoed q echo now = ok b ∧
      (b = true ↔ ∃ h ∈ live, h.1 = seq echo ∧ h.2.1 < now.val) := by
  have hs := echoed_loop_spec q v.head v.len echo now q.len.val 0#usize (by simp) (by simp)
  refine ⟨_, hs, ?_⟩
  rw [echo_record_iff v echo now]
  rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.any_eq_true]
  constructor
  · rintro ⟨e, he, hm⟩
    unfold echoes at hm
    cases hts : e.ts with
    | none => rw [hts] at hm; cases hm
    | some p =>
      obtain ⟨value, at_⟩ := p
      rw [hts] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      exact ⟨e, he, at_, by rw [hts, hm.1], hm.2⟩
  · rintro ⟨e, he, at_, hts, lt⟩
    exact ⟨e, he, by simp [echoes, hts, lt]⟩


/-! ## The entry holding a position -/

/-- An engine entry holds position `p`: `start < p ≤ end` (`send::holds`). -/
def holdsAt (p : Nat) (e : send.Sent) : Bool := decide (e.start.val < p ∧ p ≤ sentEnd e)

theorem holds_spec (e : send.Sent) (h : sentEnd e ≤ U64.max) (p : U64) :
    send.holds e p = ok (holdsAt p.val e) := by
  unfold send.holds
  obtain ⟨en, hen, henv⟩ := sent_end_spec e h
  simp only [hen, bind_ok, holdsAt]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, by rw [← henv]; exact b⟩
  · rintro ⟨a, b⟩; exact ⟨a, by show p.val ≤ en.val; rw [henv]; exact b⟩

/-- RFC 9293 section 3.3.1: in a chain each entry ends at or before the
next ones start. -/
theorem chain_contig : ∀ (lo hi : Int) (l : List TcpSpec.Sent), TcpSpec.SendReach.Chain lo hi l →
    l.Pairwise (fun a b => a.start + (a.length : Int) ≤ b.start) ∧ ∀ s ∈ l, lo ≤ s.start
  | _, _, [], _ => ⟨List.Pairwise.nil, by simp⟩
  | lo, hi, s :: rest, ⟨hs, hp, tail⟩ => by
    obtain ⟨pr, ge⟩ := chain_contig (lo + s.length) hi rest tail
    refine ⟨List.Pairwise.cons (fun b hb => ?_) pr, ?_⟩
    · have := ge b hb
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · subst h; omega
      · have := ge x h
        omega

/-- With entries one after another, the one holding `p` is the first. -/
theorem holdsAt_unique (l : List send.Sent)
    (contig : l.Pairwise (fun a b => sentEnd a ≤ b.start.val)) (p k : Nat) (hk : k < l.length)
    (hs : holdsAt p l[k] = true) : l.findIdx? (holdsAt p) = some k := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hk, hs, fun j hj => ?_⟩
  have hjk := List.pairwise_iff_getElem.mp contig j k (by omega) hk hj
  simp only [holdsAt, decide_eq_true_eq] at hs ⊢
  omega

/-- `find_holding`'s loop from place `j` to `last` is `findIdx?` of
`holdsAt` over the entries in `[j, last)`. -/
theorem holding_loop_spec (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (ends : ∀ e ∈ ringEntries q, sentEnd e ≤ U64.max) (p : U64)
    (last : Usize) (hlast : last.val ≤ q.len.val) :
    ∀ (d : Nat) (j : Usize), last.val - j.val = d →
      ∃ o, send.SentRing.find_holding_loop q.entries q.head q.len q.text p last j = ok o ∧
        o.map (·.val) =
          ((((ringEntries q).take last.val).drop j.val).findIdx? (holdsAt p.val)).map
            (· + j.val) := by
  intro d
  induction d with
  | zero =>
    intro j hd
    unfold send.SentRing.find_holding_loop
    have : ¬ j < last := by intro h; have : j.val < last.val := h; omega
    simp only [this, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    rw [List.drop_eq_nil_of_le (by
      rw [List.length_take, ringEntries_length q hl]; omega)]
    rfl
  | succ d ih =>
    intro j hd
    have hj : j.val < last.val := by omega
    have hlt : j < last := hj
    obtain ⟨i, hi, lt, he⟩ := entry_at q hh hl j (by omega)
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries i lt)
    have hmem : x ∈ ringEntries q := by rw [hxv]; exact List.mem_of_getElem? he
    have he' : ((ringEntries q).take last.val)[j.val]? = some x := by
      rw [List.getElem?_take]
      simp only [hj, ↓reduceIte]
      exact hxv ▸ he
    have drop := drop_at _ _ _ he'
    unfold send.SentRing.find_holding_loop
    simp only [hlt, ↓reduceIte]
    have hi' : send.SentRing.slot ({ entries := q.entries, head := q.head, len := q.len, text := q.text } : send.SentRing SENT) j = ok i := hi
    simp only [hi', hx, holds_spec x (ends x hmem) p, bind_ok]
    by_cases hm : holdsAt p.val x = true
    · simp only [hm, ↓reduceIte]
      refine ⟨some j, rfl, ?_⟩
      rw [drop, List.findIdx?_cons, hm]
      simp
    · simp only [Bool.not_eq_true] at hm
      simp only [hm, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨j1, hj1, hj1v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := j) (y := 1#usize) (usize_add_le _ _ SENT (by simp; omega)))
      have j1v : j1.val = j.val + 1 := by rw [hj1v]; rfl
      simp only [hj1, bind_ok]
      obtain ⟨o, ho, hov⟩ := ih j1 (by omega)
      refine ⟨o, ho, ?_⟩
      rw [hov, drop, List.findIdx?_cons, hm, j1v]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_map]
      congr 1
      funext k
      simp only [Function.comp]
      omega

/-- `find_holding p` over a ring whose entries come one after another: the
place of the entry holding `p`, the first such (there is at most one). -/
theorem find_holding_ring (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (ends : ∀ e ∈ ringEntries q, sentEnd e ≤ U64.max)
    (contig : (ringEntries q).Pairwise (fun a b => sentEnd a ≤ b.start.val)) (p : U64) :
    ∃ o, send.SentRing.find_holding q p = ok o ∧
      o.map (·.val) = (ringEntries q).findIdx? (holdsAt p.val) := by
  have len := ringEntries_length q hl
  unfold send.SentRing.find_holding
  by_cases h0 : q.len = 0#usize
  · have h0' : q.len.val = 0 := by rw [h0]; rfl
    simp only [h0, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    have hz : ringEntries q = [] := List.eq_nil_of_length_eq_zero (by rw [len, h0'])
    rw [hz]
    rfl
  have pos : 0 < q.len.val := by
    have : q.len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simp [e]))
    omega
  simp only [h0, ↓reduceIte]
  obtain ⟨k, hk, hkv⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := q.len) (y := 1#usize) (by show 1 ≤ q.len.val; omega))
  have kv : k.val = q.len.val - 1 := by rw [hkv.1]; rfl
  obtain ⟨i, hi, lt, he⟩ := entry_at q hh hl k (by omega)
  obtain ⟨y, hy, hyv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries i lt)
  have hyk : (ringEntries q)[k.val]? = some y := hyv ▸ he
  have hymem : y ∈ ringEntries q := List.mem_of_getElem? hyk
  simp only [hk, hi, hy, holds_spec y (ends y hymem) p, bind_ok]
  have klt : k.val < (ringEntries q).length := by omega
  have eqy : (ringEntries q)[k.val] = y :=
    Option.some.inj ((List.getElem?_eq_getElem klt).symm.trans hyk)
  by_cases hm : holdsAt p.val y = true
  · simp only [hm, ↓reduceIte]
    exact ⟨some k, rfl, (holdsAt_unique _ contig p.val k.val klt (by rw [eqy]; exact hm)).symm⟩
  · simp only [Bool.not_eq_true] at hm
    simp only [hm, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨lt0, h0e⟩ := head_at q hh pos
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries q.head lt0)
    have hx0 : (ringEntries q)[0]? = some x := hxv ▸ h0e
    have hxmem : x ∈ ringEntries q := List.mem_of_getElem? hx0
    simp only [hx, holds_spec x (ends x hxmem) p, bind_ok]
    by_cases hm0 : holdsAt p.val x = true
    · simp only [hm0, ↓reduceIte]
      refine ⟨some 0#usize, rfl, ?_⟩
      have e : ringEntries q = x :: (ringEntries q).drop 1 := by
        have := drop_at _ 0 x hx0
        simpa using this
      rw [e, List.findIdx?_cons, hm0]
      rfl
    · simp only [Bool.not_eq_true] at hm0
      simp only [hm0, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨o, ho, hov⟩ := holding_loop_spec q hh hl ends p k (by omega) _ 1#usize rfl
      refine ⟨o, ho, ?_⟩
      rw [hov, findIdx_middle (holdsAt p.val) (ringEntries q) k.val (by omega)
        (fun z hz => by rw [hx0] at hz; cases hz; exact hm0)
        (fun z hz => by rw [hyk] at hz; cases hz; exact hm)]
      rfl

/-- `find_holding p` against the spec's queue (`TcpSpec.entryEnd`'s
`find?`, RFC 7323 section 4: the timestamp of a sent segment goes on the
entry holding its end): the place of the outstanding entry with
`start < p ≤ start + length`, from a queue that is a chain ending below
2^64. -/
theorem find_holding_spec {q : send.SentRing SENT} {base : Int} {text : List UInt8}
    {out : List TcpSpec.Sent} {live : List (UInt32 × TcpSpec.Tick × Int)}
    (v : SentView q base text out live) {lo hi : Int}
    (chain : TcpSpec.SendReach.Chain lo hi out) (hhi : hi < 2 ^ 64) (p : U64) :
    ∃ o, send.SentRing.find_holding q p = ok o ∧
      o.map (·.val) = out.findIdx? (fun s =>
        decide (s.start < (p.val : Int) ∧ (p.val : Int) ≤ s.start + s.length)) := by
  have contig : (ringEntries q).Pairwise (fun a b => sentEnd a ≤ b.start.val) :=
    forall2_pairwise (fun a b a' b' r r' le => by
      have h1 := sentEnd_rel r
      have h2 := r'.start
      unfold spos at h2
      omega) v.entries (chain_contig _ _ _ chain).1
  obtain ⟨o, ho, hov⟩ := find_holding_ring q v.head v.len (ends_le_max v chain hhi) contig p
  refine ⟨o, ho, ?_⟩
  rw [hov]
  apply forall2_findIdx _ v.entries
  intro a b r
  have h1 := sentEnd_rel r
  have h2 := r.start
  unfold spos at h2
  unfold holdsAt
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨x, y⟩; exact ⟨by omega, by omega⟩
  · rintro ⟨x, y⟩; exact ⟨by omega, by omega⟩

#print axioms sampled_spec
#print axioms echo_record_iff
#print axioms echoed_spec
#print axioms find_holding_spec

end TcpEngineRefines
