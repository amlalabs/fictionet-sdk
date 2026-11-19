import TcpEngineRefines.Send.Acknowledge

/-! # The retransmission queue's searches for an RTT sample

The Send fork's `SentRing::sampled` and `SentRing::echoed` against
`SentView`, the two reads of an RTT sample on a new acknowledgment.

- `sampled_spec`: `sampled ack` is the spec's `outstanding.find?` of the
  first entry sent once and wholly covered by `ack` (`TcpSpec.takeSample`,
  RFC 6298 section 3: Karn's rule takes no sample from a retransmission).
- `echoed_spec`: `echoed echo now` answers whether some record above
  SND.UNA has timestamp `echo` and was recorded before `now`
  (`TcpSpec.takeTimestampSample`'s search of `tsHistory`, RFC 7323 section
  4.1); `echo_record_iff` carries the search across `SentView.stamps`.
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

#print axioms sampled_spec
#print axioms echo_record_iff
#print axioms echoed_spec

end TcpEngineRefines
