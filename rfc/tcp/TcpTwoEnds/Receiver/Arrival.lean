import TcpTwoEnds.Rules

/-! # What one segment does to RCV.NXT, the queue and the FIN

Places are natural numbers, counted from `base`. -/

set_option autoImplicit false

namespace TcpProtoSpec.TwoEnds.Receiver

open TcpProtoSpec.SendStream

variable {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event} {base : UInt32} {n : Nat} {r : Rx}

/-- `y` stands at the place `k` of the stream that begins at `base`, less than a window past `n`. -/
def Near (base : UInt32) (n : Nat) (y : UInt32) (k : Nat) : Prop := y = base + .ofNat k ∧ n ≤ k ∧ k < n + 2 ^ 30

private theorem le_of_le32 {m k : Nat} (le : le32 (base + .ofNat m) (base + .ofNat k) = true) (near : m < k + 2 ^ 31) :
    m ≤ k := by
  by_contra far
  exact Bool.false_ne_true ((le32_pos_rev base (by omega) (by omega)).symm.trans le)

private theorem lt_of_lt32 {m k : Nat} (lt : lt32 (base + .ofNat m) (base + .ofNat k) = true) (near : m < k + 2 ^ 31) :
    m < k := by
  by_contra far
  exact Bool.false_ne_true ((lt32_pos_rev base (by omega) (by omega)).symm.trans lt)

/-- RCV.NXT passes places that were queued, one after the other. -/
private theorem consumed (ready : Bool) {qs : List UInt32} (near : ∀ y ∈ qs, ∃ k, Near base n y k) :
    ∃ d ≤ 2 ^ 30, (if ready = true then consumePositions qs.length (base + .ofNat n) qs else base + .ofNat n) =
      base + .ofNat (n + d) ∧ ∀ j < d, base + .ofNat (n + j) ∈ qs := by
  have steps : ∀ fuel m, ∃ d, consumePositions fuel (base + .ofNat m) qs = base + .ofNat (m + d) ∧
      ∀ j < d, base + .ofNat (m + j) ∈ qs := by
    intro fuel
    induction fuel with
    | zero => exact fun m => ⟨0, rfl, nofun⟩
    | succ fuel ih =>
      intro m
      unfold consumePositions
      split
      · next there =>
        obtain ⟨d, stop, each⟩ := ih (m + 1)
        refine ⟨d + 1, by rw [show m + (d + 1) = m + 1 + d by omega, ← stop, ← pos_add]; rfl, fun j inside => ?_⟩
        cases j with
        | zero => exact List.contains_iff_mem.mp there
        | succ j => rw [show m + (j + 1) = m + 1 + j by omega]; exact each j (by omega)
      · exact ⟨0, rfl, nofun⟩
  cases ready with
  | false => exact ⟨0, Nat.zero_le _, rfl, nofun⟩
  | true =>
    obtain ⟨d, stop, each⟩ := steps qs.length n
    refine ⟨d, ?_, stop, each⟩
    by_contra far
    obtain ⟨k, same, from_, to_⟩ := near _ (each (2 ^ 30) (by omega))
    have := same_of_near same (by omega) (by omega)
    omega

/-- The variables before the first segment taken: its own, just after the SYN. -/
abbrev fresh (r : Rx) : ReceiveState := { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false }

/-- What a segment taken before the FIN is passed does to RCV.NXT, the queue and the FIN. `P` holds of the places with an
octet; each place that is queued or passed has one, or is the FIN's. -/
theorem arrived {P : UInt32 → Prop} {q : ReceiveState} (taken : r.taken = true) (is : (receiveState a p).getD (fresh r) = q)
    (open_ : q.finDone = false) (next : q.next = base + .ofNat n) (queued : ∀ y ∈ q.queued, ∃ k, Near base n y k)
    (fin : ∀ f, q.fin = some f → ∃ k, Near base n f k) (added : ∀ y ∈ receivePositions a p r, ∃ k, Near base n y k)
    (filled : ∀ y ∈ q.queued, P y ∨ q.fin = some y)
    (brought : ∀ y ∈ receivePositions a p r, y ∉ q.queued → P y ∨ r.seg.header.flags.fin = true ∧ finSeqOf r.seg = y) :
    ∃ c d, receiveArrival a p (receiveState a p) r = some c ∧ c.next = base + .ofNat (n + d) ∧ d ≤ 2 ^ 30 ∧
      (c.finDone = true → c.fin.isSome = true) ∧
      (∀ y ∈ c.queued, (∃ k, Near base n y k ∧ n + d ≤ k) ∧ (P y ∨ c.fin = some y)) ∧
      (∀ j < d, P (base + .ofNat (n + j)) ∨ c.fin = some (base + .ofNat (n + j))) ∧
      ∀ f, c.fin = some f → (∃ k, Near base n f k ∧ if c.finDone = true then k + 1 = n + d else n + d ≤ k) ∧
        (q.fin = some f ∨ r.seg.header.flags.fin = true ∧ finSeqOf r.seg = f) := by
  unfold receiveArrival
  simp only [taken, is, open_, Bool.not_true, Bool.false_eq_true, ite_false, next]
  generalize chosen : (if (r.seg.header.flags.fin && (receivePositions a p r).contains
      (r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1))) = true then _ else q.fin) = candidate
  have source : ∀ f, candidate = some f → (∃ k, Near base n f k) ∧
      (q.fin = some f ∨ r.seg.header.flags.fin = true ∧ finSeqOf r.seg = f) := by
    rintro f rfl
    split at chosen
    · next offers =>
      have ⟨flag, there⟩ := (Bool.and_eq_true _ _).mp offers
      have own := added _ (List.contains_iff_mem.mp there)
      split at chosen
      · next old is_ =>
        split at chosen <;> cases chosen
        · exact ⟨own, .inr ⟨flag, rfl⟩⟩
        · exact ⟨fin _ is_, .inl is_⟩
      · cases chosen; exact ⟨own, .inr ⟨flag, rfl⟩⟩
    · exact ⟨fin f chosen, .inl chosen⟩
  have all : ∀ y ∈ q.queued ++ receivePositions a p r, ∃ k, Near base n y k := fun y member =>
    (List.mem_append.mp member).elim (queued y) (added y)
  generalize eligible : List.filter _ (q.queued ++ receivePositions a p r) = qs
  have inside : ∀ y ∈ qs, (∃ k, Near base n y k) ∧ ∀ f, candidate = some f → le32 y f = true := by
    rintro y member
    rw [← eligible] at member
    have ⟨there, before⟩ := List.mem_filter.mp member
    exact ⟨all y there, fun f is => by rw [is] at before; exact ((Bool.and_eq_true _ _).mp before).2⟩
  obtain ⟨d, short, stop, each⟩ := consumed (n := n) (established a (p ++ [.received r]) ||
    ((peerSyn p).isSome && (ourFinSeq p).isSome)) fun y member => (inside y member).1
  rw [stop]
  have first : ∀ y ∈ qs, ∀ f, candidate = some f → y = f ∨ lt32 y f = true ∧ lt32 f y = false := by
    intro y member f is
    obtain ⟨⟨k, at_, from_, to_⟩, le⟩ := inside y member
    obtain ⟨⟨k', at', from', to'⟩, -⟩ := source f is
    have le := le f is
    rw [at_, at'] at le ⊢
    rcases (le_of_le32 le (by omega)).eq_or_lt with rfl | lt
    · exact .inl rfl
    · exact .inr ⟨by rw [lt32_pos base lt.le (by omega)]; exact decide_eq_true lt, lt32_pos_rev base lt.le (by omega)⟩
  have known : ∀ y ∈ qs, P y ∨ candidate = some y := by
    intro y member
    have old : q.fin = some y → candidate = some y := by
      intro is
      cases offers : r.seg.header.flags.fin && (receivePositions a p r).contains
          (r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)) with
      | false => rw [← chosen, offers, is]; rfl
      | true =>
        rw [offers, is] at chosen
        cases less : lt32 (r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)) y with
        | false => rw [← chosen]; simp [less]
        | true =>
          simp only [less, ite_true] at chosen
          rcases first y member _ chosen.symm with same | ⟨-, not⟩
          · rw [← chosen, same]
          · rw [less] at not; cases not
    by_cases queued_ : y ∈ q.queued
    · exact (filled y queued_).imp_right old
    have there : y ∈ receivePositions a p r := by
      rw [← eligible] at member
      exact (List.mem_append.mp (List.mem_of_mem_filter member)).resolve_left queued_
    refine (brought y there queued_).imp_right fun ⟨flag, own⟩ => ?_
    change r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1) = y at own
    rw [own, flag, List.contains_iff_mem.mpr there] at chosen
    cases is : q.fin with
    | none => rw [← chosen, is]; rfl
    | some f =>
      rw [is] at chosen
      cases less : lt32 y f with
      | true => rw [← chosen]; simp [less]
      | false =>
        simp only [less, Bool.and_self, ite_true, Bool.false_eq_true, ite_false] at chosen
        rcases first y member f chosen.symm with same | ⟨lt, -⟩
        · rw [← chosen, same]
        · rw [less] at lt; cases lt
  have past : ∀ y k, Near base n y k → le32 (base + .ofNat (n + d)) y = true → n + d ≤ k := fun y k near le =>
    le_of_le32 (near.1 ▸ le) (by have := near.2; omega)
  have ended : ∀ f k, candidate = some f → Near base n f k →
      if lt32 f (base + .ofNat (n + d)) = true then k + 1 = n + d else n + d ≤ k := by
    intro f k is near
    have ⟨at_, from_, to_⟩ := near
    split
    · next passed =>
      have before : k < n + d := lt_of_lt32 (at_ ▸ passed) (by omega)
      have := le_of_le32 (at_ ▸ (inside _ (each (d - 1) (by omega))).2 f is) (by omega)
      omega
    · next ahead =>
      by_contra far
      rw [at_, lt32_pos base (by omega) (by omega)] at ahead
      simp only [decide_eq_true_eq] at ahead
      omega
  generalize dropped : (_ && !Option.any _ candidate && _) = discard
  refine ⟨_, d, rfl, rfl, short, ?_⟩
  cases discard with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨fun done => Option.isSome_of_any done, fun y member => ?_, fun j lt => known _ (each j lt), fun f is_ => ?_⟩
    · have ⟨there, le⟩ := List.mem_filter.mp member
      obtain ⟨k, near⟩ := (inside y there).1
      exact ⟨⟨k, near, past y k near le⟩, known y there⟩
    · obtain ⟨⟨k, near⟩, origin⟩ := source f is_
      exact ⟨⟨k, near, by rw [is_]; exact ended f k is_ near⟩, origin⟩
  | true =>
    have open_ : Option.any (fun f => lt32 f (base + .ofNat (n + d))) candidate = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at dropped
      exact dropped.1.2
    simp only [open_, Bool.false_eq_true, ite_true, ite_false]
    refine ⟨nofun, fun y member => ?_, fun j lt => ?_, fun f is_ => ?_⟩
    · have ⟨there, le⟩ := List.mem_filter.mp member
      have either := List.mem_append.mp (List.mem_of_mem_filter there)
      obtain ⟨k, near⟩ := all y (List.mem_append.mpr (either.imp_right List.mem_of_mem_filter))
      refine ⟨⟨k, near, past y k near le⟩, ?_⟩
      have old : P y ∨ q.fin = some y := by
        by_cases queued_ : y ∈ q.queued
        · exact filled y queued_
        have ⟨new_, other⟩ := List.mem_filter.mp (either.resolve_left queued_)
        exact (brought y new_ queued_).imp_right fun ⟨_, own⟩ => absurd own.symm (bne_iff_ne.mp other)
      exact old.imp_right fun is_ => Option.filter_eq_some_iff.mpr ⟨is_, le⟩
    · refine .inl ((known _ (each j lt)).resolve_right fun is_ => ?_)
      rw [is_, Option.any_some, lt32_pos base (by omega) (by omega)] at open_
      exact of_decide_eq_false open_ (by omega)
    · have ⟨old, le⟩ := Option.filter_eq_some_iff.mp is_
      obtain ⟨k, near⟩ := fin f old
      exact ⟨⟨k, near, past f k near le⟩, .inl old⟩

end TcpProtoSpec.TwoEnds.Receiver
