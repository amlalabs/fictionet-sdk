module

@[expose] public section

/-!
# Storage at an owned byte-range seam

These are admission and ownership accounting lemmas for the Room design,
not a second byte-stream service or a transport refinement theorem.
One retained range can pin its entire backing allocation. Descriptor and
visible-byte limits alone therefore do not bound retained memory.

The world's buffer contract relates `backing` to its allocation size and
keeps the immutable bytes alive while an owner exists. An inline range has
zero backing bytes: its fixed storage belongs to the descriptor. A bound on
allocator overhead must be added once per descriptor by the allocator's
contract. Shared backing allocations may be counted more than once here;
that makes this bound conservative, never too small.

`room` reserves for the largest permitted next segment before inspecting
the input, as core's Room trait requires. `room_accepts` is the connection
between this item-independent test and admission. `reachable_memory`
bounds both visible and pinned bytes over arbitrary offers and drains.
`blocked_has_output` rules out an empty queue claiming capacity blockage.
These do not establish Free between arbitrary protocol machines.
-/

namespace ByteStream.Ownership

structure Limits where
  slots : Nat
  bytes : Nat
  segment : Nat
  backing : Nat
deriving DecidableEq, Repr

def Limits.Valid (c : Limits) : Prop :=
  0 < c.slots ∧ 0 < c.segment ∧ c.segment ≤ c.bytes

structure Footprint where
  size : Nat
  backing : Nat
deriving DecidableEq, Repr

def Footprint.Fits (c : Limits) (s : Footprint) : Prop :=
  0 < s.size ∧ s.size ≤ c.segment ∧ s.backing ≤ c.backing

instance (c : Limits) (s : Footprint) : Decidable (s.Fits c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def visible (q : List Footprint) : Nat := (q.map Footprint.size).sum

def pinned (q : List Footprint) : Nat := (q.map Footprint.backing).sum

def Fits (c : Limits) (q : List Footprint) : Prop :=
  q.length ≤ c.slots ∧ visible q ≤ c.bytes ∧ ∀ s ∈ q, s.Fits c

def room (c : Limits) (q : List Footprint) : Prop :=
  q.length < c.slots ∧ visible q + c.segment ≤ c.bytes

def offer (c : Limits) (q : List Footprint) (s : Footprint) : Option (List Footprint) :=
  if s.Fits c ∧ q.length < c.slots ∧ visible q + s.size ≤ c.bytes
  then some (q ++ [s]) else none

theorem visible_append (a b : List Footprint) : visible (a ++ b) = visible a + visible b := by
  simp [visible, List.sum_append]

theorem pinned_append (a b : List Footprint) : pinned (a ++ b) = pinned a + pinned b := by
  simp [pinned, List.sum_append]

theorem empty_fits (c : Limits) : Fits c [] := by simp [Fits, visible]

theorem empty_room {c : Limits} (h : c.Valid) : room c [] := by
  simpa [room, visible] using And.intro h.1 h.2.2

theorem room_accepts {c : Limits} {q : List Footprint} {s : Footprint}
    (hr : room c q) (hs : s.Fits c) : offer c q s = some (q ++ [s]) := by
  have bytes : visible q + s.size ≤ c.bytes := by
    have := hs.2.1
    have := hr.2
    omega
  simp [offer, hs, hr.1, bytes]

theorem offer_fits {c : Limits} {q q' : List Footprint} {s : Footprint}
    (hq : Fits c q) (h : offer c q s = some q') : Fits c q' := by
  simp only [offer] at h
  split at h
  · rename_i admitted
    cases h
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
    · simpa [visible_append, visible] using admitted.2.2
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hq.2.2 t ht
      · simpa using (List.mem_singleton.mp ht ▸ admitted.1)
  · contradiction

theorem tail_fits {c : Limits} {s : Footprint} {q : List Footprint}
    (h : Fits c (s :: q)) : Fits c q := by
  have slots := h.1
  have bytes := h.2.1
  simp only [List.length_cons] at slots
  simp only [visible, List.map_cons, List.sum_cons] at bytes
  exact ⟨by omega, by simpa [visible] using (show (q.map Footprint.size).sum ≤ c.bytes by omega),
    fun t ht => h.2.2 t (List.mem_cons_of_mem _ ht)⟩

theorem pinned_le_length {c : Limits} {q : List Footprint}
    (h : ∀ s ∈ q, s.Fits c) : pinned q ≤ q.length * c.backing := by
  induction q with
  | nil => simp [pinned]
  | cons s q ih =>
    have head := (h s List.mem_cons_self).2.2
    have tail := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [pinned, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

theorem memory {c : Limits} {q : List Footprint} (h : Fits c q) :
    q.length ≤ c.slots ∧ visible q ≤ c.bytes ∧ pinned q ≤ c.slots * c.backing := by
  exact ⟨h.1, h.2.1, Nat.le_trans (pinned_le_length h.2.2) (Nat.mul_le_mul_right _ h.1)⟩

/-- Refused offers retain ownership with the caller and leave the queue
unchanged. Every untrusted offer is covered, including oversized ones. -/
inductive Step (c : Limits) : List Footprint → List Footprint → Prop
  | accepted {q q' s} : offer c q s = some q' → Step c q q'
  | refused {q s} : offer c q s = none → Step c q q
  | pulled {s q} : Step c (s :: q) q
  | discarded {q} : Step c q []

theorem Step.fits {c : Limits} {q q' : List Footprint}
    (h : Step c q q') (hq : Fits c q) : Fits c q' := by
  cases h with
  | accepted h => exact offer_fits hq h
  | refused _ => exact hq
  | pulled => exact tail_fits hq
  | discarded => exact empty_fits c

inductive Reachable (c : Limits) : List Footprint → Prop
  | initial : Reachable c []
  | step {q q'} : Reachable c q → Step c q q' → Reachable c q'

theorem Reachable.fits {c : Limits} {q : List Footprint} (h : Reachable c q) : Fits c q := by
  induction h with
  | initial => exact empty_fits c
  | step _ h ih => exact h.fits ih

theorem reachable_memory {c : Limits} {q : List Footprint} (h : Reachable c q) :
    q.length ≤ c.slots ∧ visible q ≤ c.bytes ∧ pinned q ≤ c.slots * c.backing :=
  memory h.fits

theorem blocked_has_output {c : Limits} {q : List Footprint}
    (valid : c.Valid) (blocked : ¬ room c q) : ∃ s rest, q = s :: rest := by
  cases q with
  | nil => exact False.elim (blocked (empty_room valid))
  | cons s rest => exact ⟨s, rest, rfl⟩

inductive Drains : List Footprint → Nat → List Footprint → Prop
  | nil {q} : Drains q 0 q
  | cons {s q n rest} : Drains q n rest → Drains (s :: q) (n + 1) rest

theorem drain_all (q : List Footprint) : Drains q q.length [] := by
  induction q with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ih

theorem reachable_drain_room {c : Limits} {q : List Footprint}
    (valid : c.Valid) (reach : Reachable c q) :
    Drains q q.length [] ∧ q.length ≤ c.slots ∧ room c [] :=
  ⟨drain_all q, reach.fits.1, empty_room valid⟩

/-- Moving a range changes its owner, not its bytes or backing charge. The
new owner's Room is checked before the old owner is pulled. -/
theorem transfer_fits {lower upper : Limits} {s : Footprint} {q r : List Footprint}
    (hl : Fits lower (s :: q)) (hu : Fits upper r) (hr : room upper r)
    (joint : s.Fits upper) :
    Fits lower q ∧ Fits upper (r ++ [s]) ∧
      pinned (s :: q) + pinned r = pinned q + pinned (r ++ [s]) := by
  refine ⟨tail_fits hl, offer_fits hu (room_accepts hr joint), ?_⟩
  simp [pinned, List.sum_append, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- Even one descriptor with one visible byte can retain arbitrarily much
backing storage if admission checks only the visible byte count. -/
theorem visible_only_has_no_backing_bound (bound : Nat) :
    ∃ q : List Footprint, q.length = 1 ∧ visible q = 1 ∧ bound < pinned q := by
  exact ⟨[⟨1, bound + 1⟩], rfl, rfl, by simp [pinned]⟩

#print axioms reachable_memory
#print axioms room_accepts
#print axioms reachable_drain_room
#print axioms transfer_fits

end ByteStream.Ownership
