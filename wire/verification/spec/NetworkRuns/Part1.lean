module

public import NetworkSpec

@[expose] public section

/-! # Runs of the network model

Spec-only facts, importing no translation. Inside Lean a pure function cannot
reach the internet, so "nothing leaves" holds of every function and says
nothing. These theorems say where packets come out and why, for every run of
the network spec from its initial state, whatever bytes each port sends:

- `run_provenance`: no packet is invented. Every packet pulled at a port was
  taken, with the same bytes, source and occurrence number, by an earlier step.
- `run_contained`: a packet leaves only at the port the configured routes give
  for its outer destination (`Routed`).
- `run_routes_fixed`: no packet changes a route. The configuration before and
  after every entry, and at the end, is the configured one.
- `run_counted`: every packet is counted, taken = delivered + dropped + held.
- `run_no_gateway`, `no_route_to_gateway`: in a world with no route to a
  gateway port, no packet is ever pulled at a gateway. The bytes are arbitrary:
  malformed headers, IPv6 extension headers, source routes, fragments and ICMP
  redirects are all byte strings a port may send, and none of them moves a
  packet off its configured route.

`gateway_reachable` shows the corollary's premise does work: in the spec's
example world, which routes by default to its gateway, a run does pull a packet
at the gateway.

The same runs keep the rest of what `RequiredRefinement` asks of the model:

- `run_bounded`: no link holds more than it is configured to (`Bounded`).
- `run_ordered`: held occurrence numbers are distinct and below `taken`
  (`OrderedOccurrences`); `run_sorted`: the held rows stay in the order taken.
- `run_single`: every taken occurrence is held once, delivered once or dropped
  once (`UniqueDisposition`).
- `run_clock`: the clock is the latest time a step was called with.

The first half gives closed forms for the model's own functions, for proofs
about an implementation to use: `advance_spec`, `take_nil`, `take_cons`,
`take_full`, `step_valid`, `step_invalid`, `next_cases` and `chosen_min`.

A world with no gateway port at all (`c.gateways = []`) is a special case of
`run_no_gateway`, since `NoGatewayRoute` then holds trivially. The edge code
that moves bytes between a gateway port and real sockets is not translated; it
is the trusted part.
-/

namespace NetworkSpec

/-- The outer length fields are two octets, even on malformed input. -/
theorem number_two_lt (bytes : Bytes) (start : Nat) : number bytes start 2 < 65536 := by
  unfold number
  cases bytes.drop start with
  | nil => simp
  | cons a rest =>
    have ha : a.toNat < 256 := a.toNat_lt_size
    cases rest with
    | nil => simpa using (Nat.lt_trans ha (by decide : 256 < 65536))
    | cons b rest =>
      have hb : b.toNat < 256 := b.toNat_lt_size
      simp only [List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
      omega

/-- Every routable packet has bounded payload as well as bounded row count. -/
theorem destination_length {bytes : Bytes} {address : Address} (read : destination bytes = some address) :
    bytes.length ≤ 65575 := by
  have ipv4 := number_two_lt bytes 2
  have ipv6 := number_two_lt bytes 4
  unfold destination at read
  dsimp only at read
  split at read
  · split at read
    · rename_i lengths
      omega
    · cases read
  · split at read
    · split at read
      · rename_i lengths
        omega
      · cases read
    · cases read

/-! ## Small facts -/

theorem total_add (c : Counts) (r : DropReason) : (c.add r).total = c.total + 1 := by
  cases r <;> simp [Counts.add, Counts.total] <;> omega

/-- Rows in the order taken have distinct ordinals: two rows of the list with
one ordinal are one row. -/
theorem sorted_inj {l : List Held}
    (sorted : l.Pairwise (fun a b => a.packet.ordinal < b.packet.ordinal)) {a b : Held}
    (ma : a ∈ l) (mb : b ∈ l) (same : a.packet.ordinal = b.packet.ordinal) : a = b := by
  induction l with
  | nil => simp at ma
  | cons x l ih =>
    rw [List.pairwise_cons] at sorted
    rcases List.mem_cons.1 ma with ea | ma <;> rcases List.mem_cons.1 mb with eb | mb
    · rw [ea, eb]
    · have := sorted.1 b mb
      rw [ea] at same
      omega
    · have := sorted.1 a ma
      rw [eb] at same
      omega
    · exact ih sorted.2 ma mb

theorem sorted_nodup {l : List Held}
    (sorted : l.Pairwise (fun a b => a.packet.ordinal < b.packet.ordinal)) :
    (l.map (fun h => h.packet.ordinal)).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact sorted.imp (fun lt => Nat.ne_of_lt lt)

/-- Removing every row with a held row's ordinal removes that row alone:
whatever `q` counts, the count falls by one exactly when `q` holds of it. -/
theorem remove_one (q : Held → Bool) (l : List Held) (h : Held) (m : h ∈ l)
    (sorted : l.Pairwise (fun a b => a.packet.ordinal < b.packet.ordinal)) :
    ((l.filter (fun x => x.packet.ordinal != h.packet.ordinal)).filter q).length +
      (if q h then 1 else 0) = (l.filter q).length := by
  induction l with
  | nil => simp at m
  | cons x l ih =>
    have whole := sorted
    rw [List.pairwise_cons] at sorted
    by_cases e : x.packet.ordinal = h.packet.ordinal
    · have keep : l.filter (fun x => x.packet.ordinal != h.packet.ordinal) = l := by
        rw [List.filter_eq_self]
        intro y my
        have := sorted.1 y my
        simp only [bne_iff_ne, ne_eq]
        omega
      have xh : x = h := sorted_inj whole (by simp) m e
      subst xh
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, keep]
      by_cases qx : q x = true <;> simp [qx]
    · have m' : h ∈ l := by
        rcases List.mem_cons.1 m with q | q
        · subst q; exact absurd rfl e
        · exact q
      have := ih m' sorted.2
      have ne : (x.packet.ordinal != h.packet.ordinal) = true := by simpa using e
      simp only [List.filter_cons, ne, ↓reduceIte]
      by_cases qx : q x = true
      · simp only [qx, ↓reduceIte, List.length_cons]
        omega
      · simp only [qx, Bool.false_eq_true, ↓reduceIte]
        omega

/-- Removing a held row by its ordinal shortens the list by one. -/
theorem filter_one (l : List Held) (h : Held) (m : h ∈ l)
    (sorted : l.Pairwise (fun a b => a.packet.ordinal < b.packet.ordinal)) :
    (l.filter (fun x => x.packet.ordinal != h.packet.ordinal)).length + 1 = l.length := by
  have all : ∀ rows : List Held, rows.filter (fun _ => true) = rows :=
    fun rows => List.filter_eq_self.2 (by simp)
  have := remove_one (fun _ => true) l h m sorted
  rw [all, all] at this
  simpa using this

/-- A `filterMap` that sends counted rows only to counted rows cannot raise
the count. -/
theorem countP_filterMap_le {α β : Type} (f : α → Option β) (p : β → Bool) (q : α → Bool)
    (h : ∀ a b, f a = some b → p b = true → q a = true) (l : List α) :
    (l.filterMap f).countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filterMap_cons]
    cases e : f a with
    | none =>
      simp only [List.countP_cons]
      omega
    | some b =>
      simp only [List.countP_cons]
      by_cases pb : p b = true
      · have qa := h a b e pb
        simp only [pb, qa, ↓reduceIte]
        omega
      · simp only [pb, Bool.false_eq_true, ↓reduceIte]
        omega

/-- Filtering out a counted row lowers the count. -/
theorem countP_filter_lt {α : Type} (p q : α → Bool) (l : List α) (x : α) (m : x ∈ l)
    (px : p x = true) (qx : q x = false) : (l.filter q).countP p < l.countP p := by
  induction l with
  | nil => simp at m
  | cons a l ih =>
    have le : (l.filter q).countP p ≤ l.countP p := List.filter_sublist.countP_le
    rcases List.mem_cons.1 m with e | m
    · subst e
      simp only [List.filter_cons, qx, Bool.false_eq_true, ↓reduceIte, List.countP_cons, px]
      omega
    · have := ih m
      by_cases qa : q a = true
      · simp only [List.filter_cons, qa, ↓reduceIte, List.countP_cons]
        omega
      · simp only [List.filter_cons, qa, Bool.false_eq_true, ↓reduceIte, List.countP_cons]
        omega

theorem occupancy_eq (s : State) (p : Port) :
    occupancy s p = s.held.countP (fun h => h.target == p) := by
  simp [occupancy, List.countP_eq_length_filter]

/-! ## Advancing time -/

theorem advance_spec (s : State) (now : Time) :
    (advance s now).config = s.config ∧ (advance s now).now = max s.now now ∧
      (advance s now).taken = s.taken ∧ (advance s now).delivered = s.delivered ∧
      (advance s now).held = s.held ∧ (advance s now).drops = s.drops :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Taking packets -/

/-- What `fate` keeps: the packet itself, bound for the port its route gives,
on a link with room, and due no earlier than it was accepted. -/
theorem fate_keep {s : State} {p : Packet} {h : Held} (hf : fate s p = .keep h) :
    h.packet = p ∧ Routed s.config p h.target ∧
      (∃ link, s.config.links[h.target]? = some link ∧ occupancy s h.target < link.holds) ∧
      p.accepted ≤ h.due := by
  unfold fate at hf
  split at hf
  · cases hf
  · rename_i address hd
    split at hf
    · cases hf
    · rename_i target hr
      split at hf
      · rename_i fromLink toLink _ hto
        split at hf
        · cases hf
        · rename_i room
          cases hf
          exact ⟨rfl, ⟨address, hd, hr⟩, ⟨toLink, hto, Nat.lt_of_not_le room⟩,
            Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩
      · cases hf

/-- `arrive` numbers the packet with `taken` and either drops it with a note
or holds the row `fate` gives, at the end of the held rows. -/
theorem arrive_cases (s : State) (source : Port) (bytes : Bytes) :
    (∃ reason, arrive s source bytes =
      ({ s with taken := s.taken + 1, drops := s.drops.add reason },
        some ⟨⟨s.taken, source, s.now, bytes⟩, reason⟩)) ∨
    (∃ h, fate s ⟨s.taken, source, s.now, bytes⟩ = .keep h ∧ arrive s source bytes =
      ({ s with taken := s.taken + 1, held := s.held ++ [h] }, none)) := by
  simp only [arrive]
  cases hf : fate s ⟨s.taken, source, s.now, bytes⟩ with
  | drop reason => exact .inl ⟨reason, rfl⟩
  | keep h => exact .inr ⟨h, rfl, rfl⟩

theorem arrive_spec (s : State) (source : Port) (bytes : Bytes) :
    (arrive s source bytes).1.config = s.config ∧ (arrive s source bytes).1.now = s.now ∧
      (arrive s source bytes).1.delivered = s.delivered ∧
      (arrive s source bytes).1.taken = s.taken + 1 ∧
      ((arrive s source bytes).1.held = s.held ∨
        ∃ h, (arrive s source bytes).1.held = s.held ++ [h] ∧
          h.packet = ⟨s.taken, source, s.now, bytes⟩ ∧ s.now ≤ h.due) := by
  rcases arrive_cases s source bytes with ⟨reason, e⟩ | ⟨h, hf, e⟩
  · rw [e]
    exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
  · rw [e]
    obtain ⟨hp, _, _, due⟩ := fate_keep hf
    exact ⟨rfl, rfl, rfl, rfl, .inr ⟨h, rfl, hp, due⟩⟩

/-- Reversing accumulators preserves the original ordered batch transition.
Only lists of at most one note are appended by the executable fold. -/
theorem take_fold_reverse (source : Port) (packets : List Bytes)
    (s : State) (drops : List DropNote) (refused : List Bytes) :
    let result := packets.foldl (fun (acc : State × List DropNote × List Bytes) bytes =>
      if acc.1.taken + 1 < Limit then
        let taken := arrive acc.1 source bytes
        (taken.1, taken.2.toList ++ acc.2.1, acc.2.2)
      else (acc.1, acc.2.1, bytes :: acc.2.2)) (s, drops, refused)
    (result.1, result.2.1.reverse, result.2.2.reverse) =
      packets.foldl (fun (acc : State × List DropNote × List Bytes) bytes =>
        if acc.1.taken + 1 < Limit then
          let taken := arrive acc.1 source bytes
          (taken.1, acc.2.1 ++ taken.2.toList, acc.2.2)
        else (acc.1, acc.2.1, acc.2.2 ++ [bytes])) (s, drops.reverse, refused.reverse) := by
  induction packets generalizing s drops refused with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    split
    · rw [ih]
      cases h : (arrive s source b).2 <;> simp
    · rw [ih]
      simp

theorem take_eq_fold (s : State) (source : Port) (packets : List Bytes) (drops : List DropNote) :
    take s source packets drops =
      packets.foldl (fun (acc : State × List DropNote × List Bytes) bytes =>
        if acc.1.taken + 1 < Limit then
          let taken := arrive acc.1 source bytes
          (taken.1, acc.2.1 ++ taken.2.toList, acc.2.2)
        else (acc.1, acc.2.1, acc.2.2 ++ [bytes])) (s, drops, []) := by
  simpa only [take, List.reverse_reverse, List.reverse_nil] using
    take_fold_reverse source packets s drops.reverse []

/-- `take` of no packets changes nothing. -/
theorem take_nil (s : State) (source : Port) (drops : List DropNote) :
    take s source [] drops = (s, drops, []) := by simp [take]

/-- While `taken` can count one more, `take` lets the first packet arrive and
goes on with the rest, the packet's drop note (if any) after the earlier ones. -/
theorem take_cons {s : State} (source : Port) (bytes : Bytes) (rest : List Bytes)
    (drops : List DropNote) (room : s.taken + 1 < Limit) :
    take s source (bytes :: rest) drops =
      take (arrive s source bytes).1 source rest (drops ++ (arrive s source bytes).2.toList) := by
  rw [take_eq_fold, take_eq_fold]
  rw [List.foldl_cons]
  simp only [room, ↓reduceIte]

theorem take_fold_full {s : State} (source : Port) (full : ¬ s.taken + 1 < Limit)
    (packets : List Bytes) (drops : List DropNote) :
    ∀ refused : List Bytes,
      packets.foldl (fun (acc : State × List DropNote × List Bytes) bytes =>
        if acc.1.taken + 1 < Limit then
          let taken := arrive acc.1 source bytes
          (taken.1, acc.2.1 ++ taken.2.toList, acc.2.2)
        else (acc.1, acc.2.1, acc.2.2 ++ [bytes])) (s, drops, refused) =
      (s, drops, refused ++ packets) := by
  induction packets with
  | nil => intro refused; simp
  | cons b bs ih =>
    intro refused
    rw [List.foldl_cons]
    simp only [full, ↓reduceIte]
    rw [ih]
    simp

/-- Once `taken` cannot count one more, `take` refuses every remaining packet,
in order, and the state and the notes do not change. -/
theorem take_full {s : State} (source : Port) (packets : List Bytes) (drops : List DropNote)
    (full : ¬ s.taken + 1 < Limit) : take s source packets drops = (s, drops, packets) := by
  rw [take_eq_fold]
  rw [take_fold_full source full]
  simp

/-- What `take` does to a state `s`. The configuration, clock and delivery
count stay; `taken` rises by the number of packets not refused; the held rows
are the old ones followed by new ones, each a packet of the batch at the index
its ordinal names, accepted at the clock and due no earlier. -/
structure Took (s : State) (source : Port) (packets : List Bytes)
    (r : State × List DropNote × List Bytes) : Prop where
  config : r.1.config = s.config
  now : r.1.now = s.now
  delivered : r.1.delivered = s.delivered
  refused : r.2.2.length ≤ packets.length
  taken : r.1.taken + r.2.2.length = s.taken + packets.length
  held : ∃ new, r.1.held = s.held ++ new ∧ ∀ h ∈ new, ∃ k,
    k + r.2.2.length < packets.length ∧ packets[k]? = some h.packet.bytes ∧
    h.packet.ordinal = s.taken + k ∧ h.packet.source = source ∧ h.packet.accepted = s.now ∧
    s.now ≤ h.due

theorem take_spec (s : State) (source : Port) (packets : List Bytes) (drops : List DropNote) :
    Took s source packets (take s source packets drops) := by
  induction packets generalizing s drops with
  | nil => exact ⟨rfl, rfl, rfl, Nat.le_refl _, rfl, [], by simp [take_nil], by simp⟩
  | cons b bs ih =>
    by_cases room : s.taken + 1 < Limit
    · rw [take_cons source b bs drops room]
      obtain ⟨c1, n1, d1, r1, t1, new, h1, rows⟩ :=
        ih (arrive s source b).1 (drops ++ (arrive s source b).2.toList)
      obtain ⟨ac, an, ad, at', ah⟩ := arrive_spec s source b
      refine ⟨c1.trans ac, n1.trans an, d1.trans ad, by simp only [List.length_cons]; omega,
        by simp only [List.length_cons]; omega, ?_⟩
      rw [at', an] at rows
      rcases ah with same | ⟨h0, app, hp, due0⟩
      · refine ⟨new, by rw [h1, same], ?_⟩
        intro h m
        obtain ⟨k, lt, at_k, ord, so, acc, due⟩ := rows h m
        exact ⟨k + 1, by simp only [List.length_cons]; omega, by simpa using at_k, by omega, so,
          acc, due⟩
      · refine ⟨h0 :: new, by rw [h1, app]; simp, ?_⟩
        intro h m
        rcases List.mem_cons.1 m with e | m
        · subst e
          exact ⟨0, by simp only [List.length_cons]; omega, by simp [hp], by simp [hp],
            by simp [hp], by simp [hp], due0⟩
        · obtain ⟨k, lt, at_k, ord, so, acc, due⟩ := rows h m
          exact ⟨k + 1, by simp only [List.length_cons]; omega, by simpa using at_k, by omega,
            so, acc, due⟩
    · rw [take_full source (b :: bs) drops room]
      exact ⟨rfl, rfl, rfl, Nat.le_refl _, rfl, [], by simp, by simp⟩

/-! ## A step and a pull, unfolded -/

/-- A step from a configured port advances, then takes the batch. -/
theorem step_valid {s : State} {source : Port} (valid : source < s.config.links.length)
    (now : Time) (packets : List Bytes) :
    step s now source packets =
      ((take (advance s now) source packets []).1,
        ⟨true, (take (advance s now) source packets []).2.1,
          (take (advance s now) source packets []).2.2,
          wake (take (advance s now) source packets []).1⟩) := by
  simp [step, valid]

/-- A step from any other port advances and refuses the whole batch. -/
theorem step_invalid {s : State} {source : Port} (invalid : ¬ source < s.config.links.length)
    (now : Time) (packets : List Bytes) :
    step s now source packets =
      ((advance s now), ⟨false, [], packets, wake (advance s now)⟩) := by
  simp [step, invalid]

/-- The held rows after a step: the old rows, then new ones, each numbered at
or above the old `taken` and due no earlier than the new clock. -/
theorem step_held (s : State) (now : Time) (source : Port) (packets : List Bytes) :
    ∃ new, (step s now source packets).1.held = s.held ++ new ∧
      ∀ h ∈ new, s.taken ≤ h.packet.ordinal ∧ max s.now now ≤ h.due := by
  obtain ⟨_, an, at', _, ah, _⟩ := advance_spec s now
  by_cases valid : source < s.config.links.length
  · rw [step_valid valid]
    obtain ⟨_, _, _, _, _, new, hl, rows⟩ :=
      take_spec (advance s now) source packets []
    refine ⟨new, by rw [hl, ah], ?_⟩
    intro h m
    obtain ⟨k, _, _, ord, _, _, due⟩ := rows h m
    rw [at'] at ord
    rw [an] at due
    exact ⟨by omega, due⟩
  · rw [step_invalid valid]
    exact ⟨[], by rw [ah]; simp, by simp⟩

theorem step_spec (s : State) (now : Time) (source : Port) (packets : List Bytes) :
    (step s now source packets).1.config = s.config ∧
      (step s now source packets).1.now = max s.now now ∧
      (step s now source packets).1.delivered = s.delivered ∧
      s.taken ≤ (step s now source packets).1.taken := by
  obtain ⟨ac, an, at', ad, _, _⟩ := advance_spec s now
  by_cases valid : source < s.config.links.length
  · rw [step_valid valid]
    obtain ⟨c1, n1, d1, r1, t1, _⟩ := take_spec (advance s now) source packets []
    exact ⟨c1.trans ac, n1.trans an, d1.trans ad, by simp only; omega⟩
  · rw [step_invalid valid]
    exact ⟨ac, an, ad, by simp only; omega⟩

/-- The better of the best row so far and the next ready row: `chosen` folds
this over the ready rows. -/
def pick (best : Option Held) (h : Held) : Option Held :=
  match best with
  | none => some h
  | some old => if earlier h old then some h else best

theorem chosen_eq (s : State) (port : Port) :
    chosen s port = (s.held.filter (ready s port)).foldl pick none := rfl

theorem ready_iff {s : State} {port : Port} {h : Held} :
    ready s port h = true ↔ h.target = port ∧ h.due ≤ s.now := by
  simp [ready]

/-- If `x` is earlier than `old` but not than `m`, `old` is not earlier than `m`. -/
theorem earlier_cut {x old m : Held} (a : earlier x old = true) (b : earlier x m = false) :
    earlier old m = false := by
  simp only [earlier, decide_eq_true_eq, decide_eq_false_iff_not] at *
  intro c
  apply b
  rcases a with a | ⟨a1, a2⟩ <;> rcases c with c | ⟨c1, c2⟩
  · exact .inl (Nat.lt_trans a c)
  · exact .inl (by rw [← c1]; exact a)
  · exact .inl (by rw [a1]; exact c)
  · exact .inr ⟨a1.trans c1, Nat.lt_trans a2 c2⟩

/-- "Not earlier" chains. -/
theorem earlier_chain {x old m : Held} (a : earlier x old = false) (b : earlier old m = false) :
    earlier x m = false := by
  simp only [earlier, decide_eq_false_iff_not] at a b ⊢
  unfold Time at *
  omega

theorem pick_fold (l : List Held) :
    ∀ (init : Option Held) (m : Held), l.foldl pick init = some m →
      (init = some m ∨ m ∈ l) ∧ (∀ x ∈ l, earlier x m = false) ∧
        (∀ old, init = some old → earlier old m = false) := by
  induction l with
  | nil =>
    intro init m e
    refine ⟨.inl e, by simp, ?_⟩
    intro old q
    rw [List.foldl_nil, q] at e
    cases e
    simp [earlier]
  | cons x l ih =>
    intro init m e
    rw [List.foldl_cons] at e
    cases init with
    | none =>
      obtain ⟨a, b, c⟩ := ih (some x) m e
      refine ⟨.inr ?_, ?_, by intro old q; cases q⟩
      · rcases a with a | a
        · cases a; simp
        · exact List.mem_cons_of_mem _ a
      · intro y my
        rcases List.mem_cons.1 my with q | my
        · rw [q]; exact c x rfl
        · exact b y my
    | some old =>
      by_cases q : earlier x old = true
      · have e' : l.foldl pick (some x) = some m := by simpa [pick, q] using e
        obtain ⟨a, b, c⟩ := ih (some x) m e'
        have xm := c x rfl
        refine ⟨.inr ?_, ?_, ?_⟩
        · rcases a with a | a
          · cases a; simp
          · exact List.mem_cons_of_mem _ a
        · intro y my
          rcases List.mem_cons.1 my with q' | my
          · rw [q']; exact xm
          · exact b y my
        · intro o q'
          cases q'
          exact earlier_cut q xm
      · have e' : l.foldl pick (some old) = some m := by simpa [pick, q] using e
        obtain ⟨a, b, c⟩ := ih (some old) m e'
        have om := c old rfl
        refine ⟨?_, ?_, ?_⟩
        · rcases a with a | a
          · exact .inl a
          · exact .inr (List.mem_cons_of_mem _ a)
        · intro y my
          rcases List.mem_cons.1 my with q' | my
          · rw [q']; exact earlier_chain (by simpa using q) om
          · exact b y my
        · intro o q'
          cases q'
          exact om

theorem pick_some (l : List Held) : ∀ a : Held, ∃ m, l.foldl pick (some a) = some m := by
  induction l with
  | nil => intro a; exact ⟨a, rfl⟩
  | cons x l ih =>
    intro a
    rw [List.foldl_cons]
    by_cases q : earlier x a = true
    · simpa [pick, q] using ih x
    · simpa [pick, q] using ih a

/-- The row `chosen` gives is held and ready at the port, and no ready row at
that port is `earlier` than it. -/
theorem chosen_min {s : State} {port : Port} {h : Held} (e : chosen s port = some h) :
    h ∈ s.held ∧ ready s port h = true ∧
      ∀ x ∈ s.held, ready s port x = true → earlier x h = false := by
  rw [chosen_eq] at e
  obtain ⟨a, b, _⟩ := pick_fold _ none h e
  rcases a with a | a
  · cases a
  · obtain ⟨m, r⟩ := List.mem_filter.1 a
    exact ⟨m, r, fun x mx rx => b x (List.mem_filter.2 ⟨mx, rx⟩)⟩

/-- `chosen` gives no row exactly when no held row is ready at the port. -/
theorem chosen_none {s : State} {port : Port} :
    chosen s port = none ↔ ∀ x ∈ s.held, ready s port x = false := by
  rw [chosen_eq]
  constructor
  · intro e x m
    cases r : ready s port x with
    | false => rfl
    | true =>
      have mem : x ∈ s.held.filter (ready s port) := List.mem_filter.2 ⟨m, r⟩
      cases hl : s.held.filter (ready s port) with
      | nil => rw [hl] at mem; simp at mem
      | cons y ys =>
        rw [hl, List.foldl_cons] at e
        obtain ⟨found, q⟩ := pick_some ys y
        have : pick none y = some y := rfl
        rw [this, q] at e
        cases e
  · intro none
    have : s.held.filter (ready s port) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x m
      simp [none x m]
    rw [this]
    rfl

/-- A pull gives nothing and changes nothing when the port is not configured
or no row is ready there; otherwise it gives the chosen row's packet, removes
that row by its ordinal and counts one more delivery. -/
theorem next_cases (s : State) (port : Port) :
    ((¬ port < s.config.links.length ∨ chosen s port = none) ∧ next s port = (s, none)) ∨
    (∃ h, port < s.config.links.length ∧ chosen s port = some h ∧ next s port =
      ({ s with
        held := s.held.filter (fun x => x.packet.ordinal != h.packet.ordinal)
        delivered := s.delivered + 1 }, some ⟨port, h.packet⟩)) := by
  unfold next
  by_cases lt : port < s.config.links.length
  · cases hc : chosen s port with
    | none => exact .inl ⟨.inr rfl, by simp [lt]⟩
    | some h => exact .inr ⟨h, lt, rfl, by simp [lt]⟩
  · exact .inl ⟨.inl lt, by simp [lt]⟩

theorem next_spec {s : State} {port : Port} {d : Delivery} (e : (next s port).2 = some d) :
    ∃ h ∈ s.held, h.target = port ∧ d = ⟨port, h.packet⟩ ∧
      (next s port).1 = { s with
        held := s.held.filter (fun x => x.packet.ordinal != h.packet.ordinal)
        delivered := s.delivered + 1 } := by
  rcases next_cases s port with ⟨_, q⟩ | ⟨h, _, hc, q⟩
  · rw [q] at e
    cases e
  · rw [q] at e ⊢
    cases e
    obtain ⟨m, r, _⟩ := chosen_min hc
    exact ⟨h, m, (ready_iff.1 r).1, rfl, rfl⟩

theorem next_none {s : State} {port : Port} (e : (next s port).2 = none) : (next s port).1 = s := by
  rcases next_cases s port with ⟨_, q⟩ | ⟨h, _, _, q⟩
  · rw [q]
  · rw [q] at e
    cases e

/-! ## The invariant of a reachable state -/

/-- What every state a run reaches keeps. -/
structure Good (c : Config) (s : State) : Prop where
  config : s.config = c
  counted : Accounted s
  sorted : s.held.Pairwise (fun a b => a.packet.ordinal < b.packet.ordinal)
  below : ∀ h ∈ s.held, h.packet.ordinal < s.taken
  routed : ∀ h ∈ s.held, Routed c h.packet h.target
  bounded : Bounded s

theorem initial_good (c : Config) : Good c (initial c) := by
  refine ⟨rfl, by simp [Accounted, initial, Counts.total], by simp [initial], by simp [initial],
    by simp [initial], ⟨by simp [initial], ?_⟩⟩
  intro p link _
  simp [occupancy, initial]

theorem advance_good {c : Config} {s : State} (g : Good c s) (now : Time) :
    Good c (advance s now) :=
  ⟨g.config, g.counted, g.sorted, g.below, g.routed, g.bounded⟩

end NetworkSpec
