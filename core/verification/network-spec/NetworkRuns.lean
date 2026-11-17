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
- `run_waiting`: a row held by a condition is under a hold at the clock.

The first half gives closed forms for the model's own functions, for proofs
about an implementation to use: `advance_eq`, `take_nil`, `take_cons`,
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

/-! ## Advancing time

`advance` moves the clock to `t = max s.now now` and asks `release` about each
held row in turn. `keepOf` is the row it keeps, if any, and `noteOf` the drop
note it writes, if any. -/

/-- The row `release` keeps in place of `h` at time `t`, if it keeps one. -/
def keepOf (c : Config) (t : Time) (h : Held) : Option Held :=
  match release c t h with
  | .keep kept => some kept
  | .drop _ => none

/-- The drop note `release` writes for `h` at time `t`, if it drops it. -/
def noteOf (c : Config) (t : Time) (h : Held) : Option DropNote :=
  match release c t h with
  | .keep _ => none
  | .drop reason => some ⟨h.packet, reason⟩

/-- The four things `release` does: a scheduled row is kept as it is; a row
held by a condition is dropped, kept waiting, or scheduled, as the condition
at `t` says. -/
theorem release_cases (c : Config) (t : Time) (h : Held) :
    (∃ d, h.due = some d ∧ release c t h = .keep h) ∨
    (h.due = none ∧ condition c t h.packet.source h.target = .drop ∧
      release c t h = .drop .condition) ∨
    (h.due = none ∧ condition c t h.packet.source h.target = .hold ∧
      release c t h = .keep h) ∨
    (h.due = none ∧ ∃ extra, condition c t h.packet.source h.target = .open extra ∧
      release c t h = .keep { h with due := some (max h.baseDue t + extra) }) := by
  unfold release
  cases hd : h.due with
  | some d => simp
  | none => cases hc : condition c t h.packet.source h.target <;> simp

/-- `release` keeps a row or drops it for the condition, never both. A kept
row has the same packet and target; it is the same row, or a waiting row now
due at `t` or later; and it is still waiting only under a hold at `t`. -/
theorem released (c : Config) (t : Time) (h : Held) :
    (∃ k, keepOf c t h = some k ∧ noteOf c t h = none ∧ k.packet = h.packet ∧
      k.target = h.target ∧ (k = h ∨ (h.due = none ∧ ∃ d, k.due = some d ∧ t ≤ d)) ∧
      (k.due = none → condition c t h.packet.source h.target = .hold)) ∨
    (keepOf c t h = none ∧ noteOf c t h = some ⟨h.packet, .condition⟩) := by
  rcases release_cases c t h with ⟨d, hd, r⟩ | ⟨_, _, r⟩ | ⟨_, hc, r⟩ | ⟨hd, extra, _, r⟩
  · refine .inl ⟨h, by simp [keepOf, r], by simp [noteOf, r], rfl, rfl, .inl rfl, ?_⟩
    intro waiting
    rw [hd] at waiting
    cases waiting
  · exact .inr ⟨by simp [keepOf, r], by simp [noteOf, r]⟩
  · exact .inl ⟨h, by simp [keepOf, r], by simp [noteOf, r], rfl, rfl, .inl rfl, fun _ => hc⟩
  · refine .inl ⟨{ h with due := some (max h.baseDue t + extra) }, by simp [keepOf, r],
      by simp [noteOf, r], rfl, rfl, .inr ⟨hd, max h.baseDue t + extra, rfl,
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _)⟩, ?_⟩
    intro waiting
    cases waiting

theorem keepOf_some {c : Config} {t : Time} {h k : Held} (e : keepOf c t h = some k) :
    k.packet = h.packet ∧ k.target = h.target ∧
      (k = h ∨ (h.due = none ∧ ∃ d, k.due = some d ∧ t ≤ d)) ∧
      (k.due = none → condition c t h.packet.source h.target = .hold) := by
  rcases released c t h with ⟨k', e1, _, r⟩ | ⟨e1, _⟩
  · rw [e1] at e
    cases e
    exact r
  · rw [e1] at e
    cases e

/-- A scheduled row is kept as it is. -/
theorem keepOf_due {c : Config} {t : Time} {h : Held} (due : h.due ≠ none) :
    keepOf c t h = some h := by
  rcases released c t h with ⟨k, e1, _, _, _, same | ⟨waiting, _⟩, _⟩ | ⟨e1, _⟩
  · rw [e1, same]
  · exact absurd waiting due
  · rcases release_cases c t h with ⟨d, _, r⟩ | ⟨waiting, _⟩ | ⟨waiting, _⟩ | ⟨waiting, _⟩
    · simp [keepOf, r] at e1
    · exact absurd waiting due
    · exact absurd waiting due
    · exact absurd waiting due

/-- Every row is kept or noted, so the two lists split the held rows. -/
theorem kept_dropped (c : Config) (t : Time) (l : List Held) :
    (l.filterMap (keepOf c t)).length + (l.filterMap (noteOf c t)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rcases released c t x with ⟨k, e1, e2, _⟩ | ⟨e1, e2⟩ <;>
      simp only [List.filterMap_cons, e1, e2, List.length_cons] <;> omega

theorem advance_fold (c : Config) (t : Time) (held : List Held) :
    ∀ acc : State × List DropNote,
      held.foldl (fun (acc : State × List DropNote) h =>
        match release c t h with
        | .keep h => ({ acc.1 with held := acc.1.held ++ [h] }, acc.2)
        | .drop reason =>
            ({ acc.1 with drops := acc.1.drops.add reason }, acc.2 ++ [⟨h.packet, reason⟩])) acc =
      ({ acc.1 with
          held := acc.1.held ++ held.filterMap (keepOf c t)
          drops := { acc.1.drops with
            condition := acc.1.drops.condition + (held.filterMap (noteOf c t)).length } },
        acc.2 ++ held.filterMap (noteOf c t)) := by
  induction held with
  | nil => intro acc; simp
  | cons x held ih =>
    intro acc
    rw [List.foldl_cons, ih]
    rcases release_cases c t x with ⟨d, _, r⟩ | ⟨_, _, r⟩ | ⟨_, _, r⟩ | ⟨_, extra, _, r⟩ <;>
      simp [keepOf, noteOf, r, Counts.add, Nat.add_assoc, Nat.add_comm 1]

/-- `advance` in closed form. With `t = max s.now now`: the clock is `t`, the
held rows are the kept ones in their old order, the `condition` drop count
rises by the number of rows dropped and the other three counts stay, and the
notes are the dropped rows' in their old order. -/
theorem advance_eq (s : State) (now : Time) :
    advance s now =
      ({ s with
          now := max s.now now
          held := s.held.filterMap (keepOf s.config (max s.now now))
          drops := { s.drops with
            condition := s.drops.condition +
              (s.held.filterMap (noteOf s.config (max s.now now))).length } },
        s.held.filterMap (noteOf s.config (max s.now now))) := by
  exact advance_fold s.config (max s.now now) s.held ({ s with now := max s.now now, held := [] }, [])

/-- Every note `advance` writes is for the condition, about a dropped row. -/
theorem noteOf_some {c : Config} {t : Time} {h : Held} {note : DropNote}
    (e : noteOf c t h = some note) : note = ⟨h.packet, .condition⟩ ∧ keepOf c t h = none := by
  rcases released c t h with ⟨k, _, e2, _⟩ | ⟨e1, e2⟩
  · rw [e2] at e
    cases e
  · rw [e2] at e
    cases e
    exact ⟨rfl, e1⟩

theorem advance_spec (s : State) (now : Time) :
    (advance s now).1.config = s.config ∧ (advance s now).1.now = max s.now now ∧
      (advance s now).1.taken = s.taken ∧ (advance s now).1.delivered = s.delivered ∧
      (advance s now).1.held = s.held.filterMap (keepOf s.config (max s.now now)) ∧
      (advance s now).2 = s.held.filterMap (noteOf s.config (max s.now now)) := by
  rw [advance_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Taking packets -/

/-- What `fate` keeps: the packet itself, bound for the port its route gives,
on a link with room, waiting only under a hold, and due no earlier than it was
accepted. -/
theorem fate_keep {s : State} {p : Packet} {h : Held} (hf : fate s p = .keep h) :
    h.packet = p ∧ Routed s.config p h.target ∧
      (∃ link, s.config.links[h.target]? = some link ∧ occupancy s h.target < link.holds) ∧
      (h.due = none → condition s.config s.now p.source h.target = .hold) ∧
      (∀ d, h.due = some d → p.accepted ≤ d) := by
  unfold fate at hf
  split at hf
  · cases hf
  · rename_i address hd
    split at hf
    · cases hf
    · rename_i target hr
      split at hf
      · rename_i fromLink toLink _ hto
        generalize hc : condition s.config s.now p.source target = effect at hf
        cases effect with
        | drop => cases hf
        | hold =>
          dsimp only at hf
          split at hf
          · cases hf
          · rename_i room
            cases hf
            exact ⟨rfl, ⟨address, hd, hr⟩, ⟨toLink, hto, Nat.lt_of_not_le room⟩, fun _ => hc,
              fun d e => by cases e⟩
        | «open» extra =>
          dsimp only at hf
          split at hf
          · cases hf
          · rename_i room
            cases hf
            refine ⟨rfl, ⟨address, hd, hr⟩, ⟨toLink, hto, Nat.lt_of_not_le room⟩,
              (fun e => by cases e), ?_⟩
            intro d e
            cases e
            exact Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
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
          h.packet = ⟨s.taken, source, s.now, bytes⟩ ∧ ∀ d, h.due = some d → s.now ≤ d) := by
  rcases arrive_cases s source bytes with ⟨reason, e⟩ | ⟨h, hf, e⟩
  · rw [e]
    exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
  · rw [e]
    obtain ⟨hp, _, _, _, due⟩ := fate_keep hf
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
    ∀ d, h.due = some d → s.now ≤ d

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
      ((take (advance s now).1 source packets (advance s now).2).1,
        ⟨true, (take (advance s now).1 source packets (advance s now).2).2.1,
          (take (advance s now).1 source packets (advance s now).2).2.2,
          wake (take (advance s now).1 source packets (advance s now).2).1⟩) := by
  simp [step, valid]

/-- A step from any other port advances and refuses the whole batch. -/
theorem step_invalid {s : State} {source : Port} (invalid : ¬ source < s.config.links.length)
    (now : Time) (packets : List Bytes) :
    step s now source packets =
      ((advance s now).1, ⟨false, (advance s now).2, packets, wake (advance s now).1⟩) := by
  simp [step, invalid]

/-- The held rows after a step: the rows `advance` keeps, then new ones, each
numbered at or above the old `taken` and due no earlier than the new clock. -/
theorem step_held (s : State) (now : Time) (source : Port) (packets : List Bytes) :
    ∃ new, (step s now source packets).1.held =
        s.held.filterMap (keepOf s.config (max s.now now)) ++ new ∧
      ∀ h ∈ new, s.taken ≤ h.packet.ordinal ∧ ∀ d, h.due = some d → max s.now now ≤ d := by
  obtain ⟨_, an, at', _, ah, _⟩ := advance_spec s now
  by_cases valid : source < s.config.links.length
  · rw [step_valid valid]
    obtain ⟨_, _, _, _, _, new, hl, rows⟩ :=
      take_spec (advance s now).1 source packets (advance s now).2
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
    obtain ⟨c1, n1, d1, r1, t1, _⟩ := take_spec (advance s now).1 source packets (advance s now).2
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
    ready s port h = true ↔ h.target = port ∧ ∃ d, h.due = some d ∧ d ≤ s.now := by
  cases hd : h.due <;> simp [ready, hd]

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

/-- Among scheduled rows, "not earlier" chains. -/
theorem earlier_chain {x old m : Held} (dx : x.due.isSome) (dold : old.due.isSome)
    (dm : m.due.isSome) (a : earlier x old = false) (b : earlier old m = false) :
    earlier x m = false := by
  obtain ⟨dx, hx⟩ := Option.isSome_iff_exists.1 dx
  obtain ⟨dold, ho⟩ := Option.isSome_iff_exists.1 dold
  obtain ⟨dm, hm⟩ := Option.isSome_iff_exists.1 dm
  simp only [earlier, decide_eq_false_iff_not, hx, ho, hm, Option.getD_some,
    Option.some.injEq] at a b ⊢
  unfold Time at *
  omega

theorem pick_fold (l : List Held) :
    ∀ (init : Option Held) (m : Held), (∀ x ∈ l, x.due.isSome) →
      (∀ old, init = some old → old.due.isSome) → l.foldl pick init = some m →
      (init = some m ∨ m ∈ l) ∧ (∀ x ∈ l, earlier x m = false) ∧
        (∀ old, init = some old → earlier old m = false) := by
  induction l with
  | nil =>
    intro init m _ _ e
    refine ⟨.inl e, by simp, ?_⟩
    intro old q
    rw [List.foldl_nil, q] at e
    cases e
    simp [earlier]
  | cons x l ih =>
    intro init m due idue e
    rw [List.foldl_cons] at e
    have dx := due x (by simp)
    have dl : ∀ y ∈ l, y.due.isSome := fun y my => due y (List.mem_cons_of_mem _ my)
    cases init with
    | none =>
      obtain ⟨a, b, c⟩ := ih (some x) m dl (by intro old q; cases q; exact dx) e
      refine ⟨.inr ?_, ?_, by intro old q; cases q⟩
      · rcases a with a | a
        · cases a; simp
        · exact List.mem_cons_of_mem _ a
      · intro y my
        rcases List.mem_cons.1 my with q | my
        · rw [q]; exact c x rfl
        · exact b y my
    | some old =>
      have dold := idue old rfl
      by_cases q : earlier x old = true
      · have e' : l.foldl pick (some x) = some m := by simpa [pick, q] using e
        obtain ⟨a, b, c⟩ := ih (some x) m dl (by intro o q'; cases q'; exact dx) e'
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
        obtain ⟨a, b, c⟩ := ih (some old) m dl (by intro o q'; cases q'; exact dold) e'
        have om := c old rfl
        have dm : m.due.isSome := by
          rcases a with a | a
          · cases a; exact dold
          · exact dl m a
        refine ⟨?_, ?_, ?_⟩
        · rcases a with a | a
          · exact .inl a
          · exact .inr (List.mem_cons_of_mem _ a)
        · intro y my
          rcases List.mem_cons.1 my with q' | my
          · rw [q']; exact earlier_chain dx dold dm (by simpa using q) om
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
  have due : ∀ x ∈ s.held.filter (ready s port), x.due.isSome := by
    intro x m
    obtain ⟨_, d, hd, _⟩ := ready_iff.1 (List.mem_filter.1 m).2
    simp [hd]
  rw [chosen_eq] at e
  obtain ⟨a, b, _⟩ := pick_fold _ none h due (by intro o q; cases q) e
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
  waiting : ∀ h ∈ s.held, h.due = none →
    condition c s.now h.packet.source h.target = .hold

theorem initial_good (c : Config) : Good c (initial c) := by
  refine ⟨rfl, by simp [Accounted, initial, Counts.total], by simp [initial], by simp [initial],
    by simp [initial], ⟨by simp [initial], ?_⟩, by simp [initial]⟩
  intro p link _
  simp [occupancy, initial]

theorem advance_good {c : Config} {s : State} (g : Good c s) (now : Time) :
    Good c (advance s now).1 := by
  rw [advance_eq]
  refine ⟨g.config, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · have := g.counted
    have len := kept_dropped s.config (max s.now now) s.held
    unfold Accounted Counts.total at this ⊢
    simp only
    omega
  · exact g.sorted.filterMap _ (fun a a' lt b eb b' eb' => by
      rw [(keepOf_some eb).1, (keepOf_some eb').1]
      exact lt)
  · intro k m
    obtain ⟨h, mh, e⟩ := List.mem_filterMap.1 m
    rw [(keepOf_some e).1]
    exact g.below h mh
  · intro k m
    obtain ⟨h, mh, e⟩ := List.mem_filterMap.1 m
    rw [(keepOf_some e).1, (keepOf_some e).2.1]
    exact g.routed h mh
  · intro k m
    obtain ⟨h, mh, e⟩ := List.mem_filterMap.1 m
    rw [(keepOf_some e).2.1]
    exact g.bounded.1 h mh
  · intro p link at_p
    have old := g.bounded.2 p link at_p
    rw [occupancy_eq] at old ⊢
    exact Nat.le_trans (countP_filterMap_le _ _ _ (by
      intro a b e hb
      rw [(keepOf_some e).2.1] at hb
      exact hb) s.held) old
  · intro k m waiting
    obtain ⟨h, mh, e⟩ := List.mem_filterMap.1 m
    have := (keepOf_some e).2.2.2 waiting
    rw [(keepOf_some e).1, (keepOf_some e).2.1]
    rw [g.config] at this
    exact this

theorem arrive_good {c : Config} {s : State} (g : Good c s) (source : Port) (bytes : Bytes) :
    Good c (arrive s source bytes).1 := by
  rcases arrive_cases s source bytes with ⟨reason, e⟩ | ⟨h, hf, e⟩
  · rw [e]
    refine ⟨g.config, ?_, g.sorted, ?_, g.routed, g.bounded, g.waiting⟩
    · have := g.counted
      unfold Accounted at this ⊢
      simp only [total_add]
      omega
    · intro h m
      have := g.below h m
      simp only
      omega
  · obtain ⟨hp, hr, ⟨link, hl, room⟩, hw, _⟩ := fate_keep hf
    rw [e]
    refine ⟨g.config, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · have := g.counted
      unfold Accounted at this ⊢
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · refine List.pairwise_append.2 ⟨g.sorted, by simp, ?_⟩
      intro a ma b mb
      simp only [List.mem_singleton] at mb
      have := g.below a ma
      rw [mb, hp]
      exact this
    · intro x m
      rcases List.mem_append.1 m with m | m
      · have := g.below x m
        simp only
        omega
      · simp only [List.mem_singleton] at m
        rw [m, hp]
        simp only
        omega
    · intro x m
      rcases List.mem_append.1 m with m | m
      · exact g.routed x m
      · simp only [List.mem_singleton] at m
        rw [m, hp]
        rw [g.config] at hr
        exact hr
    · intro x m
      rcases List.mem_append.1 m with m | m
      · exact g.bounded.1 x m
      · simp only [List.mem_singleton] at m
        rw [m]
        exact (List.getElem?_eq_some_iff.1 hl).1
    · intro p link' at_p
      have old := g.bounded.2 p link' at_p
      rw [occupancy_eq] at old room ⊢
      simp only [List.countP_append, List.countP_cons, List.countP_nil]
      by_cases tp : h.target = p
      · subst tp
        have same : link = link' := Option.some.inj (hl.symm.trans at_p)
        subst same
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have ne : (h.target == p) = false := by simpa using tp
        simp only [ne, Bool.false_eq_true, ↓reduceIte]
        omega
    · intro x m waiting
      rcases List.mem_append.1 m with m | m
      · exact g.waiting x m waiting
      · simp only [List.mem_singleton] at m
        subst m
        have := hw waiting
        rw [g.config] at this
        rw [hp]
        exact this

theorem take_good {c : Config} {s : State} (g : Good c s) (source : Port) (packets : List Bytes)
    (drops : List DropNote) : Good c (take s source packets drops).1 := by
  induction packets generalizing s drops with
  | nil => exact g
  | cons b bs ih =>
    by_cases room : s.taken + 1 < Limit
    · rw [take_cons source b bs drops room]
      exact ih (arrive_good g source b) _
    · rw [take_full source (b :: bs) drops room]
      exact g

theorem next_good {c : Config} {s : State} (g : Good c s) (port : Port) :
    Good c (next s port).1 := by
  rcases next_cases s port with ⟨_, q⟩ | ⟨h, _, hc, q⟩
  · rw [q]
    exact g
  · rw [q]
    obtain ⟨m, _, _⟩ := chosen_min hc
    refine ⟨g.config, ?_, g.sorted.filter _, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · have := g.counted
      have one := filter_one s.held h m g.sorted
      unfold Accounted at this ⊢
      simp only
      omega
    · intro x mx
      exact g.below x (List.mem_filter.1 mx).1
    · intro x mx
      exact g.routed x (List.mem_filter.1 mx).1
    · intro x mx
      exact g.bounded.1 x (List.mem_filter.1 mx).1
    · intro p link at_p
      have old := g.bounded.2 p link at_p
      rw [occupancy_eq] at old ⊢
      exact Nat.le_trans List.filter_sublist.countP_le old
    · intro x mx
      exact g.waiting x (List.mem_filter.1 mx).1

theorem evaluate_step (s : State) (now : Time) (source : Port) (packets : List Bytes) :
    (evaluate s (.step now source packets)).1 = (step s now source packets).1 := rfl

theorem evaluate_next (s : State) (port : Port) :
    (evaluate s (.next port)).1 = (next s port).1 := rfl

/-- Every action keeps the invariant. -/
theorem evaluate_good {c : Config} {s : State} (g : Good c s) (a : Action) :
    Good c (evaluate s a).1 := by
  cases a with
  | step now source packets =>
    show Good c (step s now source packets).1
    by_cases valid : source < s.config.links.length
    · rw [step_valid valid]
      exact take_good (advance_good g now) _ _ _
    · rw [step_invalid valid]
      exact advance_good g now
  | next port => exact next_good g port

/-- A step moves the clock to the later of the clock and its time; a pull
leaves the clock alone. -/
theorem evaluate_now (s : State) (a : Action) :
    (evaluate s a).1.now = match a with
      | .step now _ _ => max s.now now
      | .next _ => s.now := by
  cases a with
  | step now source packets => exact (step_spec s now source packets).2.1
  | next port =>
    show (next s port).1.now = s.now
    rcases next_cases s port with ⟨_, q⟩ | ⟨h, _, _, q⟩ <;> rw [q]

theorem evaluate_now_le (s : State) (a : Action) : s.now ≤ (evaluate s a).1.now := by
  rw [evaluate_now]
  cases a with
  | step now source packets => exact Nat.le_max_left _ _
  | next port => exact Nat.le_refl _

theorem evaluate_taken_le (s : State) (a : Action) : s.taken ≤ (evaluate s a).1.taken := by
  cases a with
  | step now source packets => exact (step_spec s now source packets).2.2.2
  | next port =>
    show s.taken ≤ (next s port).1.taken
    rcases next_cases s port with ⟨_, q⟩ | ⟨h, _, _, q⟩ <;> rw [q] <;> exact Nat.le_refl _

/-! ## Counting an occurrence

`UniqueDisposition` counts, for one packet `p`, the held rows, the pulls and
the drop notes that carry it. Each action moves `p` between the three or
leaves it; a step that takes `p` adds one. -/

/-- The held rows that carry `p`. -/
def heldCount (p : Packet) (s : State) : Nat := (s.held.filter (fun h => h.packet == p)).length

/-- Whether an entry pulled `p`. -/
def pulledOf (p : Packet) (x : Entry) : Bool :=
  match x.action, x.output with
  | .next port, .pulled (some d) => d.port == port && d.packet == p
  | _, _ => false

/-- The drop notes an entry wrote for `p`. -/
def droppedOf (p : Packet) (x : Entry) : List DropNote :=
  match x.output with
  | .stepped output => output.drops.filter (fun d => d.packet == p)
  | _ => []

/-- Everywhere `p` is after a run: held, pulled or dropped. -/
def dispositions (p : Packet) (history : List Entry) (last : State) : Nat :=
  heldCount p last + (history.filter (pulledOf p)).length +
    (history.flatMap (droppedOf p)).length

theorem unique_iff (history : List Entry) (last : State) :
    UniqueDisposition history last ↔
      ∀ e ∈ history, ∀ p, Takes e p → dispositions p history last = 1 := Iff.rfl

theorem dispositions_append (p : Packet) (history : List Entry) (e : Entry) (last : State) :
    dispositions p (history ++ [e]) last =
      heldCount p last + ((history.filter (pulledOf p)).length + if pulledOf p e then 1 else 0) +
        ((history.flatMap (droppedOf p)).length + (droppedOf p e).length) := by
  unfold dispositions
  by_cases q : pulledOf p e = true <;> simp [List.filter_append, q]

/-- Held rows and notes that carry `p`. -/
def tally (p : Packet) (held : List Held) (notes : List DropNote) : Nat :=
  (held.filter (fun h => h.packet == p)).length + (notes.filter (fun d => d.packet == p)).length

/-- `advance` moves each row carrying `p` to the kept rows or to the notes. -/
theorem advance_tally (p : Packet) (s : State) (now : Time) :
    tally p (advance s now).1.held (advance s now).2 = heldCount p s := by
  obtain ⟨_, _, _, _, ah, an⟩ := advance_spec s now
  rw [ah, an]
  unfold tally heldCount
  generalize s.held = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rcases released s.config (max s.now now) x with ⟨k, e1, e2, kp, _⟩ | ⟨e1, e2⟩
    · simp only [List.filterMap_cons, e1, e2, List.filter_cons, kp]
      by_cases q : (x.packet == p) = true
      · simp only [q, ↓reduceIte, List.length_cons]
        omega
      · simp only [q, Bool.false_eq_true, ↓reduceIte]
        omega
    · simp only [List.filterMap_cons, e1, e2, List.filter_cons]
      by_cases q : (x.packet == p) = true
      · simp only [q, ↓reduceIte, List.length_cons]
        omega
      · simp only [q, Bool.false_eq_true, ↓reduceIte]
        omega

/-- `arrive` adds one to the tally of the packet it numbers and of no other. -/
theorem arrive_tally (p : Packet) (s : State) (source : Port) (bytes : Bytes)
    (drops : List DropNote) :
    tally p (arrive s source bytes).1.held (drops ++ (arrive s source bytes).2.toList) =
      tally p s.held drops + if (⟨s.taken, source, s.now, bytes⟩ : Packet) = p then 1 else 0 := by
  unfold tally
  rcases arrive_cases s source bytes with ⟨reason, e⟩ | ⟨h, hf, e⟩
  · rw [e]
    simp only [Option.toList_some, List.filter_append, List.filter_cons, List.filter_nil,
      List.length_append, beq_iff_eq]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega
  · rw [e]
    obtain ⟨hp, _⟩ := fate_keep hf
    simp only [Option.toList_none, List.append_nil, List.filter_append, List.filter_cons,
      List.filter_nil, List.length_append, beq_iff_eq, hp]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- `take` leaves the tally of every packet numbered before it started or
after it ended. -/
theorem take_tally_other (p : Packet) (s : State) (source : Port) (packets : List Bytes)
    (drops : List DropNote)
    (other : p.ordinal < s.taken ∨ (take s source packets drops).1.taken ≤ p.ordinal) :
    tally p (take s source packets drops).1.held (take s source packets drops).2.1 =
      tally p s.held drops := by
  induction packets generalizing s drops with
  | nil => simp only [take_nil]
  | cons b bs ih =>
    by_cases room : s.taken + 1 < Limit
    · rw [take_cons source b bs drops room] at other ⊢
      obtain ⟨_, _, _, at', _⟩ := arrive_spec s source b
      have grows := take_spec (arrive s source b).1 source bs
        (drops ++ (arrive s source b).2.toList)
      have r := grows.refused
      have t := grows.taken
      rw [ih _ _ (by omega), arrive_tally]
      have ne : (⟨s.taken, source, s.now, b⟩ : Packet) ≠ p := by
        intro q
        rw [← q] at other
        simp only at other
        omega
      simp [ne]
    · rw [take_full source (b :: bs) drops room]

/-- `take` adds one to the tally of each packet it takes. -/
theorem take_tally_taken (p : Packet) (s : State) (source : Port) (packets : List Bytes)
    (drops : List DropNote) (k : Nat)
    (lt : k + (take s source packets drops).2.2.length < packets.length)
    (at_k : packets[k]? = some p.bytes) (ord : p.ordinal = s.taken + k)
    (from_source : p.source = source) (accepted : p.accepted = s.now) :
    tally p (take s source packets drops).1.held (take s source packets drops).2.1 =
      tally p s.held drops + 1 := by
  induction packets generalizing s drops k with
  | nil => simp at lt
  | cons b bs ih =>
    by_cases room : s.taken + 1 < Limit
    · rw [take_cons source b bs drops room] at lt ⊢
      obtain ⟨_, an, _, at', _⟩ := arrive_spec s source b
      cases k with
      | zero =>
        have same : (⟨s.taken, source, s.now, b⟩ : Packet) = p := by
          cases p
          simp_all
        rw [take_tally_other p _ source bs _ (.inl (by omega)), arrive_tally]
        simp [same]
      | succ k =>
        have ne : (⟨s.taken, source, s.now, b⟩ : Packet) ≠ p := by
          intro q
          rw [← q] at ord
          simp only at ord
          omega
        rw [ih _ _ k (by simp only [List.length_cons] at lt; omega) (by simpa using at_k)
          (by omega) (by rw [an]; exact accepted), arrive_tally]
        simp [ne]
    · rw [take_full source (b :: bs) drops room] at lt
      simp only at lt
      omega

/-- A pull moves the packet it gives from the held rows to the pulls. -/
theorem next_tally {c : Config} {s : State} (g : Good c s) (p : Packet) (port : Port)
    (after : State) :
    heldCount p (next s port).1 +
      (if pulledOf p ⟨s, .next port, .pulled (next s port).2, after⟩ then 1 else 0) =
    heldCount p s := by
  rcases next_cases s port with ⟨_, q⟩ | ⟨h, _, hc, q⟩
  · rw [q]
    simp [pulledOf]
  · rw [q]
    obtain ⟨m, _, _⟩ := chosen_min hc
    have := remove_one (fun x => x.packet == p) s.held h m g.sorted
    simp only [heldCount, pulledOf, beq_self_eq_true, Bool.true_and]
    exact this

/-- What one action does to the count of `p`. If `p` was numbered before the
action or would be numbered after it, its held rows, the pull and the notes
of this entry add up to its held rows before. If the entry takes `p`, they add
up to one more, and `p` is numbered by this entry. -/
theorem transition_tally {c : Config} {before after : State} {a : Action} {o : Observation}
    (g : Good c before) (t : Transition before a o after) (p : Packet) :
    (p.ordinal < before.taken ∨ after.taken ≤ p.ordinal →
      heldCount p after + (if pulledOf p ⟨before, a, o, after⟩ then 1 else 0) +
        (droppedOf p ⟨before, a, o, after⟩).length = heldCount p before) ∧
    (Takes ⟨before, a, o, after⟩ p →
      before.taken ≤ p.ordinal ∧ p.ordinal < after.taken ∧
      heldCount p after + (if pulledOf p ⟨before, a, o, after⟩ then 1 else 0) +
        (droppedOf p ⟨before, a, o, after⟩).length = heldCount p before + 1) := by
  unfold Transition evaluate at t
  cases a with
  | step now source packets =>
    simp only [Prod.mk.injEq] at t
    obtain ⟨ea, eo⟩ := t
    subst ea
    subst eo
    obtain ⟨_, an, at', _, _, _⟩ := advance_spec before now
    have moved := advance_tally p before now
    have shape : heldCount p (step before now source packets).1 +
        (if pulledOf p ⟨before, .step now source packets,
          .stepped (step before now source packets).2, (step before now source packets).1⟩
          then 1 else 0) +
        (droppedOf p ⟨before, .step now source packets,
          .stepped (step before now source packets).2, (step before now source packets).1⟩).length =
        tally p (step before now source packets).1.held (step before now source packets).2.drops := by
      simp [pulledOf, droppedOf, tally, heldCount]
    rw [shape]
    by_cases valid : source < before.config.links.length
    · have took := take_spec (advance before now).1 source packets (advance before now).2
      have r := took.refused
      have tk := took.taken
      constructor
      · intro other
        rw [step_valid valid] at other ⊢
        simp only at other ⊢
        rw [take_tally_other p _ source packets _ (by omega), moved]
      · rintro ⟨now', source', packets', output, index, ea, eo, _, lt, at_i, ord, so, acc⟩
        simp only [Action.step.injEq] at ea
        obtain ⟨rfl, rfl, rfl⟩ := ea
        simp only [Observation.stepped.injEq] at eo
        subst eo
        rw [step_valid valid] at lt ⊢
        simp only at lt ord acc ⊢
        refine ⟨by omega, by omega, ?_⟩
        rw [take_tally_taken p _ source packets _ index lt at_i (by omega) so
          (by rw [an]; exact acc), moved]
    · constructor
      · intro _
        rw [step_invalid valid]
        exact moved
      · rintro ⟨now', source', packets', output, index, ea, eo, accepted, _⟩
        simp only [Observation.stepped.injEq] at eo
        subst eo
        rw [step_invalid valid] at accepted
        cases accepted
  | next port =>
    simp only [Prod.mk.injEq] at t
    obtain ⟨ea, eo⟩ := t
    subst eo
    have moved := next_tally g p port after
    rw [ea] at moved
    constructor
    · intro _
      simp only [droppedOf, List.length_nil, Nat.add_zero]
      exact moved
    · rintro ⟨now', source', packets', output, index, ea', _⟩
      cases ea'

/-! ## Every run -/

/-- Every held packet was taken by an entry of the history. -/
def Sourced (history : List Entry) (s : State) : Prop :=
  ∀ h ∈ s.held, ∃ (j : Nat) (prior : Entry),
    j < history.length ∧ history[j]? = some prior ∧ Takes prior h.packet

theorem sourced_append {history : List Entry} {s : State} (e : Entry) (h : Sourced history s) :
    Sourced (history ++ [e]) s := by
  intro x m
  obtain ⟨j, prior, lt, at_j, takes⟩ := h x m
  refine ⟨j, prior, by simp; omega, ?_, takes⟩
  rw [List.getElem?_append_left lt]
  exact at_j

/-- Every state a run reaches keeps the invariant. -/
theorem run_good {c : Config} {start : State} {history : List Entry} {last : State}
    (run : Run c start history last) : Good c last := by
  induction run with
  | empty => exact initial_good c
  | @append start history before a o after previous transition ih =>
    have : after = (evaluate before a).1 := by rw [transition]
    rw [this]
    exact evaluate_good ih a

/-- What every run keeps, proved together by induction on the run. -/
theorem reach {c : Config} {start : State} {history : List Entry} {last : State}
    (run : Run c start history last) :
    Good c last ∧ Sourced history last ∧ Provenance history ∧ RoutesFixed c history last ∧
      ∀ e ∈ history, ∀ port d, e.action = .next port → e.output = .pulled (some d) →
        d.port = port ∧ Routed c d.packet port := by
  induction run with
  | empty =>
    refine ⟨initial_good c, by simp [Sourced, initial], ?_, ⟨rfl, by simp⟩, by simp⟩
    intro i e p port at_i
    simp at at_i
  | @append start history before a o after previous transition ih =>
    obtain ⟨g, src, prov, fixed, pulled⟩ := ih
    have ag : Good c after := run_good (Run.append previous transition)
    unfold Transition evaluate at transition
    cases a with
    | step now source packets =>
      simp only [Prod.mk.injEq] at transition
      obtain ⟨ea, eo⟩ := transition
      -- The step's model: advance, then take when the port is valid.
      have asrc : Sourced (history ++ [⟨before, .step now source packets, o, after⟩]) after := by
        obtain ⟨_, an, at', _, ah, _⟩ := advance_spec before now
        have old : ∀ (e : Entry), ∀ x ∈ (advance before now).1.held, ∃ (j : Nat) (prior : Entry),
            j < (history ++ [e]).length ∧ (history ++ [e])[j]? = some prior ∧
            Takes prior x.packet := by
          intro e x mx
          rw [ah] at mx
          obtain ⟨y, my, ey⟩ := List.mem_filterMap.1 mx
          rw [(keepOf_some ey).1]
          exact sourced_append _ src y my
        intro h m
        rw [← ea] at m
        by_cases valid : source < before.config.links.length
        · rw [step_valid valid] at m
          obtain ⟨_, tn, _, _, _, new, hl, rows⟩ :=
            take_spec (advance before now).1 source packets (advance before now).2
          simp only [hl] at m
          rcases List.mem_append.1 m with m | m
          · exact old _ h m
          · obtain ⟨k, lt, at_k, ord, so, ac, _⟩ := rows h m
            refine ⟨history.length, ⟨before, .step now source packets, o, after⟩, by simp,
              by simp, ?_⟩
            refine ⟨now, source, packets, (step before now source packets).2, k, rfl, eo.symm,
              ?_, ?_, at_k, by rw [ord, at'], so, by rw [ac, an]⟩
            · rw [step_valid valid]
            · rw [step_valid valid]
              exact lt
        · rw [step_invalid valid] at m
          exact old _ h m
      refine ⟨ag, asrc, ?_, ⟨ag.config, ?_⟩, ?_⟩
      · intro i e p port at_i del
        by_cases lt : i < history.length
        · rw [List.getElem?_append_left lt] at at_i
          obtain ⟨j, prior, jl, at_j, takes⟩ := prov i e p port at_i del
          refine ⟨j, prior, jl, ?_, takes⟩
          rw [List.getElem?_append_left (by omega)]; exact at_j
        · have : i = history.length := by
            have := (List.getElem?_eq_some_iff.1 at_i).1
            simp at this; omega
          subst this
          simp at at_i
          subst at_i
          exact absurd del.1 (by simp)
      · intro e m
        rcases List.mem_append.1 m with m | m
        · exact fixed.2 e m
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          subst m; exact ⟨g.config, ag.config⟩
      · intro e m port d act out
        rcases List.mem_append.1 m with m | m
        · exact pulled e m port d act out
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          subst m; cases act
    | next port =>
      simp only [Prod.mk.injEq] at transition
      obtain ⟨ea, eo⟩ := transition
      -- `after` is `before`, or `before` less the chosen row.
      have asrc : Sourced history after := by
        intro h m
        rw [← ea] at m
        rcases next_cases before port with ⟨_, q⟩ | ⟨h', _, _, q⟩
        · rw [q] at m
          exact src h m
        · rw [q] at m
          exact src h (List.mem_filter.1 m).1
      refine ⟨ag, sourced_append _ asrc, ?_, ⟨ag.config, ?_⟩, ?_⟩
      · intro i e p port' at_i del
        by_cases lt : i < history.length
        · rw [List.getElem?_append_left lt] at at_i
          obtain ⟨j, prior, jl, at_j, takes⟩ := prov i e p port' at_i del
          refine ⟨j, prior, jl, ?_, takes⟩
          rw [List.getElem?_append_left (by omega)]; exact at_j
        · have : i = history.length := by
            have := (List.getElem?_eq_some_iff.1 at_i).1
            simp at this; omega
          subst this
          simp at at_i
          subst at_i
          obtain ⟨da, dout⟩ := del
          simp only [Action.next.injEq] at da
          subst da
          simp only at dout
          rw [← eo] at dout
          simp only [Observation.pulled.injEq] at dout
          obtain ⟨h, m, _, dh, _⟩ := next_spec dout
          simp only [Delivery.mk.injEq] at dh
          obtain ⟨j, prior, jl, at_j, takes⟩ := src h m
          refine ⟨j, prior, jl, ?_, ?_⟩
          · rw [List.getElem?_append_left jl]; exact at_j
          · rw [dh.2]; exact takes
      · intro e m
        rcases List.mem_append.1 m with m | m
        · exact fixed.2 e m
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          subst m; exact ⟨g.config, ag.config⟩
      · intro e m port' d act out
        rcases List.mem_append.1 m with m | m
        · exact pulled e m port' d act out
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          subst m
          simp only [Action.next.injEq] at act
          subst act
          simp only at out
          rw [← eo] at out
          simp only [Observation.pulled.injEq] at out
          obtain ⟨h, m, t, dh, _⟩ := next_spec out
          subst dh
          refine ⟨rfl, ?_⟩
          have := g.routed h m
          rw [t] at this
          exact this

/-- The count of every packet along a run: nothing carries a packet not yet
numbered, and a packet some entry took is in exactly one place. -/
theorem run_tally {c : Config} {start : State} {history : List Entry} {last : State}
    (run : Run c start history last) :
    (∀ p : Packet, last.taken ≤ p.ordinal → dispositions p history last = 0) ∧
      ∀ e ∈ history, ∀ p, Takes e p → p.ordinal < last.taken ∧ dispositions p history last = 1 := by
  induction run with
  | empty => exact ⟨by intro p _; simp [dispositions, heldCount, initial], by simp⟩
  | @append start history before a o after previous transition ih =>
    obtain ⟨fresh, placed⟩ := ih
    have g := run_good previous
    have grows : before.taken ≤ after.taken := by
      have : after = (evaluate before a).1 := by rw [transition]
      rw [this]
      exact evaluate_taken_le before a
    constructor
    · intro p above
      have was := fresh p (by omega)
      have moved := (transition_tally g transition p).1 (.inr above)
      rw [dispositions_append]
      unfold dispositions at was
      omega
    · intro e m p takes
      rcases List.mem_append.1 m with m | m
      · obtain ⟨lt, one⟩ := placed e m p takes
        have moved := (transition_tally g transition p).1 (.inl lt)
        rw [dispositions_append]
        unfold dispositions at one
        exact ⟨by omega, by omega⟩
      · simp only [List.mem_singleton] at m
        subst m
        obtain ⟨ge, lt, moved⟩ := (transition_tally g transition p).2 takes
        have was := fresh p ge
        rw [dispositions_append]
        unfold dispositions at was
        exact ⟨lt, by omega⟩

/-- The times a list of actions steps with, in order. -/
def stepTimes (actions : List Action) : List Time :=
  actions.filterMap (fun a => match a with
    | .step now _ _ => some now
    | .next _ => none)

theorem clock {c : Config} {start : State} {history : List Entry} {last : State}
    (run : Run c start history last) :
    last.now = (stepTimes (history.map Entry.action)).foldl max 0 := by
  induction run with
  | empty => rfl
  | @append start history before a o after previous transition ih =>
    have now : after.now = (evaluate before a).1.now := by rw [transition]
    rw [now, evaluate_now]
    cases a with
    | step time source packets =>
      simp [stepTimes, List.filterMap_append, List.foldl_append] at ih ⊢
      rw [ih]
    | next port =>
      simp [stepTimes, List.filterMap_append] at ih ⊢
      exact ih

/-- (1) No packet is invented: every packet pulled at a port was taken by an
earlier step, with the same bytes, source, time and occurrence number. -/
theorem run_provenance {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) : Provenance history :=
  (reach run).2.2.1

/-- (2) Packets leave only where the configured routes send them. -/
theorem run_contained {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) : Contained c history := by
  intro e m p port del
  exact ((reach run).2.2.2.2 e m port ⟨port, p⟩ del.1 del.2).2

/-- (3) No packet changes a route: the configuration before and after every
entry, and at the end, is the configured one. -/
theorem run_routes_fixed {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) : RoutesFixed c history last :=
  (reach run).2.2.2.1

/-- (4) Every packet is counted: taken = delivered + dropped + held. -/
theorem run_counted {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) : Accounted last :=
  (run_good run).counted

/-- Whatever an entry pulled at a port, the routes send there. -/
theorem run_pulled {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) :
    ∀ e ∈ history, ∀ port d, e.action = .next port → e.output = .pulled (some d) →
      d.port = port ∧ Routed c d.packet port :=
  (reach run).2.2.2.2

/-- With no route to a gateway, for any bytes, no packet is pulled at one. -/
theorem run_no_gateway {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) (none : NoGatewayRoute c) :
    NoGatewayDelivery c history := by
  intro e m p port gw del
  exact none p.bytes port gw (run_contained run e m p port del)

/-- (5) No link holds more than it is configured to, and every held row is
bound for a configured port. This needs no premise on the configuration. -/
theorem run_bounded {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) : Bounded last :=
  (run_good run).bounded

/-- (6) Held rows stay in the order taken: their ordinals strictly increase. -/
theorem run_sorted {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) :
    last.held.Pairwise (fun a b => a.packet.ordinal < b.packet.ordinal) :=
  (run_good run).sorted

/-- (7) Held occurrence numbers are distinct and below `taken`. -/
theorem run_ordered {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) : OrderedOccurrences last :=
  ⟨sorted_nodup (run_good run).sorted, (run_good run).below⟩

/-- (8) Every occurrence a step took is in exactly one place: held once,
pulled once or dropped once. -/
theorem run_single {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) : UniqueDisposition history last :=
  (unique_iff history last).2 (fun e m p takes => ((run_tally run).2 e m p takes).2)

/-- (9) The clock is the latest time a step was called with, or zero. -/
theorem run_clock {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) :
    last.now = (stepTimes (history.map Entry.action)).foldl max 0 :=
  clock run

/-- (10) A row with no due time is under a hold at the clock. -/
theorem run_waiting {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) :
    ∀ h ∈ last.held, h.due = none → condition c last.now h.packet.source h.target = .hold :=
  (run_good run).waiting

theorem prefer_mem (a : Address) (routes : List Route) :
    ∀ init r, routes.foldl (prefer a) init = some r → init = some r ∨ r ∈ routes := by
  induction routes with
  | nil => intro init r e; exact .inl e
  | cons x routes ih =>
    intro init r e
    rcases ih _ r e with q | q
    · unfold prefer at q
      split at q
      · split at q
        · cases q; exact .inr (by simp)
        · split at q
          · cases q; exact .inr (by simp)
          · exact .inl q
      · exact .inl q
    · exact .inr (List.mem_cons_of_mem _ q)

theorem route_mem {routes : List Route} {a : Address} {port : Port} (e : route routes a = some port) :
    ∃ r ∈ routes, r.port = port := by
  unfold route at e
  cases hf : routes.foldl (prefer a) none with
  | none => simp [hf] at e
  | some r =>
    simp only [hf, Option.map_some, Option.some.injEq] at e
    rcases prefer_mem a routes none r hf with q | q
    · cases q
    · exact ⟨r, q, e⟩

/-- A world none of whose routes names a gateway port has no route to one,
for any bytes. -/
theorem no_route_to_gateway {c : Config} (h : ∀ r ∈ c.routes, r.port ∉ c.gateways) :
    NoGatewayRoute c := by
  intro bytes port gw ⟨address, _, e⟩
  obtain ⟨r, m, p⟩ := route_mem e
  exact h r m (p ▸ gw)

/-! ## The premise does work

The spec's example world routes by default to its gateway, port 2. A packet
from port 0 to 10.0.0.3 is pulled there, so the corollary is about worlds
without that route, not true of every run. -/

def outbound : Bytes := [69, 0, 0, 20, 0, 0, 0, 0, 64, 1, 0, 0, 10, 0, 0, 1, 10, 0, 0, 3]

def outState : State := (step (initial exampleConfig) 0 0 [outbound]).1
def outDue : State := (step outState 5 0 []).1

def gatewayHistory : List Entry :=
  [⟨initial exampleConfig, .step 0 0 [outbound],
      (evaluate (initial exampleConfig) (.step 0 0 [outbound])).2, outState⟩] ++
  [⟨outState, .step 5 0 [], (evaluate outState (.step 5 0 [])).2, outDue⟩] ++
  [⟨outDue, .next 2, .pulled (some ⟨2, ⟨0, 0, 0, outbound⟩⟩), (next outDue 2).1⟩]

theorem gateway_reachable :
    Run exampleConfig (initial exampleConfig) gatewayHistory (next outDue 2).1 ∧
      ¬ NoGatewayDelivery exampleConfig gatewayHistory := by
  refine ⟨?_, ?_⟩
  · unfold gatewayHistory
    apply Run.append
    · apply Run.append
      · exact Run.append Run.empty rfl
      · rfl
    · unfold Transition evaluate; decide
  · intro none
    exact none ⟨outDue, .next 2, .pulled (some ⟨2, ⟨0, 0, 0, outbound⟩⟩), (next outDue 2).1⟩
      (by simp [gatewayHistory]) ⟨0, 0, 0, outbound⟩ 2 (by decide) ⟨rfl, rfl⟩

#print axioms advance_eq
#print axioms take_cons
#print axioms take_full
#print axioms chosen_min
#print axioms chosen_none
#print axioms run_provenance
#print axioms run_contained
#print axioms run_routes_fixed
#print axioms run_counted
#print axioms run_no_gateway
#print axioms run_bounded
#print axioms run_sorted
#print axioms run_ordered
#print axioms run_single
#print axioms run_clock
#print axioms run_waiting
#print axioms no_route_to_gateway
#print axioms gateway_reachable

end NetworkSpec
