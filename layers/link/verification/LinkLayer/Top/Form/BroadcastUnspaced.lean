import LinkLayer.Effect.Address4
import LinkLayer.Effect.ArpKept
import LinkLayer.Effect.Constants
import LinkLayer.Effect.Discovery.Install
import LinkLayer.Effect.New
import LinkLayer.Lemmas.ReadySteps
import LinkLayer.Top.Called.Spaced
import LinkLayer.Top.Form.BroadcastInv

/-! # Without `spaced`, `stateInv_set_ipv4_broadcasts_at` and `emptySpaced_at_of_stateInv` are false

A link that meets all of `StateInv` at 6000 ms, and is itself at 5500 ms, has a free row and a taken row of
10.0.0.255. Both were asked for within the last second. A list that names 10.0.0.255 leaves two taken rows of
it, which no `StateInv` allows.

The link is written by hand. No calls lead to it (`not_called`), and none lead to any link without the spacing
(`LinkCalled.emptySpaced`), so this is no fault a program can meet: `spaced` is there because the statements are about
every link that meets `StateInv`.

`PollEntryLinkClockUnspaced` and `PollConfigureLinkUnspaced` of the stack read it for the stack's statements. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkLayerReady LinkLayerState LinkLayerTop LinkLayerArp LinkStateFrame LinkRecord

set_option autoImplicit false

namespace LinkLayerForm.Unspaced

/-- 10.0.0.255. -/
def x : U32 := 167772415#u32

/-- Never used. -/
def unused : Neighbour :=
  { kept := .Empty, address := 0#u32, link := Array.repeat 6#usize 0#u8, «until» := 0#u64, updated := 0#u64
    sent := 0#u8, want := .No, asked := .Never, origin := .Peer }

/-- Free, last asked for at 5000 ms. -/
def free : Neighbour := { unused with address := x, asked := .At 5000#u64 }

/-- Taken until 5900 ms, last asked for at 5200 ms. -/
def live : Neighbour := { unused with kept := .Resolved, address := x, «until» := 5900#u64, asked := .At 5200#u64 }

def rows : Std.Array Neighbour 8#usize :=
  Array.make 8#usize [free, live, unused, unused, unused, unused, unused, unused]

theorem rows_val : rows.val = [free, live, unused, unused, unused, unused, unused, unused] := by
  simp only [rows, Array.make_val]

/-- The new list: the one address. -/
def list : Slice U32 := Array.to_slice (Array.make 1#usize [x])

theorem list_val : list.val = [x] := by simp only [list, Array.val_to_slice, Array.make_val]

/-- A link as made, with the two rows, at 5500 ms. -/
def at5500 (s₀ : ArrayLink) : ArrayLink := { s₀ with neighbours := rows, neighbours_used := 2#usize, now := 5500#u64 }

theorem mem_rows {n : Neighbour} (h : n ∈ rows.val) : n = free ∨ n = live ∨ n = unused := by
  rw [rows_val] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  tauto

/-- What holds of the rows of a link that has none in use. -/
private theorem unused_rows {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {s₀ : ArrayLink}
    (held : StateInv c { s₀ with now := 6000#u64 } q) (none_ : s₀.neighbours_used = 0#usize) :
    ∀ n ∈ s₀.neighbours.val, n.kept = .Empty ∧ n.«until» = 0#u64 := by
  intro n mem
  obtain ⟨j, inside, at_⟩ := List.getElem_of_mem mem
  have eight : s₀.neighbours.val.length = 8 := s₀.neighbours.property
  exact held.nb_used_bound.2 j (by change s₀.neighbours_used.val ≤ j; rw [none_]; exact Nat.zero_le _)
    (eight ▸ inside) n (List.getElem?_eq_some_iff.mpr ⟨inside, at_⟩)

/-- **All of `StateInv` at 6000 ms** holds of the link with the two rows. -/
theorem meets_inv {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {s₀ : ArrayLink}
    (held : StateInv c { s₀ with now := 6000#u64 } q) (none_ : s₀.neighbours_used = 0#usize)
    (noHint : s₀.neighbour_hint.«until» = 0#u64) :
    StateInv c { at5500 s₀ with now := 6000#u64 } q := by
  have old := unused_rows held none_
  refine inv_frame held [.neighbours, .neighboursUsed] [] ?_ (fun p _ => by cases p <;> rfl) fun f read => ?_
  · intro p other
    cases p <;> first | rfl | exact absurd (by decide) other
  · cases f with
    | arp f =>
      cases f with
      | nbNodup =>
        intro i j hi hj differ n1 n2 h1 h2 k1 k2
        have one : ∀ k < 8, ∀ n, rows.val[k]? = some n → n.kept ≠ .Empty → k = 1 := by
          intro k hk n h kept
          rw [rows_val] at h
          interval_cases k <;> first | rfl | (cases h; exact absurd rfl kept)
        exact absurd ((one i hi n1 h1 k1).trans (one j hj n2 h2 k2).symm) differ
      | nbClaimsDistinct =>
        intro i j differ n1 n2 h1 h2 k1 k2
        have one : ∀ k n, rows.val[k]? = some n → ArpPlaceClaimed 6000#u64 n → k = 1 := by
          intro k n read claimed
          have inside := (List.getElem?_eq_some_iff.mp read).1
          have low : k < 8 := by simpa [rows_val] using inside
          rw [rows_val] at read
          interval_cases k <;> first
          | rfl
          | cases read
            rcases claimed with nonempty | live
            · exact (nonempty rfl).elim
            · exact (Nat.not_lt_zero _ live).elim
        exact absurd ((one i n1 h1 k1).trans (one j n2 h2 k2).symm) differ
      | nbResolvedInTable =>
        intro n mem kept late
        exfalso
        rcases mem_rows mem with rfl | rfl | rfl
        · cases kept
        · exact absurd (show (6000 : Nat) < 5900 from late) (by decide)
        · cases kept
      | askedBound =>
        intro p mem
        rcases held.asked_bound p mem with ⟨n, inside, kept, _⟩ | past
        · exact absurd (old n inside).1 kept
        · exact .inr past
      | nbAskedLe =>
        intro n mem a asked
        rcases mem_rows mem with rfl | rfl | rfl <;> cases asked
        · exact (by decide : (5000 : Nat) ≤ 6000)
        · exact (by decide : (5200 : Nat) ≤ 6000)
      | nbEmptySpaced =>
        intro n mem kept a asked
        rcases mem_rows mem with rfl | rfl | rfl
        · cases asked; exact Nat.le_refl 6000
        · cases kept
        · cases asked
      | arpDueBound =>
        intro _ n mem kept
        rcases mem_rows mem with rfl | rfl | rfl <;> cases kept
      | nbWantUnicast =>
        intro n mem kept
        rcases mem_rows mem with rfl | rfl | rfl <;> cases kept
      | nbArpUnresolvedWanted =>
        intro n mem kept
        rcases mem_rows mem with rfl | rfl | rfl <;> cases kept
      | nbArpAttempts =>
        intro n mem kept
        rcases mem_rows mem with rfl | rfl | rfl <;> cases kept
      | nbArpWaiting =>
        intro n mem kept
        rcases mem_rows mem with rfl | rfl | rfl <;> cases kept
      | nbArpCooldown =>
        intro address expiry late
        refine ⟨fun failed => ?_, fun ⟨n, mem, kept, _, till⟩ => ?_⟩
        · obtain ⟨n, inside, _, _, till⟩ := (held.nb_arp_cooldown address expiry late).mp failed
          rw [(old n inside).2] at till
          subst till
          exact absurd late (Nat.not_lt_zero _)
        · rcases mem_rows mem with rfl | rfl | rfl
          · subst till; exact absurd (show (6000 : Nat) < 0 from late) (by decide)
          · cases kept
          · subst till; exact absurd (show (6000 : Nat) < 0 from late) (by decide)
      | nbUsedBound =>
        refine ⟨(by decide : (2 : Nat) ≤ 8), fun j low high n at_ => ?_⟩
        change rows.val[j]? = some n at at_
        rw [rows_val] at at_
        have low : 2 ≤ j := low
        interval_cases j <;> (cases at_; exact ⟨rfl, rfl⟩)
      | nbHintValid => exact fun hint => absurd noHint hint
      | _ => exact absurd read (by decide)
    | conf f => cases f <;> exact absurd read (by decide)
    | owed f => cases f <;> exact absurd read (by decide)
    | own f => cases f <;> exact absurd read (by decide)
    | cache f => cases f <;> exact absurd read (by decide)
    | nd f => cases f <;> exact absurd read (by decide)

/-- So does the room for failure notices. -/
theorem meets_room {s₀ : ArrayLink} (before : ResolutionCapacity { s₀ with now := 6000#u64 }) :
    ResolutionCapacity { at5500 s₀ with now := 6000#u64 } := by
  unfold ResolutionCapacity at before ⊢
  have none : pendingArpCount { at5500 s₀ with now := 6000#u64 } = 0 := by
    simp [pendingArpCount, at5500, rows_val, isPendingArp, free, live, unused]
  rw [none]
  exact Nat.le_trans (by simp [at5500, pendingNdCount]) before

/-- **After the setter no `StateInv` holds**, at any clock and for any RFC state: rows 0 and 1 are both
taken and of one address. -/
theorem breaks {s s' : ArrayLink} {list : Slice U32} (named : list.val = [x]) (held : s.neighbours = rows)
    (two : s.neighbours_used = 2#usize) (at_ : s.now = 5500#u64) (room : s.broadcasts_capacity = 4#usize)
    (ran : Link.set_ipv4_broadcasts Mem s list = ok s') (clock : U64)
    (c : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State) :
    ¬ StateInv c { s' with now := clock } q := by
  intro inv
  obtain ⟨size, taken, _⟩ := set_ipv4_broadcasts_list ran
  have one : s'.broadcasts_len.val = 1 := by
    rw [size, named, room]; rfl
  have first : s'.ipv4_broadcasts.val[0]? = some x := by rw [taken 0 (by omega), named]; rfl
  have broadcast : Link.broadcast_hop4 Mem s' x = ok true := by
    obtain ⟨b, call, iff⟩ := LinkStationSend.ok_of_spec
      (LinkStationSend.broadcast_hop4_spec (mi := Mem) s' s'.ipv4_broadcasts.to_slice rfl x)
    rw [call, iff.mpr (.inr (.inl ⟨by decide, ?_⟩))]
    rw [one, Array.val_to_slice]
    exact List.mem_iff_getElem?.mpr ⟨0, by rw [List.getElem?_take_of_lt (by decide)]; exact first⟩
  have eight : s'.neighbours.val.length = 8 := s'.neighbours.property
  obtain ⟨n0, at0⟩ : ∃ n, s'.neighbours.val[0]? = some n := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨n1, at1⟩ : ∃ n, s'.neighbours.val[1]? = some n := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have is0 : n0 = { free with kept := .Resolved, «until» := 5500#u64, want := .No } := by
    rcases (set_ipv4_broadcasts_row ran 0 free n0 (by rw [held, rows_val]; rfl) at0).1 (by rw [two]; decide) broadcast with ⟨_, past⟩ | ⟨is, _⟩
    · have past := past _ rfl; rw [at_] at past; exact absurd (show (5000 : Nat) + 1000 ≤ 5500 from past) (by decide)
    · rw [at_] at is; exact is
  have is1 : n1 = { live with kept := .Resolved, «until» := 5500#u64, want := .No } := by
    rcases (set_ipv4_broadcasts_row ran 1 live n1 (by rw [held, rows_val]; rfl) at1).1 (by rw [two]; decide) broadcast with ⟨_, past⟩ | ⟨is, _⟩
    · have past := past _ rfl; rw [at_] at past; exact absurd (show (5200 : Nat) + 1000 ≤ 5500 from past) (by decide)
    · rw [at_] at is; exact is
  exact inv.nb_nodup 0 1 (by decide) (by decide) (by decide) n0 n1 at0 at1
    (by rw [is0]; exact nofun) (by rw [is1]; exact nofun) (by rw [is0, is1]; rfl)

/-- **`stateInv_set_ipv4_broadcasts_at` without `spaced` is false**, for each link with `StateInv` at 6000 ms, no row
in use and no hint. -/
theorem set_ipv4_broadcasts_false {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {s₀ : ArrayLink}
    (held : StateInv c { s₀ with now := 6000#u64 } q) (none_ : s₀.neighbours_used = 0#usize)
    (noHint : s₀.neighbour_hint.«until» = 0#u64) (room : s₀.broadcasts_capacity = 4#usize) :
    ¬ ∀ {c : _root_.Link.Calls.Config} {s s0 : ArrayLink} {q : _root_.Link.Calls.State} {bs : Slice U32} {clock : U64}
        (_ : StateInv c s q) (_ : clock.val ≤ s.now.val)
        (_ : Link.set_ipv4_broadcasts Mem { s with now := clock } bs = ok s0),
        let c' := withBroadcasts c ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)
        StateInv c' { s0 with now := s.now } (filterBroadcastArp c' q) ∧
          (ResolutionCapacity s → ResolutionCapacity s0) := by
  intro old
  obtain ⟨s', ran⟩ := set_ipv4_broadcasts_returns (at5500 s₀) list (by decide : (2 : Nat) ≤ 8)
  exact breaks (s := at5500 s₀) list_val rfl rfl rfl room ran _ _ _
    (old (s := { at5500 s₀ with now := 6000#u64 }) (clock := 5500#u64) (meets_inv held none_ noHint)
      (by decide : (5500 : Nat) ≤ 6000) ran).1

/-- The link breaks the premise the new text has: at 5500 ms its free row's request is 500 ms old. -/
theorem not_spaced (s₀ : ArrayLink) : ¬ EmptySpaced (at5500 s₀) := fun spaced => by
  have second := spaced free (by change free ∈ rows.val; rw [rows_val]; simp) rfl 5000#u64 rfl
  change 5000 + 1000 ≤ 5500 at second
  omega

/-- **`emptySpaced_at_of_stateInv` without `spaced` is false** by the same link. -/
theorem emptySpaced_at_of_stateInv_false {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {s₀ : ArrayLink}
    (held : StateInv c { s₀ with now := 6000#u64 } q) (none_ : s₀.neighbours_used = 0#usize)
    (noHint : s₀.neighbour_hint.«until» = 0#u64) :
    ¬ ∀ {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State} {clock : U64}
        (_ : StateInv c s q) (_ : clock.val ≤ s.now.val), EmptySpaced { s with now := clock } := fun old =>
  not_spaced s₀ (old (s := { at5500 s₀ with now := 6000#u64 }) (clock := 5500#u64) (meets_inv held none_ noHint)
    (by decide : (5500 : Nat) ≤ 6000))

/-- No calls lead to the link. -/
theorem not_called (places : Usize) (defers : Prop) (s₀ : ArrayLink) : ¬ LinkCalled places defers (at5500 s₀) := fun called => not_spaced s₀ called.emptySpaced

/-! ## The calls of a configuration return on the link -/

/-- What the calls of a configuration ask of a link to return, and keep. -/
def TakesCalls (link : ArrayLink) : Prop :=
  LinkReady link ∧ link.addresses_len.val ≤ 4 ∧ link.neighbours_used.val ≤ 8

/-- A link as `Link.new` makes it. -/
structure Fresh (s₀ : ArrayLink) : Prop where
  now : s₀.now = 0#u64
  used : s₀.neighbours_used = 0#usize
  hint : s₀.neighbour_hint.«until» = 0#u64
  room : s₀.broadcasts_capacity = 4#usize
  silent : s₀.broadcasts_len = 0#usize
  takes : TakesCalls (at5500 s₀)

theorem fresh_of_new {arenas : ArrayArenas} {medium : Medium} {address : Std.Array U8 6#usize} {sources : Sources}
    {mtu : U32} {s₀ : ArrayLink}
    (new : Link.new Mem memory.Config.DEFAULT arenas medium address sources mtu = ok (some s₀)) : Fresh s₀ := by
  have ready : LinkReady s₀ := .of_new new
  cases (LinkEffect.link_new_effect Mem _ _ _ _ _ _ (some s₀)).mp new with
  | created _ _ _ _ _ _ _ _ _ _ _ fields =>
    exact {
      now := fields.nowEq
      used := fields.neighboursUsedEq
      hint := by rw [fields.neighbourHintEq, LinkEffect.empty_hint_eq]
      room := by rw [fields.broadcastsCapacityEq]; simp [memory.Config.DEFAULT, ADDRESSES]
      silent := fields.broadcastsLenEq
      takes := ⟨ready.unread, by change s₀.addresses_len.val ≤ 4; rw [fields.addressesLenEq]; decide,
        by change 2 ≤ 8; decide⟩ }

namespace TakesCalls

variable {link : ArrayLink}

theorem own (takes : TakesCalls link) : link.nd.own_len.val ≤ 4 ∧
    ((link.nd.own.val.take link.nd.own_len.val).map nd.Own.address).Nodup :=
  ⟨takes.1.own_len, takes.1.own_distinct⟩

theorem address4 (takes : TakesCalls link) (request : fictionet_interface_packets.Address4Request) :
    ∃ next, Link.address4 Mem link request = ok next ∧ TakesCalls next := by
  obtain ⟨ready, few, small⟩ := takes
  obtain ⟨next, done⟩ := LinkEffect.address4_held link request few ready.owed_start ready.owed_len
  refine ⟨next, done.run, (address4_step_kept done.run).ready ready, done.len, ?_⟩
  rw [LinkEffect.address4_frame _ done.run]
  exact small

theorem set_ipv4_broadcasts (takes : TakesCalls link) (addresses : Slice U32) :
    ∃ next, Link.set_ipv4_broadcasts Mem link addresses = ok next ∧ TakesCalls next := by
  obtain ⟨ready, few, small⟩ := takes
  obtain ⟨next, run⟩ := set_ipv4_broadcasts_returns link addresses small
  refine ⟨next, run, ready.set_ipv4_broadcasts run, ?_, Nat.le_trans (set_ipv4_broadcasts_used run).1 small⟩
  rw [set_ipv4_broadcasts_frame run]
  exact few

/-- `few` is the count of IPv4 addresses, which the call leaves. -/
theorem request (takes : TakesCalls link) (now : U64) (request : fictionet_interface_packets.AddressRequest) :
    ∃ next, discovery.Link.request Mem link now request = ok next ∧
      (next.addresses_len = link.addresses_len → TakesCalls next) := by
  obtain ⟨ready, few, small⟩ := takes
  have returns : ∃ next, discovery.Link.request Mem link now request = ok next := by
    cases request with
    | Withdraw address =>
      obtain ⟨next, run, _⟩ := LinkStationSend.ok_of_spec (withdraw_rows ready address)
      exact ⟨next, run⟩
    | Install address anycast preferred valid =>
      cases preferred with
      | some _ => exact ⟨link, rfl⟩
      | none =>
        cases valid with
        | some _ => exact ⟨link, rfl⟩
        | none =>
          obtain ⟨next, run, _⟩ := LinkStationSend.ok_of_spec (install_rows ready now address anycast)
          exact ⟨next, run⟩
  obtain ⟨next, run⟩ := returns
  exact ⟨next, run, fun same => ⟨(request_step_kept run).ready ready, by rw [same]; exact few,
    by rw [(request_step_kept run).unchanged.2.1]; exact small⟩⟩

end TakesCalls

#print axioms set_ipv4_broadcasts_false
#print axioms emptySpaced_at_of_stateInv_false
#print axioms not_called

end LinkLayerForm.Unspaced
