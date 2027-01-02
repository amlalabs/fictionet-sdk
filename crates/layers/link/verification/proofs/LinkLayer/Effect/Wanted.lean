import LinkLayer.Effect.Lengths
import LinkLayer.Effect.Oldest
import LinkLayer.Effect.Pending
import LinkLayer.Effect.ReadyAt
import LinkLayer.Effect.Spaced
import LinkLayer.Effect.Constants

/-! # `Link::wanted`, the one place proofs read it

`wanted` answers the place whose ARP request goes at `now`: of those that
hold an address being resolved, want a request, have requests left and
were asked last at least a second ago (RFC 1122 section 2.3.2.1), the one
asked longest ago. It answers the number of places for none, and when the
link has no IPv4 address to ask from.

`wanted_effect` states a run as `WantedRun`; the scan is the search
`Oldest` over the places read as `WantedRow`. It is the only proof that
unfolds `Link.wanted` or names its loop. `asksNow` is the test of one
place. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkLayerState

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- Whether the request for the address of the row `n` goes at `now`: the
address is being resolved, a request is wanted, requests are left, and it is
spaced from the last. -/
def asksNow (n : Neighbour) (now : U64) : Bool :=
  ((isPending n.kept &&
      (match n.want with | .No => false | .Yes => true)) && decide (n.sent < ARP_ATTEMPTS)) &&
    spacedNow n.asked now

theorem asksNow_eq_true (n : Neighbour) (now : U64) :
    asksNow n now = true ↔ isPending n.kept ∧ n.want = .Yes ∧ n.sent.val < 3 ∧
      spacedNow n.asked now = true := by
  have attempts : ARP_ATTEMPTS.val = 3 := by simp [LinkEffect.arp_attempts_eq]
  unfold asksNow
  cases n.kept <;> cases n.want <;> simp [UScalar.lt_equiv, attempts]

/-- The place `at_` is read: its request goes at `now` and is ready since the answer, or does not go. -/
inductive WantedRow (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (at_ : Usize) : Option U64 → Prop
  | waits {rows : Slice Neighbour} {n : Neighbour}
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
      (read : Slice.index_usize rows at_ = ok n) (waits : asksNow n now = false) :
      WantedRow s now at_ none
  | asks {rows : Slice Neighbour} {n : Neighbour}
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
      (read : Slice.index_usize rows at_ = ok n) (asks : asksNow n now = true) :
      WantedRow s now at_ (some (readyTime n))

/-- The effect relation of `Link::wanted`, one constructor per outcome. -/
inductive WantedRun (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Usize → Prop
  /-- No IPv4 address to ask from: none. -/
  | unaddressed {count : Usize}
      (len : Link.neighbours_len mem s = ok count)
      (unaddressed : s.addresses_len = 0#usize) :
      WantedRun s now count
  /-- The places are searched for the one asked longest ago. -/
  | scan {count r : Usize}
      (len : Link.neighbours_len mem s = ok count)
      (addressed : s.addresses_len ≠ 0#usize)
      (oldest : Oldest (WantedRow mem s now) count r) :
      WantedRun s now r

variable (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)

/-- The loop of `wanted` over the fields of `s`. -/
private abbrev wantedLoop (count next at_ : Usize) : Result Usize :=
  Link.wanted_loop mem s.medium s.receive_limit s.device_mtu s.address s.addresses s.addresses_len s.ipv4_broadcasts
    s.broadcasts_capacity s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms s.nd
    s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start s.owed_up_len s.upward_notices s.now s.due s.arp_due
    s.deferred s.last_deferral s.prior_deferral now count next at_

private theorem wantedLoop_step (count : Usize) (best : Usize × U64) (at_ at1 r : Usize) (below : at_.val < count.val)
    (inc : at_ + 1#usize = ok at1) (kept : BestRead (WantedRow mem s now) count best) :
    wantedLoop mem s now count best.1 at_ = ok r ↔
      ∃ o, WantedRow mem s now at_ o ∧ wantedLoop mem s now count (older count at_ o best).1 at1 = ok r := by
  obtain ⟨next, since⟩ := best
  have lt : at_ < count := below
  have body : ∀ {rows n o}, mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows →
      Slice.index_usize rows at_ = ok n → (o = if asksNow n now then some (readyTime n) else none) →
      wantedLoop mem s now count next at_ = wantedLoop mem s now count (older count at_ o (next, since)).1 at1 := by
    rintro rows n o asRef read rfl
    have here : Link.ready_at mem s at_ = ok (readyTime n) := (ready_at_effect mem s at_ _).mpr (.ready asRef read)
    have best : next ≠ count → Link.ready_at mem s next = ok since := fun some_ => by
      obtain ⟨-, _ | ⟨asRef, read, -⟩⟩ := kept.resolve_left some_
      exact (ready_at_effect mem s next _).mpr (.ready asRef read)
    rw [wantedLoop, Link.wanted_loop.eq_1, ite_eq_left lt, asRef, Std.bind_ok, read, Std.bind_ok, spaced_eq, pending_eq]
    by_cases first : next = count
    · unfold asksNow older
      cases n.kept <;> cases n.want <;> grind [Std.bind_ok, isPending]
    · rw [here, best first]
      unfold asksNow older
      cases n.kept <;> cases n.want <;> grind [Std.bind_ok, isPending]
  constructor
  · intro run
    have run' := run
    rw [wantedLoop, Link.wanted_loop.eq_1, ite_eq_left lt] at run'
    obtain ⟨rows, asRef, run'⟩ := Library.bind_ok_inv run'
    obtain ⟨n, read, -⟩ := Library.bind_ok_inv run'
    rw [body asRef read rfl] at run
    refine ⟨_, ?_, run⟩
    split
    · exact .asks asRef read ‹_›
    · exact .waits asRef read (Bool.eq_false_of_not_eq_true ‹_›)
  · rintro ⟨_, ⟨asRef, read, waits⟩ | ⟨asRef, read, asks⟩, rest⟩
    · rwa [body asRef read (by rw [waits])]
    · rwa [body asRef read (by rw [asks])]

theorem wanted_effect (r : Usize) : Link.wanted mem s now = ok r ↔ WantedRun mem s now r := by
  have loop := fun count => oldest_iff (fun best at_ => wantedLoop mem s now count best.1 at_)
    (fun best at_ r past => by
      rw [wantedLoop, Link.wanted_loop.eq_1, ite_eq_right (show ¬ at_ < count from past)]
      exact ⟨fun is => (Library.ok_inj is).symm, (congrArg ok ·.symm)⟩)
    (fun best at_ at1 r below inc kept => wantedLoop_step mem s now count best at_ at1 r below inc kept) r
  unfold Link.wanted
  constructor
  · intro run
    obtain ⟨count, len, run⟩ := Library.bind_ok_inv run
    by_cases unaddressed : s.addresses_len = 0#usize
    · rw [ite_eq_left unaddressed] at run
      cases Library.ok_inj run
      exact .unaddressed len unaddressed
    · rw [ite_eq_right unaddressed] at run
      exact .scan len unaddressed ((loop count).mp run)
  · rintro (⟨len, unaddressed⟩ | ⟨len, addressed, oldest⟩)
    · rw [len, Std.bind_ok, ite_eq_left unaddressed]
    · rw [len, Std.bind_ok, ite_eq_right addressed]
      exact (loop _).mpr oldest

/-- `wanted` reads the places and the number of IPv4 addresses. -/
theorem wanted_same {s t : Link M A N O N6 R6 D6 Ow OU} {now : U64} {r : Usize} (rows : t.neighbours = s.neighbours)
    (addresses : t.addresses_len = s.addresses_len) (run : Link.wanted mem s now = ok r) : Link.wanted mem t now = ok r := by
  have same := neighbours_len_same mem rows
  have row : WantedRow mem s now = WantedRow mem t now := by
    funext at_ o
    refine propext ⟨?_, ?_⟩ <;> rintro (⟨asRef, read, waits⟩ | ⟨asRef, read, asks⟩)
    · exact .waits (rows ▸ asRef) read waits
    · exact .asks (rows ▸ asRef) read asks
    · exact .waits (rows ▸ asRef) read waits
    · exact .asks (rows ▸ asRef) read asks
  refine (wanted_effect mem t now r).mpr ?_
  rcases (wanted_effect mem s now r).mp run with ⟨len, none_⟩ | ⟨len, some_, oldest⟩
  · exact .unaddressed (same.trans len) (addresses.trans none_)
  · exact .scan (same.trans len) (addresses ▸ some_) (row ▸ oldest)

end LinkEffect
