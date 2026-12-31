import LinkLayer.Effect.Pending
import LinkLayer.Effect.WhenReadyAt
import LinkLayer.Effect.Emptied
import LinkLayer.Effect.Merge
import Library

/-! # `Link::resolve4`, the one place proofs read it

`resolve4` resolves the IPv4 neighbour `address` at `now` (RFC 826, "Packet
Generation"). An IPv4 group address, one whose resolution failed and is
cooling down or is still to be told to IP, or any address while the link has no IPv4 address to ask
from, changes nothing. Otherwise a held address changes nothing; an address
with no place takes the one `Link::place_for` gives a lookup of this host's
(a free one, else a peer's, else one of its own, least recently updated
first; call 6), and with none the link wakes when one frees
(`Link::freed_at`). The place then holds the address, pending, with a
request wanted, made by this host, unless a new round would exceed the
resolution credit (`Link::has_resolution_credit`), and the link wakes when
the request may go (`Link::ready_at`, `Link::ask_at`).

`resolve4_effect` states a run as `Resolve4Run`; the part the translation
repeats for each place is `Resolve4Tail`. It is the only proof that unfolds
`Link.resolve4`. `pendingAt` is whether the place already resolves the
address, `roundRow` starts a round of requests, and `lookupRow` is the row
written. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkLayerState

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- Whether the place, the address's own (`at_ ≠ count`), already resolves
it. -/
def pendingAt (at_ count : Usize) (before : Neighbour) : Bool :=
  if at_ = count then false
  else isPending before.kept

/-- The row a lookup starts from: a new one for the address in a fresh
place, which goes on remembering a failure, else the place's own. -/
def startRow (at_ count : Usize) (address : U32) (n : Neighbour) : Neighbour :=
  if at_ = count then { emptiedRow n with address } else n

/-- The row a round starts from: `n` as it is while it is pending, else with
its request to be written and none sent. -/
def roundRow (pending : Bool) (n : Neighbour) : Neighbour :=
  if pending then n else { n with kept := .Wanted, «until» := 0#u64, sent := 0#u8 }

theorem roundRow_address (pending : Bool) (n : Neighbour) : (roundRow pending n).address = n.address := by
  cases pending <;> rfl

theorem roundRow_asked (pending : Bool) (n : Neighbour) : (roundRow pending n).asked = n.asked := by
  cases pending <;> rfl

theorem roundRow_failed (pending : Bool) (n : Neighbour) : (roundRow pending n).failed = n.failed := by
  cases pending <;> rfl

/-- A round leaves its row pending. -/
theorem roundRow_pending (n : Neighbour) : isPending (roundRow (isPending n.kept) n).kept = true := by
  cases kept : n.kept <;> simp [roundRow, kept]

/-- The row a lookup writes: pending, with a request wanted, made by this
host. -/
def lookupRow (at_ count : Usize) (pending : Bool) (address : U32) (n : Neighbour) : Neighbour :=
  { roundRow pending (startRow at_ count address n) with want := .Yes, origin := .Ours }

/-- A lookup leaves its row pending. -/
theorem lookupRow_pending (at_ count : Usize) (address : U32) (n : Neighbour) :
    isPending (lookupRow at_ count (pendingAt at_ count n) address n).kept = true := by
  unfold lookupRow pendingAt startRow
  by_cases lacks : at_ = count
  · rw [ite_eq_left lacks, ite_eq_left lacks]; rfl
  · rw [ite_eq_right lacks, ite_eq_right lacks]; exact roundRow_pending n

/-- The credit a new round needs: none while the place resolves already. -/
inductive Resolve4Credit (s : Link M A N O N6 R6 D6 Ow OU) : Bool → Prop
  | pending : Resolve4Credit s true
  | credit (credit : Link.has_resolution_credit mem s false = ok true) : Resolve4Credit s false

/-- What `resolve4` does at the place `p` it takes (`at_` is the address's
own, `count` for none): the row written and the wake asked for, or nothing
when a new round has no credit. -/
inductive Resolve4Tail (s : Link M A N O N6 R6 D6 Ow OU) (address : U32) (at_ count p : Usize) :
    Link M A N O N6 R6 D6 Ow OU → Prop
  | write {rows rowsMut : Slice Neighbour} {before n : Neighbour} {back : Slice Neighbour → N}
      {put : Neighbour → Slice Neighbour} {used1 : Usize} {ready : U64}
      {s1 s' : Link M A N O N6 R6 D6 Ow OU}
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
      (read : Slice.index_usize rows p = ok before)
      (credit : Resolve4Credit mem s (pendingAt at_ count before))
      (nextUsed : p + 1#usize = ok used1)
      (forget : Link.forget_neighbour_hint mem
        { s with neighbours_used := grownUsed s.neighbours_used used1 } p = ok s1)
      (asMut : mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s1.neighbours =
        ok (rowsMut, back))
      (write : Slice.index_mut_usize rowsMut p = ok (n, put))
      (readyAt : Link.ready_at mem
        { s1 with neighbours := back (put (lookupRow at_ count (pendingAt at_ count before) address n)) }
        p = ok ready)
      (ask : Link.ask_at mem
        { s1 with neighbours := back (put (lookupRow at_ count (pendingAt at_ count before) address n)) }
        ready = ok s') :
      Resolve4Tail s address at_ count p s'
  | noCredit {rows : Slice Neighbour} {before : Neighbour}
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
      (read : Slice.index_usize rows p = ok before)
      (settled : pendingAt at_ count before = false)
      (credit : Link.has_resolution_credit mem s false = ok false) :
      Resolve4Tail s address at_ count p s

/-- The place a lookup takes: the one `place_for` gives this host for an
address with no place, else the address's own while it is not held. -/
inductive Resolve4Spot (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (at_ count : Usize) : Usize → Prop
  | fresh {p : Usize} (lacks : at_ = count) (offered : Link.place_for mem s now .Ours = ok p)
      (room : p ≠ count) : Resolve4Spot s now at_ count p
  | own (has : at_ ≠ count) (notHeld : Link.held mem s at_ now = ok false) :
      Resolve4Spot s now at_ count at_

/-- A failure of the address holds a lookup back: it cools down, or IP is still owed it. -/
inductive Resolve4Refused (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U32) : Prop
  | cooling (failed : Link.failed4 mem s now address = ok true)
  | owed (cooled : Link.failed4 mem s now address = ok false)
      (owes : Link.owes_failure mem s (.V4 (core.num.U32.to_be_bytes address)) = ok true)

/-- No failure of the address holds a lookup back. -/
structure Resolve4Open (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U32) : Prop where
  cooled : Link.failed4 mem s now address = ok false
  told : Link.owes_failure mem s (.V4 (core.num.U32.to_be_bytes address)) = ok false

/-- Whether `Link::resolve4` ended due ARP lookups before resolving. -/
inductive Resolve4Due (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) :
    Link M A N O N6 R6 D6 Ow OU → Prop
  | skip (early : ¬ now ≥ s.arp_due) : Resolve4Due s now s
  | fail {s1 : Link M A N O N6 R6 D6 Ow OU} (due : now ≥ s.arp_due)
      (ran : Link.fail_due_arp mem s now = ok s1) : Resolve4Due s now s1

/-- When no ARP slot is pending, `fail_due_arp` returns the link unchanged. -/
theorem fail_due_arp_of_none_pending {s : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    {rows : Slice Neighbour}
    (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
    (nonePending : ∀ n ∈ rows.val, isPending n.kept = false) :
    Link.fail_due_arp mem s now = ok s := by
  have hloop : ∀ (fuel : Nat) (k : Usize), rows.length - k.val = fuel → k.val ≤ rows.length →
      Link.fail_due_arp_loop mem s now k = ok s := by
    intro fuel
    induction fuel with
    | zero =>
      intro k hfuel hk
      rw [Link.fail_due_arp_loop.eq_1]
      unfold Link.neighbours_len
      rw [asRef, Std.bind_ok, Std.bind_ok]
      have hge : ¬ k < Slice.len rows := by scalar_tac
      rw [ite_eq_right hge]
    | succ fuel ih =>
      intro k hfuel hk
      rw [Link.fail_due_arp_loop.eq_1]
      unfold Link.neighbours_len
      rw [asRef, Std.bind_ok, Std.bind_ok]
      have hlt : k < Slice.len rows := by scalar_tac
      rw [ite_eq_left hlt, Std.bind_ok]
      have hlt_val : k.val < rows.length := by scalar_tac
      have okOf : ∀ {α : Type} {m : Result α} {P : α → Prop}, m ⦃ P ⦄ → ∃ v, m = ok v ∧ P v := by
        intro α m P h; cases m <;> simp_all
      obtain ⟨n, hidx, hnv⟩ := okOf (Slice.index_usize_spec rows k hlt_val)
      have hget : rows.val[k.val]? = some n := by
        rw [List.getElem?_eq_getElem hlt_val]; exact congrArg some hnv.symm
      rw [hidx, Std.bind_ok, pending_eq, nonePending n (List.mem_of_getElem? hget), Std.bind_ok,
        ite_eq_right Bool.false_ne_true, Std.bind_ok]
      obtain ⟨k1, hadd, hk1⟩ := okOf (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      rw [hadd, Std.bind_ok]
      exact ih k1 (by scalar_tac) (by scalar_tac)
  unfold Link.fail_due_arp
  exact hloop rows.length 0#usize (by simp) (Nat.zero_le _)

/-- A `Resolve4Due` pass preserves any predicate kept by `Link.fail_due_arp`. -/
theorem Resolve4Due.preserves {P : Link M A N O N6 R6 D6 Ow OU → Prop}
    {s s1 : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    (due : Resolve4Due mem s now s1) (h : P s)
    (hfail : Link.fail_due_arp mem s now = ok s1 → P s1) : P s1 := by
  cases due with
  | skip => exact h
  | fail _ ran => exact hfail ran

/-- A `Resolve4Due` pass is a no-op when the table has no pending ARP slots. -/
theorem resolve4Due_of_none_pending {s : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    {rows : Slice Neighbour}
    (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
    (nonePending : ∀ n ∈ rows.val, isPending n.kept = false) :
    Resolve4Due mem s now s := by
  by_cases hdue : now ≥ s.arp_due
  · exact .fail hdue (fail_due_arp_of_none_pending mem asRef nonePending)
  · exact .skip hdue

/-- The effect relation of `Link::resolve4`, one constructor per outcome. -/
inductive Resolve4Run (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U32) :
    Link M A N O N6 R6 D6 Ow OU → Prop
  /-- An IPv4 group address: nothing. -/
  | group (group : Link.arp_group4 mem s address = ok true) : Resolve4Run s now address s
  /-- Its resolution failed and cools down, or IP is still owed that failure: nothing after due failures. -/
  | failed {s1 : Link M A N O N6 R6 D6 Ow OU}
      (group : Link.arp_group4 mem s address = ok false)
      (failed : Resolve4Refused mem s1 now address)
      (due : Resolve4Due mem s now s1 := by assumption) : Resolve4Run s now address s1
  /-- No IPv4 address to ask from: nothing after due failures. -/
  | unaddressed {s1 : Link M A N O N6 R6 D6 Ow OU}
      (group : Link.arp_group4 mem s address = ok false)
      (failed : Resolve4Open mem s1 now address)
      (unaddressed : s1.addresses_len = 0#usize)
      (due : Resolve4Due mem s now s1 := by assumption) : Resolve4Run s now address s1
  /-- The address is held: nothing after due failures. -/
  | held {s1 : Link M A N O N6 R6 D6 Ow OU} {count at_ : Usize}
      (group : Link.arp_group4 mem s address = ok false)
      (failed : Resolve4Open mem s1 now address)
      (addressed : s1.addresses_len ≠ 0#usize)
      (len : Link.neighbours_len mem s1 = ok count)
      (place : Link.place_of mem s1 address = ok at_)
      (has : at_ ≠ count)
      (held : Link.held mem s1 at_ now = ok true)
      (due : Resolve4Due mem s now s1 := by assumption) : Resolve4Run s now address s1
  /-- No place: the link wakes when one frees. -/
  | full {s1 s' : Link M A N O N6 R6 D6 Ow OU} {count at_ : Usize} {freed next : U64}
      (group : Link.arp_group4 mem s address = ok false)
      (failed : Resolve4Open mem s1 now address)
      (addressed : s1.addresses_len ≠ 0#usize)
      (len : Link.neighbours_len mem s1 = ok count)
      (place : Link.place_of mem s1 address = ok at_)
      (lacks : at_ = count)
      (none : Link.place_for mem s1 now .Ours = ok count)
      (freedAt : Link.freed_at mem s1 = ok freed)
      (nextArp : Link.next_arp mem s1 = ok next)
      (ask : Link.ask_at mem { s1 with arp_due := next } freed = ok s')
      (due : Resolve4Due mem s now s1 := by assumption) :
      Resolve4Run s now address s'
  /-- A place taken: its tail. -/
  | taken {s1 s' : Link M A N O N6 R6 D6 Ow OU} {count at_ p : Usize}
      (group : Link.arp_group4 mem s address = ok false)
      (failed : Resolve4Open mem s1 now address)
      (addressed : s1.addresses_len ≠ 0#usize)
      (len : Link.neighbours_len mem s1 = ok count)
      (place : Link.place_of mem s1 address = ok at_)
      (spot : Resolve4Spot mem s1 now at_ count p)
      (tail : Resolve4Tail mem s1 address at_ count p s')
      (due : Resolve4Due mem s now s1 := by
        first
        | assumption
        | exact Resolve4Due.skip (by assumption)
        | (refine LinkEffect.resolve4Due_of_none_pending _ (by first | rfl | simp) fun n hn => ?_
           have h0 : n = fictionet_layer_link.NO_NEIGHBOUR := by solve_by_elim
           rw [h0]; simp [LinkEffect.isPending, LinkEffect.no_neighbour_eq])) :
      Resolve4Run s now address s'

/-- The translation's own test of `pendingAt`. -/
private theorem flag_eq (flagOf : Neighbour → Result Bool) (at_ count : Usize)
    (flag : ∀ before, flagOf before = ok (pendingAt at_ count before)) (before : Neighbour) :
    flagOf before = ok (pendingAt at_ count before) := flag before

private theorem start_eq (at_ count : Usize) (address : U32) (n : Neighbour) :
    (if at_ = count then (do let n2 ← emptied n; ok { n2 with address }) else ok n : Result Neighbour) =
      ok (startRow at_ count address n) := by
  unfold startRow
  split
  · rw [emptied_eq, Std.bind_ok]
  · rfl

private theorem round_eq (pending : Bool) (n : Neighbour) :
    (if pending then ok n else ok { n with kept := .Wanted, «until» := 0#u64, sent := 0#u8 } : Result Neighbour) =
      ok (roundRow pending n) := by
  cases pending <;> rfl

private theorem grown_resolve_eq (cur used1 : Usize) :
    (if used1 > cur then ok used1 else ok cur : Result Usize) = ok (grownUsed cur used1) := by
  unfold grownUsed
  split <;> rfl

/-- The write the tail makes, as the translation writes it. -/
private theorem write_of {s s' : Link M A N O N6 R6 D6 Ow OU} {address : U32} {at_ count p : Usize}
    {pending : Bool}
    (h : (do
      let i ← p + 1#usize
      let i1 ← if i > s.neighbours_used then ok i else ok s.neighbours_used
      let self1 ← Link.forget_neighbour_hint mem { s with neighbours_used := i1 } p
      let (s1, as_mut_back) ←
        mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut self1.neighbours
      let (n, index_mut_back) ← Slice.index_mut_usize s1 p
      let n1 ← if at_ = count then (do let n2 ← emptied n; ok { n2 with address }) else ok n
      let n2 ←
        if pending then ok n1 else ok { n1 with kept := .Wanted, «until» := 0#u64, sent := 0#u8 }
      let s2 := index_mut_back { n2 with want := .Yes, origin := .Ours }
      let t := as_mut_back s2
      let ready ← Link.ready_at mem { self1 with neighbours := t } p
      Link.ask_at mem { self1 with neighbours := t } ready) = ok s') :
    ∃ (used1 : Usize) (self1 : Link M A N O N6 R6 D6 Ow OU) (rowsMut : Slice Neighbour) (n : Neighbour)
      (back : Slice Neighbour → N) (put : Neighbour → Slice Neighbour) (ready : U64),
      p + 1#usize = ok used1 ∧
      Link.forget_neighbour_hint mem { s with neighbours_used := grownUsed s.neighbours_used used1 } p =
        ok self1 ∧
      mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut self1.neighbours =
        ok (rowsMut, back) ∧
      Slice.index_mut_usize rowsMut p = ok (n, put) ∧
      Link.ready_at mem { self1 with neighbours := back (put (lookupRow at_ count pending address n)) } p =
        ok ready ∧
      Link.ask_at mem { self1 with neighbours := back (put (lookupRow at_ count pending address n)) } ready =
        ok s' := by
  obtain ⟨used1, nextUsed, h⟩ := Library.bind_ok_inv h
  rw [grown_resolve_eq, Std.bind_ok] at h
  obtain ⟨self1, forget, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨rowsMut, back⟩, asMut, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨n, put⟩, write, h⟩ := Library.bind_ok_inv h
  obtain ⟨n1, start, h⟩ := Library.bind_ok_inv h
  rw [start_eq] at start
  cases Result.ok_injective start
  obtain ⟨n2, round, h⟩ := Library.bind_ok_inv h
  rw [round_eq] at round
  cases Result.ok_injective round
  obtain ⟨ready, readyAt, h⟩ := Library.bind_ok_inv h
  exact ⟨used1, self1, rowsMut, n, back, put, ready, nextUsed, forget, asMut, write, readyAt, h⟩

private theorem of_write {s s1 s' : Link M A N O N6 R6 D6 Ow OU} {address : U32} {at_ count p used1 : Usize}
    {pending : Bool} {rowsMut : Slice Neighbour} {n : Neighbour} {back : Slice Neighbour → N}
    {put : Neighbour → Slice Neighbour} {ready : U64}
    (nextUsed : p + 1#usize = ok used1)
    (forget : Link.forget_neighbour_hint mem
      { s with neighbours_used := grownUsed s.neighbours_used used1 } p = ok s1)
    (asMut : mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s1.neighbours =
      ok (rowsMut, back))
    (write : Slice.index_mut_usize rowsMut p = ok (n, put))
    (readyAt : Link.ready_at mem
      { s1 with neighbours := back (put (lookupRow at_ count pending address n)) } p = ok ready)
    (ask : Link.ask_at mem
      { s1 with neighbours := back (put (lookupRow at_ count pending address n)) } ready = ok s') :
    (do
      let i ← p + 1#usize
      let i1 ← if i > s.neighbours_used then ok i else ok s.neighbours_used
      let self1 ← Link.forget_neighbour_hint mem { s with neighbours_used := i1 } p
      let (s1, as_mut_back) ←
        mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut self1.neighbours
      let (n, index_mut_back) ← Slice.index_mut_usize s1 p
      let n1 ← if at_ = count then (do let n2 ← emptied n; ok { n2 with address }) else ok n
      let n2 ←
        if pending then ok n1 else ok { n1 with kept := .Wanted, «until» := 0#u64, sent := 0#u8 }
      let s2 := index_mut_back { n2 with want := .Yes, origin := .Ours }
      let t := as_mut_back s2
      let ready ← Link.ready_at mem { self1 with neighbours := t } p
      Link.ask_at mem { self1 with neighbours := t } ready) = ok s' := by
  rw [nextUsed, Std.bind_ok, grown_resolve_eq, Std.bind_ok, forget, Std.bind_ok]
  refine Library.bind_eq_ok.mpr ⟨_, asMut, ?_⟩
  refine Library.bind_eq_ok.mpr ⟨_, write, ?_⟩
  refine Library.bind_eq_ok.mpr ⟨_, start_eq at_ count address n, ?_⟩
  refine Library.bind_eq_ok.mpr ⟨_, round_eq pending _, ?_⟩
  exact Library.bind_eq_ok.mpr ⟨_, readyAt, ask⟩

/-- The tail, from its run in the translation (the place's test offered as
`flagOf`). -/
private theorem tail_of {s s' : Link M A N O N6 R6 D6 Ow OU} {address : U32} {at_ count p : Usize}
    (flagOf : Neighbour → Result Bool)
    (flag : ∀ before, flagOf before = ok (pendingAt at_ count before))
    (h : (do
      let rows ← mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours
      let before ← Slice.index_usize rows p
      let unresolved ← flagOf before
      if unresolved then do
        let i ← p + 1#usize
        let i1 ← if i > s.neighbours_used then ok i else ok s.neighbours_used
        let self1 ← Link.forget_neighbour_hint mem { s with neighbours_used := i1 } p
        let (s1, as_mut_back) ←
          mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut self1.neighbours
        let (n, index_mut_back) ← Slice.index_mut_usize s1 p
        let n1 ← if at_ = count then (do let n2 ← emptied n; ok { n2 with address }) else ok n
        let n2 ←
          if unresolved then ok n1 else ok { n1 with kept := .Wanted, «until» := 0#u64, sent := 0#u8 }
        let s2 := index_mut_back { n2 with want := .Yes, origin := .Ours }
        let t := as_mut_back s2
        let ready ← Link.ready_at mem { self1 with neighbours := t } p
        Link.ask_at mem { self1 with neighbours := t } ready
      else do
        let b3 ← Link.has_resolution_credit mem s false
        if b3 then do
          let i ← p + 1#usize
          let i1 ← if i > s.neighbours_used then ok i else ok s.neighbours_used
          let self1 ← Link.forget_neighbour_hint mem { s with neighbours_used := i1 } p
          let (s1, as_mut_back) ←
            mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut self1.neighbours
          let (n, index_mut_back) ← Slice.index_mut_usize s1 p
          let n1 ← if at_ = count then (do let n2 ← emptied n; ok { n2 with address }) else ok n
          let n2 ←
            if unresolved then ok n1 else ok { n1 with kept := .Wanted, «until» := 0#u64, sent := 0#u8 }
          let s2 := index_mut_back { n2 with want := .Yes, origin := .Ours }
          let t := as_mut_back s2
          let ready ← Link.ready_at mem { self1 with neighbours := t } p
          Link.ask_at mem { self1 with neighbours := t } ready
        else ok s) = ok s') :
    Resolve4Tail mem s address at_ count p s' := by
  obtain ⟨rows, asRef, h⟩ := Library.bind_ok_inv h
  obtain ⟨before, read, h⟩ := Library.bind_ok_inv h
  rw [flag_eq flagOf at_ count flag before, Std.bind_ok] at h
  by_cases pending : pendingAt at_ count before = true
  · rw [ite_eq_left (α := Result (Link M A N O N6 R6 D6 Ow OU)) pending] at h
    obtain ⟨used1, self1, rowsMut, n, back, put, ready, nextUsed, forget, asMut, write, readyAt, ask⟩ :=
      write_of mem h
    exact .write asRef read (by rw [pending]; exact .pending) nextUsed forget asMut write readyAt ask
  · rw [ite_eq_right (α := Result (Link M A N O N6 R6 D6 Ow OU)) pending] at h
    have settled : pendingAt at_ count before = false := by simpa using pending
    obtain ⟨hasCredit, credit, h⟩ := Library.bind_ok_inv h
    cases hasCredit with
    | true =>
      rw [ite_eq_left (α := Result (Link M A N O N6 R6 D6 Ow OU)) rfl] at h
      obtain ⟨used1, self1, rowsMut, n, back, put, ready, nextUsed, forget, asMut, write, readyAt, ask⟩ :=
        write_of mem h
      exact .write asRef read (by rw [settled]; exact .credit credit) nextUsed forget asMut write readyAt ask
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at h
      cases Result.ok_injective h
      exact .noCredit asRef read settled credit

private theorem of_tail {s s' : Link M A N O N6 R6 D6 Ow OU} {address : U32} {at_ count p : Usize}
    (flagOf : Neighbour → Result Bool)
    (flag : ∀ before, flagOf before = ok (pendingAt at_ count before))
    (run : Resolve4Tail mem s address at_ count p s') :
    (do
      let rows ← mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours
      let before ← Slice.index_usize rows p
      let unresolved ← flagOf before
      if unresolved then do
        let i ← p + 1#usize
        let i1 ← if i > s.neighbours_used then ok i else ok s.neighbours_used
        let self1 ← Link.forget_neighbour_hint mem { s with neighbours_used := i1 } p
        let (s1, as_mut_back) ←
          mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut self1.neighbours
        let (n, index_mut_back) ← Slice.index_mut_usize s1 p
        let n1 ← if at_ = count then (do let n2 ← emptied n; ok { n2 with address }) else ok n
        let n2 ←
          if unresolved then ok n1 else ok { n1 with kept := .Wanted, «until» := 0#u64, sent := 0#u8 }
        let s2 := index_mut_back { n2 with want := .Yes, origin := .Ours }
        let t := as_mut_back s2
        let ready ← Link.ready_at mem { self1 with neighbours := t } p
        Link.ask_at mem { self1 with neighbours := t } ready
      else do
        let b3 ← Link.has_resolution_credit mem s false
        if b3 then do
          let i ← p + 1#usize
          let i1 ← if i > s.neighbours_used then ok i else ok s.neighbours_used
          let self1 ← Link.forget_neighbour_hint mem { s with neighbours_used := i1 } p
          let (s1, as_mut_back) ←
            mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut self1.neighbours
          let (n, index_mut_back) ← Slice.index_mut_usize s1 p
          let n1 ← if at_ = count then (do let n2 ← emptied n; ok { n2 with address }) else ok n
          let n2 ←
            if unresolved then ok n1 else ok { n1 with kept := .Wanted, «until» := 0#u64, sent := 0#u8 }
          let s2 := index_mut_back { n2 with want := .Yes, origin := .Ours }
          let t := as_mut_back s2
          let ready ← Link.ready_at mem { self1 with neighbours := t } p
          Link.ask_at mem { self1 with neighbours := t } ready
        else ok s) = ok s' := by
  cases run with
  | write asRef read credit nextUsed forget asMut write readyAt ask =>
    rw [asRef, Std.bind_ok, read, Std.bind_ok, flag, Std.bind_ok]
    generalize pendingAt at_ count _ = p at credit readyAt ask ⊢
    cases credit with
    | pending =>
      rw [ite_eq_left (α := Result (Link M A N O N6 R6 D6 Ow OU)) rfl]
      exact of_write mem nextUsed forget asMut write readyAt ask
    | credit credit =>
      rw [ite_eq_right (α := Result (Link M A N O N6 R6 D6 Ow OU)) Bool.false_ne_true, credit, Std.bind_ok,
        ite_eq_left (α := Result (Link M A N O N6 R6 D6 Ow OU)) rfl]
      exact of_write mem nextUsed forget asMut write readyAt ask
  | noCredit asRef read settled credit =>
    rw [asRef, Std.bind_ok, read, Std.bind_ok, flag, Std.bind_ok, settled,
      ite_eq_right (α := Result (Link M A N O N6 R6 D6 Ow OU)) Bool.false_ne_true,
      credit, Std.bind_ok, ite_eq_right (α := Result (Link M A N O N6 R6 D6 Ow OU)) Bool.false_ne_true]

private theorem resolve4_to_run (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U32)
    (s' : Link M A N O N6 R6 D6 Ow OU) (h : Link.resolve4 mem s now address = ok s') :
    Resolve4Run mem s now address s' := by
  unfold Link.resolve4 at h
  obtain ⟨isGroup, group, h⟩ := Library.bind_ok_inv h
  cases isGroup with
  | true =>
    rw [ite_eq_left rfl] at h
    cases Result.ok_injective h
    exact .group group
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at h
  obtain ⟨s1, hdueStep, h⟩ := Library.bind_ok_inv h
  have hdue : Resolve4Due mem s now s1 := by
    by_cases hge : now ≥ s.arp_due
    · rw [ite_eq_left hge] at hdueStep
      exact .fail hge hdueStep
    · rw [ite_eq_right hge] at hdueStep
      cases Result.ok_injective hdueStep
      exact .skip hge
  obtain ⟨isFailed, failed, h⟩ := Library.bind_ok_inv h
  cases isFailed with
  | true =>
    rw [ite_eq_left rfl] at h
    cases Result.ok_injective h
    exact .failed group (.cooling failed) hdue
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at h
  rw [lift, Std.bind_ok] at h
  obtain ⟨isOwed, owes, h⟩ := Library.bind_ok_inv h
  cases isOwed with
  | true =>
    rw [ite_eq_left rfl] at h
    cases Result.ok_injective h
    exact .failed group (.owed failed owes) hdue
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at h
  replace failed : Resolve4Open mem s1 now address := ⟨failed, owes⟩
  by_cases unaddressed : s1.addresses_len = 0#usize
  · rw [ite_eq_left unaddressed] at h
    cases Result.ok_injective h
    exact .unaddressed group failed unaddressed hdue
  rw [ite_eq_right unaddressed] at h
  obtain ⟨count, len, h⟩ := Library.bind_ok_inv h
  obtain ⟨at_, place, h⟩ := Library.bind_ok_inv h
  by_cases lacks : at_ = count
  · rw [ite_eq_left lacks, ite_eq_left lacks] at h
    obtain ⟨p, offered, h⟩ := Library.bind_ok_inv h
    by_cases none : p = count
    · rw [ite_eq_left none] at h
      obtain ⟨freed, freedAt, h⟩ := Library.bind_ok_inv h
      obtain ⟨next, nextArp, h⟩ := Library.bind_ok_inv h
      rw [none] at offered
      exact .full group failed unaddressed len place lacks offered freedAt nextArp h hdue
    · rw [ite_eq_right none] at h
      exact .taken group failed unaddressed len place (.fresh lacks offered none)
        (tail_of mem _ (fun before => by unfold pendingAt; rw [ite_eq_left lacks, ite_eq_left lacks]) h) hdue
  · rw [ite_eq_right lacks] at h
    obtain ⟨isHeld, held, h⟩ := Library.bind_ok_inv h
    cases isHeld with
    | true =>
      rw [ite_eq_left rfl] at h
      cases Result.ok_injective h
      exact .held group failed unaddressed len place lacks held hdue
    | false =>
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right lacks] at h
      exact .taken group failed unaddressed len place (.own lacks held)
        (tail_of mem _ (fun before => by
          unfold pendingAt; rw [ite_eq_right lacks, ite_eq_right lacks]; exact pending_eq _) h) hdue

private theorem resolve4Due_eq {s s1 : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    (due : Resolve4Due mem s now s1) :
    (if now ≥ s.arp_due then Link.fail_due_arp mem s now else ok s) = ok s1 := by
  cases due with
  | skip early => rw [ite_eq_right early]
  | fail hge ran => rw [ite_eq_left hge, ran]

private theorem resolve4_of_run (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U32)
    (s' : Link M A N O N6 R6 D6 Ow OU) (run : Resolve4Run mem s now address s') :
    Link.resolve4 mem s now address = ok s' := by
  unfold Link.resolve4
  cases run with
  | group group => rw [group, Std.bind_ok, ite_eq_left rfl]
  | failed group failed due =>
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true, resolve4Due_eq mem due, Std.bind_ok]
    cases failed with
    | cooling failed => rw [failed, Std.bind_ok, ite_eq_left rfl]
    | owed cooled owes =>
      rw [cooled, Std.bind_ok, ite_eq_right Bool.false_ne_true, lift, Std.bind_ok, owes, Std.bind_ok, ite_eq_left rfl]
  | unaddressed group failed unaddressed due =>
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true, resolve4Due_eq mem due, Std.bind_ok,
      failed.cooled, Std.bind_ok,
      ite_eq_right Bool.false_ne_true, lift, Std.bind_ok, failed.told, Std.bind_ok, ite_eq_right Bool.false_ne_true,
      ite_eq_left unaddressed]
  | held group failed addressed len place has held due =>
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true, resolve4Due_eq mem due, Std.bind_ok,
      failed.cooled, Std.bind_ok,
      ite_eq_right Bool.false_ne_true, lift, Std.bind_ok, failed.told, Std.bind_ok, ite_eq_right Bool.false_ne_true,
      ite_eq_right addressed, len, Std.bind_ok, place, Std.bind_ok, ite_eq_right has, held, Std.bind_ok, ite_eq_left rfl]
  | full group failed addressed len place lacks none freedAt nextArp ask due =>
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true, resolve4Due_eq mem due, Std.bind_ok,
      failed.cooled, Std.bind_ok,
      ite_eq_right Bool.false_ne_true, lift, Std.bind_ok, failed.told, Std.bind_ok, ite_eq_right Bool.false_ne_true,
      ite_eq_right addressed, len, Std.bind_ok, place, Std.bind_ok, ite_eq_left lacks, ite_eq_left lacks, none,
      Std.bind_ok, ite_eq_left rfl, freedAt, Std.bind_ok, nextArp, Std.bind_ok, ask]
  | taken group failed addressed len place spot tail due =>
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true, resolve4Due_eq mem due, Std.bind_ok,
      failed.cooled, Std.bind_ok,
      ite_eq_right Bool.false_ne_true, lift, Std.bind_ok, failed.told, Std.bind_ok, ite_eq_right Bool.false_ne_true,
      ite_eq_right addressed, len, Std.bind_ok, place, Std.bind_ok]
    cases spot with
    | fresh lacks offered room =>
      rw [ite_eq_left lacks, ite_eq_left lacks, offered, Std.bind_ok, ite_eq_right room]
      exact of_tail mem _ (fun before => by unfold pendingAt; rw [ite_eq_left lacks, ite_eq_left lacks]) tail
    | own has notHeld =>
      rw [ite_eq_right has, notHeld, Std.bind_ok, ite_eq_right Bool.false_ne_true, ite_eq_right has]
      exact of_tail mem _ (fun before => by
        unfold pendingAt; rw [ite_eq_right has, ite_eq_right has]; exact pending_eq _) tail

theorem resolve4_effect (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U32)
    (s' : Link M A N O N6 R6 D6 Ow OU) :
    Link.resolve4 mem s now address = ok s' ↔ Resolve4Run mem s now address s' :=
  ⟨resolve4_to_run mem s now address s', resolve4_of_run mem s now address s'⟩

end LinkEffect
