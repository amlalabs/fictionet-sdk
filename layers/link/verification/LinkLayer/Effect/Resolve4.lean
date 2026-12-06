import ReceiveBufferProofs
import LinkLayer.Effect.WhenReadyAt
import Library

/-! # `Link::resolve4`, the one place proofs read it

`resolve4` resolves the IPv4 neighbour `address` at `now` (RFC 826, "Packet
Generation"). An IPv4 group address, or one whose resolution failed and is
cooling down, changes nothing. With no IPv4 address to ask from, the link
only wakes when the period counted from `unheld_since` ends. Otherwise a
held address changes nothing; an address with no place takes a free one
(`Link::free_place`), and with none the link wakes when one frees
(`Link::freed_at`). The place then holds the address unresolved with a
request wanted, unless a new round would exceed the resolution credit
(`Link::has_resolution_credit`), and the link wakes when the request may go
(`Link::ready_at`, `Link::ask_at`).

`resolve4_effect` states a run as `Resolve4Run`; the part the translation
repeats for each place is `Resolve4Tail`. It is the only proof that unfolds
`Link.resolve4`. `pendingAt` is whether the place already resolves the
address, and `lookupRow` the row written. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkLayerState

variable {M A N O N6 R6 Ow : Type} (mem : memory.Memory M A N O N6 R6 Ow)

/-- Whether the place, the address's own (`at_ ≠ count`), already resolves
it. -/
def pendingAt (at_ count : Usize) (before : Neighbour) : Bool :=
  if at_ = count then false
  else match before.kept with
    | .Empty => false
    | .Unresolved => true
    | .Resolved => false

/-- The row a lookup starts from: a new one for the address in a fresh
place, the place's own while it resolves, else the place's with its count
of requests reset. -/
def startRow (at_ count : Usize) (pending : Bool) (address : U32) (n : Neighbour) : Neighbour :=
  if at_ = count then { NO_NEIGHBOUR with address }
  else if pending then n
  else { n with sent := 0#u8 }

/-- The row a lookup writes: unresolved, with a request wanted. -/
def lookupRow (at_ count : Usize) (pending : Bool) (address : U32) (n : Neighbour) : Neighbour :=
  { startRow at_ count pending address n with kept := Kept.Unresolved, want := Want.Yes }

/-- The credit a new round needs: none while the place resolves already. -/
inductive Resolve4Credit (s : Link M A N O N6 R6 Ow) : Bool → Prop
  | pending : Resolve4Credit s true
  | credit (credit : Link.has_resolution_credit mem s false = ok true) : Resolve4Credit s false

/-- What `resolve4` does at the place `p` it takes (`at_` is the address's
own, `count` for none): the row written and the wake asked for, or nothing
when a new round has no credit. -/
inductive Resolve4Tail (s : Link M A N O N6 R6 Ow) (address : U32) (at_ count p : Usize) :
    Link M A N O N6 R6 Ow → Prop
  | write {rows rowsMut : Slice Neighbour} {before n : Neighbour} {back : Slice Neighbour → N}
      {put : Neighbour → Slice Neighbour} {ready : U64} {s' : Link M A N O N6 R6 Ow}
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
      (read : Slice.index_usize rows p = ok before)
      (credit : Resolve4Credit mem s (pendingAt at_ count before))
      (asMut : mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours =
        ok (rowsMut, back))
      (write : Slice.index_mut_usize rowsMut p = ok (n, put))
      (readyAt : Link.ready_at mem
        { s with neighbours := back (put (lookupRow at_ count (pendingAt at_ count before) address n)) }
        p = ok ready)
      (ask : Link.ask_at mem
        { s with neighbours := back (put (lookupRow at_ count (pendingAt at_ count before) address n)) }
        ready = ok s') :
      Resolve4Tail s address at_ count p s'
  | noCredit {rows : Slice Neighbour} {before : Neighbour}
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
      (read : Slice.index_usize rows p = ok before)
      (settled : pendingAt at_ count before = false)
      (credit : Link.has_resolution_credit mem s false = ok false) :
      Resolve4Tail s address at_ count p s

/-- The place a lookup takes: a free one for an address with no place, else
the address's own while it is not held. -/
inductive Resolve4Spot (s : Link M A N O N6 R6 Ow) (now : U64) (at_ count : Usize) : Usize → Prop
  | fresh {p : Usize} (lacks : at_ = count) (free : Link.free_place mem s now = ok p)
      (room : p ≠ count) : Resolve4Spot s now at_ count p
  | own (has : at_ ≠ count) (unheld : Link.held mem s at_ now = ok false) :
      Resolve4Spot s now at_ count at_

/-- The effect relation of `Link::resolve4`, one constructor per outcome. -/
inductive Resolve4Run (s : Link M A N O N6 R6 Ow) (now : U64) (address : U32) :
    Link M A N O N6 R6 Ow → Prop
  /-- An IPv4 group address: nothing. -/
  | group (group : Link.arp_group4 mem s address = ok true) : Resolve4Run s now address s
  /-- Its resolution failed and cools down: nothing. -/
  | failed (group : Link.arp_group4 mem s address = ok false)
      (failed : Link.failed4 mem s now address = ok true) : Resolve4Run s now address s
  /-- No IPv4 address, while the period counted from `unheld_since` runs:
  the link wakes when it ends. -/
  | heldBack {s' : Link M A N O N6 R6 Ow}
      (group : Link.arp_group4 mem s address = ok false)
      (failed : Link.failed4 mem s now address = ok false)
      (unaddressed : s.addresses_len = 0#usize)
      (unheld : Link.unheld_live mem s now = ok true)
      (ask : Link.ask_at mem s (whenReadyAt s.unheld_since s.keep_ms) = ok s') :
      Resolve4Run s now address s'
  /-- No IPv4 address, and no such period: nothing. -/
  | unaddressed (group : Link.arp_group4 mem s address = ok false)
      (failed : Link.failed4 mem s now address = ok false)
      (unaddressed : s.addresses_len = 0#usize)
      (unheld : Link.unheld_live mem s now = ok false) : Resolve4Run s now address s
  /-- The address is held: nothing. -/
  | held {count at_ : Usize}
      (group : Link.arp_group4 mem s address = ok false)
      (failed : Link.failed4 mem s now address = ok false)
      (addressed : s.addresses_len ≠ 0#usize)
      (len : Link.neighbours_len mem s = ok count)
      (place : Link.place_of mem s address = ok at_)
      (has : at_ ≠ count)
      (held : Link.held mem s at_ now = ok true) : Resolve4Run s now address s
  /-- No place: the link wakes when one frees. -/
  | full {count at_ : Usize} {freed next : U64} {s' : Link M A N O N6 R6 Ow}
      (group : Link.arp_group4 mem s address = ok false)
      (failed : Link.failed4 mem s now address = ok false)
      (addressed : s.addresses_len ≠ 0#usize)
      (len : Link.neighbours_len mem s = ok count)
      (place : Link.place_of mem s address = ok at_)
      (lacks : at_ = count)
      (free : Link.free_place mem s now = ok count)
      (freedAt : Link.freed_at mem s = ok freed)
      (nextArp : Link.next_arp mem s = ok next)
      (ask : Link.ask_at mem { s with arp_due := next } freed = ok s') :
      Resolve4Run s now address s'
  /-- A place taken: its tail. -/
  | taken {count at_ p : Usize} {s' : Link M A N O N6 R6 Ow}
      (group : Link.arp_group4 mem s address = ok false)
      (failed : Link.failed4 mem s now address = ok false)
      (addressed : s.addresses_len ≠ 0#usize)
      (len : Link.neighbours_len mem s = ok count)
      (place : Link.place_of mem s address = ok at_)
      (spot : Resolve4Spot mem s now at_ count p)
      (tail : Resolve4Tail mem s address at_ count p s') :
      Resolve4Run s now address s'

/-- The translation's own test of `pendingAt`. -/
private theorem flag_eq (flagOf : Neighbour → Result Bool) (at_ count : Usize)
    (flag : ∀ before, flagOf before = ok (pendingAt at_ count before)) (before : Neighbour) :
    flagOf before = ok (pendingAt at_ count before) := flag before

private theorem start_eq (at_ count : Usize) (pending : Bool) (address : U32) (n : Neighbour) :
    (if at_ = count then ok { NO_NEIGHBOUR with address }
      else if pending then ok n else ok { n with sent := 0#u8 } : Result Neighbour) =
      ok (startRow at_ count pending address n) := by
  unfold startRow
  split
  · rfl
  · split <;> rfl

/-- The write the tail makes, as the translation writes it. -/
private theorem write_of {s s' : Link M A N O N6 R6 Ow} {address : U32} {at_ count p : Usize}
    {pending : Bool}
    (h : (do
      let (s1, as_mut_back) ←
        mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours
      let (n, index_mut_back) ← Slice.index_mut_usize s1 p
      let n1 ←
        if at_ = count then ok { NO_NEIGHBOUR with address }
        else if pending then ok n else ok { n with sent := 0#u8 }
      let s2 := index_mut_back { n1 with kept := Kept.Unresolved, want := Want.Yes }
      let t := as_mut_back s2
      let ready ← Link.ready_at mem { s with neighbours := t } p
      Link.ask_at mem { s with neighbours := t } ready) = ok s') :
    ∃ (rowsMut : Slice Neighbour) (n : Neighbour) (back : Slice Neighbour → N)
      (put : Neighbour → Slice Neighbour) (ready : U64),
      mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours =
        ok (rowsMut, back) ∧
      Slice.index_mut_usize rowsMut p = ok (n, put) ∧
      Link.ready_at mem { s with neighbours := back (put (lookupRow at_ count pending address n)) } p =
        ok ready ∧
      Link.ask_at mem { s with neighbours := back (put (lookupRow at_ count pending address n)) } ready =
        ok s' := by
  obtain ⟨⟨rowsMut, back⟩, asMut, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨⟨n, put⟩, write, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨n1, start, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  rw [start_eq] at start
  cases Result.ok_injective start
  obtain ⟨ready, readyAt, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  exact ⟨rowsMut, n, back, put, ready, asMut, write, readyAt, h⟩

private theorem of_write {s s' : Link M A N O N6 R6 Ow} {address : U32} {at_ count p : Usize}
    {pending : Bool} {rowsMut : Slice Neighbour} {n : Neighbour} {back : Slice Neighbour → N}
    {put : Neighbour → Slice Neighbour} {ready : U64}
    (asMut : mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours =
      ok (rowsMut, back))
    (write : Slice.index_mut_usize rowsMut p = ok (n, put))
    (readyAt : Link.ready_at mem
      { s with neighbours := back (put (lookupRow at_ count pending address n)) } p = ok ready)
    (ask : Link.ask_at mem
      { s with neighbours := back (put (lookupRow at_ count pending address n)) } ready = ok s') :
    (do
      let (s1, as_mut_back) ←
        mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours
      let (n, index_mut_back) ← Slice.index_mut_usize s1 p
      let n1 ←
        if at_ = count then ok { NO_NEIGHBOUR with address }
        else if pending then ok n else ok { n with sent := 0#u8 }
      let s2 := index_mut_back { n1 with kept := Kept.Unresolved, want := Want.Yes }
      let t := as_mut_back s2
      let ready ← Link.ready_at mem { s with neighbours := t } p
      Link.ask_at mem { s with neighbours := t } ready) = ok s' := by
  refine Library.bind_eq_ok.mpr ⟨_, asMut, ?_⟩
  refine Library.bind_eq_ok.mpr ⟨_, write, ?_⟩
  refine Library.bind_eq_ok.mpr ⟨_, start_eq at_ count pending address n, ?_⟩
  exact Library.bind_eq_ok.mpr ⟨_, readyAt, ask⟩

/-- The tail, from its run in the translation (the place's test given as
`flagOf`). -/
private theorem tail_of {s s' : Link M A N O N6 R6 Ow} {address : U32} {at_ count p : Usize}
    (flagOf : Neighbour → Result Bool)
    (flag : ∀ before, flagOf before = ok (pendingAt at_ count before))
    (h : (do
      let rows ← mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours
      let before ← Slice.index_usize rows p
      let unresolved ← flagOf before
      if unresolved then do
        let (s1, as_mut_back) ←
          mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours
        let (n, index_mut_back) ← Slice.index_mut_usize s1 p
        let n1 ←
          if at_ = count then ok { NO_NEIGHBOUR with address }
          else if unresolved then ok n else ok { n with sent := 0#u8 }
        let s2 := index_mut_back { n1 with kept := Kept.Unresolved, want := Want.Yes }
        let t := as_mut_back s2
        let ready ← Link.ready_at mem { s with neighbours := t } p
        Link.ask_at mem { s with neighbours := t } ready
      else do
        let b3 ← Link.has_resolution_credit mem s false
        if b3 then do
          let (s1, as_mut_back) ←
            mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours
          let (n, index_mut_back) ← Slice.index_mut_usize s1 p
          let n1 ←
            if at_ = count then ok { NO_NEIGHBOUR with address }
            else if unresolved then ok n else ok { n with sent := 0#u8 }
          let s2 := index_mut_back { n1 with kept := Kept.Unresolved, want := Want.Yes }
          let t := as_mut_back s2
          let ready ← Link.ready_at mem { s with neighbours := t } p
          Link.ask_at mem { s with neighbours := t } ready
        else ok s) = ok s') :
    Resolve4Tail mem s address at_ count p s' := by
  obtain ⟨rows, asRef, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨before, read, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  rw [flag_eq flagOf at_ count flag before, Std.bind_ok] at h
  by_cases pending : pendingAt at_ count before = true
  · rw [ite_eq_left (α := Result (Link M A N O N6 R6 Ow)) pending] at h
    obtain ⟨rowsMut, n, back, put, ready, asMut, write, readyAt, ask⟩ := write_of mem h
    exact .write asRef read (by rw [pending]; exact .pending) asMut write readyAt ask
  · rw [ite_eq_right (α := Result (Link M A N O N6 R6 Ow)) pending] at h
    have settled : pendingAt at_ count before = false := by simpa using pending
    obtain ⟨hasCredit, credit, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    cases hasCredit with
    | true =>
      rw [ite_eq_left (α := Result (Link M A N O N6 R6 Ow)) rfl] at h
      obtain ⟨rowsMut, n, back, put, ready, asMut, write, readyAt, ask⟩ := write_of mem h
      exact .write asRef read (by rw [settled]; exact .credit credit) asMut write readyAt ask
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at h
      cases Result.ok_injective h
      exact .noCredit asRef read settled credit

private theorem of_tail {s s' : Link M A N O N6 R6 Ow} {address : U32} {at_ count p : Usize}
    (flagOf : Neighbour → Result Bool)
    (flag : ∀ before, flagOf before = ok (pendingAt at_ count before))
    (run : Resolve4Tail mem s address at_ count p s') :
    (do
      let rows ← mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours
      let before ← Slice.index_usize rows p
      let unresolved ← flagOf before
      if unresolved then do
        let (s1, as_mut_back) ←
          mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours
        let (n, index_mut_back) ← Slice.index_mut_usize s1 p
        let n1 ←
          if at_ = count then ok { NO_NEIGHBOUR with address }
          else if unresolved then ok n else ok { n with sent := 0#u8 }
        let s2 := index_mut_back { n1 with kept := Kept.Unresolved, want := Want.Yes }
        let t := as_mut_back s2
        let ready ← Link.ready_at mem { s with neighbours := t } p
        Link.ask_at mem { s with neighbours := t } ready
      else do
        let b3 ← Link.has_resolution_credit mem s false
        if b3 then do
          let (s1, as_mut_back) ←
            mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours
          let (n, index_mut_back) ← Slice.index_mut_usize s1 p
          let n1 ←
            if at_ = count then ok { NO_NEIGHBOUR with address }
            else if unresolved then ok n else ok { n with sent := 0#u8 }
          let s2 := index_mut_back { n1 with kept := Kept.Unresolved, want := Want.Yes }
          let t := as_mut_back s2
          let ready ← Link.ready_at mem { s with neighbours := t } p
          Link.ask_at mem { s with neighbours := t } ready
        else ok s) = ok s' := by
  cases run with
  | write asRef read credit asMut write readyAt ask =>
    rw [asRef, Std.bind_ok, read, Std.bind_ok, flag, Std.bind_ok]
    generalize pendingAt at_ count _ = p at credit readyAt ask ⊢
    cases credit with
    | pending =>
      rw [ite_eq_left (α := Result (Link M A N O N6 R6 Ow)) rfl]
      exact of_write mem asMut write readyAt ask
    | credit credit =>
      rw [ite_eq_right (α := Result (Link M A N O N6 R6 Ow)) Bool.false_ne_true, credit, Std.bind_ok,
        ite_eq_left (α := Result (Link M A N O N6 R6 Ow)) rfl]
      exact of_write mem asMut write readyAt ask
  | noCredit asRef read settled credit =>
    rw [asRef, Std.bind_ok, read, Std.bind_ok, flag, Std.bind_ok, settled,
      ite_eq_right (α := Result (Link M A N O N6 R6 Ow)) Bool.false_ne_true,
      credit, Std.bind_ok, ite_eq_right (α := Result (Link M A N O N6 R6 Ow)) Bool.false_ne_true]

private theorem resolve4_to_run (s : Link M A N O N6 R6 Ow) (now : U64) (address : U32)
    (s' : Link M A N O N6 R6 Ow) (h : Link.resolve4 mem s now address = ok s') :
    Resolve4Run mem s now address s' := by
  unfold Link.resolve4 at h
  obtain ⟨isGroup, group, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  cases isGroup with
  | true =>
    rw [ite_eq_left rfl] at h
    cases Result.ok_injective h
    exact .group group
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at h
  obtain ⟨isFailed, failed, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  cases isFailed with
  | true =>
    rw [ite_eq_left rfl] at h
    cases Result.ok_injective h
    exact .failed group failed
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at h
  by_cases unaddressed : s.addresses_len = 0#usize
  · rw [ite_eq_left unaddressed] at h
    obtain ⟨live, unheld, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    cases live with
    | true =>
      rw [ite_eq_left rfl, when_ready_at_eq, Std.bind_ok] at h
      exact .heldBack group failed unaddressed unheld h
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at h
      cases Result.ok_injective h
      exact .unaddressed group failed unaddressed unheld
  rw [ite_eq_right unaddressed] at h
  obtain ⟨count, len, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨at_, place, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  by_cases lacks : at_ = count
  · rw [ite_eq_left lacks, ite_eq_left lacks] at h
    obtain ⟨p, free, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    by_cases none : p = count
    · rw [ite_eq_left none] at h
      obtain ⟨freed, freedAt, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨next, nextArp, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      rw [none] at free
      exact .full group failed unaddressed len place lacks free freedAt nextArp h
    · rw [ite_eq_right none] at h
      exact .taken group failed unaddressed len place (.fresh lacks free none)
        (tail_of mem _ (fun before => by unfold pendingAt; rw [ite_eq_left lacks, ite_eq_left lacks]) h)
  · rw [ite_eq_right lacks] at h
    obtain ⟨isHeld, held, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    cases isHeld with
    | true =>
      rw [ite_eq_left rfl] at h
      cases Result.ok_injective h
      exact .held group failed unaddressed len place lacks held
    | false =>
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right lacks] at h
      exact .taken group failed unaddressed len place (.own lacks held)
        (tail_of mem _ (fun before => by
          unfold pendingAt; rw [ite_eq_right lacks, ite_eq_right lacks]; cases before.kept <;> rfl) h)

private theorem resolve4_of_run (s : Link M A N O N6 R6 Ow) (now : U64) (address : U32)
    (s' : Link M A N O N6 R6 Ow) (run : Resolve4Run mem s now address s') :
    Link.resolve4 mem s now address = ok s' := by
  unfold Link.resolve4
  cases run with
  | group group => rw [group, Std.bind_ok, ite_eq_left rfl]
  | failed group failed =>
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true, failed, Std.bind_ok, ite_eq_left rfl]
  | heldBack group failed unaddressed unheld ask =>
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true, failed, Std.bind_ok, ite_eq_right Bool.false_ne_true,
      ite_eq_left unaddressed, unheld, Std.bind_ok, ite_eq_left rfl, when_ready_at_eq, Std.bind_ok, ask]
  | unaddressed group failed unaddressed unheld =>
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true, failed, Std.bind_ok, ite_eq_right Bool.false_ne_true,
      ite_eq_left unaddressed, unheld, Std.bind_ok, ite_eq_right Bool.false_ne_true]
  | held group failed addressed len place has held =>
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true, failed, Std.bind_ok, ite_eq_right Bool.false_ne_true,
      ite_eq_right addressed, len, Std.bind_ok, place, Std.bind_ok, ite_eq_right has, held, Std.bind_ok, ite_eq_left rfl]
  | full group failed addressed len place lacks free freedAt nextArp ask =>
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true, failed, Std.bind_ok, ite_eq_right Bool.false_ne_true,
      ite_eq_right addressed, len, Std.bind_ok, place, Std.bind_ok, ite_eq_left lacks, ite_eq_left lacks, free,
      Std.bind_ok, ite_eq_left rfl, freedAt, Std.bind_ok, nextArp, Std.bind_ok, ask]
  | taken group failed addressed len place spot tail =>
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true, failed, Std.bind_ok, ite_eq_right Bool.false_ne_true,
      ite_eq_right addressed, len, Std.bind_ok, place, Std.bind_ok]
    cases spot with
    | fresh lacks free room =>
      rw [ite_eq_left lacks, ite_eq_left lacks, free, Std.bind_ok, ite_eq_right room]
      exact of_tail mem _ (fun before => by unfold pendingAt; rw [ite_eq_left lacks, ite_eq_left lacks]) tail
    | own has unheld =>
      rw [ite_eq_right has, unheld, Std.bind_ok, ite_eq_right Bool.false_ne_true, ite_eq_right has]
      exact of_tail mem _ (fun before => by
        unfold pendingAt; rw [ite_eq_right has, ite_eq_right has]; cases before.kept <;> rfl) tail

theorem resolve4_effect (s : Link M A N O N6 R6 Ow) (now : U64) (address : U32)
    (s' : Link M A N O N6 R6 Ow) :
    Link.resolve4 mem s now address = ok s' ↔ Resolve4Run mem s now address s' :=
  ⟨resolve4_to_run mem s now address s', resolve4_of_run mem s now address s'⟩

end LinkEffect
