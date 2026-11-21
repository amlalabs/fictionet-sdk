module
public import FictionetCore
@[expose] public section

/-! The demux, going up: where one item goes.

The theorems are over the translation of `core/src/stack/demux.rs`, for
three routes in a tuple with the number as a const generic:
`Demux<(On<NA, MA>, On<NB, MB>, On<NC, MC>)>`. The three upper machines, the
lower machine's items and the source the demux reads are arbitrary.

A route reads its items through a gate. A gate with the item's number shows
the item (`gate_shows`). A gate with another number shows nothing, and a
`discard` or a `next` through it changes nothing (`gate_hides`).

`claimed_first`, `claimed_second` and `claimed_third`: the lower machine
shows an item whose number is the number of one route, and that route has
room. Then that route is stepped on the gate that shows the item. When that
step takes the item, the demux drops it from the lower machine. The other
two routes are not stepped, and the demux holds no new notice.

`unclaimed`: the lower machine shows an item whose number is the number of
no route. Then the demux drops it from the lower machine and holds its
number, and the next item the demux gives down is `Unclaimed` with that
number (`unclaimed_given`). -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines.Demux

variable {P S : Type} (rt : stack.demux.Routed P) (src : Source S (stack.Up P))

/-- A gate shows the item its source shows when the item carries the
gate's number. -/
theorem gate_shows {s : S} {item : P} {p : U8}
    (hf : src.front s = ok (some item)) (hp : rt.protocol item = ok p) :
    (stack.demux.Gate.Insts.Fictionet_coreSourceUp rt src).front
      { number := p, inputs := s, taken := false } = ok (some item) := by
  simp [stack.demux.Gate.Insts.Fictionet_coreSourceUp.front, hf, hp]

/-- A gate with another number than the item's shows nothing, and a
`discard` or a `next` through it changes nothing: the item is not marked
taken. -/
theorem gate_hides {s : S} {item : P} {p n : U8}
    (hf : src.front s = ok (some item)) (hp : rt.protocol item = ok p) (hn : n ≠ p) :
    let gate : stack.demux.Gate S := { number := n, inputs := s, taken := false }
    (stack.demux.Gate.Insts.Fictionet_coreSourceUp rt src).front gate = ok none ∧
    (stack.demux.Gate.Insts.Fictionet_coreSourceUp rt src).discard gate = ok gate ∧
    (stack.demux.Gate.Insts.Fictionet_coreSourceUp rt src).next gate = ok (none, gate) := by
  have hn' : ¬ p = n := fun e => hn e.symm
  simp [stack.demux.Gate.Insts.Fictionet_coreSourceUp.front,
    stack.demux.Gate.Insts.Fictionet_coreSourceUp.discard,
    stack.demux.Gate.Insts.Fictionet_coreSourceUp.next, stack.demux.shows, stack.demux.carried,
    hf, hp, hn']

section Offer

variable {M : Type} (sm : SM M (stack.Up P)) (rm : Room M (stack.Up P)) (wk : Wake M)

/-- The route whose number the item carries, with room: it is stepped on
its gate. If the step marked the item taken, the item is dropped from the
source; if not, the source is as it was. -/
theorem offer_claimed {m m' : M} {now : Time} {s : S} {p : U8} {w r : Option Time}
    {g' : stack.demux.Gate S}
    (hw : wk.wake m = ok w) (hr : rm.room m = ok true)
    (hs : sm.step (stack.demux.Gate.Insts.Fictionet_coreSourceUp rt src) m now
      { number := p, inputs := s, taken := false } = ok (r, m', g')) :
    stack.demux.offer rt sm rm wk src p m now (some p) s =
      (if g'.taken then do
          let s' ← src.discard s
          ok (({ claimed := true, did := decide (r = some now) } : stack.demux.Pass), m', s')
        else ok ({ claimed := true, did := decide (r = some now) }, m', s)) := by
  cases w <;> cases r <;> simp [stack.demux.offer, Time.due, stack.busy, hw, hr, hs]

/-- A route with another number than the item's, with no work of its own
waiting: it is not stepped, and the source is as it was. -/
theorem offer_unclaimed {m : M} {now : Time} {s : S} {p n : U8} {w : Option Time} {b : Bool}
    (hn : n ≠ p) (hw : wk.wake m = ok w) (hd : Time.due w now = ok false)
    (hr : rm.room m = ok b) :
    stack.demux.offer rt sm rm wk src n m now (some p) s =
      ok ({ claimed := false, did := false }, m, s) := by
  have hn' : ¬ p = n := fun e => hn e.symm
  simp [stack.demux.offer, hw, hd, hr, hn']

end Offer

section Three

variable {MA MB MC : Type} (NA NB NC : U8)
variable (smA : SM MA (stack.Up P)) (rmA : Room MA (stack.Up P)) (wkA : Wake MA)
variable (smB : SM MB (stack.Up P)) (rmB : Room MB (stack.Up P)) (wkB : Wake MB)
variable (smC : SM MC (stack.Up P)) (rmC : Room MC (stack.Up P)) (wkC : Wake MC)

/-- The step from below of `Demux<(On<NA, MA>, On<NB, MB>, On<NC, MC>)>`,
as translated. -/
abbrev step (d : stack.demux.Demux
      (stack.demux.On MA NA × stack.demux.On MB NB × stack.demux.On MC NC))
    (now : Time) (s : S) :=
  stack.demux.Demux.Insts.Fictionet_coreSMUp.step rt
    (TupleABC.Insts.Fictionet_coreStackDemuxAscend
      (stack.demux.On.Insts.Fictionet_coreStackDemuxAscend NA rt smA rmA wkA)
      (stack.demux.On.Insts.Fictionet_coreStackDemuxAscend NB rt smB rmB wkB)
      (stack.demux.On.Insts.Fictionet_coreStackDemuxAscend NC rt smC rmC wkC))
    (TupleABC.Insts.Fictionet_coreWake
      (stack.demux.On.Insts.Fictionet_coreWake NA wkA)
      (stack.demux.On.Insts.Fictionet_coreWake NB wkB)
      (stack.demux.On.Insts.Fictionet_coreWake NC wkC))
    src d now s

variable {ma : MA} {mb : MB} {mc : MC} {now : Time} {s s' : S} {item : P}
variable {notice : Option U8} {turn : Usize} {wa wb wc : Option Time} {ra rb rc : Bool}

/-- The item carries the first route's number, and that route has room. The
first route is stepped on the gate that shows the item, and takes it. The
item is then dropped from the lower machine. The other two routes, and the
notice, are as they were. -/
theorem claimed_first {ma' : MA} {g' : stack.demux.Gate S}
    (hf : src.front s = ok (some item)) (hp : rt.protocol item = ok NA)
    (hb : NB ≠ NA) (hc : NC ≠ NA)
    (hwa : wkA.wake ma = ok wa) (hra : rmA.room ma = ok true)
    (hwb : wkB.wake mb = ok wb) (hdb : Time.due wb now = ok false) (hrb : rmB.room mb = ok rb)
    (hwc : wkC.wake mc = ok wc) (hdc : Time.due wc now = ok false) (hrc : rmC.room mc = ok rc)
    (hs : smA.step (stack.demux.Gate.Insts.Fictionet_coreSourceUp rt src) ma now
      { number := NA, inputs := s, taken := false } = ok (some now, ma', g'))
    (ht : g'.taken = true) (hd : src.discard s = ok s') :
    step rt src NA NB NC smA rmA wkA smB rmB wkB smC rmC wkC
        { routes := (ma, mb, mc), notice, turn } now s =
      ok (some now, { routes := (ma', mb, mc), notice, turn }, s') := by
  have eA := offer_claimed rt src smA rmA wkA hwa hra hs
  have eB := offer_unclaimed rt src smB rmB wkB (s := s') hb hwb hdb hrb
  have eC := offer_unclaimed rt src smC rmC wkC (s := s') hc hwc hdc hrc
  simp [step, stack.demux.Demux.Insts.Fictionet_coreSMUp.step, stack.demux.carried,
    TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer,
    stack.demux.On.Insts.Fictionet_coreStackDemuxAscend.offer, stack.demux.Pass.or,
    hf, hp, eA, eB, eC, ht, hd]

/-- The same for the second route. -/
theorem claimed_second {mb' : MB} {g' : stack.demux.Gate S}
    (hf : src.front s = ok (some item)) (hp : rt.protocol item = ok NB)
    (ha : NA ≠ NB) (hc : NC ≠ NB)
    (hwa : wkA.wake ma = ok wa) (hda : Time.due wa now = ok false) (hra : rmA.room ma = ok ra)
    (hwb : wkB.wake mb = ok wb) (hrb : rmB.room mb = ok true)
    (hwc : wkC.wake mc = ok wc) (hdc : Time.due wc now = ok false) (hrc : rmC.room mc = ok rc)
    (hs : smB.step (stack.demux.Gate.Insts.Fictionet_coreSourceUp rt src) mb now
      { number := NB, inputs := s, taken := false } = ok (some now, mb', g'))
    (ht : g'.taken = true) (hd : src.discard s = ok s') :
    step rt src NA NB NC smA rmA wkA smB rmB wkB smC rmC wkC
        { routes := (ma, mb, mc), notice, turn } now s =
      ok (some now, { routes := (ma, mb', mc), notice, turn }, s') := by
  have eA := offer_unclaimed rt src smA rmA wkA (s := s) ha hwa hda hra
  have eB := offer_claimed rt src smB rmB wkB hwb hrb hs
  have eC := offer_unclaimed rt src smC rmC wkC (s := s') hc hwc hdc hrc
  simp [step, stack.demux.Demux.Insts.Fictionet_coreSMUp.step, stack.demux.carried,
    TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer,
    stack.demux.On.Insts.Fictionet_coreStackDemuxAscend.offer, stack.demux.Pass.or,
    hf, hp, eA, eB, eC, ht, hd]

/-- The same for the third route. -/
theorem claimed_third {mc' : MC} {g' : stack.demux.Gate S}
    (hf : src.front s = ok (some item)) (hp : rt.protocol item = ok NC)
    (ha : NA ≠ NC) (hb : NB ≠ NC)
    (hwa : wkA.wake ma = ok wa) (hda : Time.due wa now = ok false) (hra : rmA.room ma = ok ra)
    (hwb : wkB.wake mb = ok wb) (hdb : Time.due wb now = ok false) (hrb : rmB.room mb = ok rb)
    (hwc : wkC.wake mc = ok wc) (hrc : rmC.room mc = ok true)
    (hs : smC.step (stack.demux.Gate.Insts.Fictionet_coreSourceUp rt src) mc now
      { number := NC, inputs := s, taken := false } = ok (some now, mc', g'))
    (ht : g'.taken = true) (hd : src.discard s = ok s') :
    step rt src NA NB NC smA rmA wkA smB rmB wkB smC rmC wkC
        { routes := (ma, mb, mc), notice, turn } now s =
      ok (some now, { routes := (ma, mb, mc'), notice, turn }, s') := by
  have eA := offer_unclaimed rt src smA rmA wkA (s := s) ha hwa hda hra
  have eB := offer_unclaimed rt src smB rmB wkB (s := s) hb hwb hdb hrb
  have eC := offer_claimed rt src smC rmC wkC hwc hrc hs
  simp [step, stack.demux.Demux.Insts.Fictionet_coreSMUp.step, stack.demux.carried,
    TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer,
    stack.demux.On.Insts.Fictionet_coreStackDemuxAscend.offer, stack.demux.Pass.or,
    hf, hp, eA, eB, eC, ht, hd]

/-- The item carries the number of no route, and no number is held. No
route is stepped. The item is dropped from the lower machine and its number
is held. -/
theorem unclaimed {p : U8}
    (hf : src.front s = ok (some item)) (hp : rt.protocol item = ok p)
    (ha : NA ≠ p) (hb : NB ≠ p) (hc : NC ≠ p)
    (hwa : wkA.wake ma = ok wa) (hda : Time.due wa now = ok false) (hra : rmA.room ma = ok ra)
    (hwb : wkB.wake mb = ok wb) (hdb : Time.due wb now = ok false) (hrb : rmB.room mb = ok rb)
    (hwc : wkC.wake mc = ok wc) (hdc : Time.due wc now = ok false) (hrc : rmC.room mc = ok rc)
    (hd : src.discard s = ok s') :
    step rt src NA NB NC smA rmA wkA smB rmB wkB smC rmC wkC
        { routes := (ma, mb, mc), notice := none, turn } now s =
      ok (some now, { routes := (ma, mb, mc), notice := some p, turn }, s') := by
  have eA := offer_unclaimed rt src smA rmA wkA (s := s) ha hwa hda hra
  have eB := offer_unclaimed rt src smB rmB wkB (s := s) hb hwb hdb hrb
  have eC := offer_unclaimed rt src smC rmC wkC (s := s) hc hwc hdc hrc
  simp [step, stack.demux.Demux.Insts.Fictionet_coreSMUp.step, stack.demux.carried,
    TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer,
    stack.demux.On.Insts.Fictionet_coreStackDemuxAscend.offer, stack.demux.Pass.or,
    hf, hp, eA, eB, eC, hd]

end Three

/-- A demux that holds a number gives it down next, as `Unclaimed`, whatever
its routes are, and then holds none. -/
theorem unclaimed_given {R T : Type} (routes : stack.demux.Descend R T) {r : R} {p : U8}
    {turn : Usize} :
    stack.demux.Demux.Insts.Fictionet_coreSourceDownOutgoing.next routes
        { routes := r, notice := some p, turn } =
      ok (some (stack.demux.Outgoing.Unclaimed p), { routes := r, notice := none, turn }) := by
  simp [stack.demux.Demux.Insts.Fictionet_coreSourceDownOutgoing.next]

end Machines.Demux

#print axioms Machines.Demux.gate_shows
#print axioms Machines.Demux.gate_hides
#print axioms Machines.Demux.claimed_first
#print axioms Machines.Demux.claimed_second
#print axioms Machines.Demux.claimed_third
#print axioms Machines.Demux.unclaimed
#print axioms Machines.Demux.unclaimed_given
