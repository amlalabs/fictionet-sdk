import FictionetLayerUdp.Groups.Queue_reserve
import UdpLayer.Effect.Fits
import UdpLayer.Effect.QueuePushParts
import UdpLayer.Record.Build.Meta

/-! # What `Queue::reserve` runs

`Queue::reserve` refuses a datagram longer than the Length fields can say
(`fits`), places a run of `len` octets (`Queue::place`), moves the
queue's runs to the end of the octets when the place is at the front
(`Queue::wrap_runs`), and appends the entry that names the place.
`queue_reserve_effect` states its run as `QueueReserveRun`. This is the only
file that unfolds `Queue.reserve`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `Queue::reserve` answers. -/
inductive QueueReserveRun {M P : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (q : Queue M P) (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) (len : Usize) :
    Option Usize → Queue M P → Prop
  /-- The datagram is too long: nothing changes. -/
  | too_long (over : ¬ LengthAllowed rem len) :
      QueueReserveRun refM mutM refP mutP q loc rem port entry len none q
  /-- `Queue::place` finds no room: nothing changes. -/
  | full (allowed : LengthAllowed rem len) (found : Queue.place refM mutM refP mutP q len = ok none) :
      QueueReserveRun refM mutM refP mutP q loc rem port entry len none q
  /-- `Queue::place` finds `at_`: the entry goes behind the ones of `ready`. -/
  | placed {at_ next : Usize} {ready q' : Queue M P} (allowed : LengthAllowed rem len)
      (found : Queue.place refM mutM refP mutP q len = ok (some at_))
      (wrap : (if at_ < q.tail then Queue.wrap_runs refM mutM refP mutP q else ok q) = ok ready)
      (add_len : at_ + len = ok next)
      (commit : QueuePushCommit refM mutM ready at_ len next (UdpBuild.queueMeta loc rem port at_ len entry) q') :
      QueueReserveRun refM mutM refP mutP q loc rem port entry len (some at_) q'

variable {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
  {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)} {q q' : Queue M P}
  {loc rem : fictionet_core.addresses.Address} {port : U16} {entry : Entry} {len : Usize} {place : Option Usize}

/-- `Queue::reserve` returns `(place, q')` if and only if a `QueueReserveRun` yields it. -/
theorem queue_reserve_effect :
    Queue.reserve refM mutM refP mutP q loc rem port entry len = ok (place, q') ↔
      QueueReserveRun refM mutM refP mutP q loc rem port entry len place q' := by
  constructor
  · intro h
    unfold Queue.reserve at h
    rw [fits_eq, bind_ok] at h
    by_cases allowed : LengthAllowed rem len
    case neg =>
      simp only [allowed, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
      exact .too_long allowed
    simp only [allowed, decide_true, ↓reduceIte] at h
    obtain ⟨found, hfound, h⟩ := Library.bind_ok_inv h
    cases found with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
      exact .full allowed hfound
    | some at_ =>
      obtain ⟨ready, hready, h⟩ := Library.bind_ok_inv h
      obtain ⟨metas, hmetas, h⟩ := Library.bind_ok_inv h
      obtain ⟨last, hlast, h⟩ := Library.bind_ok_inv h
      obtain ⟨slot, hslot, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨metas₂, back⟩, hmut, h⟩ := Library.bind_ok_inv h
      obtain ⟨written, hwritten, h⟩ := Library.bind_ok_inv h
      obtain ⟨count, hcount, h⟩ := Library.bind_ok_inv h
      obtain ⟨next, hnext, h⟩ := Library.bind_ok_inv h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
      exact .placed allowed hfound hready hnext (.mk (.mk hmetas hlast (wrap_slot_to_run hslot)) (.mk hmut hwritten hcount))
  · intro h
    unfold Queue.reserve
    rw [fits_eq, bind_ok]
    cases h with
    | too_long over => simp only [over, decide_false, Bool.false_eq_true, ↓reduceIte]
    | full allowed hfound => simp only [allowed, decide_true, ↓reduceIte, hfound, Std.bind_ok]
    | placed allowed hfound hready hnext commit =>
      cases commit with
      | mk slot metas =>
        cases slot with
        | mk hmetas hlast hslot =>
          cases metas with
          | mk hmut hwritten hcount eq =>
            subst eq
            simp only at hwritten
            simp only [allowed, decide_true, ↓reduceIte, hfound, Std.bind_ok, hready, hmetas, hlast, wrap_slot_of_run hslot, hmut,
              uncurry_apply_pair, hwritten, hcount, hnext]

end UdpEffect
