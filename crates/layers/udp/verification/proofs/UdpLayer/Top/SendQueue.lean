import UdpLayer.Lemmas.QueueSend
import UdpLayer.Top.Waiting

/-! # What one send does to a send queue, in datagrams

A layer above that puts a datagram into a queue reads these statements.

* `push_joins`: after `Queue::push` the datagrams that waited wait still, in the
  same order, and the new one is last; or the push is refused and the queue is
  the one it was.
* `reserve_joins`: the same of `Queue::reserve`, whose datagram has the octets
  that lay in the place it answers.
* `reserve_place`: the place `Queue::reserve` answers is the one `Queue::place` finds.
* `push_refused`: a refused push changes nothing, whatever the queue holds.

An entry says where in the queue's octets its datagram lies. A send may change
that for the entries that wait; no statement here says when or how. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
  (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

/-- The queue `q'` holds the datagrams the entries `es` stood for in `pay`, in
their order (`old`), and then the one with these addresses, port and octets. -/
structure Joined (q' : Queue M P) (es : List Meta) (pay : Slice U8)
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) (len : Usize) (data : List U8)
    (at' : Usize) (old : List Meta) (met' : Slice Meta) (pay' : Slice U8) : Prop where
  /-- The octets of the queue are as many. -/
  pay_len : pay'.length = pay.length
  /-- The new datagram is no longer than the Length fields can say. -/
  allowed : LengthAllowed rem len
  /-- The queue holds `old` and then the new entry. -/
  view : View refM refP q' (old ++ [UdpBuild.queueMeta loc rem port at' len entry]) met' pay'
  /-- `old` are the datagrams that waited. -/
  older : old.map (waitingOf pay'.val) = es.map (waitingOf pay.val)
  /-- The new entry has the octets. -/
  newest : octetsOf pay'.val (UdpBuild.queueMeta loc rem port at' len entry) = data
  /-- The runs are packed if they were. -/
  packed : UdpRing.Packed pay.length (es.map run) →
    UdpRing.Packed pay.length ((old ++ [UdpBuild.queueMeta loc rem port at' len entry]).map run)

/-- What a call that may add a datagram leaves: `joined`, or a refusal and the
queue it was. A queue with memory and nothing waiting refuses only what is longer than it or than the Length fields can say. -/
structure SendOut (q : Queue M P) (es : List Meta) (pay : Slice U8)
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) (len : Usize) (data : List U8)
    (taken : Bool) (q' : Queue M P) : Prop where
  refused : taken = false → q' = q ∧ (LengthAllowed rem len → es ≠ [] ∨ NoPlaces refM q ∨ pay.length < len.val)
  /-- The places for entries are as many. -/
  places : ∀ met, refM.as_ref q.meta = ok met → ∃ met', refM.as_ref q'.meta = ok met' ∧ met'.length = met.length
  joined : taken = true → ∃ at' old met' pay', Joined refM refP q' es pay loc rem port entry len data at' old met' pay'

private theorem older_of_keeps {es : List Meta} {pay pay' : List U8} {gap : Nat}
    (keeps : ∀ e ∈ es, octetsOf pay' (moved gap e) = octetsOf pay e) :
    (es.map (moved gap)).map (waitingOf pay') = es.map (waitingOf pay) := by
  rw [List.map_map]
  refine List.map_congr_left fun e he => ?_
  exact waitingOf_placedAt (keeps e he)

/-- **A push adds its datagram, the options and the data behind them, behind those that
wait**, or is refused and changes nothing. -/
theorem push_joins (hM : Lawful refM mutM) (hP : Lawful refP mutP) {q : Queue M P} {es : List Meta}
    {met : Slice Meta} {pay : Slice U8} (v : View refM refP q es met pay)
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) {options data unit : Slice U8}
    (whole : unit.val = options.val ++ data.val) :
    ∃ taken q', Queue.push refM mutM refP mutP q loc rem port entry options data = ok (taken, q') ∧
      SendOut refM refP q es pay loc rem port entry (Slice.len unit) unit.val taken q' := by
  obtain ⟨taken, q', out⟩ := push_tx_view refM mutM refP mutP hM hP v loc rem port entry whole
  refine ⟨taken, q', out.call, fun no => ?_, out.places, fun yes => ?_⟩
  · rw [slice_len_val]; exact out.full no
  · obtain ⟨at', gap, met', pay', queued⟩ := out.queued yes
    exact ⟨at', _, met', pay', queued.pay_len, queued.allowed, queued.view, older_of_keeps queued.keeps, queued.reads,
        queued.packed⟩

/-- **A place taken adds a datagram behind those that wait**, with the octets
that lay in the place, or none is found and nothing changes. -/
theorem reserve_joins (hM : Lawful refM mutM) (hP : Lawful refP mutP) {q : Queue M P} {es : List Meta}
    {met : Slice Meta} {pay : Slice U8} (v : View refM refP q es met pay)
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) (len : Usize) :
    ∃ place q', Queue.reserve refM mutM refP mutP q loc rem port entry len = ok (place, q') ∧
      (place = none → q' = q ∧ (LengthAllowed rem len → es ≠ [] ∨ NoPlaces refM q ∨ pay.length < len.val)) ∧
      (∀ met, refM.as_ref q.meta = ok met → ∃ met', refM.as_ref q'.meta = ok met' ∧ met'.length = met.length) ∧
      ∀ at', place = some at' → ∃ old met' pay', Joined refM refP q' es pay loc rem port entry len
        ((pay.val.drop at'.val).take len.val) at' old met' pay' := by
  obtain ⟨place, q', out⟩ := reserve_view refM mutM refP mutP hM hP v loc rem port entry len
  refine ⟨place, q', out.call, out.full, out.places, fun at' is_ => ?_⟩
  obtain ⟨gap, met', pay', queued⟩ := out.queued at' is_
  exact ⟨_, met', pay', queued.pay_len, queued.allowed, queued.view, older_of_keeps queued.keeps, queued.untouched, queued.packed⟩

/-- `reserve` answers the place `Queue::place` finds for a datagram that is not too long. -/
theorem reserve_place {q q' : Queue M P} {loc rem : fictionet_core.addresses.Address} {port : U16} {entry : Entry}
    {len at' : Usize} {place : Option Usize} (allowed : LengthAllowed rem len)
    (found : Queue.place refM mutM refP mutP q len = ok (some at'))
    (ran : Queue.reserve refM mutM refP mutP q loc rem port entry len = ok (place, q')) : place = some at' := by
  cases UdpEffect.queue_reserve_effect.1 ran with
  | too_long over => exact absurd allowed over
  | full _ found' | placed _ found' => exact Library.ok_inj (found'.symm.trans found)

/-- A push that found no room leaves the queue as it was, whatever the queue holds. -/
theorem push_refused {q q' : Queue M P} {loc rem : fictionet_core.addresses.Address} {port : U16} {entry : Entry}
    {options data : Slice U8} (push : Queue.push refM mutM refP mutP q loc rem port entry options data = ok (false, q')) :
    q' = q := by
  unfold Queue.push at push
  obtain ⟨_, _, push⟩ := Library.bind_ok_inv push
  obtain ⟨⟨place, _⟩, reserve, push⟩ := Library.bind_ok_inv push
  cases place with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj push)
    cases UdpEffect.queue_reserve_effect.1 reserve <;> rfl
  | some _ =>
    obtain ⟨⟨_, _⟩, _, push⟩ := Library.bind_ok_inv push
    obtain ⟨⟨_, _⟩, _, push⟩ := Library.bind_ok_inv push
    cases (Prod.mk.inj (Library.ok_inj push)).1

end UdpLayerTop
