import UdpLayer.Lemmas.QueueSend

/-! # What one send does to a send queue, in datagrams

A layer above that puts a datagram into a queue reads these statements.

* `push_joins`: after `Queue::push` the datagrams that waited wait still, in the
  same order, and the new one is last; or the push is refused and the queue is
  the one it was.
* `reserve_joins`: the same of `Queue::reserve`, whose datagram has the octets
  that lay in the place it answers.
* `reserve_place`: the place `Queue::reserve` answers is the one `Queue::place` finds.
* `push_of_reserve`: reserving a place that holds the octets is pushing them.
* `push_refused`: a refused push changes nothing, whatever the queue holds.

An entry says where in the queue's octets its datagram lies. A send may change
that for the entries that wait; no statement here says when or how. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

/-- A datagram that waits to be sent: everything its entry says but where the
octets lie, and the octets. -/
structure Waiting where
  /-- The source. -/
  «local» : fictionet_core.addresses.Address
  /-- The destination. -/
  remote : fictionet_core.addresses.Address
  /-- The destination port. -/
  port : U16
  /-- How many octets the entry says. -/
  len : Usize
  /-- What it is sent with. -/
  entry : Entry
  /-- The octets. -/
  data : List U8

/-- The datagram an entry stands for in the octets `pay`. -/
def waitingOf (pay : List U8) (m : Meta) : Waiting :=
  { «local» := m.local, remote := m.remote, port := m.port, len := m.len, entry := m.entry, data := octetsOf pay m }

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
queue it was. A queue with nothing waiting refuses only what is longer than it. -/
structure SendOut (q : Queue M P) (es : List Meta) (pay : Slice U8)
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) (len : Usize) (data : List U8)
    (taken : Bool) (q' : Queue M P) : Prop where
  refused : taken = false → q' = q ∧ (es ≠ [] ∨ pay.length < len.val)
  /-- The places for entries are as many. -/
  places : ∀ met, refM.as_ref q.meta = ok met → ∃ met', refM.as_ref q'.meta = ok met' ∧ met'.length = met.length
  joined : taken = true → ∃ at' old met' pay', Joined refM refP q' es pay loc rem port entry len data at' old met' pay'

private theorem older_of_keeps {es : List Meta} {pay pay' : List U8} {gap : Nat}
    (keeps : ∀ e ∈ es, octetsOf pay' (moved gap e) = octetsOf pay e) :
    (es.map (moved gap)).map (waitingOf pay') = es.map (waitingOf pay) := by
  rw [List.map_map]
  refine List.map_congr_left fun e he => ?_
  show Waiting.mk _ _ _ _ _ _ = Waiting.mk _ _ _ _ _ _
  rw [keeps e he]
  rfl

/-- **A push adds its datagram behind those that wait**, or is refused and
changes nothing. -/
theorem push_joins (hM : Lawful refM mutM) (hP : Lawful refP mutP) {q : Queue M P} {es : List Meta}
    {met : Slice Meta} {pay : Slice U8} (v : View refM refP q es met pay)
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) (data : Slice U8) :
    ∃ taken q', Queue.push refM mutM refP mutP q loc rem port entry data = ok (taken, q') ∧
      SendOut refM refP q es pay loc rem port entry (Slice.len data) data.val taken q' := by
  obtain ⟨taken, q', out⟩ := push_tx_view refM mutM refP mutP hM hP v loc rem port entry data
  refine ⟨taken, q', out.call, fun no => ?_, out.places, fun yes => ?_⟩
  · rw [slice_len_val]; exact out.full no
  · obtain ⟨at', gap, met', pay', queued⟩ := out.queued yes
    exact ⟨at', _, met', pay', queued.pay_len, queued.view, older_of_keeps queued.keeps, queued.reads, queued.packed⟩

/-- **A place taken adds a datagram behind those that wait**, with the octets
that lay in the place, or none is found and nothing changes. -/
theorem reserve_joins (hM : Lawful refM mutM) (hP : Lawful refP mutP) {q : Queue M P} {es : List Meta}
    {met : Slice Meta} {pay : Slice U8} (v : View refM refP q es met pay)
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) (len : Usize) :
    ∃ place q', Queue.reserve refM mutM refP mutP q loc rem port entry len = ok (place, q') ∧
      (place = none → q' = q ∧ (es ≠ [] ∨ pay.length < len.val)) ∧
      (∀ met, refM.as_ref q.meta = ok met → ∃ met', refM.as_ref q'.meta = ok met' ∧ met'.length = met.length) ∧
      ∀ at', place = some at' → ∃ old met' pay', Joined refM refP q' es pay loc rem port entry len
        ((pay.val.drop at'.val).take len.val) at' old met' pay' := by
  obtain ⟨place, q', out⟩ := reserve_view refM mutM refP mutP hM hP v loc rem port entry len
  refine ⟨place, q', out.call, out.full, out.places, fun at' is_ => ?_⟩
  obtain ⟨gap, met', pay', queued⟩ := out.queued at' is_
  exact ⟨_, met', pay', queued.pay_len, queued.view, older_of_keeps queued.keeps, queued.untouched, queued.packed⟩

/-- `reserve` answers the place `Queue::place` finds. -/
theorem reserve_place {q q' : Queue M P} {loc rem : fictionet_core.addresses.Address} {port : U16} {entry : Entry}
    {len at' : Usize} {place : Option Usize} (found : Queue.place refM mutM refP mutP q len = ok (some at'))
    (ran : Queue.reserve refM mutM refP mutP q loc rem port entry len = ok (place, q')) : place = some at' := by
  cases UdpEffect.queue_reserve_effect.1 ran with
  | full found' | placed found' => exact Library.ok_inj (found'.symm.trans found)

/-- Where the octets of `data` already lie in the run `reserve` finds, `push`
leaves the queue `reserve` leaves, its octets written back as they were. -/
theorem push_of_reserve (hM : Lawful refM mutM) (hP : Lawful refP mutP) {q q' : Queue M P} {es : List Meta}
    {met : Slice Meta} {pay data : Slice U8} {loc rem : fictionet_core.addresses.Address} {port : U16}
    {entry : Entry} {at' : Usize} (v : View refM refP q es met pay)
    (ran : Queue.reserve refM mutM refP mutP q loc rem port entry (Slice.len data) = ok (some at', q'))
    (there : (pay.val.drop at'.val).take data.length = data.val) :
    ∃ pay' back, mutP.as_mut q'.payload = ok (pay', back) ∧
      Queue.push refM mutM refP mutP q loc rem port entry data = ok (true, { q' with payload := back pay' }) := by
  have dataVal := slice_len_val data
  obtain ⟨place, q₁, out⟩ := reserve_view refM mutM refP mutP hM hP v loc rem port entry (Slice.len data)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (out.call.symm.trans ran))
  obtain ⟨gap, met', pay', r⟩ := out.queued at' rfl
  have fits := r.fits
  have size := r.pay_len
  have twice := r.view.fitsP
  have here : (pay'.val.drop at'.val).take data.val.length = data.val := by
    have := r.untouched
    rw [dataVal, there] at this
    exact this
  obtain ⟨back, hmut, _⟩ := lawful_of hP r.view.hpay
  obtain ⟨last, hlast, lastVal⟩ := ok_of_spec (Usize.add_spec (x := at') (y := Slice.len data) (by omega))
  obtain ⟨window, put_, hwindow, shape⟩ := range_mut_spec
    ({ start := at', «end» := last } : core.ops.range.Range Usize) pay'
    (by show at'.val ≤ last.val; omega) (by show last.val ≤ pay'.length; omega)
  obtain ⟨copied, hcopied, isData⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
    core.marker.CopyU8 window data (by rw [shape.length]; show last.val - at'.val = _; omega))
  have unchanged : put_ data = pay' := by
    apply Slice.ext
    rw [shape.write, Slice.setSlice!_val]
    show pay'.val.setSlice! at'.val data.val = pay'.val
    rw [setSlice_eq _ _ _ (by simp only [Slice.length] at dataVal size fits ⊢; omega)]
    conv_rhs => rw [← List.take_append_drop at'.val pay'.val,
      ← List.take_append_drop data.val.length (pay'.val.drop at'.val), here, List.drop_drop]
    rw [List.append_assoc]
  refine ⟨pay', back, hmut, ?_⟩
  unfold Queue.push
  simp only [ran, Std.bind_ok, uncurry_apply_pair, hmut, hlast, Slice.index_mut_SliceIndexRangeUsizeSliceInst,
    hwindow, hcopied, isData, unchanged]

/-- A push that found no room leaves the queue as it was, whatever the queue holds. -/
theorem push_refused {q q' : Queue M P} {loc rem : fictionet_core.addresses.Address} {port : U16} {entry : Entry}
    {data : Slice U8} (push : Queue.push refM mutM refP mutP q loc rem port entry data = ok (false, q')) :
    q' = q := by
  unfold Queue.push at push
  obtain ⟨⟨place, q₁⟩, reserve, push⟩ := Library.bind_ok_inv push
  cases place with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj push)
    cases UdpEffect.queue_reserve_effect.1 reserve
    rfl
  | some _ =>
    obtain ⟨⟨_, _⟩, _, push⟩ := Library.bind_ok_inv push
    obtain ⟨_, _, push⟩ := Library.bind_ok_inv push
    obtain ⟨⟨_, _⟩, _, push⟩ := Library.bind_ok_inv push
    obtain ⟨_, _, push⟩ := Library.bind_ok_inv push
    cases (Prod.mk.inj (Library.ok_inj push)).1

/-! ## Reading the datagrams that waited -/

variable {pay pay' : List U8} {es old : List Meta}

/-- Entries whose octets are the same stand for the same datagrams. -/
theorem waiting_same (same_ : ∀ e ∈ es, octetsOf pay' e = octetsOf pay e) :
    es.map (waitingOf pay') = es.map (waitingOf pay) :=
  List.map_congr_left fun e he => by unfold waitingOf; rw [same_ e he]

theorem older_length (older : old.map (waitingOf pay') = es.map (waitingOf pay)) : old.length = es.length := by
  simpa using congrArg List.length older

/-- The datagram at a place in the queue is at that place still. -/
theorem older_get (older : old.map (waitingOf pay') = es.map (waitingOf pay)) {k : Nat} {m : Meta}
    (here : es[k]? = some m) : ∃ m', old[k]? = some m' ∧ waitingOf pay' m' = waitingOf pay m := by
  have same_ := congrArg (·[k]?) older
  simp only [List.getElem?_map, here, Option.map_some] at same_
  exact Option.map_eq_some_iff.mp same_

/-- Each entry stands for a datagram that waited. -/
theorem older_mem (older : old.map (waitingOf pay') = es.map (waitingOf pay)) {m' : Meta} (here : m' ∈ old) :
    ∃ m ∈ es, waitingOf pay' m' = waitingOf pay m := by
  have : waitingOf pay' m' ∈ es.map (waitingOf pay) := older ▸ List.mem_map_of_mem here
  obtain ⟨m, there, same_⟩ := List.mem_map.mp this
  exact ⟨m, there, same_.symm⟩

/-- What the datagrams stand for, they stand for still. -/
theorem older_forall₂ {α : Type*} {R R' : Meta → α → Prop} {xs : List α}
    (step : ∀ {m m' x}, waitingOf pay' m' = waitingOf pay m → R m x → R' m' x)
    (older : old.map (waitingOf pay') = es.map (waitingOf pay)) (related : List.Forall₂ R es xs) :
    List.Forall₂ R' old xs := by
  induction related generalizing old with
  | nil => rw [List.map_eq_nil_iff.mp older]; exact .nil
  | cons head _ rest =>
    obtain ⟨_, _, rfl, same_, older⟩ := List.map_eq_cons_iff.mp older
    exact .cons (step same_ head) (rest older)

/-- Datagrams picked by their places in the queue are the same ones. -/
theorem older_picked (older : old.map (waitingOf pay') = es.map (waitingOf pay)) (k : Nat) (pick : Nat → Bool) :
    (((old.zipIdx k).filter fun e => pick e.2).map Prod.fst).map (waitingOf pay') =
      (((es.zipIdx k).filter fun e => pick e.2).map Prod.fst).map (waitingOf pay) := by
  have all (l : List Meta) (f : Meta → Waiting) : (((l.zipIdx k).filter fun e => pick e.2).map Prod.fst).map f =
      (((l.map f).zipIdx k).filter fun e => pick e.2).map Prod.fst := by
    rw [List.zipIdx_map, List.filter_map, List.map_map, List.map_map]
    rfl
  rw [all, all, older]

end UdpLayerTop
