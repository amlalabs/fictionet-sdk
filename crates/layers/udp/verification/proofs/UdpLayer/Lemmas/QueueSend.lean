import UdpLayer.Lemmas.QueueWrap
import UdpLayer.Effect.QueueReserve

/-! # A datagram to send, appended to its queue

* `append_view`: an entry put behind the ones a queue holds, its run in a
  place found for it;
* `reserve_view`: `reserve` appends one entry whose run is left as it was,
  or, when `place` finds no room, changes nothing;
* `push_tx_view`: `push` does the same and fills the run with the options and
  the data.

Every other entry stays, in the same order and with its octets. Its run may
lie further on (`moved`): the queue moves its runs to the end of the octets
when it wraps. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpQueue

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
  (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

/-- `q` has no place for an entry: it has no memory. -/
def NoPlaces (q : Queue M P) : Prop := ∀ met, refM.as_ref q.meta = ok met → met.length = 0

/-- `place` on a queue that holds `es`. -/
theorem place_view {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q es met pay) (len : Usize) :
    ∃ o, Queue.place refM mutM refP mutP q len = ok o ∧
      match o with
      | none => es ≠ [] ∨ NoPlaces refM q ∨ pay.length < len.val
      | some at' => Placement q len met pay at' := by
  have first : q.len.val ≠ 0 → q.start.val < met.length ∧
      ∀ m ∈ met.val[q.start.val]?, m.offset.val ≤ pay.length := by
    intro h0
    have hne : 0 < es.length := by have := v.len; omega
    refine ⟨v.first hne, fun m' hm' => ?_⟩
    have h0' := v.slots 0 hne
    rw [Nat.add_zero, Nat.mod_eq_of_lt (v.first hne), Option.mem_def] at *
    rw [hm', Option.some.injEq] at h0'
    have := UdpRing.layout_bounds v.layout (run es[0]) (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)
    subst h0'; simp only [run] at this; omega
  obtain ⟨o, found, placed⟩ := place_spec refM mutM refP mutP q len met pay v.hmeta v.hpay v.room first
    (layout_tail v.layout)
  refine ⟨o, found, ?_⟩
  cases o with
  | some at' => exact placed
  | none =>
    refine placed.imp (fun held empty => held (by rw [v.len, empty]; rfl)) (.imp_left fun none_ met read => ?_)
    rwa [← Library.ok_inj (v.hmeta.symm.trans read)]

/-- A place found is where `Placed` says, for the runs the queue holds. -/
theorem placed_run {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {at' len : Usize}
    (v : View refM refP q es met pay) (placed : Placement q len met pay at') :
    UdpRing.Placed pay.length q.tail.val len.val (((es.map run).head?.map Prod.fst).getD 0) (!(es.map run).isEmpty) at'.val := by
  have held := v.len
  cases es with
  | nil => exact placed.placed_empty (by simpa using held)
  | cons e rest =>
    have h0 := v.slots 0 (by simp)
    rw [Nat.add_zero, Nat.mod_eq_of_lt (v.first (by simp))] at h0
    exact placed.placed_after e (by simp at held; omega) h0

/-- The run in a place found shares no octet with the ones a queue holds, and
may follow them. -/
theorem placed_layout {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {at' len : Usize}
    (v : View refM refP q es met pay) (placed : Placement q len met pay at') :
    (∀ e ∈ es, UdpRing.Disjoint (at'.val, len.val) (run e)) ∧
      UdpRing.Layout pay.length (at'.val + len.val) (es.map run ++ [(at'.val, len.val)]) := by
  have both := UdpRing.place_layout v.layout (placed_run refM refP v placed)
  exact ⟨fun e he => both.1 (run e) (List.mem_map.2 ⟨e, he, rfl⟩), both.2⟩

/-- An entry put behind the ones of a queue, its run in a place found for it. -/
theorem append_view (hM : Lawful refM mutM) {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    {at' len : Usize} (v : View refM refP q es met pay) (placed : Placement q len met pay at') (m : Meta) :
    ∃ next q' met', at' + len = ok next ∧ UdpEffect.QueuePushCommit refM mutM q at' len next m q' ∧
      q'.payload = q.payload ∧ met'.length = met.length ∧ View refM refP q' (es ++ [{ m with offset := at', len := len }]) met' pay := by
  have fits := placed.fits
  have free := placed.room
  have held := v.len
  have twice := v.fitsP
  have twice' := v.fitsM
  have start := v.start
  have entriesVal := slice_len_val met
  obtain ⟨back, hmut, keep⟩ := lawful_of hM v.hmeta
  obtain ⟨last, hlast, lastVal⟩ := ok_of_spec (Usize.add_spec (x := q.start) (y := q.len) (by omega))
  obtain ⟨slot, hslot, slotVal⟩ := wrap_slot_spec last (Slice.len met) (by omega)
  rw [entriesVal, lastVal, held] at slotVal
  have inside : slot.val < met.length := by rw [slotVal]; exact Nat.mod_lt _ (by omega)
  obtain ⟨met', hwritten, written⟩ := ok_of_spec (Slice.update_spec met slot { m with offset := at', len := len } inside)
  have size : met'.length = met.length := by
    show met'.val.length = met.val.length
    rw [written, Slice.set_val_eq, List.length_set]
  obtain ⟨count, hcount, countVal⟩ := ok_of_spec (Usize.add_spec (x := q.len) (y := 1#usize)
    (by show q.len.val + 1 ≤ Usize.max; omega))
  have countVal' : count.val = es.length + 1 := by rw [countVal, held]; rfl
  obtain ⟨next, hnext, nextVal⟩ := ok_of_spec (Usize.add_spec (x := at') (y := len) (by omega))
  have layout := (placed_layout refM refP v placed).2
  refine ⟨next, _, met', hnext, .mk (.mk v.hmeta hlast (UdpEffect.wrap_slot_to_run hslot)) (.mk hmut hwritten hcount),
    rfl, size, {
      hmeta := keep met' size, hpay := v.hpay,
      len := by rw [List.length_append]; exact countVal', room := by rw [size]; show count.val ≤ _; omega,
      start := by rw [size]; exact start, slots := fun k hk => ?_,
      layout := by rw [List.map_append]; show UdpRing.Layout _ next.val _; rw [nextVal]; exact layout,
      fitsP := twice, fitsM := by rw [size]; exact twice' }⟩
  rw [size, written, Slice.set_val_eq]
  simp only [List.length_append, List.length_singleton] at hk
  by_cases new : k = es.length
  · subst new
    rw [← slotVal, List.getElem?_set_self inside]
    simp
  · have old : k < es.length := by omega
    rw [List.getElem?_set_ne (by rw [slotVal]; exact fun e => mod_ne old (by omega) e.symm), v.slots k old,
      List.getElem_append_left old]

/-- What `reserve` leaves when it appends an entry with its run at `at'`:
the queue holds the entries `es`, their runs `gap` octets further on, then
that one. Every entry has its octets, and the new run what lay there. -/
structure ReserveQueued (es : List Meta) (q' : Queue M P) (loc rem : fictionet_core.addresses.Address)
    (port : U16) (entry : Entry) (len : Usize) (pay : Slice U8) (at' : Usize) (gap : Nat) (met' : Slice Meta)
    (pay' : Slice U8) : Prop where
  /-- The octets are as many. -/
  pay_len : pay'.length = pay.length
  /-- The new datagram is no longer than the Length fields can say. -/
  allowed : LengthAllowed rem len
  /-- The new run lies inside them. -/
  fits : at'.val + len.val ≤ pay.length
  /-- The queue holds `es` then the new entry. -/
  view : View refM refP q' (es.map (moved gap) ++ [UdpBuild.queueMeta loc rem port at' len entry]) met' pay'
  /-- Every other entry's octets are as they were. -/
  keeps : ∀ e ∈ es, octetsOf pay'.val (moved gap e) = octetsOf pay.val e
  /-- The new run shares no octet with theirs. -/
  apart : ∀ e ∈ es, UdpRing.Disjoint (at'.val, len.val) (run (moved gap e))
  /-- The new run holds what lay there. -/
  untouched : (pay'.val.drop at'.val).take len.val = (pay.val.drop at'.val).take len.val
  /-- The runs are packed if they were. -/
  packed : UdpRing.Packed pay.length (es.map run) → UdpRing.Packed pay.length
    ((es.map (moved gap) ++ [UdpBuild.queueMeta loc rem port at' len entry]).map run)

/-- What `reserve` answers on a queue holding `es`: a place and the entry
appended (`ReserveQueued`), or no place and nothing changed, only when the
queue holds an entry, or has no memory, or `len` octets are more than it has. -/
structure ReserveOut (q : Queue M P) (es : List Meta) (pay : Slice U8)
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) (len : Usize)
    (place : Option Usize) (q' : Queue M P) : Prop where
  /-- The call. -/
  call : Queue.reserve refM mutM refP mutP q loc rem port entry len = ok (place, q')
  /-- Refused, nothing changed. -/
  full : place = none → q' = q ∧ (LengthAllowed rem len → es ≠ [] ∨ NoPlaces refM q ∨ pay.length < len.val)
  /-- The places for entries are as many. -/
  places : ∀ met, refM.as_ref q.meta = ok met → ∃ met', refM.as_ref q'.meta = ok met' ∧ met'.length = met.length
  /-- Appended. -/
  queued : ∀ at', place = some at' → ∃ gap met' pay',
    ReserveQueued refM refP es q' loc rem port entry len pay at' gap met' pay'

/-- `reserve` appends one entry whose run is left as it was, or, when `place`
finds no room, changes nothing. -/
theorem reserve_view (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} (v : View refM refP q es met pay)
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) (len : Usize) :
    ∃ place q', ReserveOut refM mutM refP mutP q es pay loc rem port entry len place q' := by
  by_cases allowed : LengthAllowed rem len
  case neg =>
    exact ⟨none, q, UdpEffect.queue_reserve_effect.2 (.too_long allowed), fun _ => ⟨rfl, fun yes => absurd yes allowed⟩,
      fun met read => ⟨met, read, rfl⟩, fun _ h => by cases h⟩
  obtain ⟨o, found, placed⟩ := place_view refM mutM refP mutP v len
  cases o with
  | none =>
    exact ⟨none, q, UdpEffect.queue_reserve_effect.2 (.full allowed found), fun _ => ⟨rfl, fun _ => placed⟩,
      fun met read => ⟨met, read, rfl⟩, fun _ h => by cases h⟩
  | some at' =>
    obtain ⟨gap, ready, met₁, pay₁, r⟩ := ready_view refM mutM refP mutP hM hP v placed
    obtain ⟨next, q', met', hnext, commit, payload, places, view⟩ := append_view refM mutM refP hM r.view r.placed
      (UdpBuild.queueMeta loc rem port at' len entry)
    refine ⟨some at', q', {
      call := UdpEffect.queue_reserve_effect.2 (.placed allowed found r.call hnext commit)
      full := by intro h; cases h
      places := fun met read => ⟨met', view.hmeta, places.trans (r.room met read)⟩
      queued := ?_ }⟩
    intro other eq
    obtain rfl := Option.some.inj eq
    refine ⟨gap, met', pay₁, r.pay_len, allowed, placed.fits, view, r.keeps,
      fun e he => (placed_layout refM refP r.view r.placed).1 _ (List.mem_map.2 ⟨e, he, rfl⟩), r.untouched,
      fun packed => ?_⟩
    have layout := r.view.layout
    have found := placed_run refM refP r.view r.placed
    rw [r.pay_len] at layout found
    rw [List.map_append]
    exact UdpRing.packed_place layout (r.packed packed) found r.front

/-- What `push` leaves when it appends the send of `data` with its run at
`at'`: the queue holds the entries `es`, their runs `gap` octets further on,
then that one. Every other entry has its octets, and the new run holds
`data`. -/
structure PushTxQueued (es : List Meta) (q' : Queue M P) (loc rem : fictionet_core.addresses.Address)
    (port : U16) (entry : Entry) (data pay : Slice U8) (at' : Usize) (gap : Nat) (met' : Slice Meta)
    (pay' : Slice U8) : Prop where
  /-- The octets are as many. -/
  pay_len : pay'.length = pay.length
  /-- The new datagram is no longer than the Length fields can say. -/
  allowed : LengthAllowed rem (Slice.len data)
  /-- The queue holds `es` then the new entry. -/
  view : View refM refP q'
    (es.map (moved gap) ++ [UdpBuild.queueMeta loc rem port at' (Slice.len data) entry]) met' pay'
  /-- Every other entry's octets are as they were. -/
  keeps : ∀ e ∈ es, octetsOf pay'.val (moved gap e) = octetsOf pay.val e
  /-- The new run holds `data`. -/
  reads : octetsOf pay'.val (UdpBuild.queueMeta loc rem port at' (Slice.len data) entry) = data.val
  /-- The runs are packed if they were. -/
  packed : UdpRing.Packed pay.length (es.map run) → UdpRing.Packed pay.length
    ((es.map (moved gap) ++ [UdpBuild.queueMeta loc rem port at' (Slice.len data) entry]).map run)

/-- What the call `ran`, which appends the send of `data` to a queue holding `es`, answers: appended (`true`,
`PushTxQueued`), or nothing changed (`false`), only when the queue holds an entry, or has no memory, or `data` does
not fit its octets. -/
structure PushTxOut (ran : Result (Bool × Queue M P)) (q : Queue M P) (es : List Meta) (pay : Slice U8)
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) (data : Slice U8)
    (b : Bool) (q' : Queue M P) : Prop where
  /-- The call. -/
  call : ran = ok (b, q')
  /-- Refused, nothing changed. -/
  full : b = false → q' = q ∧ (LengthAllowed rem (Slice.len data) → es ≠ [] ∨ NoPlaces refM q ∨ pay.length < data.length)
  /-- The places for entries are as many. -/
  places : ∀ met, refM.as_ref q.meta = ok met → ∃ met', refM.as_ref q'.meta = ok met' ∧ met'.length = met.length
  /-- Appended. -/
  queued : b = true → ∃ (at' : Usize) (gap : Nat) (met' : Slice Meta) (pay' : Slice U8),
    PushTxQueued refM refP es q' loc rem port entry data pay at' gap met' pay'

/-- `q'` is `q` with the octets `data` written at `at'` in the octets `pay`. -/
structure Filled (q q' : Queue M P) (at' : Usize) (data : List U8) (pay : Slice U8) : Prop where
  metas : q'.meta = q.meta
  start : q'.start = q.start
  len : q'.len = q.len
  tail : q'.tail = q.tail
  payload : ∃ pay', refP.as_ref q'.payload = ok pay' ∧ pay'.val = pay.val.setSlice! at'.val data

variable {refM refP} in
/-- A queue filled holds the same entries, in as many octets. -/
theorem View.filled {q q' : Queue M P} {es : List Meta} {met : Slice Meta} {pay pay' : Slice U8} {at' : Usize}
    {data : List U8} (v : View refM refP q es met pay) (f : Filled refP q q' at' data pay)
    (read : refP.as_ref q'.payload = ok pay') : View refM refP q' es met pay' ∧ pay'.length = pay.length := by
  obtain ⟨_, read', written⟩ := f.payload
  obtain rfl := Library.ok_inj (read.symm.trans read')
  have size : pay'.length = pay.length := by simp [Slice.length, written]
  exact ⟨{ hmeta := by rw [f.metas]; exact v.hmeta, hpay := read,
           len := by rw [f.len]; exact v.len, room := by rw [f.len]; exact v.room,
           start := by rw [f.start]; exact v.start, slots := by rw [f.start]; exact v.slots,
           layout := by rw [f.tail, size]; exact v.layout, fitsP := by rw [size]; exact v.fitsP,
           fitsM := v.fitsM }, size⟩

/-- A call that reserves a run for `data` and then writes `data` into it (`fill`) appends one entry holding
`data`, or, when it is too long or `place` finds no room, changes nothing. -/
private theorem reserve_filled (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} (v : View refM refP q es met pay)
    {loc rem : fictionet_core.addresses.Address} {port : U16} {entry : Entry} {data : Slice U8}
    (fill : Queue M P → Usize → Result (Bool × Queue M P))
    (fills : ∀ {q₁ : Queue M P} {pay₁ : Slice U8} {at' : Usize}, refP.as_ref q₁.payload = ok pay₁ →
      at'.val + data.length ≤ pay₁.length → pay₁.length + pay₁.length ≤ Usize.max →
      ∃ q₂, fill q₁ at' = ok (true, q₂) ∧ Filled refP q₁ q₂ at' data.val pay₁) :
    ∃ b q', PushTxOut refM refP (do
      let (place, q₁) ← Queue.reserve refM mutM refP mutP q loc rem port entry (Slice.len data)
      match place with
      | none => ok (false, q₁)
      | some at' => fill q₁ at') q es pay loc rem port entry data b q' := by
  have dataVal := slice_len_val data
  obtain ⟨place, q₁, out⟩ := reserve_view refM mutM refP mutP hM hP v loc rem port entry (Slice.len data)
  cases place with
  | none =>
    obtain ⟨rfl, why⟩ := out.full rfl
    exact ⟨false, q₁, by simp only [out.call, Std.bind_ok, uncurry_apply_pair],
      fun _ => ⟨rfl, by rw [← dataVal]; exact why⟩, out.places, nofun⟩
  | some at' =>
    obtain ⟨gap, met', pay₁, r⟩ := out.queued at' rfl
    have fits := r.fits
    have size := r.pay_len
    rw [dataVal] at fits
    obtain ⟨q₂, ran, filled⟩ := fills r.view.hpay (at' := at') (by omega) r.view.fitsP
    obtain ⟨pay₂, read, written⟩ := filled.payload
    obtain ⟨view, size'⟩ := r.view.filled filled read
    have inside : at'.val + data.val.length ≤ pay₁.val.length := by
      simp only [Slice.length] at size fits ⊢; omega
    refine ⟨true, q₂, by simp only [out.call, Std.bind_ok, uncurry_apply_pair, ran], nofun,
      by rw [filled.metas]; exact out.places,
      fun _ => ⟨at', gap, met', pay₂, size'.trans size, r.allowed, view, fun e he => ?_, ?_, r.packed⟩⟩
    · rw [← r.keeps e he]
      unfold octetsOf
      rw [written]
      exact setSlice_keeps _ _ _ _ _ inside (by have := r.apart e he; rw [dataVal] at this; exact this)
    · unfold octetsOf
      rw [written]
      show ((pay₁.val.setSlice! at'.val data.val).drop at'.val).take (Slice.len data).val = _
      rw [dataVal]
      exact setSlice_reads _ _ _ inside

/-- The length of a unit that is the options and the data behind them. -/
theorem unit_len {options data unit : Slice U8} (whole : unit.val = options.val ++ data.val) :
    Slice.len options + Slice.len data = ok (Slice.len unit) := by
  have long : unit.length = options.length + data.length := by simp [Slice.length, whole]
  obtain ⟨len, ran, value⟩ := ok_of_spec (Usize.add_spec (x := Slice.len options) (y := Slice.len data) (by
    rw [slice_len_val, slice_len_val, ← long]; exact unit.property))
  exact ran.trans (congrArg ok (UScalar.eq_of_val_eq (by
    rw [value, slice_len_val, slice_len_val, slice_len_val, long])))

/-- `push` appends one entry holding the options and the data behind them, or, when `place`
finds no room, changes nothing. -/
theorem push_tx_view (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} (v : View refM refP q es met pay)
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) {options data unit : Slice U8}
    (whole : unit.val = options.val ++ data.val) :
    ∃ b q', PushTxOut refM refP (Queue.push refM mutM refP mutP q loc rem port entry options data)
      q es pay loc rem port entry unit b q' := by
  have long : unit.length = options.length + data.length := by simp [Slice.length, whole]
  unfold Queue.push
  simp only [unit_len whole, Std.bind_ok]
  refine reserve_filled refM mutM refP mutP hM hP v _ fun {q₁ pay₁ at'} read inside twice => ?_
  obtain ⟨next, q₂, first⟩ := put_spec refM mutM refP mutP hP q₁ at' options pay₁ read (by omega)
  obtain ⟨pay₂, read₂, written₂⟩ := first.payload
  have size : pay₂.length = pay₁.length := by simp [Slice.length, written₂]
  obtain ⟨last, q₃, second⟩ := put_spec refM mutM refP mutP hP q₂ next data pay₂ read₂
    (by have := first.next_val; omega)
  obtain ⟨pay₃, read₃, written₃⟩ := second.payload
  refine ⟨q₃, by simp only [first.call, second.call, Std.bind_ok, uncurry_apply_pair],
    second.metas.trans first.metas, second.start.trans first.start, second.len.trans first.len,
    second.tail.trans first.tail, pay₃, read₃, ?_⟩
  rw [written₃, written₂, first.next_val, whole]
  exact setSlice_append _ _ _ _ (by simp only [Slice.length] at inside long ⊢; omega)

/-- What `push_parts` leaves when it appends `m` with its run at `at'` of
`len` octets: the queue holds the entries `es`, their runs `gap` octets
further on, then that one. Every other entry keeps its octets, and the new
run holds the two parts. -/
structure PushQueued (es : List Meta) (q' : Queue M P) (m : Meta) (first second pay : Slice U8)
    (at' len : Usize) (gap : Nat) (met' : Slice Meta) (pay' : Slice U8) : Prop where
  /-- The run is as long as the two parts. -/
  len_val : len.val = first.length + second.length
  /-- The octets are as many. -/
  pay_len : pay'.length = pay.length
  /-- The queue holds `es`, moved by `gap`, then the new entry. -/
  view : View refM refP q' (es.map (moved gap) ++ [{ m with offset := at', len := len }]) met' pay'
  /-- Every other entry's octets are as they were. -/
  keeps : ∀ e ∈ es, octetsOf pay'.val (moved gap e) = octetsOf pay.val e
  /-- The new run holds the two parts. -/
  reads : octetsOf pay'.val { m with offset := at', len := len } = first.val ++ second.val
  /-- The runs are packed if they were. -/
  packed : UdpRing.Packed pay.length (es.map run) → UdpRing.Packed pay.length
    ((es.map (moved gap) ++ [{ m with offset := at', len := len }]).map run)

/-- Where `push_parts` put the new entry: its run at `offset` of `len`
octets, how far existing runs moved (`gap`), and the queue's entries `metas`
and octets `octets` after. -/
structure PushPlace where
  /-- Where the run starts. -/
  offset : Usize
  /-- Its length. -/
  len : Usize
  /-- How far existing runs moved. -/
  gap : Nat
  /-- The entries after. -/
  metas : Slice Meta
  /-- The octets after. -/
  octets : Slice U8

/-- What `push_parts` answers on a queue holding `es`: appended (`true`,
`PushQueued`), or nothing changed (`false`), only when the queue holds an
entry, or has no memory, or the parts do not fit its octets. -/
structure PushOut (q : Queue M P) (es : List Meta) (pay : Slice U8) (m : Meta)
    (first second : Slice U8) (b : Bool) (q' : Queue M P) : Prop where
  /-- The call. -/
  call : Queue.push_parts refM mutM refP mutP q m first second = ok (b, q')
  /-- Refused, nothing changed. -/
  full : b = false → q' = q ∧ (es ≠ [] ∨ NoPlaces refM q ∨ pay.length < first.length + second.length)
  /-- Appended. -/
  queued : b = true → ∃ o : PushPlace,
    PushQueued refM refP es q' m first second pay o.offset o.len o.gap o.metas o.octets

/-- `push_parts` appends one entry holding the two parts, or, only when the
queue holds an entry, or has no memory, or the parts do not fit its octets, changes nothing. -/
theorem push_view
    (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q es met pay) (m : Meta) (first second : Slice U8) :
    ∃ b q', PushOut refM mutM refP mutP q es pay m first second b q' := by
  have hpl := slice_len_val pay
  have hfl := slice_len_val first
  have hsl := slice_len_val second
  by_cases ha : Slice.len first > Slice.len pay
  · refine ⟨false, q, {
      call := UdpEffect.queue_push_parts_of_run (.total_none v.hpay (.a_over ha)),
      full := fun _ => ⟨rfl, .inr (.inr ?_)⟩, queued := fun h => by simp at h }⟩
    have : (Slice.len first).val > (Slice.len pay).val := ha
    omega
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len pay) (y := Slice.len first)
    (by have : ¬ (Slice.len first).val > (Slice.len pay).val := ha; omega))
  by_cases hb : Slice.len second > c
  · refine ⟨false, q, {
      call := UdpEffect.queue_push_parts_of_run (.total_none v.hpay (.b_over ha hc hb)),
      full := fun _ => ⟨rfl, .inr (.inr ?_)⟩, queued := fun h => by simp at h }⟩
    have : (Slice.len second).val > c.val := hb
    have : ¬ (Slice.len first).val > (Slice.len pay).val := ha
    omega
  have hbn : ¬ (Slice.len second).val > c.val := hb
  have han : ¬ (Slice.len first).val > (Slice.len pay).val := ha
  obtain ⟨len, hlen, hlenv⟩ := ok_of_spec (Usize.add_spec (x := Slice.len first)
    (y := Slice.len second) (by scalar_tac))
  have htotr : UdpEffect.TotalRun (Slice.len pay) (Slice.len first) (Slice.len second)
      (some len) := .ok ha hc hb hlen
  have hlenf : len.val = first.length + second.length := by rw [hlenv, hfl, hsl]
  obtain ⟨o, found, placed⟩ := place_view refM mutM refP mutP v len
  have hpr := UdpEffect.queue_place_to_run found
  cases o with
  | none =>
    refine ⟨false, q, {
      call := UdpEffect.queue_push_parts_of_run (.place_none v.hpay htotr hpr),
      full := fun _ => ⟨rfl, by rw [← hlenf]; exact placed⟩, queued := fun h => by simp at h }⟩
  | some at' =>
    obtain ⟨gap, ready, met₁, pay₁, r⟩ := ready_view refM mutM refP mutP hM hP v placed
    have hat := placed.fits
    have hpay1len := r.pay_len
    obtain ⟨n1, q1, p1⟩ := put_spec refM mutM refP mutP hP ready at' first pay₁ r.view.hpay (by omega)
    obtain ⟨pay2, hp2, hp2v⟩ := p1.payload
    have hp2l : pay2.length = pay₁.length := by simp only [Slice.length]; rw [hp2v]; simp
    obtain ⟨n2, q2, p2⟩ := put_spec refM mutM refP mutP hP q1 n1 second pay2 hp2 (by have := p1.next_val; omega)
    obtain ⟨pay3, hp3, hp3v⟩ := p2.payload
    have hp3eq : pay3.val = pay₁.val.setSlice! at'.val (first.val ++ second.val) := by
      rw [hp3v, hp2v, p1.next_val]
      exact setSlice_append _ _ _ _ (by simp only [Slice.length] at hat hpay1len hlenf ⊢; omega)
    have hq2s : q2.start = ready.start := p2.start.trans p1.start
    have hq2l : q2.len = ready.len := p2.len.trans p1.len
    have hq2t : q2.tail = ready.tail := p2.tail.trans p1.tail
    obtain ⟨v2, hp3l⟩ := r.view.filled ⟨p2.metas.trans p1.metas, hq2s, hq2l, hq2t, pay3, hp3, hp3eq⟩ hp3
    have placed2 : Placement q2 len met₁ pay3 at' := {
      fits := by rw [hp3l]; exact r.placed.fits, room := by rw [hq2l]; exact r.placed.room,
      placed_empty := by rw [hq2l, hq2t, hp3l]; exact r.placed.placed_empty,
      placed_after := by rw [hq2l, hq2s, hq2t, hp3l]; exact r.placed.placed_after }
    obtain ⟨next, q', met', hnext, commit, _, _, view⟩ := append_view refM mutM refP hM v2 placed2 m
    obtain ⟨next', hnext', hnextv⟩ := ok_of_spec (Usize.add_spec (x := at') (y := len) (by have := r.view.fitsP; omega))
    obtain rfl := Library.ok_inj (hnext.symm.trans hnext')
    have hn2eq : n2 = next := UScalar.eq_of_val_eq (by
      have h1 := p1.next_val
      have h2 := p2.next_val
      omega)
    subst hn2eq
    have hDlen : (first.val ++ second.val).length = len.val := by
      simp only [List.length_append]; simp only [Slice.length] at hlenf; omega
    have hinside : at'.val + (first.val ++ second.val).length ≤ pay₁.val.length := by
      simp only [Slice.length] at hat hpay1len; omega
    have heq : Queue.push_parts refM mutM refP mutP q m first second = ok (true, q') :=
      UdpEffect.queue_push_parts_of_run (.pushed (.mk v.hpay htotr hpr) r.call
        (.mk (UdpEffect.queue_put_to_run p1.call) (UdpEffect.queue_put_to_run p2.call)) commit)
    refine ⟨true, q', {
      call := heq, full := fun h => by simp at h,
      queued := fun _ => ⟨{ offset := at', len := len, gap := gap, metas := met', octets := pay3 }, {
        len_val := hlenf, pay_len := hp3l.trans hpay1len, view := view,
        keeps := fun e he => by
          rw [← r.keeps e he]
          unfold octetsOf
          rw [hp3eq]
          have hdis := (placed_layout refM refP r.view r.placed).1 (moved gap e) (List.mem_map.2 ⟨e, he, rfl⟩)
          exact setSlice_keeps _ _ _ _ _ hinside (by rw [hDlen]; exact hdis),
        reads := by
          unfold octetsOf
          rw [hp3eq]
          show ((pay₁.val.setSlice! at'.val (first.val ++ second.val)).drop at'.val).take len.val = _
          rw [← hDlen]
          exact setSlice_reads _ _ _ hinside,
        packed := fun packed => by
          have layout := r.view.layout
          have fp := placed_run refM refP r.view r.placed
          rw [hpay1len] at layout fp
          rw [List.map_append]
          exact UdpRing.packed_place layout (r.packed packed) fp r.front }⟩ }⟩

/-- What `push_parts` leaves on a queue without `UdpRing.Layout`, stating the
new entry and how every active entry shifts by `gap`. -/
structure PartsRawQueued (q : Queue M P) (m : Meta) (first second : Slice U8) (met : Slice Meta)
    (pay : Slice U8) (q' : Queue M P) (at' len : Usize) : Prop where
  len_val : len.val = first.length + second.length
  fits : at'.val + len.val ≤ pay.length
  metas : ∃ met' pay',
    refM.as_ref q'.meta = ok met' ∧ refP.as_ref q'.payload = ok pay' ∧
    (let gap := if at'.val < q.tail.val then pay.length - q.tail.val else 0
    if gap = 0 then
      met'.val = met.val.set ((q.start.val + q.len.val) % met.length) { m with offset := at', len := len } ∧
      pay'.val = pay.val.setSlice! at'.val (first.val ++ second.val)
    else
      met'.length = met.length ∧ pay'.length = pay.length ∧
      met'.val[(q.start.val + q.len.val) % met.length]? = some { m with offset := at', len := len } ∧
      (pay'.val.drop at'.val).take len.val = first.val ++ second.val ∧
      ∀ j, j < q.len.val → ∀ old ∈ met.val[(q.start.val + j) % met.length]?,
        ∃ moved_m, met'.val[(q.start.val + j) % met.length]? = some moved_m ∧
          moved_m.local = old.local ∧ moved_m.remote = old.remote ∧ moved_m.port = old.port ∧
          moved_m.len = old.len ∧ moved_m.entry = old.entry ∧
          moved_m.offset.val = old.offset.val + gap ∧
          ((∀ m0 ∈ met.val[q.start.val]?, m0.offset.val ≤ old.offset.val) →
            old.offset.val + old.len.val ≤ q.tail.val →
            (pay'.val.drop moved_m.offset.val).take moved_m.len.val =
            (pay.val.drop old.offset.val).take old.len.val))
  start : q'.start = q.start
  len_succ : q'.len.val = q.len.val + 1
  tail : q'.tail.val = at'.val + len.val

/-- What `push_parts` answers without `UdpRing.Layout`. -/
structure PushPartsRawOut (q : Queue M P) (m : Meta) (first second : Slice U8) (met : Slice Meta)
    (pay : Slice U8) (b : Bool) (q' : Queue M P) : Prop where
  call : Queue.push_parts refM mutM refP mutP q m first second = ok (b, q')
  full : b = false → q' = q ∧ (q.len.val ≠ 0 ∨ met.length = 0 ∨
    pay.length < first.length + second.length)
  queued : b = true → ∃ at' len : Usize, PartsRawQueued refM refP q m first second met pay q' at' len

/-- `push_parts` on a queue whose active entries' offsets lie within `pay`
(used by `take_rfc`). -/
theorem push_parts_raw_spec
    (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    (q : Queue M P) (m : Meta) (first second : Slice U8) (met : Slice Meta) (pay : Slice U8)
    (hm : refM.as_ref q.meta = ok met) (hp : refP.as_ref q.payload = ok pay)
    (hent : 0 < met.length) (hl : q.len.val ≤ met.length) (ht : q.tail.val ≤ pay.length)
    (hfitP : pay.length + pay.length ≤ Usize.max) (hfitM : met.length + met.length ≤ Usize.max)
    (hempty : q.len.val = 0 → q.tail.val = 0)
    (hs : q.len.val ≠ 0 → q.start.val < met.length ∧
      ∀ j, j < q.len.val → ∀ m ∈ met.val[(q.start.val + j) % met.length]?, m.offset.val ≤ pay.length) :
    ∃ b q', PushPartsRawOut refM mutM refP mutP q m first second met pay b q' := by
  have hpl := slice_len_val pay
  have hfl := slice_len_val first
  have hsl := slice_len_val second
  have hs0 : q.len.val ≠ 0 → q.start.val < met.length ∧
      ∀ m ∈ met.val[q.start.val]?, m.offset.val ≤ pay.length := by
    intro hne
    obtain ⟨hst, hall⟩ := hs hne
    refine ⟨hst, fun m hm0 => ?_⟩
    have := hall 0 (by omega) m
    rw [Nat.add_zero, Nat.mod_eq_of_lt hst] at this
    exact this hm0
  by_cases ha : Slice.len first > Slice.len pay
  · refine ⟨false, q, {
      call := UdpEffect.queue_push_parts_of_run (.total_none hp (.a_over ha)),
      full := fun _ => ⟨rfl, Or.inr (Or.inr ?_)⟩, queued := fun h => by simp at h }⟩
    have : (Slice.len first).val > (Slice.len pay).val := ha
    omega
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len pay) (y := Slice.len first)
    (by have : ¬ (Slice.len first).val > (Slice.len pay).val := ha; omega))
  by_cases hb : Slice.len second > c
  · refine ⟨false, q, {
      call := UdpEffect.queue_push_parts_of_run (.total_none hp (.b_over ha hc hb)),
      full := fun _ => ⟨rfl, Or.inr (Or.inr ?_)⟩, queued := fun h => by simp at h }⟩
    have : (Slice.len second).val > c.val := hb
    have : ¬ (Slice.len first).val > (Slice.len pay).val := ha
    omega
  have hbn : ¬ (Slice.len second).val > c.val := hb
  have han : ¬ (Slice.len first).val > (Slice.len pay).val := ha
  obtain ⟨len, hlen, hlenv⟩ := ok_of_spec (Usize.add_spec (x := Slice.len first)
    (y := Slice.len second) (by scalar_tac))
  have htotr : UdpEffect.TotalRun (Slice.len pay) (Slice.len first) (Slice.len second)
      (some len) := .ok ha hc hb hlen
  have hlenf : len.val = first.length + second.length := by rw [hlenv, hfl, hsl]
  obtain ⟨o, ho, hom⟩ := place_spec refM mutM refP mutP q len met pay hm hp hl hs0 ht
  have hpr := UdpEffect.queue_place_to_run ho
  rcases o with _ | at'
  · refine ⟨false, q, {
      call := UdpEffect.queue_push_parts_of_run (.place_none hp htotr hpr),
      full := fun _ => ⟨rfl, by rw [← hlenf]; exact hom⟩, queued := fun h => by simp at h }⟩
  have hat := hom.fits
  have hqlt := hom.room
  set gap : Nat := if at'.val < q.tail.val then pay.length - q.tail.val else 0 with hgapdef
  have hready : ∃ (ready : Queue M P) (met₁ : Slice Meta) (pay₁ : Slice U8),
      (if at' < q.tail then Queue.wrap_runs refM mutM refP mutP q else ok q) = ok ready ∧
      refM.as_ref ready.meta = ok met₁ ∧ refP.as_ref ready.payload = ok pay₁ ∧
      met₁.length = met.length ∧ pay₁.length = pay.length ∧
      ready.start = q.start ∧ ready.len = q.len ∧
      (gap = 0 → met₁ = met ∧ pay₁ = pay) ∧
      (∀ j, j < q.len.val → ∀ old ∈ met.val[(q.start.val + j) % met.length]?,
        met₁.val[(q.start.val + j) % met.length]? = some (moved gap old) ∧
        (old.offset.val + gap ≤ Usize.max) ∧
        ((∀ m0 ∈ met.val[q.start.val]?, m0.offset.val ≤ old.offset.val) →
          old.offset.val + old.len.val ≤ q.tail.val →
          (pay₁.val.drop (old.offset.val + gap)).take old.len.val =
            (pay.val.drop old.offset.val).take old.len.val ∧
          UdpRing.Disjoint (at'.val, len.val) (old.offset.val + gap, old.len.val))) := by
    by_cases front : at' < q.tail
    · have front' : at'.val < q.tail.val := front
      have hne : q.len.val ≠ 0 := by intro h0; have := hempty h0; omega
      obtain ⟨hst, hall⟩ := hs hne
      have h0 : met.val[q.start.val]? = some (met.val[q.start.val]'hst) := List.getElem?_eq_getElem hst
      set m0 := met.val[q.start.val]'hst
      have hwraps : UdpRing.WrapsToStart pay.length q.tail.val len.val m0.offset.val true at'.val := by
        rcases hom.placed_after m0 hne h0 with h | h | h | h
        · exact absurd h.empty (by simp)
        · have := h.at_tail; omega
        · exact h
        · have := h.at_tail; omega
      obtain ⟨gap', ready, met₁, pay₁, w⟩ := wrap_runs_raw refM mutM refP mutP hM hP hm hp hent hl hst ht
        hfitP hfitM h0 hwraps.unwrapped hall
      have hge : gap' = gap := by
        have := w.gap_val
        rw [hgapdef, ite_eq_left front']
        omega
      subst hge
      refine ⟨ready, met₁, pay₁, by rw [ite_eq_left front]; exact w.call, w.hmeta, w.hpay,
        w.met_len, w.octets.length, w.start, w.len, w.unchanged, fun j hj old hold => ?_⟩
      have hoff := hall j hj old hold
      refine ⟨w.slots j hj old hold, by have := w.gap_val; omega, fun hle hle2 => ?_⟩
      have hm0le : m0.offset.val ≤ old.offset.val := hle m0 h0
      exact ⟨w.octets.run hm0le hle2, Or.inl (by have := hwraps.at_zero; have := hwraps.before_first; omega)⟩
    · have front' : ¬ at'.val < q.tail.val := front
      have hg0 : gap = 0 := by rw [hgapdef, ite_eq_right front']
      refine ⟨q, met, pay, by rw [ite_eq_right front], hm, hp, rfl, rfl, rfl, rfl,
        fun _ => ⟨rfl, rfl⟩, fun j hj old hold => ?_⟩
      have hne : q.len.val ≠ 0 := by omega
      have hoff := (hs hne).2 j hj old hold
      rw [hg0, moved_zero, Nat.add_zero]
      exact ⟨hold, by omega, fun _ hle2 => ⟨rfl, Or.inr (by omega)⟩⟩
  obtain ⟨ready, met₁, pay₁, hwr, hm₁, hp₁, hml₁, hpl₁, hst₁, hln₁, hready_unch, hready_slots⟩ := hready
  obtain ⟨n1, q1, p1⟩ := put_spec refM mutM refP mutP hP ready at' first pay₁ hp₁ (by omega)
  obtain ⟨pay2, hp2, hp2v⟩ := p1.payload
  have hp2l : pay2.length = pay₁.length := by simp only [Slice.length]; rw [hp2v]; simp
  obtain ⟨n2, q2, p2⟩ := put_spec refM mutM refP mutP hP q1 n1 second pay2 hp2 (by have := p1.next_val; omega)
  obtain ⟨pay3, hp3, hp3v⟩ := p2.payload
  have hp3eq : pay3.val = pay₁.val.setSlice! at'.val (first.val ++ second.val) := by
    rw [hp3v, hp2v, p1.next_val]
    exact setSlice_append _ _ _ _ (by simp only [Slice.length] at hat hpl₁ hlenf ⊢; omega)
  have hp3l : pay3.length = pay.length := by simp only [Slice.length] at hpl₁ ⊢; rw [hp3eq]; simp [hpl₁]
  have hm2 : refM.as_ref q2.meta = ok met₁ := by rw [p2.metas, p1.metas]; exact hm₁
  have hq2s : q2.start = q.start := (p2.start.trans p1.start).trans hst₁
  have hq2l : q2.len = q.len := (p2.len.trans p1.len).trans hln₁
  obtain ⟨backM, hmutM, hbM⟩ := lawful_of hM hm2
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := q2.start) (y := q2.len) (by
    rw [hq2s, hq2l]
    by_cases h0 : q.len.val = 0
    · rw [h0]; scalar_tac
    · have := (hs h0).1; scalar_tac))
  obtain ⟨slot, hslot, hslotv⟩ := wrap_slot_spec i3 (Slice.len met₁) (by rw [slice_len_val, hml₁]; exact hent)
  have hslot_eq : slot.val = (q.start.val + q.len.val) % met.length := by
    rw [hslotv, hi3v, slice_len_val, hml₁, hq2s, hq2l]
  have hslotlt : slot.val < met₁.length := by rw [hslot_eq, hml₁]; exact Nat.mod_lt _ hent
  obtain ⟨s5, hs5, hs5v⟩ := ok_of_spec (Slice.update_spec met₁ slot { m with offset := at', len := len } hslotlt)
  have hs5l : s5.length = met.length := by
    show s5.val.length = met.length
    rw [hs5v, Slice.set_val_eq, List.length_set]
    exact hml₁
  obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := q2.len) (y := 1#usize) (by rw [hq2l]; scalar_tac))
  have heq : Queue.push_parts refM mutM refP mutP q m first second =
      ok (true, { q2 with «meta» := backM s5, len := i5, tail := n2 }) :=
    UdpEffect.queue_push_parts_of_run (.pushed (.mk hp htotr hpr) hwr
      (.mk (UdpEffect.queue_put_to_run p1.call) (UdpEffect.queue_put_to_run p2.call))
      (.mk (.mk hm2 hi3 (UdpEffect.wrap_slot_to_run hslot)) (.mk hmutM hs5 hi5)))
  have hDlen : (first.val ++ second.val).length = len.val := by
    simp only [List.length_append]; simp only [Slice.length] at hlenf; omega
  have hinside : at'.val + (first.val ++ second.val).length ≤ pay₁.val.length := by
    simp only [Slice.length] at hat hpl₁; omega
  refine ⟨true, _, {
    call := heq, full := fun h => by simp at h,
    queued := fun _ => ⟨at', len, {
      len_val := hlenf, fits := by omega,
      metas := ⟨s5, pay3, hbM s5 (by rw [hs5l, hml₁]), hp3, ?_⟩,
      start := hq2s, len_succ := by show i5.val = _; rw [hi5v, hq2l]; rfl,
      tail := by show n2.val = _; rw [p2.next_val, p1.next_val, hlenf]; simp only [Slice.length]; omega }⟩ }⟩
  dsimp only
  change if gap = 0 then _ else _
  by_cases hg0 : gap = 0
  · simp only [hg0, ↓reduceIte]
    obtain ⟨rfl, rfl⟩ := hready_unch hg0
    exact ⟨by rw [hs5v, Slice.set_val_eq, hslot_eq], hp3eq⟩
  · simp only [hg0, ↓reduceIte]
    refine ⟨hs5l, hp3l, ?_, ?_, ?_⟩
    · rw [hs5v, Slice.set_val_eq, ← hslot_eq, List.getElem?_set_self (by simpa using hslotlt)]
    · rw [hp3eq, ← hDlen]
      exact setSlice_reads _ _ _ hinside
    · intro j hj old hold
      obtain ⟨hslot1, hfit_old, hoct_old⟩ := hready_slots j hj old hold
      refine ⟨moved gap old, ?_, rfl, rfl, rfl, rfl, rfl, moved_offset hfit_old, fun hm0 htail_old => ?_⟩
      · rw [hs5v, Slice.set_val_eq, List.getElem?_set_ne (by rw [hslot_eq]; exact Ne.symm (mod_ne hj hqlt))]
        exact hslot1
      · obtain ⟨hkeep1, hdis⟩ := hoct_old hm0 htail_old
        rw [moved_offset hfit_old, hp3eq, ← hkeep1]
        exact setSlice_keeps _ _ _ _ _ hinside (by rw [hDlen]; exact hdis)

end UdpQueue
