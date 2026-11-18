import IpRustCharge
import IpRustLinks

/-! # Step theorems for the messages that read no packet

Every message the engine takes has one theorem here (or in a file of its
own) of one of two shapes, both with the hypotheses `BufferLaws` (the
caller's buffer type) and `Rel` only:

* An upper message (a request, a drain, a setting) returns normally. When
  the engine takes it, the spec admits the same message from the related
  state (`IpSpec.Admitted`) to a state related to the engine's; when the
  engine does not, the engine is exactly as it was and the spec admits no
  step at all (`UpperStep`).
* A lower message (a packet, a link failure) is always taken, through an
  accepted transition or a congestion drop (`LowerStep`).

The drains hand out the item they took; their theorems also say it is the
spec queue's head. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Step

variable {B : Type} (bytes : B → List U8)

/-- The two sides of an upper message: taken gives an admitted spec step to
a related state; not taken leaves the engine as it was, and the spec admits
no step from the related state. -/
def UpperStep {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (message : IpSpec.Message) (r : Bool) (s' : engine.Ip B Q S F H) : Prop :=
  s'.config = s.config ∧
    if r = true then
      ∃ m', IpSpec.Admitted (conf s.config Q S F H) m message m' ∧ Rel bytes s' m'
    else s' = s ∧ ¬ ∃ m', IpSpec.Admitted (conf s.config Q S F H) m message m'

/-- A lower message is always taken: the spec admits it (as an accepted
transition, or as a congestion drop when no result fits) to a related
state. -/
def LowerStep {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (message : IpSpec.Message) (s' : engine.Ip B Q S F H) : Prop :=
  s'.config = s.config ∧
    ∃ m', IpSpec.Admitted (conf s.config Q S F H) m message m' ∧ Rel bytes s' m'

/-! ## Storage of the queues -/

theorem storage_received (m : IpSpec.Machine) (o : IpSpec.Output) (rest : List IpSpec.Output)
    (h : m.received = o :: rest) :
    m.storage = { m with received := rest }.storage + (1 + o.storage) := by
  simp only [IpSpec.Machine.storage, IpSpec.storageList, Admission.charge, h, List.map_cons,
    List.sum_cons]
  omega

theorem storage_transmitted (m : IpSpec.Machine) (f : IpSpec.Frame) (rest : List IpSpec.Frame)
    (h : m.transmitted = f :: rest) :
    m.storage = { m with transmitted := rest }.storage +
      (1 + (f.nextHop.length + f.bytes.length)) := by
  simp only [IpSpec.Machine.storage, IpSpec.storageList, Admission.charge, h, List.map_cons,
    List.sum_cons]
  omega

/-- Lowering the storage by a charge it holds. -/
theorem release_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (c : U64) (le : c.val ≤ s.storage.val) :
    ∃ v, engine.Ip.release_storage inst s c = ok { s with storage := v } ∧
      v.val = s.storage.val - c.val := by
  unfold engine.Ip.release_storage
  have ge : s.storage ≥ c := (UScalar.le_equiv _ _).mpr le
  simp only [ge, ↓reduceIte]
  obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.sub_spec (x := s.storage) (y := c) (by omega))
  simp only [hv, bind_ok]
  exact ⟨v, rfl, hvv.1⟩

/-! ## The drains -/

/-- `takeReceived`: the engine hands up the head of the upper queue, which is
the spec's head, and the spec takes it to a related state; from an empty
queue the engine hands up nothing, changes nothing, and the spec has no
step. -/
theorem take_received_refines {Draft : Type} {Q S F H : Usize} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) :
    ∃ r s', engine.Ip.take_received inst s = ok (r, s') ∧ s'.config = s.config ∧
      match r with
      | some o => m.received.head? = some (output bytes o) ∧
          ∃ m', IpSpec.Admitted (conf s.config Q S F H) m .takeReceived m' ∧ Rel bytes s' m'
      | none => s' = s ∧ ¬ ∃ m', IpSpec.Admitted (conf s.config Q S F H) m .takeReceived m' := by
  obtain ⟨xs, held, hm, hin⟩ := rel.received
  cases xs with
  | nil =>
    have hz : s.received.len = 0#usize := by have := held.1; scalar_tac
    refine ⟨none, s, ?_, rfl, rfl, ?_⟩
    · unfold engine.Ip.take_received fictionet_core.queue.Queue.pop
      simp [hz]
    · rintro ⟨m', h⟩
      cases h with
      | accept t _ =>
        cases t with
        | receive o rest head => simp [hm] at head
      | congested lower => exact lower
  | cons x rest =>
    obtain ⟨q', hpop, held'⟩ := QueueProofs.pop_spec s.received (x :: rest) held
    have split := storage_received m (output bytes x) (rest.map (output bytes)) (by simp [hm])
    have total := rel.storage
    have bound := s.storage.hBounds
    obtain ⟨c, hc, hcv⟩ := output_charge bytes laws x (hin x (by simp))
      (by simp at bound; omega)
    obtain ⟨charge, hch, hchv⟩ := add_ok 1#u64 c (by simp at bound ⊢; omega)
    have le : charge.val ≤ s.storage.val := by
      simp only [hchv, hcv]; simp; omega
    obtain ⟨v, hv, hvv⟩ := release_spec inst { s with received := q' } charge le
    have run : engine.Ip.take_received inst s =
        ok (some x, { s with received := q', storage := v }) := by
      unfold engine.Ip.take_received
      simp [hpop, hc, hch, hv]
    let m' : IpSpec.Machine := { m with received := rest.map (output bytes) }
    have storage' : m'.storage = v.val := by
      simp only [m']
      simp only [hvv, hchv, hcv]; simp; omega
    have fits' : m'.Fits (conf s.config Q S F H) := by
      have f := rel.fits
      unfold IpSpec.Machine.Fits at f ⊢
      simp only [m', hm, List.length_map, List.length_cons] at f ⊢
      omega
    refine ⟨some x, _, run, rfl, by simp [hm], m',
      .accept (.receive m (output bytes x) (rest.map (output bytes)) (by simp [hm])) fits', ?_⟩
    exact
      { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
        errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
        sizes := rel.sizes
        received := ⟨rest, held', rfl, fun o ho => hin o (by simp [ho])⟩
        transmitted := rel.transmitted, icmp := rel.icmp, delivered := rel.delivered
        slots := rel.slots, recent := rel.recent, sent := rel.sent, paths := rel.paths
        routes := rel.routes, failed := rel.failed, controls := rel.controls
        errors := rel.errors, storage := storage', fits := fits', distinct := rel.distinct
        oneRoute := rel.oneRoute, onePath := rel.onePath, clock := rel.clock }

/-- `takeTransmitted`: the engine hands the link the head of the link queue,
which is the spec's head, and the spec takes it to a related state; from an
empty queue the engine hands out nothing, changes nothing, and the spec has
no step. -/
theorem take_transmitted_refines {Draft : Type} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft}
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) :
    ∃ r s', engine.Ip.take_transmitted inst s = ok (r, s') ∧ s'.config = s.config ∧
      match r with
      | some f => m.transmitted.head? = some (frame bytes f) ∧
          ∃ m', IpSpec.Admitted (conf s.config Q S F H) m .takeTransmitted m' ∧ Rel bytes s' m'
      | none => s' = s ∧
          ¬ ∃ m', IpSpec.Admitted (conf s.config Q S F H) m .takeTransmitted m' := by
  obtain ⟨xs, held, hm, hin⟩ := rel.transmitted
  cases xs with
  | nil =>
    have hz : s.transmitted.len = 0#usize := by have := held.1; scalar_tac
    refine ⟨none, s, ?_, rfl, rfl, ?_⟩
    · unfold engine.Ip.take_transmitted fictionet_core.queue.Queue.pop
      simp [hz]
    · rintro ⟨m', h⟩
      cases h with
      | accept t _ =>
        cases t with
        | transmitted d rest head => simp [hm] at head
      | congested lower => exact lower
  | cons x rest =>
    obtain ⟨q', hpop, held'⟩ := QueueProofs.pop_spec s.transmitted (x :: rest) held
    have split := storage_transmitted m (frame bytes x) (rest.map (frame bytes)) (by simp [hm])
    have total := rel.storage
    have bound := s.storage.hBounds
    obtain ⟨c, hc, hcv⟩ := frame_charge bytes inst.coreconvertAsRefSelfSliceU8Inst x
      (hin x (by simp)) (by simp at bound; omega)
    obtain ⟨charge, hch, hchv⟩ := add_ok 1#u64 c (by simp at bound ⊢; omega)
    have le : charge.val ≤ s.storage.val := by
      simp only [hchv, hcv]; simp; omega
    obtain ⟨v, hv, hvv⟩ := release_spec inst { s with transmitted := q' } charge le
    have run : engine.Ip.take_transmitted inst s =
        ok (some x, { s with transmitted := q', storage := v }) := by
      unfold engine.Ip.take_transmitted
      simp [hpop, hc, hch, hv]
    let m' : IpSpec.Machine := { m with transmitted := rest.map (frame bytes) }
    have storage' : m'.storage = v.val := by
      simp only [m']
      simp only [hvv, hchv, hcv]; simp; omega
    have fits' : m'.Fits (conf s.config Q S F H) := by
      have f := rel.fits
      unfold IpSpec.Machine.Fits at f ⊢
      simp only [m', hm, List.length_map, List.length_cons] at f ⊢
      omega
    refine ⟨some x, _, run, rfl, by simp [hm], m',
      .accept (.transmitted m (frame bytes x) (rest.map (frame bytes)) (by simp [hm])) fits', ?_⟩
    exact
      { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
        errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
        sizes := rel.sizes, received := rel.received
        transmitted := ⟨rest, held', rfl, fun o ho => hin o (by simp [ho])⟩
        icmp := rel.icmp, delivered := rel.delivered
        slots := rel.slots, recent := rel.recent, sent := rel.sent, paths := rel.paths
        routes := rel.routes, failed := rel.failed, controls := rel.controls
        errors := rel.errors, storage := storage', fits := fits', distinct := rel.distinct
        oneRoute := rel.oneRoute, onePath := rel.onePath, clock := rel.clock }

/-! ## Releasing a delivery -/

theorem storageList_eraseIdx {α : Type} (f : α → Nat) (l : List α) (k : Nat)
    (hk : k < l.length) :
    IpSpec.storageList f l = IpSpec.storageList f (l.eraseIdx k) + (1 + f l[k]) := by
  simp only [IpSpec.storageList, Admission.charge]
  rw [List.eraseIdx_eq_take_drop_succ]
  conv_lhs => rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

theorem map_eraseIdx {α β : Type} (f : α → β) (l : List α) (k : Nat) :
    (l.eraseIdx k).map f = (l.map f).eraseIdx k := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, List.getElem?_eraseIdx]
  split <;> simp

theorem mask_val (h : U64) : (h &&& 4294967295#u64).val = h.val % 2 ^ 32 := by
  rw [UScalar.val_and]
  have : (4294967295#u64).val = 2 ^ 32 - 1 := by rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

/-- The use count of row `row` of a table, as `uses` reads it. -/
def usesOf {T : Type} {N : Usize} (l : types.Links T N) (row : Nat) : Nat :=
  (l.uses.val.getD row 0#u32).val

/-- The row a handle names: its low 32 bits, when that row holds a delivery
of the chain and has held as many items as the high bits say. -/
def Names {T : Type} {N : Usize} (l : types.Links T N) (c : types.Chain) (handle : Nat)
    (row : Nat) : Prop :=
  row ∈ rowsOf l c ∧ row = handle % 2 ^ 32 ∧ usesOf l row = handle / 2 ^ 32

theorem delivered_at_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (handle : U64) :
    ∃ row, engine.Ip.delivered_at inst s handle = ok row ∧
      if row.val < Q.val then Names s.delivered s.delivered_chain handle.val row.val
      else ∀ x, ¬ Names s.delivered s.delivered_chain handle.val x := by
  obtain ⟨okL, -⟩ := rel.delivered
  have rows1 : [s.delivered_chain].flatMap (rowsOf s.delivered) =
      rowsOf s.delivered s.delivered_chain := by simp
  have endQ : ¬ types.END.val < Q.val := by rw [end_val]; have := rel.sizes.1; omega
  have mv := mask_val handle
  obtain ⟨row, hrow, hrowv⟩ := ok_of_spec (UScalar.cast_inBounds_spec .Usize
    (handle &&& 4294967295#u64) (by
      rw [mv]; have := Nat.mod_lt handle.val (by norm_num : 0 < 2 ^ 32); scalar_tac))
  rw [mv] at hrowv
  unfold engine.Ip.delivered_at
  simp only [show lift (handle &&& 4294967295#u64) = ok (handle &&& 4294967295#u64) from rfl,
    bind_ok, hrow]
  by_cases big : row ≥ Q
  · simp only [big, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp only [endQ, ↓reduceIte]
    rintro x ⟨mem, e, -⟩
    have := okL.below x (by rw [rows1]; exact mem)
    have := okL.fresh
    have := (UScalar.le_equiv _ _).mp big
    omega
  have rq : row.val < Q.val := by
    have : ¬ Q.val ≤ row.val := fun h => big ((UScalar.le_equiv _ _).mpr h)
    omega
  simp only [big, ↓reduceIte]
  obtain ⟨o, ho, hov⟩ := IpRust.index_ok s.delivered.items row rq
  have notN : ¬ row ≥ Q := big
  unfold types.Links.get
  simp only [notN, ↓reduceIte, ho, bind_ok]
  cases o with
  | none =>
    simp only [bind_ok, core.option.Option.is_some]
    refine ⟨_, rfl, ?_⟩
    simp only [endQ, ↓reduceIte]
    rintro x ⟨mem, e, -⟩
    have xQ : x < Q.val := by
      have := okL.below x (by rw [rows1]; exact mem)
      have := okL.fresh
      omega
    have held := (okL.held x xQ).mpr (by rw [rows1]; exact mem)
    obtain ⟨v, hv⟩ := held
    rw [e, ← hrowv, hov] at hv
    cases hv
  | some d =>
    simp only [bind_ok, core.option.Option.is_some]
    obtain ⟨u, hu, huv⟩ := IpRust.index_ok s.delivered.uses row rq
    unfold types.Links.impl.uses
    simp only [notN, ↓reduceIte, hu, bind_ok]
    obtain ⟨u64, hu64, hu64v⟩ := ok_of_spec (UScalar.cast_inBounds_spec .U64 u (by scalar_tac))
    obtain ⟨hi, hhi, hhiv⟩ := ok_of_spec (U64.ShiftRight_IScalar_spec handle 32#i32
      (by decide) (by decide))
    simp only [hu64, hhi, bind_ok]
    have usesv : usesOf s.delivered row.val = u.val := by
      unfold usesOf; simp [List.getD_eq_getElem?_getD, huv]
    have hival : hi.val = handle.val / 2 ^ 32 := by
      rw [hhiv.1, Nat.shiftRight_eq_div_pow]; rfl
    have mem : row.val ∈ rowsOf s.delivered s.delivered_chain := by
      rw [← rows1]
      exact (okL.held row.val rq).mp ⟨d, hov⟩
    by_cases same : u64 = hi
    · simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨row, rfl, ?_⟩
      simp only [rq, ↓reduceIte]
      refine ⟨mem, hrowv, ?_⟩
      rw [usesv, ← hival, ← same, hu64v]
    · have ne : (u64 != hi) = true := by simpa using same
      simp only [ne, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      simp only [endQ, ↓reduceIte]
      rintro x ⟨-, e, ue⟩
      apply same
      apply UScalar.eq_of_val_eq
      rw [hu64v, hival, ← ue, e, ← hrowv, usesv]

theorem storage_forget (m : IpSpec.Machine) (k : Nat) (hk : k < m.delivered.length) :
    m.storage = (m.forgetDelivery k).storage + (1 + (m.delivered[k]).storage) := by
  have e := storageList_eraseIdx IpSpec.Delivery.storage m.delivered k hk
  simp only [IpSpec.Machine.storage, IpSpec.Machine.forgetDelivery] at e ⊢
  omega

/-- `releaseDelivery`, for every handle. When the handle names an
outstanding delivery (its row, at position `k` of the delivery chain, and
that row's use count), the engine forgets it and the spec forgets the
delivery at position `k`, to a related state. Otherwise the handle names no
delivery, and the engine is as it was. -/
theorem release_refines {Draft : Type} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft}
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (handle : U64) :
    ∃ r s', engine.Ip.release inst s handle = ok (r, s') ∧ s'.config = s.config ∧
      if r = true then
        ∃ k row d, (rowsOf s.delivered s.delivered_chain)[k]? = some row ∧
          Names s.delivered s.delivered_chain handle.val row ∧ m.delivered[k]? = some d ∧
          IpSpec.Admitted (conf s.config Q S F H) m (.releaseDelivery d) (m.forgetDelivery k) ∧
          Rel bytes s' (m.forgetDelivery k)
      else s' = s ∧ ∀ row, ¬ Names s.delivered s.delivered_chain handle.val row := by
  obtain ⟨row, hrow, out⟩ := delivered_at_spec bytes inst s m rel handle
  by_cases big : row ≥ Q
  · have nq : ¬ row.val < Q.val := fun h => by have := (UScalar.le_equiv _ _).mp big; omega
    rw [ite_no nq] at out
    have run : engine.Ip.release inst s handle = ok (false, s) := by
      unfold engine.Ip.release; rw [hrow, bind_ok]; simp only [big, ↓reduceIte]
    exact ⟨false, s, run, rfl, by simp only [Bool.false_eq_true, ↓reduceIte, true_and]; exact out⟩
  have rq : row.val < Q.val := by
    have : ¬ Q.val ≤ row.val := fun h => big ((UScalar.le_equiv _ _).mpr h)
    omega
  rw [ite_yes rq] at out
  have names := out
  obtain ⟨mem, -, -⟩ := out
  obtain ⟨okL, xs, holds, hm, hin⟩ := rel.delivered
  obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem mem
  have hk' : k < xs.length := by
    rw [rowsOf, chainRows_length, holds.length] at hk; exact hk
  have hrow' : (rowsOf s.delivered s.delivered_chain)[k]? = some row.val := by
    rw [List.getElem?_eq_getElem hk, hkv]
  obtain ⟨row', hr', item⟩ := holds.items k hk'
  rw [hrow'] at hr'
  cases hr'
  have din := hin xs[k] (List.getElem_mem hk')
  -- The charge.
  have mk : m.delivered[k]? = some (delivery bytes xs[k]) := by simp [hm, hk']
  have mk' : k < m.delivered.length := by simp [hm, hk']
  have split := storage_forget m k mk'
  have mdk : m.delivered[k] = delivery bytes xs[k] := by simp [hm]
  rw [mdk] at split
  have total := rel.storage
  have bound := s.storage.hBounds
  obtain ⟨c, hc, hcv⟩ := delivery_charge bytes inst.coreconvertAsRefSelfSliceU8Inst xs[k] din
    (by simp at bound; omega)
  obtain ⟨charge, hch, hchv⟩ := add_ok 1#u64 c (by simp at bound ⊢; omega)
  -- The table after the removal.
  have clen : 0 < s.delivered_chain.len.val := by rw [holds.length]; omega
  have llen : 0 < s.delivered.len.val := by have := okL.count; simp at this; omega
  obtain ⟨l', c', hrem, removed, hhead, htail, hclen⟩ :=
    remove_spec s.delivered s.delivered_chain row xs[k] rq item clen llen
  obtain ⟨okL', holds'⟩ := remove_chain s.delivered l' s.delivered_chain c' xs k okL holds hk'
    row.val hrow' removed hhead htail hclen
  have le : charge.val ≤ s.storage.val := by rw [hchv, hcv]; simp; omega
  obtain ⟨v, hv, hvv⟩ := release_spec inst
    { s with delivered := l', delivered_chain := c' } charge le
  have notN : ¬ row ≥ Q := big
  obtain ⟨o, ho, hov⟩ := IpRust.index_ok s.delivered.items row rq
  rw [item] at hov
  cases hov
  have run : engine.Ip.release inst s handle =
      ok (true, { s with delivered := l', delivered_chain := c', storage := v }) := by
    unfold engine.Ip.release engine.Ip.forget engine.Ip.delivered_charge engine.delivered_storage
      types.Links.get
    simp [hrow, ho, hc, hch, hrem, hv, show ¬ (Q.val ≤ row.val) by omega]
  refine ⟨true, _, run, rfl, ?_⟩
  simp only [↓reduceIte]
  let m' := m.forgetDelivery k
  have storage' : m'.storage = v.val := by
    simp only [m', hvv, hchv, hcv]; simp; omega
  have fits' : m'.Fits (conf s.config Q S F H) := by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := rel.fits
    have st : m'.storage ≤ m.storage := by simp only [m']; omega
    have len : m'.delivered.length ≤ m.delivered.length := by
      simp only [m', IpSpec.Machine.forgetDelivery, List.length_eraseIdx_of_lt mk']; omega
    exact ⟨le_trans st f1, f2, f3, f4, le_trans len f5, f6, f7, f8, f9, f10⟩
  refine ⟨k, row.val, _, hrow', names, mk,
    .accept (.releaseDelivery m (delivery bytes xs[k]) k mk) fits', ?_⟩
  exact
    { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
      errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
      sizes := rel.sizes, received := rel.received, transmitted := rel.transmitted
      icmp := rel.icmp
      delivered := ⟨okL', xs.eraseIdx k, holds', by
          simp [IpSpec.Machine.forgetDelivery, hm, map_eraseIdx], fun d hd =>
          hin d (List.mem_of_mem_eraseIdx hd)⟩
      slots := rel.slots, recent := rel.recent, sent := rel.sent, paths := rel.paths
      routes := rel.routes, failed := rel.failed, controls := rel.controls
      errors := rel.errors, storage := storage', fits := fits', distinct := rel.distinct
      oneRoute := rel.oneRoute, onePath := rel.onePath, clock := rel.clock }

end Step

end IpRust
