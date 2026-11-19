import IpRustLinksPush
import IpRustSettings
import IpRustCharge

/-! # Handing a datagram up

`deliver_spec`: the translated `deliver` with no reassembly to release
(`END`), from any related state, for a delivery whose ranges lie in their
buffers. When it takes the delivery, the spec's `Machine.deliver` of its view
fits, the engine is related to it, and the delivery is queued with a handle
that is issued (`HandleIssued`): its serial is the next one and it names the
new last row of the delivery chain, which holds a clone reading as the
delivery (`HoldsAs`). When it does not, the engine is as it was and the
spec's result does not fit (the upper queue or the delivery table is full,
or the budget is spent).

The one machine limit (owner decision 1): a serial is spent per delivery and
serials are 64-bit, so the theorem assumes the next serial is not the last
one. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Deliver

variable {B : Type} (bytes : B → List U8)

/-- A cloned range is the same range of a buffer holding the same octets. -/
theorem held_clone_spec {Draft : Type} {draft : Draft → List U8} {inst : buffer.Buffer B Draft}
    (laws : BufferLaws bytes inst draft) (h : types.Held B) :
    ∃ h', types.Held.Insts.CoreCloneClone.clone inst.corecloneCloneInst h = ok h' ∧
      h'.span = h.span ∧ bytes h'.buf = bytes h.buf := by
  obtain ⟨b, hb, hbv⟩ := laws.clone h.buf
  refine ⟨{ buf := b, span := h.span }, ?_, rfl, hbv⟩
  unfold types.Held.Insts.CoreCloneClone.clone
  simp [hb, fictionet_codec.parse.Span.Insts.CoreCloneClone.clone]

/-- A cloned delivery reads as the delivery and its ranges lie in their
buffers when the delivery's do. -/
theorem delivery_clone_spec {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft) (d : engine.Delivery B)
    (inside : DeliveryIn bytes d) :
    ∃ d', engine.Delivery.Insts.CoreCloneClone.clone inst.corecloneCloneInst d = ok d' ∧
      delivery bytes d' = delivery bytes d ∧ DeliveryIn bytes d' := by
  obtain ⟨h1, e1, s1, b1⟩ := held_clone_spec bytes laws d.header
  obtain ⟨h2, e2, s2, b2⟩ := held_clone_spec bytes laws d.payload
  obtain ⟨h3, e3, s3, b3⟩ := held_clone_spec bytes laws d.invoking
  refine ⟨{ d with header := h1, payload := h2, invoking := h3 }, ?_, ?_, ?_⟩
  · unfold engine.Delivery.Insts.CoreCloneClone.clone
    simp [e1, e2, e3]
  · simp only [delivery, held, s1, s2, s3, b1, b2, b3]
  · obtain ⟨i1, i2, i3⟩ := inside
    refine ⟨?_, ?_, ?_⟩
    · unfold HeldIn at i1 ⊢; rw [s1, b1]; exact i1
    · unfold HeldIn at i2 ⊢; rw [s2, b2]; exact i2
    · unfold HeldIn at i3 ⊢; rw [s3, b3]; exact i3

theorem storage_deliver_fits {cfg : IpSpec.Config} {m : IpSpec.Machine} {d : IpSpec.Delivery}
    (fits : m.Fits cfg) (storage : (m.deliver d).storage ≤ cfg.stateBudget)
    (row : m.received.length + 1 ≤ cfg.receivedRows)
    (table : m.delivered.length + 1 ≤ cfg.deliveredRows) : (m.deliver d).Fits cfg := by
  unfold IpSpec.Machine.Fits at fits ⊢
  simp only [IpSpec.Machine.deliver, List.length_append, List.length_singleton] at fits storage ⊢
  omega

/-- The serial of a row after the serial of `row` is set to `v`. -/
theorem serialOf_set {Q S F H : Usize} (s : engine.Ip B Q S F H) (row : Usize) (hr : row.val < Q.val)
    (v : U64) (y : Nat) :
    serialOf { s with serials := Aeneas.Std.Array.set s.serials row v } y =
      if y = row.val then v.val else serialOf s y := by
  unfold serialOf
  have len : s.serials.val.length = Q.val := s.serials.property
  by_cases e : y = row.val
  · subst e
    simp [Aeneas.Std.Array.set_val_eq, List.getD_eq_getElem?_getD, len, hr]
  · simp [Aeneas.Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), e]

set_option linter.unusedSimpArgs false in
/-- `deliver` with no reassembly to release (see the file header). -/
theorem deliver_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (d : engine.Delivery B) (inside : DeliveryIn bytes d)
    (small : 2 * (1 + (delivery bytes d).storage) < 2 ^ 64)
    (serial : s.next_serial.val + 1 < 2 ^ 64) :
    ∃ r s', receive.Ip.deliver inst s d types.END = ok (r, s') ∧ s'.config = s.config ∧
      HandlesStep s s' ∧
      if r = true then
        (m.deliver (delivery bytes d)).Fits (conf s.config Q S F H) ∧
          Rel bytes s' (m.deliver (delivery bytes d)) ∧
          ∃ h : engine.Handle, h.serial = s.next_serial ∧ HandleIssued bytes s' (.Deliver d h) ∧
            ∃ xs, QueueProofs.Holds s.received xs ∧
              QueueProofs.Holds s'.received (xs ++ [.Deliver d h])
      else s' = s ∧ ¬ (m.deliver (delivery bytes d)).Fits (conf s.config Q S F H) := by
  obtain ⟨xs, held, hm, hin, hfresh⟩ := rel.received
  obtain ⟨okL, ys, holds, hmd, hdin⟩ := rel.delivered
  have room := rel.room
  have rows1 : [s.delivered_chain].flatMap (rowsOf s.delivered) =
      rowsOf s.delivered s.delivered_chain := by simp
  have lenc : s.delivered.len.val = ys.length := by
    have := okL.count; simp at this; rw [this, holds.length]
  obtain ⟨n, hn, hnv⟩ := delivery_charge bytes inst.coreconvertAsRefSelfSliceU8Inst d inside
    (by omega)
  unfold receive.Ip.deliver
  simp only [hn, bind_ok]
  obtain ⟨one, ho, hov⟩ := ok_of_spec (UScalar.add_spec (x := 1#u64) (y := n) (by scalar_tac))
  simp only [ho, bind_ok]
  have hov' : one.val = 1 + (delivery bytes d).storage := by simp at hov; omega
  obtain ⟨q, hq, hqv⟩ := QueueProofs.len_spec s.received xs held
  rw [hq, bind_ok]
  -- The spec's result, its storage and its rows.
  have spec_storage : (m.deliver (delivery bytes d)).storage =
      s.storage.val + 2 * (1 + (delivery bytes d).storage) := by
    rw [IpSpec.storage_deliver, rel.storage]
  by_cases full : q ≥ Q
  · simp only [full, ↓reduceIte]
    refine ⟨false, s, rfl, rfl, HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun fit => ?_⟩
    have r := fit.2.1
    have nq : Q.val ≤ q.val := (UScalar.le_equiv _ _).mp full
    simp only [IpSpec.Machine.deliver, List.length_append, List.length_singleton, hm,
      List.length_map, conf] at r
    omega
  have qroom : q.val < Q.val := by
    have : ¬ Q.val ≤ q.val := fun h => full ((UScalar.le_equiv _ _).mpr h)
    omega
  simp only [full, ↓reduceIte]
  unfold types.Links.is_full
  simp only [bind_ok]
  by_cases tfull : s.delivered.len ≥ Q
  · simp only [tfull, ↓reduceIte]
    refine ⟨false, s, rfl, rfl, HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun fit => ?_⟩
    have r := fit.2.2.2.2.1
    have nq : Q.val ≤ s.delivered.len.val := (UScalar.le_equiv _ _).mp tfull
    simp only [IpSpec.Machine.deliver, List.length_append, List.length_singleton, hmd,
      List.length_map, conf] at r
    omega
  have troom : s.delivered.len.val < Q.val := by
    have : ¬ Q.val ≤ s.delivered.len.val := fun h => tfull ((UScalar.le_equiv _ _).mpr h)
    omega
  simp only [tfull, ↓reduceIte]
  have notmax : ¬ s.next_serial = core.num.U64.MAX := by
    intro e
    have : s.next_serial.val = 2 ^ 64 - 1 := by rw [e]; rfl
    omega
  simp only [notmax, ↓reduceIte]
  obtain ⟨two, h2, h2v⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := one) (by scalar_tac))
  simp only [h2, bind_ok, slot_charge_end bytes inst s m rel]
  have h2v' : two.val = 2 * (1 + (delivery bytes d).storage) := by simp at h2v; omega
  unfold reassembly.Ip.fits_after
  have nonneg : s.storage ≥ 0#u64 := (UScalar.le_equiv _ _).mpr (by simp)
  simp only [nonneg, ↓reduceIte]
  obtain ⟨after, ha, hav⟩ :=
    ok_of_spec (UScalar.sub_spec (x := s.storage) (y := 0#u64) (by simp))
  simp only [ha, bind_ok]
  have hav' : after.val = s.storage.val := by simpa using hav
  have under : ¬ after > s.config.state_budget := by
    intro h
    have := (UScalar.lt_equiv _ _).mp h
    omega
  simp only [under, ↓reduceIte]
  obtain ⟨left, hl, hlv⟩ := ok_of_spec
    (UScalar.sub_spec (x := s.config.state_budget) (y := after) (by omega))
  simp only [hl, bind_ok]
  by_cases fits : two ≤ left
  swap
  · simp only [fits, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨false, s, rfl, rfl, HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun fit => fits ((UScalar.le_equiv _ _).mpr ?_)⟩
    have budget := fit.1
    rw [spec_storage] at budget
    simp only [conf] at budget
    omega
  have fitsv : two.val ≤ left.val := (UScalar.le_equiv _ _).mp fits
  simp only [fits, decide_true, ↓reduceIte, free_slot_end bytes inst s m rel, bind_ok]
  obtain ⟨kept, hk, same, keptIn⟩ := delivery_clone_spec bytes laws d inside
  simp only [hk, bind_ok]
  obtain ⟨row, l', c', push, rowQ, wasFree, notOld, okL', holds', rows', itemRow, itemOther⟩ :=
    push_back_spec s.delivered s.delivered_chain ys kept okL holds troom rel.sizes.1
  have up := update_ok s.serials row s.next_serial rowQ
  simp only [push, bind_ok, up]
  obtain ⟨next, hnext, hnextv⟩ :=
    ok_of_spec (UScalar.add_spec (x := s.next_serial) (y := 1#u64) (by scalar_tac))
  simp only [hnext, bind_ok]
  have hnextv' : next.val = s.next_serial.val + 1 := by simpa using hnextv
  obtain ⟨r, q', pushq, cases⟩ := QueueProofs.push_spec s.received xs held
    (.Deliver d { row := row, serial := s.next_serial })
  simp only [decide_false, Bool.false_eq_true, ↓reduceIte]
  rcases cases with ⟨_, rfl, held'⟩ | ⟨long, -, -⟩
  swap
  · exfalso; omega
  obtain ⟨total, ht, htv⟩ := ok_of_spec
    (UScalar.add_spec (x := s.storage) (y := two) (by scalar_tac))
  simp only [ht, bind_ok]
  -- The state after.
  set s' : engine.Ip B Q S F H :=
    { s with storage := total, received := q', delivered := l', delivered_chain := c',
             serials := Aeneas.Std.Array.set s.serials row s.next_serial, next_serial := next }
    with hs'
  have ser : ∀ y, serialOf s' y = if y = row.val then s.next_serial.val else serialOf s y :=
    serialOf_set s row rowQ s.next_serial
  have rowsS' : rowsOf s'.delivered s'.delivered_chain =
      rowsOf s.delivered s.delivered_chain ++ [row.val] := rows'
  -- Every row of the old chain has an older serial than the new row's.
  have oldSerial : ∀ y ∈ rowsOf s.delivered s.delivered_chain, y ≠ row.val :=
    fun y hy e => notOld (e ▸ hy)
  -- A handle naming a row after the step whose serial is below the old next
  -- serial names an old row.
  have back : ∀ (h : engine.Handle) y, h.serial.val < s.next_serial.val → Names s' h y →
      Names s h y ∧ s'.delivered.items.val[y]? = s.delivered.items.val[y]? := by
    intro h y lt ⟨mem, ey, sy⟩
    have ne : y ≠ row.val := by
      intro e; simp only [ser, e, ↓reduceIte] at sy; omega
    rw [rowsS'] at mem
    rcases List.mem_append.mp mem with mem | mem
    · refine ⟨⟨mem, ey, ?_⟩, itemOther y ne⟩
      simp only [ser, ne, ↓reduceIte] at sy; exact sy
    · exact absurd (List.mem_singleton.mp mem) ne
  have fwd : ∀ (h : engine.Handle) y, Names s h y → Names s' h y := by
    intro h y ⟨mem, ey, sy⟩
    refine ⟨by rw [rowsS']; exact List.mem_append_left _ mem, ey, ?_⟩
    simp only [ser, oldSerial y mem, ↓reduceIte]; exact sy
  have hstep : HandlesStep s s' := by
    refine ⟨⟨by simp only [s']; omega, fun h y lt n => back h y lt n,
      fun h y _ n => .inl (fwd h y n)⟩, fun h y n => .inl (fwd h y n), ?_⟩
    refine ⟨.inl ⟨[row.val], rowsS'⟩, fun y hy _ => itemOther y (oldSerial y hy)⟩
  let hnd : engine.Handle := { row := row, serial := s.next_serial }
  have names : Names s' hnd row.val := by
    refine ⟨by rw [rowsS']; simp, rfl, ?_⟩
    simp only [ser, ↓reduceIte]; rfl
  have freshNew : HandleFresh bytes s' (.Deliver d hnd) := by
    refine ⟨by simp only [s', hnd]; omega, fun y ⟨mem, ey, _⟩ => ?_⟩
    have : y = row.val := ey
    subst this
    exact ⟨kept, itemRow, same⟩
  have freshOld : ∀ o ∈ xs, HandleFresh bytes s' o := by
    intro o ho
    have f := hfresh o ho
    cases o with
    | Deliver d0 h0 =>
      obtain ⟨lt, holds0⟩ := f
      refine ⟨by simp only [s']; omega, fun y n => ?_⟩
      obtain ⟨n0, e⟩ := back h0 y lt n
      unfold HoldsAs; rw [e]
      exact holds0 y n0
    | _ => trivial
  have fit : (m.deliver (delivery bytes d)).Fits (conf s.config Q S F H) := by
    refine storage_deliver_fits rel.fits ?_ ?_ ?_
    · rw [spec_storage]; simp only [conf]; omega
    · simp only [hm, List.length_map, conf]; omega
    · simp only [hmd, List.length_map, conf]; omega
  have storage' : (m.deliver (delivery bytes d)).storage = total.val := by
    rw [spec_storage, htv, h2v']
  refine ⟨true, s', by simp [up, pushq, s'], rfl, hstep, ?_⟩
  simp only [↓reduceIte]
  refine ⟨fit, ?_, hnd, rfl, ⟨freshNew, names⟩, xs, held, held'⟩
  exact
    { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
      errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
      sizes := rel.sizes
      received := ⟨xs ++ [.Deliver d hnd], held', by simp [IpSpec.Machine.deliver, hm, output], by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hin x hx
        · rw [List.mem_singleton.mp hx]; exact inside, by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact freshOld x hx
        · rw [List.mem_singleton.mp hx]; exact freshNew⟩
      transmitted := rel.transmitted, icmp := rel.icmp
      delivered := ⟨okL', ys ++ [kept], holds', by
          simp [IpSpec.Machine.deliver, hmd, same], by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hdin x hx
          · rw [List.mem_singleton.mp hx]; exact keptIn⟩
      slots := rel.slots, recent := rel.recent, sent := rel.sent, paths := rel.paths
      routes := rel.routes, failed := rel.failed, controls := rel.controls
      errors := rel.errors, storage := storage', fits := fit, distinct := rel.distinct
      oneRoute := rel.oneRoute, onePath := rel.onePath, pathFamily := rel.pathFamily
      routeFamily := rel.routeFamily, oneFailed := rel.oneFailed
      freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders, valid := rel.valid
      ids := rel.ids
      issued := by
        intro y hy
        rw [rowsS'] at hy
        rw [ser]
        simp only [s']
        rcases List.mem_append.mp hy with hy | hy
        · simp only [oldSerial y hy, ↓reduceIte]; have := rel.issued y hy; omega
        · simp only [List.mem_singleton.mp hy, ↓reduceIte]; omega }

/-- The machine limit of `deliver` (owner decision 1): once the last serial
is reached, a delivery is refused, whatever reassembly it would release, and
the engine is unchanged. -/
theorem deliver_exhausted {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (d : engine.Delivery B) (inside : DeliveryIn bytes d)
    (small : 2 * (1 + (delivery bytes d).storage) < 2 ^ 64) (release : Usize)
    (last : s.next_serial.val = 2 ^ 64 - 1) :
    receive.Ip.deliver inst s d release = ok (false, s) := by
  obtain ⟨xs, held, -, -, -⟩ := rel.received
  obtain ⟨n, hn, hnv⟩ := delivery_charge bytes inst.coreconvertAsRefSelfSliceU8Inst d inside
    (by omega)
  unfold receive.Ip.deliver
  simp only [hn, bind_ok]
  obtain ⟨one, ho, -⟩ := ok_of_spec (UScalar.add_spec (x := 1#u64) (y := n) (by scalar_tac))
  simp only [ho, bind_ok]
  obtain ⟨q, hq, -⟩ := QueueProofs.len_spec s.received xs held
  rw [hq, bind_ok]
  have ismax : s.next_serial = core.num.U64.MAX := by
    apply UScalar.eq_of_val_eq
    rw [last]
    rfl
  unfold types.Links.is_full
  by_cases full : q ≥ Q <;> by_cases tfull : s.delivered.len ≥ Q <;> simp [full, tfull, ismax]

end Deliver

end IpRust

#print axioms IpRust.deliver_exhausted
#print axioms IpRust.held_clone_spec
#print axioms IpRust.delivery_clone_spec
#print axioms IpRust.deliver_spec
