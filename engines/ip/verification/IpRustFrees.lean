import IpRustExpireSlots
import IpRustSettings
import IpRustStep
import IpRustDeliver

/-! # Releasing a held reassembly before a dispatch

`Receive4.whole` may release the reassembly with the datagram's identity
(RFC 791 3.2) and `Receive4.finish` releases the completed one (RFC 791 3.2
step (16)); either way the dispatch starts from `m.put k none`. The engine
passes the reassembly's row (`release`) down to the action that queues the
result, which checks the room with the row's charge freed
(`fits_after(x, slot_charge(release))`) and frees the row only once the
result fits; a refusal leaves the engine as it was.

* `Frees s m release m1`: the spec state the dispatch starts from. With
  `END`, `m` itself; with the row at position `p` of the slot chain, `m`
  without the reassembly at position `p`.
* `FreedAt inst s release s1`: `s1` is `s` with that row freed:
  `free_slot` gives it, and it differs from `s` only in the slot table, the
  slot chain, the fragments table and the storage, less the row's charge.
* `frees_rel`: under `Rel`, the freed engine is related to the start state
  `Frees` names.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Frees

variable {B : Type} (bytes : B → List U8)

/-- With distinct keys, erasing the key at position `p` erases position `p`. -/
theorem filter_key_eraseIdx {β : Type} (l : List (IpSpec.Key × β)) (p : Nat)
    (hp : p < l.length) (nd : (l.map Prod.fst).Nodup) :
    l.filter (fun e => e.1 != l[p].1) = l.eraseIdx p := by
  induction l generalizing p with
  | nil => simp at hp
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    cases p with
    | zero =>
      simp only [List.getElem_cons_zero, List.eraseIdx_cons_zero, List.filter_cons,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      apply List.filter_eq_self.mpr
      intro e he
      simp only [bne_iff_ne, ne_eq]
      intro h
      exact nd.1 (h ▸ List.mem_map_of_mem he)
    | succ q =>
      have hq : q < t.length := by simpa using hp
      have ne : (a.1 != t[q].1) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h
        exact nd.1 (h ▸ List.mem_map_of_mem (List.getElem_mem hq))
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ, List.filter_cons, ne,
        ↓reduceIte, ih q hq nd.2]

/-- The spec state a dispatch starts from when `dispatch4` is given the row
`release`: with `END`, the machine itself; with the row of the slot chain's
position `p`, whose reassembly has the key `k`, the machine without that
reassembly (`Receive4.whole`'s flush, `Receive4.finish`). -/
def Frees {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (release : Usize)
    (m1 : IpSpec.Machine) : Prop :=
  (release = types.END ∧ m1 = m) ∨
    ∃ (p : Nat) (k : IpSpec.Key), (rowsOf s.slots s.slot_chain)[p]? = some release.val ∧
      (m.slots[p]?).map Prod.fst = some k ∧ m1 = m.put k none

/-- `s1` is `s` with the reassembly in row `release` (if any) freed: what
`free_slot` returns, `s` with the slot table, the slot chain, the fragments
table and the storage changed, the storage less the row's charge. -/
def FreedAt {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (release : Usize) (s1 : engine.Ip B Q S F H) : Prop :=
  ∃ c : U64, ∃ l ch f, ∃ v : U64, engine.Ip.slot_charge inst s release = ok c ∧
    c.val ≤ s.storage.val ∧ reassembly.Ip.free_slot inst s release = ok s1 ∧
    s1 = { s with slots := l, slot_chain := ch, fragments := f, storage := v } ∧
    v.val = s.storage.val - c.val

/-- Under `Rel`, freeing the row `Frees` names gives an engine related to
the start state it names. -/
theorem frees_rel {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (release : Usize)
    (m1 : IpSpec.Machine) (fr : Frees s m release m1) :
    ∃ s1, FreedAt inst s release s1 ∧ Rel bytes s1 m1 := by
  rcases fr with ⟨rfl, e⟩ | ⟨p, k, hrow, hk, rfl⟩
  · subst e
    refine ⟨s, ⟨0#u64, s.slots, s.slot_chain, s.fragments, s.storage,
      slot_charge_end bytes inst s _ rel, by simp, free_slot_end bytes inst s _ rel, rfl,
      by simp⟩, rel⟩
  obtain ⟨okS, xs, holdS, okF, inSlots, rin⟩ := rel.slots
  have lenx : xs.length = m.slots.length := inSlots.length_eq
  have hp : p < m.slots.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hk
    simp at hk
  have hpx : p < xs.length := by omega
  obtain ⟨fs, holdF, arr, -⟩ := inSlots.get hpx hp
  obtain ⟨-, gs, -, -, held_, he⟩ := arr
  simp only [List.get_eq_getElem] at he
  have kk : m.slots[p].1 = k := by
    rw [List.getElem?_eq_getElem hp] at hk
    simpa using hk
  -- The row's charge is the spec storage of its reassembly.
  have below : 1 + (m.slots[p].1.storage + m.slots[p].2.storage) ≤ s.storage.val := by
    have e := storageList_eraseIdx (fun e : IpSpec.Key × IpSpec.Reassembly =>
      e.1.storage + e.2.storage) m.slots p hp
    have st := rel.storage
    unfold IpSpec.Machine.storage at st
    omega
  have small : 1 + (slot bytes xs[p] gs).1.storage + (slot bytes xs[p] gs).2.storage < 2 ^ 64 := by
    have := s.storage.hBounds
    rw [← he]
    simp only [UScalarTy.numBits] at this ⊢
    omega
  obtain ⟨c, charge, cv⟩ := slot_storage_spec bytes inst.coreconvertAsRefSelfSliceU8Inst xs[p] gs
    (rin _ (List.getElem_mem hpx)) held_ small
  rw [← he] at cv
  have le : c.val ≤ s.storage.val := by omega
  -- `slot_charge` reads that charge.
  obtain ⟨r, hr, hv⟩ := holdS.items p hpx
  rw [hrow] at hr
  cases hr
  have rows1 : [s.slot_chain].flatMap (rowsOf s.slots) = rowsOf s.slots s.slot_chain := by simp
  have rS : release.val < S.val := by
    have := okS.below release.val (by rw [rows1]; exact List.mem_of_getElem? hrow)
    have := okS.fresh; omega
  have slotCharge : engine.Ip.slot_charge inst s release = ok c := by
    unfold engine.Ip.slot_charge
    rw [links_get_some s.slots release rS xs[p] hv, bind_ok]
    exact charge
  obtain ⟨l, ch, f, v, run, okL, holdL, -, okF', others, vv⟩ :=
    free_slot_spec inst s xs p hpx okS holdS okF fs holdF release hrow c charge le
  -- The spec start state.
  have hput : (m.put k none).slots = m.slots.eraseIdx p := by
    rw [IpSpec.Machine.put_eq, ← kk, filter_key_eraseIdx m.slots p hp rel.distinct]
    simp
  have spec_storage : (m.put k none).storage + c.val = m.storage := by
    have keep : (m.put k none).storage +
        IpSpec.storageList (fun e => e.1.storage + e.2.storage) m.slots =
        m.storage + IpSpec.storageList (fun e => e.1.storage + e.2.storage)
          (m.put k none).slots := by
      unfold IpSpec.Machine.storage
      simp only [IpSpec.Machine.put]
      omega
    have e := storageList_eraseIdx (fun e : IpSpec.Key × IpSpec.Reassembly =>
      e.1.storage + e.2.storage) m.slots p hp
    rw [← hput] at e
    omega
  have put_le : (m.put k none).storage ≤ m.storage := by omega
  have st := rel.storage
  have mem_put : ∀ e ∈ (m.put k none).slots, e ∈ m.slots := by
    intro e he
    rw [hput] at he
    exact List.mem_of_mem_eraseIdx he
  refine ⟨_, ⟨c, l, ch, f, v, slotCharge, le, run, rfl, vv⟩, ?_⟩
  have fits := rel.fits
  have frag : ((m.put k none).slots.map (fun e => e.2.fragments.length)).sum ≤
      (m.slots.map (fun e => e.2.fragments.length)).sum := by
    rw [hput]
    exact Admission.charge_sublist_le (w := fun e : IpSpec.Key × IpSpec.Reassembly =>
      e.2.fragments.length) (List.eraseIdx_sublist _ _)
  exact
    { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
      errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
      sizes := rel.sizes, received := rel.received, transmitted := rel.transmitted
      icmp := rel.icmp, delivered := rel.delivered
      slots := ⟨okL, xs.eraseIdx p, holdL, okF', by
        rw [hput]
        exact slotIn_free bytes s.fragments f xs m.slots p inSlots others, fun r hr =>
          rin r (List.mem_of_mem_eraseIdx hr)⟩
      recent := rel.recent, sent := rel.sent, paths := rel.paths, routes := rel.routes
      failed := rel.failed, controls := rel.controls, errors := rel.errors
      storage := by simp only; omega
      fits := ⟨le_trans put_le fits.1, fits.2.1, fits.2.2.1, fits.2.2.2.1,
          fits.2.2.2.2.1, le_trans frag fits.2.2.2.2.2.1, fits.2.2.2.2.2.2⟩
      distinct := IpSpec.distinct_put _ _ _ rel.distinct
      oneRoute := rel.oneRoute, onePath := rel.onePath, pathFamily := rel.pathFamily
      routeFamily := rel.routeFamily, oneFailed := rel.oneFailed
      freshSlots := fun e he => rel.freshSlots e (mem_put e he)
      zeroHeaders := fun e he => rel.zeroHeaders e (mem_put e he)
      valid := rel.valid, issued := rel.issued, ids := rel.ids }

/-! ## A run with a held row is the run from the freed engine

Each action checks its room with the row's charge freed and frees the row
only once the result fits, and what it reads before that is the same in the
freed engine (only the slot tables and the storage differ). So with a held
row it does what it does from the freed engine with `END`, except that a
refusal leaves the engine as it was before the freeing (`fromFreed`). -/

/-- A run from the freed engine, read from the engine `s` before the
freeing: taken, the same result; refused, `s`. -/
def fromFreed {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (x : Result (Bool × engine.Ip B Q S F H)) : Result (Bool × engine.Ip B Q S F H) := do
  let p ← x
  ok (p.1, if p.1 then p.2 else s)

@[simp] theorem fromFreed_ok {Q S F H : Usize} (s t : engine.Ip B Q S F H) (r : Bool) :
    fromFreed s (ok (r, t)) = ok (r, if r then t else s) := by
  simp [fromFreed]

@[simp] theorem fromFreed_bind {α : Type} {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (x : Result α) (k : α → Result (Bool × engine.Ip B Q S F H)) :
    fromFreed s (Std.bind x k) = Std.bind x fun a => fromFreed s (k a) := by
  simp only [fromFreed]
  exact Std.bind_assoc _ _ _

@[simp] theorem fromFreed_ite {Q S F H : Usize} (s : engine.Ip B Q S F H) (c : Prop)
    [Decidable c] (x y : Result (Bool × engine.Ip B Q S F H)) :
    fromFreed s (if c then x else y) = if c then fromFreed s x else fromFreed s y := by
  split <;> rfl

/-- Through a tuple the translation destructures (`Std.uncurry`). -/
@[simp] theorem fromFreed_uncurry {α β : Type} {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (f : α → β → Result (Bool × engine.Ip B Q S F H)) (p : α × β) :
    fromFreed s (Std.uncurry f p) = Std.uncurry (fun a b => fromFreed s (f a b)) p := by
  cases p
  rfl

/-- The room check with the row's charge freed, from `s`, is the room check
with nothing freed, from the freed engine. -/
theorem fits_after_freed {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (c : U64)
    (le : c.val ≤ s.storage.val) (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (v : U64) (hv : v.val = s.storage.val - c.val)
    (added : U64) :
    reassembly.Ip.fits_after inst s added c =
      reassembly.Ip.fits_after inst
        { s with slots := l, slot_chain := ch, fragments := f, storage := v } added 0#u64 := by
  have room := rel.room
  rw [fits_after_spec inst s added c le room,
    fits_after_spec inst _ added 0#u64 (by simp) (by simp only; omega)]
  simp [hv]

/-- `deliver` with a held row is `deliver` from the freed engine with
`END`, a refusal leaving `s`. -/
theorem deliver_freed {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s s1 : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (rel1 : Rel bytes s1 m1) (release : Usize) (fr : FreedAt inst s release s1)
    (d : engine.Delivery B) (inside : DeliveryIn bytes d)
    (small : 2 * (1 + (delivery bytes d).storage) < 2 ^ 64) :
    receive.Ip.deliver inst s d release = fromFreed s (receive.Ip.deliver inst s1 d types.END) := by
  obtain ⟨c, l, ch, f, v, hc, le, hfree, rfl, hv⟩ := fr
  obtain ⟨xs, held, -, -, -⟩ := rel.received
  obtain ⟨okL, ys, holds, -, -⟩ := rel.delivered
  obtain ⟨n, hn, hnv⟩ := delivery_charge bytes inst.coreconvertAsRefSelfSliceU8Inst d inside
    (by omega)
  obtain ⟨one, ho, hov⟩ := ok_of_spec (UScalar.add_spec (x := 1#u64) (y := n) (by scalar_tac))
  have hov' : one.val = 1 + (delivery bytes d).storage := by simp at hov; omega
  obtain ⟨two, h2, -⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := one) (by scalar_tac))
  unfold receive.Ip.deliver
  simp only [hn, ho, h2, bind_ok, hc, slot_charge_end bytes inst _ m1 rel1,
    free_slot_end bytes inst _ m1 rel1, hfree,
    fits_after_freed bytes inst s m rel c le l ch f v hv, fromFreed_bind, fromFreed_ite,
    fromFreed_ok]
  unfold types.Links.is_full
  simp only [bind_ok]
  by_cases tfull : s.delivered.len ≥ Q
  · simp [tfull]
  have troom : s.delivered.len.val < Q.val := by
    have : ¬ Q.val ≤ s.delivered.len.val := fun h => tfull ((UScalar.le_equiv _ _).mpr h)
    omega
  obtain ⟨kept, hk, -, -⟩ := delivery_clone_spec bytes laws d inside
  obtain ⟨row, l', c', push, -⟩ :=
    push_back_spec s.delivered s.delivered_chain ys kept okL holds troom rel.sizes.1
  obtain ⟨r, q, pushq, -⟩ := QueueProofs.push_spec s.received xs held
    (.Deliver d { row := row, serial := s.next_serial })
  simp [tfull, hk, push, pushq]

/-- `emit_freeing` with a held row is `emit` from the freed engine, a
refusal leaving `s`. -/
theorem emit_freeing_freed {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s s1 : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (rel1 : Rel bytes s1 m1) (release : Usize) (fr : FreedAt inst s release s1)
    (o : engine.Output B) :
    engine.Ip.emit_freeing inst s o release =
      fromFreed s (engine.Ip.emit_freeing inst s1 o types.END) := by
  obtain ⟨c, l, ch, f, v, hc, le, hfree, rfl, hv⟩ := fr
  obtain ⟨xs, held, -, -, -⟩ := rel.received
  obtain ⟨n, hn, hnv⟩ := QueueProofs.len_spec s.received xs held
  unfold engine.Ip.emit_freeing
  simp only [hn, bind_ok, hc, slot_charge_end bytes inst _ m1 rel1,
    free_slot_end bytes inst _ m1 rel1, hfree,
    fits_after_freed bytes inst s m rel c le l ch f v hv, fromFreed_bind, fromFreed_ite,
    fromFreed_ok]
  by_cases full : n ≥ Q
  · simp [full]
  obtain ⟨r, q, push, cases⟩ := QueueProofs.push_spec s.received xs held o
  rcases cases with ⟨-, rfl, -⟩ | ⟨long, -, -⟩
  · simp [full, push]
  · exfalso
    exact full ((UScalar.le_equiv _ _).mpr (by omega))

/-- `outgoing` with a held row is `outgoing` from the freed engine with
`END`, a refusal leaving `s`. -/
theorem outgoing_freed {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s s1 : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (rel1 : Rel bytes s1 m1) (release : Usize) (fr : FreedAt inst s release s1)
    (o : engine.IcmpOutgoing B) :
    receive.Ip.outgoing inst s o release =
      fromFreed s (receive.Ip.outgoing inst s1 o types.END) := by
  obtain ⟨c, l, ch, f, v, hc, le, hfree, rfl, hv⟩ := fr
  obtain ⟨xs, ring, -, -⟩ := rel.icmp
  obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec s.icmp xs ring
  unfold receive.Ip.outgoing
  simp only [hn, bind_ok, hc, slot_charge_end bytes inst _ m1 rel1,
    free_slot_end bytes inst _ m1 rel1, hfree,
    fits_after_freed bytes inst s m rel c le l ch f v hv, fromFreed_bind, fromFreed_ite,
    fromFreed_ok]
  by_cases full : n ≥ Q
  · simp [full]
  obtain ⟨r, q, push, cases⟩ := DequeProofs.push_back_spec s.icmp xs ring o
  rcases cases with ⟨-, rfl, -⟩ | ⟨long, -, -⟩
  · simp [full, push]
  · exfalso
    exact full ((UScalar.le_equiv _ _).mpr (by omega))

/-- `error_goes` reads the configuration only. -/
theorem error_goes_with {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (v : U64) (r : engine.Report B) (credit : U64)
    (quote : engine.Quote) :
    engine.Ip.error_goes inst
        { s with slots := l, slot_chain := ch, fragments := f, storage := v } r credit quote =
      engine.Ip.error_goes inst s r credit quote := rfl

/-- `report` with a held row is `report` from the freed engine with `END`,
a refusal leaving `s`. -/
theorem report_freed {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s s1 : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (rel1 : Rel bytes s1 m1) (release : Usize) (fr : FreedAt inst s release s1)
    (r : engine.Report B) :
    receive.Ip.report inst s r release = fromFreed s (receive.Ip.report inst s1 r types.END) := by
  obtain ⟨c, l, ch, f, v, hc, le, hfree, rfl, hv⟩ := fr
  unfold receive.Ip.report
  simp only [bind_ok, hc, slot_charge_end bytes inst _ m1 rel1,
    free_slot_end bytes inst _ m1 rel1, hfree, error_goes_with,
    fits_after_freed bytes inst s m rel c le l ch f v hv, fromFreed_bind]
  congr 1
  funext o
  cases o with
  | none => simp
  | some octets =>
    simp only [fromFreed_bind, fromFreed_ite, fromFreed_ok]
    congr 1
    funext i
    split
    · simp
    · congr 1
      funext b
      split
      · simp
      · congr 1
        funext o1
        cases o1 with
        | none => simp
        | some octets1 => simp

/-- Freeing the row and taking the input: the freed engine, from either
side. -/
theorem free_true_freed {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s s1 : engine.Ip B Q S F H) (m1 : IpSpec.Machine) (rel1 : Rel bytes s1 m1)
    (release : Usize) (fr : FreedAt inst s release s1) :
    Std.bind (reassembly.Ip.free_slot inst s release) (fun x => ok (true, x)) =
      fromFreed s (Std.bind (reassembly.Ip.free_slot inst s1 types.END) (fun x => ok (true, x))) := by
  obtain ⟨c, l, ch, f, v, hc, le, hfree, rfl, hv⟩ := fr
  simp [hfree, free_slot_end bytes inst _ m1 rel1]

/-- `transport_error` with a held row is `transport_error` from the freed
engine with `END`, a refusal leaving `s`. -/
theorem transport_error_freed {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s s1 : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (rel1 : Rel bytes s1 m1) (release : Usize) (fr : FreedAt inst s release s1)
    (c : engine.Control B) (ipv6 : Bool) :
    receive.Ip.transport_error inst s c ipv6 release =
      fromFreed s (receive.Ip.transport_error inst s1 c ipv6 types.END) := by
  have em := emit_freeing_freed bytes inst s s1 m m1 rel rel1 release fr
  have ft := free_true_freed bytes inst s s1 m1 rel1 release fr
  obtain ⟨cc, l, ch, f, v, hc, le, hfree, rfl, hv⟩ := fr
  unfold receive.Ip.transport_error
  have te : receive.Ip.transport_error_of inst
      { s with slots := l, slot_chain := ch, fragments := f, storage := v } c ipv6 =
      receive.Ip.transport_error_of inst s c ipv6 := rfl
  rw [te, fromFreed_bind]
  refine congrArg _ (funext fun o => ?_)
  cases o with
  | none => exact ft
  | some e => exact em e

/-- `echo4` with a held row is `echo4` from the freed engine with `END`, a
refusal leaving `s`. -/
theorem echo4_freed {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s s1 : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (rel1 : Rel bytes s1 m1) (release : Usize) (fr : FreedAt inst s release s1)
    (c : engine.Control B) :
    receive.Ip.echo4 inst s c release = fromFreed s (receive.Ip.echo4 inst s1 c types.END) := by
  have og := outgoing_freed bytes inst s s1 m m1 rel rel1 release fr
  have ft := free_true_freed bytes inst s s1 m1 rel1 release fr
  obtain ⟨cc, l, ch, f, v, hc, le, hfree, rfl, hv⟩ := fr
  unfold receive.Ip.echo4
  rcases c with ⟨source, destination, hop, fh, spec, header, body⟩
  rcases spec with _ | (a1 | a1)
  · simpa only [fromFreed_bind] using ft
  · rcases source with a2 | a2
    · simp only [fromFreed_bind, fromFreed_ite, fromFreed_uncurry, og, ft]
    · simpa only [fromFreed_bind] using ft
  · simpa only [fromFreed_bind] using ft

end Frees

end IpRust

#print axioms IpRust.filter_key_eraseIdx
#print axioms IpRust.frees_rel
#print axioms IpRust.fits_after_freed
#print axioms IpRust.deliver_freed
#print axioms IpRust.emit_freeing_freed
#print axioms IpRust.outgoing_freed
#print axioms IpRust.error_goes_with
#print axioms IpRust.report_freed
