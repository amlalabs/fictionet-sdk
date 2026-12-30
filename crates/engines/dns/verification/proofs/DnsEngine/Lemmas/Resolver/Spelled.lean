import DnsEngine.Effect.Zones.SameName
import DnsEngine.Lemmas.Names.Zones
import DnsEngine.Lemmas.Resolver.Few
import DnsEngine.Lemmas.Resolver.ReadRows
import DnsEngine.Lemmas.Responder.Echo

/-! # Reading a name at a place of a message

Where the octets spell a name (`Spells`), `Message::name_at` gives that name: its walk never
comes to one place twice, so it has no more steps than the message has octets. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation DnsResponderRun DnsEffect.Responder.Read
open DnsNameWire (usize_at)
open DnsMessage (Spells)

set_option autoImplicit false

namespace DnsResolver

/-- The steps to the root octet are known from the place alone. -/
private theorem steps_eq {o : Dns.Bytes} {j k p : Nat} {n n' : Dns.Name}
    (spells : Spells o j p n) (other : Spells o k p n') : j = k := by
  induction spells generalizing k n' with
  | root => cases other <;> omega
  | label _ _ _ _ ih =>
    cases other with
    | label _ _ _ rest => rw [ih rest]
    | _ => omega
  | pointer _ _ leads _ _ ih =>
    cases other with
    | pointer _ _ leads' _ rest => rw [ih (leads.trans leads'.symm ▸ rest)]
    | _ => omega

private theorem steps_lt {o : Dns.Bytes} {k p : Nat} {n : Dns.Name}
    (spells : Spells o k p n) : k < o.length := by
  suffices ∀ i < k + 1, ∃ p ∈ List.range o.length, ∃ n, Spells o i p n by
    simpa using few (fun _ _ _ ⟨_, one⟩ ⟨_, other⟩ => steps_eq one other) this
  induction spells with
  | @root p inside zero =>
    exact fun i less => ⟨p, List.mem_range.2 inside, [], Nat.lt_one_iff.1 less ▸ .root inside zero⟩
  | @label k p n some_ short inside rest ih =>
    intro i less
    rcases Nat.lt_succ_iff_lt_or_eq.1 less with less | rfl
    · exact ih i less
    · exact ⟨p, List.mem_range.2 (by omega), _, .label some_ short inside rest⟩
  | @pointer k p target n tag inside leads prior rest ih =>
    intro i less
    rcases Nat.lt_succ_iff_lt_or_eq.1 less with less | rfl
    · exact ih i less
    · exact ⟨p, List.mem_range.2 (by omega), _, .pointer tag inside leads prior rest⟩

/-- A label that fits is copied, with its length octet, after the octets that are there. -/
private theorem copy_label {o st : Slice U8} {here len : Usize} {tag : U8} (short : tag.val ≤ 63)
    (inside : here.val + 1 + tag.val ≤ o.length) (fits : len.val + tag.val + 1 ≤ 255)
    (room : st.length = 255) :
    ∃ total size st1, Copy o 0#usize here len st tag total size true st1 ∧
      total.val = len.val + (tag.val + 1) ∧ size.val = tag.val + 1 ∧ st1.length = 255 ∧
      st1.val.take total.val = st.val.take len.val ++ (o.val.drop here.val).take (tag.val + 1) := by
  obtain ⟨total, isTotal⟩ := usize_at (len.val + tag.val + 1) (by scalar_tac)
  obtain ⟨size, isSize⟩ := usize_at (tag.val + 1) (by scalar_tac)
  obtain ⟨copied, st1, copy, iff_, written, -⟩ :=
    DnsResponderEcho.copy_spec o st here size len st.property o.property
  obtain rfl := iff_.2 ⟨by omega, by omega⟩
  have written := written rfl
  refine ⟨total, size, st1, .run short isTotal
    (by rw [DnsEffect.Responder.Names.NAME_MAX_val]; omega) isSize (Nat.zero_add _).symm copy,
    by omega, isSize, ?_, ?_⟩
  · rw [← room, Slice.length, written]
    exact DnsEffect.Responder.Names.copied_length _ _ _ _ _ (by simp at inside ⊢; omega)
      (by simp at room ⊢; omega)
  · rw [written, DnsEffect.Responder.Names.copied, isSize]
    simp only [Slice.length] at inside room
    exact List.take_left' (by simp; omega)

/-- A length octet and its label, as the spec reads them. -/
private theorem label_octets {o : Slice U8} {p k : Nat} (inside : p < o.length) :
    wireOf ((o.val.drop p).take (k + 1)) =
      (Dns.octet wire(o.val) p).toUInt8 :: Dns.slice wire(o.val) (p + 1) k := by
  simp only [Slice.length] at inside
  rw [List.drop_eq_getElem_cons inside, List.take_succ_cons]
  simp [wireOf, Dns.octet, Dns.slice, List.getD_eq_getElem?_getD, inside]
  exact (UInt8.ofNat_toNat (x := ⟨(o.val[p]).bv⟩)).symm

/-- `expand` writes the name that is spelled at `here` after the `len` octets that are there. -/
private theorem expand_spelled {o : Slice U8} {k p : Nat} {n : Dns.Name}
    (spells : Spells wire(o.val) k p n) {here len hops : Usize} {st : Slice U8} (at_ : here.val = p)
    (few : hops.val + k < o.length) (fits : len.val + n.flat.length ≤ 255)
    (room : st.length = 255) :
    ∃ total st1, Expand o 0#usize here len hops st (some total, st1) ∧ st1.length = 255 ∧
      total.val = len.val + n.flat.length ∧
      wireOf (st1.val.take total.val) = wireOf (st.val.take len.val) ++ n.flat := by
  subst at_
  have most : o.length ≤ Usize.max := o.property
  have same : o.length = o.val.length := rfl
  obtain ⟨tag, readTag, isTag⟩ := DnsResponderEcho.names_octet o here
  change tag.val = Dns.octet wire(o.val) here.val at isTag
  generalize place : here.val = p at spells isTag
  subst place
  obtain ⟨hops1, isHops1⟩ := usize_at (hops.val + 1) (by omega)
  cases spells with
  | root inside zero =>
    obtain rfl : tag = 0#u8 := UScalar.eq_of_val_eq (isTag.trans zero)
    simp only [List.length_map] at inside
    obtain ⟨total, size, st1, copy, isTotal, -, room, octets⟩ :=
      copy_label (len := len) (tag := 0#u8) (by simp) (by simpa using inside)
        (by simpa [Dns.Name.flat] using fits) room
    refine ⟨total, st1, .root (by omega) readTag copy rfl, room, isTotal, ?_⟩
    rw [octets, wireOf, List.map_append, ← wireOf, ← wireOf, label_octets inside, zero]
    rfl
  | @label k _ n some_ short inside rest =>
    rw [← isTag] at some_ short inside rest fits ⊢
    simp only [List.length_map] at inside
    have length : (Dns.slice wire(o.val) (here.val + 1) tag.val).length = tag.val := by
      simp [Dns.slice]; omega
    rw [Dns.Wire.flat_cons, length] at fits ⊢
    simp only [List.length_append, List.length_cons, length] at fits ⊢
    obtain ⟨total, size, st1, copy, isTotal, isSize, room, octets⟩ :=
      copy_label (len := len) (tag := tag) (by omega) inside (by omega) room
    obtain ⟨here1, isHere1⟩ := usize_at (here.val + size.val) (by omega)
    obtain ⟨total', st2, walk, room, isTotal', octets'⟩ := expand_spelled rest
      (here := here1) (len := total) (hops := hops1) (by omega) (by omega) (by omega) room
    refine ⟨total', st2, .label (by omega) readTag copy ?_ isHere1 isHops1 walk, room, by omega, ?_⟩
    · rintro rfl
      exact absurd some_ (by simp)
    · rw [octets', octets, wireOf, List.map_append, ← wireOf, ← wireOf,
        label_octets (by omega), ← isTag, List.append_assoc]
  | @pointer k _ target n pointer inside leads prior rest =>
    rw [← isTag] at pointer leads
    simp only [List.length_map] at inside
    obtain ⟨next, isNext⟩ := usize_at (here.val + 1) (by omega)
    obtain ⟨low, readLow, isLow⟩ := DnsResponderEcho.names_octet o next
    change low.val = Dns.octet wire(o.val) next.val at isLow
    rw [isNext] at isLow
    obtain ⟨target, rfl⟩ := usize_at target (by omega)
    obtain ⟨total, st1, walk, rest⟩ := expand_spelled rest
      (here := target) (len := len) (hops := hops1) rfl (by omega) fits room
    exact ⟨total, st1, .back (by omega) readTag
      (.read pointer isNext readLow (by scalar_tac)) prior isHops1 walk, rest⟩
termination_by k

/-- `Message::name_at` gives the name that the octets spell. -/
theorem name_at_spelled {msg : message.Message} {place : Usize} {k : Nat} {n : Dns.Name}
    (valid : n.Valid) (short : msg.octets.length ≤ 65535)
    (spells : Spells wire(msg.octets.val) k place.val n) :
    ∃ nm, message.Message.name_at msg place = ok (some nm) ∧ IsName nm n := by
  have few := steps_lt spells
  have most := valid.2
  rw [← Dns.Wire.length_flat] at most
  simp only [List.length_map] at few
  unfold message.Message.name_at
  generalize Array.repeat 255#usize 0#u8 = wire
  obtain ⟨total, st1, walk, room, isTotal, octets⟩ := expand_spelled spells (here := place)
    (len := 0#usize) (hops := 0#usize) (st := wire.to_slice) rfl
    (by simpa using few) (by simpa using most) (by simp)
  have run := (expand_effect ..).2 ⟨by scalar_tac, walk⟩
  have isLen : (UScalar.cast .U8 total).val = total.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp at isTotal ⊢; omega)
  refine ⟨⟨UScalar.cast .U8 total, wire.from_slice st1⟩, ?_, valid, ?_⟩
  · simp [lift, Array.to_slice_mut, run]
  · rw [DnsEffect.Names.nameBytes_val, isLen, Array.from_slice_val _ _ room, octets]
    simp [wireOf]

/-- `Name::eq` is the comparison of the spec. -/
theorem name_eq {a b : names.Name} {n n' : Dns.Name} (isA : IsName a n) (isB : IsName b n') :
    ∃ same, names.Name.Insts.CoreCmpPartialEqName.eq a b = ok same ∧
      (same = true ↔ Dns.Name.Equiv n n') := by
  have reads : ∀ {nm : names.Name} {n : Dns.Name}, IsName nm n → ∃ rest,
      wire(nm.wire.to_slice.val.drop (0#usize).val) = n.flat ++ rest := by
    intro nm n is_
    refine ⟨wireOf (nm.wire.val.drop nm.len.val), ?_⟩
    rw [← is_.flat, DnsEffect.Names.nameBytes_val]
    simp [wireOf, Array.to_slice, List.take_append_drop]
  obtain ⟨_, readsA⟩ := reads isA
  obtain ⟨_, readsB⟩ := reads isB
  simpa only [names.Name.Insts.CoreCmpPartialEqName.eq, lift, bind_ok] using
    DnsEngineNames.zones_same_name_rfc _ _ _ _ _ _ _ _ isA.valid isB.valid readsA readsB

/-- `Message::is_at` tells whether a record belongs to the name. -/
theorem is_at_eq {msg : message.Message} {row : message.RecordAt} {nm : names.Name}
    {own n : Dns.Name} (short : msg.octets.length ≤ 65535)
    (owner : NameAt msg.octets row.name_at own) (is_ : IsName nm n) :
    ∃ at_, message.Message.is_at msg row nm = ok at_ ∧ (at_ = true ↔ Dns.Name.Equiv own n) := by
  obtain ⟨valid, k, spells⟩ := owner
  obtain ⟨own', read, isOwn⟩ := name_at_spelled
    (place := UScalar.cast .Usize row.name_at) valid short (by simpa using spells)
  simpa only [message.Message.is_at, lift, bind_ok, read] using name_eq isOwn is_

end DnsResolver
