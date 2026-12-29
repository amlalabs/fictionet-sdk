import DnsEngine.Effect.Names.Copied
import DnsEngine.Effect.Names.FromAscii
import DnsEngine.Effect.Names.FromWire
import DnsEngine.Lemmas.Names.WithCase
import DnsEngine.Lemmas.Responder.Store.Inv

/-! # Every name a program can have is valid

`DnsResponderRun.CallFits` asks a program for valid names (`NameOk`). A
program gets a `Name` as `Name::ROOT`, from `Name::from_text` or
`Name::from_wire`, from `Name::with_case`, and from the server as
`Outcome::Missing` or `Stop::Missing`, for which `MeetsRfc` says it. The
theorems here say it of the others. `Name::from_text` is `ROOT` for `"."` and
`Name::from_ascii` of the text's octets otherwise; that step is not
translated. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Names DnsResponderRun

set_option autoImplicit false

namespace DnsResponderNames

/-- Valid labels in wire form and the root octet after them make a valid name. -/
private theorem nameOk_of_labels {wire : Array U8 255#usize} {len : U8} {k : Nat} {n : Dns.Name}
    (labels : ∀ l ∈ n, Dns.Label.Valid l)
    (flat : wireOf (wire.val.take k) = (n.map (fun l => l.length.toUInt8 :: l)).flatten)
    (root : wire.val[k]? = some 0#u8) (size : len.val = k + 1) : NameOk { len, wire } := by
  have octets : wireOf (nameBytes { len, wire }).val = n.flat := by
    rw [nameBytes_val]
    show wireOf (wire.val.take len.val) = _
    rw [size, List.take_add_one, root, DnsResponderLift.wireOf_append, flat]
    rfl
  refine ⟨n, ⟨labels, ?_⟩, octets⟩
  rw [← Dns.Wire.length_flat, ← octets, DnsResponderLift.wireOf_length]
  have := nameBytes_length { len, wire }
  simp only [Slice.length] at this
  rw [this]; scalar_tac

theorem root_ok : NameOk names.Name.ROOT := by
  refine nameOk_of_labels (wire := names.Name.ROOT.wire) (len := names.Name.ROOT.len) (k := 0) (n := [])
    (by simp) rfl ?_ ?_
  · rw [name_root_wire_val]; rfl
  · rw [name_root_len]; rfl

/-- What `from_ascii` has written: the labels `done` before `start`, the open
label's length octet there and its octets up to `stop`, then zeros. -/
private structure Written (wire : Array U8 255#usize) (start stop : Nat) (done : Dns.Name) : Prop where
  labels : ∀ l ∈ done, Dns.Label.Valid l
  flat : wireOf (wire.val.take start) = (done.map (fun l => l.length.toUInt8 :: l)).flatten
  open_ : start < stop
  inside : stop ≤ 255
  room : start + 1 < stop → stop ≤ 254
  short : stop - start ≤ 64
  tag : ∃ tag : U8, wire.val[start]? = some tag ∧ tag.val = stop - start - 1
  zeros : ∀ j, stop ≤ j → j < 255 → wire.val[j]? = some 0#u8

/-- With the open label, when it has octets, the labels before `stop`. -/
private theorem Written.close {wire : Array U8 255#usize} {start stop : Nat} {done : Dns.Name}
    (w : Written wire start stop done) (some_ : start + 1 < stop) :
    ∃ more : Dns.Name, (∀ l ∈ more, Dns.Label.Valid l) ∧
      wireOf (wire.val.take stop) = (more.map (fun l => l.length.toUInt8 :: l)).flatten := by
  obtain ⟨tag, read, count⟩ := w.tag
  have size : wire.val.length = 255 := wire.property
  have := w.inside; have := w.short
  let label := wireOf ((wire.val.drop (start + 1)).take (stop - start - 1))
  have length : label.length = stop - start - 1 := by
    simp only [label, DnsResponderLift.wireOf_length, List.length_take, List.length_drop]; omega
  refine ⟨done ++ [label], ?_, ?_⟩
  · intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact w.labels l h
    · rw [List.mem_singleton.mp h]; exact ⟨by omega, by omega⟩
  · have split : wire.val.take stop =
        wire.val.take start ++ tag :: (wire.val.drop (start + 1)).take (stop - start - 1) := by
      conv_lhs => rw [show stop = start + 1 + (stop - start - 1) by omega]
      rw [List.take_add, List.take_add_one, read]
      simp
    have octet : UInt8.ofBitVec tag.bv = label.length.toUInt8 := by
      rw [length, ← count]
      apply UInt8.toNat_inj.mp
      simp [Nat.toUInt8]
    rw [split, DnsResponderLift.wireOf_append, w.flat]
    simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    rw [← octet]; rfl

private theorem reads_ok {wire : Array U8 255#usize} {start stop : Usize} {nm : names.Name}
    (walk : Reads wire start stop nm) : ∀ done, Written wire start.val stop.val done → NameOk nm := by
  induction walk with
  | @dot wire start stop next nm some_ step _ ih =>
    intro done w
    have := w.open_
    have := w.room (by omega)
    obtain ⟨more, labels, flat⟩ := w.close (by omega)
    refine ih more {
      labels, flat, open_ := by omega, inside := by omega, room := by omega, short := by omega,
      tag := ⟨0#u8, w.zeros _ (le_refl _) (by omega), ?_⟩, zeros := fun j h => w.zeros j (by omega) }
    rw [step]; simp
  | @octet wire grown start stop next nm octet tag tag1 short room read count write step _ ih =>
    intro done w
    have := w.open_
    have size : wire.val.length = 255 := wire.property
    obtain ⟨tag0, read0, count0⟩ := w.tag
    rw [List.getElem?_set_ne (by omega), read0, Option.some.injEq] at read
    subst read
    refine ih done {
      labels := w.labels, flat := ?_, open_ := by omega, inside := by omega,
      room := by omega, short := by omega, tag := ⟨tag1, ?_, by omega⟩, zeros := fun j h k => ?_ }
    · rw [write, List.take_set_of_le (le_refl _), List.take_set_of_le (by omega), w.flat]
    · rw [write, List.getElem?_set_self (by simp; omega)]
    · rw [write, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact w.zeros j (by omega) k
  | @label wire start stop len some_ root =>
    intro done w
    obtain ⟨more, labels, flat⟩ := w.close some_
    have := w.room some_
    refine nameOk_of_labels labels flat (w.zeros _ (le_refl _) (by omega)) ?_
    rw [root, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
  | @root wire start stop none_ =>
    intro done w
    have := w.open_; have := w.inside
    obtain ⟨tag, read, count⟩ := w.tag
    have zero : tag = 0#u8 := UScalar.eq_of_val_eq (by rw [count]; simp; omega)
    refine nameOk_of_labels w.labels w.flat (zero ▸ read) ?_
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
    omega

/-- A name that a text's octets spell. -/
theorem from_ascii_ok {text : Slice U8} {nm : names.Name}
    (run : names.Name.from_ascii text = ok (.Ok nm)) : NameOk nm := by
  have zeros : ∀ j, j < 255 → (Array.repeat 255#usize 0#u8).val[j]? = some 0#u8 := by
    intro j h
    rw [Array.repeat_val]
    exact List.getElem?_replicate_of_lt h
  exact reads_ok (from_ascii_reads run) [] {
    labels := by simp, flat := by simp [wireOf], open_ := by simp, inside := by simp, room := by simp,
    short := by simp, tag := ⟨0#u8, zeros 0 (by omega), by simp⟩, zeros := fun j _ h => zeros j h }

open DnsResponderStore in
/-- A name made from its wire form, which is all of the octets given. -/
theorem from_wire_ok {wire : Slice U8} {nm : names.Name}
    (run : names.Name.from_wire wire = ok (.Ok nm)) : ∃ n, IsName nm n ∧ wireOf wire.val = n.flat := by
  have made := from_wire_name run
  obtain ⟨n, hn⟩ :=
    validName_true ((DnsEffect.Zones.valid_name_effect wire 0#usize true).mp made.named) rfl (le_refl _)
  have hls := hn.labels; have hlen := hn.room
  obtain ⟨post, hpost⟩ := hn.at_
  rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hpost
  have hroom := congrArg List.length hpost
  simp only [DnsResponderLift.wireOf_length, List.length_append] at hroom
  obtain ⟨stop, hend, hstop⟩ := name_end_flat wire n 0#usize hls ⟨post, by simpa using hpost⟩
    (by have : wire.length = wire.val.length := rfl; scalar_tac)
  rw [made.ends, ok.injEq] at hend
  subst hend
  simp only [Slice.len_val, Slice.length] at hstop
  have hp : post = [] := List.length_eq_zero_iff.mp (by simp at hstop; omega)
  have flat : wireOf wire.val = n.flat := by rw [hpost, hp, List.append_nil]
  obtain ⟨copy, hcopy, octets⟩ := copied_eq wire 0#usize (Slice.len wire) (by simp)
    (by simp only [Slice.len_val, Slice.length]; simp at hstop hlen; omega)
  rw [made.copied, ok.injEq] at hcopy
  subst hcopy
  refine ⟨n, ⟨⟨hls, by rw [← Dns.Wire.length_flat]; simpa using hlen⟩, ?_⟩, flat⟩
  rw [octets, ← flat]
  simp

/-- `with_case` of a valid name. -/
theorem with_case_ok {nm cased : names.Name} {case : Array U8 32#usize} (valid : NameOk nm)
    (run : names.Name.with_case nm case = ok cased) : NameOk cased := by
  obtain ⟨n, hn⟩ := valid
  obtain ⟨m, hm, flat⟩ := DnsEngineNames.with_case_preserves_valid nm cased case run
    ⟨n, hn.valid, by have := hn.flat; rwa [nameBytes_val] at this⟩
  exact ⟨m, hm, by rw [nameBytes_val]; exact flat⟩

end DnsResponderNames
