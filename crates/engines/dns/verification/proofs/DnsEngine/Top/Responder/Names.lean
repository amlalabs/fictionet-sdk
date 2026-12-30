import DnsEngine.Effect.Names.Copied
import DnsEngine.Effect.Names.FromText
import DnsEngine.Effect.Names.FromWire
import DnsEngine.Lemmas.Names.WithCase
import DnsEngine.Lemmas.Responder.Store.Inv

/-! # Every name a program can have is valid

`DnsResponderRun.CallFits` and `DnsResolver.resolver_rfc` ask a program for
valid names (`NameOk`). A program gets a `Name` as `Name::ROOT`, from
`Name::from_text`, `Name::from_wire`, `Name::with_case` or `Name::clone`,
from the server as `Outcome::Missing` or `Stop::Missing`, for which
`MeetsRfc` says it, and from the resolver in `Taken::Answer`
(`DnsResolver.ShowsBelow`) and `Output::Query` (`DnsResolver.SentOk`). The
theorems here say it of the others, and that `Name::from_text` returns for
every text. -/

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

/-- The labels `done` are what `wire` has before `start`. -/
private structure Closed (wire : Array U8 255#usize) (start : Nat) (done : Dns.Name) : Prop where
  labels : ∀ l ∈ done, Dns.Label.Valid l
  flat : wireOf (wire.val.take start) = (done.map (fun l => l.length.toUInt8 :: l)).flatten

/-- With the open label, when it has octets, the labels before `stop`. -/
private theorem Closed.dot {wire : Array U8 255#usize} {start stop : Nat} {done : Dns.Name}
    (before : Closed wire start done) (w : Open wire start stop) (some_ : start + 1 < stop) :
    ∃ more : Dns.Name, Closed wire stop more := by
  obtain ⟨tag, read, count⟩ := w.tag
  have size : wire.val.length = 255 := wire.property
  have := w.inside; have := w.short
  let label := wireOf ((wire.val.drop (start + 1)).take (stop - start - 1))
  have length : label.length = stop - start - 1 := by
    simp only [label, DnsResponderLift.wireOf_length, List.length_take, List.length_drop]; omega
  refine ⟨done ++ [label], ?_, ?_⟩
  · intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact before.labels l h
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
    rw [split, DnsResponderLift.wireOf_append, before.flat]
    simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    rw [← octet]; rfl

private theorem reads_ok {wire : Array U8 255#usize} {start stop : Nat} {nm : names.Name}
    (walk : Reads wire start stop nm) : ∀ done, Closed wire start done → NameOk nm := by
  induction walk with
  | oneDot => exact fun _ _ => root_ok
  | dot opened some_ _ ih =>
    intro done before
    obtain ⟨more, closed⟩ := before.dot opened some_
    exact ih more closed
  | octet opened write _ ih =>
    intro done before
    refine ih done { labels := before.labels, flat := ?_ }
    rw [write, List.take_set_of_le (le_refl _), List.take_set_of_le opened.after.le, before.flat]
  | label opened some_ root =>
    intro done before
    obtain ⟨more, closed⟩ := before.dot opened some_
    have := opened.room some_
    exact nameOk_of_labels closed.labels closed.flat (opened.zeros _ (le_refl _) (by omega)) root
  | root opened root =>
    intro done before
    obtain ⟨tag, read, count⟩ := opened.tag
    have zero : tag = 0#u8 := UScalar.eq_of_val_eq (by rw [count]; simp)
    exact nameOk_of_labels before.labels before.flat (zero ▸ read) root

/-- `from_text` returns for every text, and a name it answers with is valid. -/
theorem from_text_ok (text : Str) :
    ∃ r, names.Name.from_text text = ok r ∧ ∀ nm, r = .Ok nm → NameOk nm := by
  obtain ⟨r, run, reads⟩ := DnsEffect.Lib.ok_of_spec (from_text_spec text)
  exact ⟨r, run, fun nm answer =>
    reads_ok (reads nm answer) [] { labels := by simp, flat := by simp [wireOf] }⟩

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

theorem clone_ok {nm copy : names.Name} (valid : NameOk nm)
    (run : names.Name.Insts.CoreCloneClone.clone nm = ok copy) : NameOk copy :=
  DnsEffect.Lib.ok_inj run ▸ valid

end DnsResponderNames
