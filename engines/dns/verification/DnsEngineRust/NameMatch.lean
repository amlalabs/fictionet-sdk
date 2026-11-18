import DnsEngineRust.NameWalk
import DnsEngineRust.Closing
import DnsNameReads

/-! # `name_is` compares a decoded name (step 4)

Where the octets read a name `n` from a position (`NameReads.Reads`), the
walk of `name_is` from there is the comparison of `n` with the engine's
name without ASCII case (RFC 1035 section 2.3.3): `walk_reads`. The engine's
name is held as its wire form (`nameWire`) from `mine` on, inside its
length (`SuffixAt`). At any name field of a decoded message, `name_is` is
that comparison (`name_is_at`), so at offset 12 it is `Dns.Name.Equiv` of
the first question's name and the engine's name (`name_is_question`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns
open DnsEngine.NameReads

namespace DnsEngineRust

/-- From `mine` on, the engine's wire holds the name `m`, inside `len`. -/
def SuffixAt (wire : List U8) (len mine : Nat) (m : Dns.Name) : Prop :=
  (∀ l ∈ m, Dns.Label.Valid l) ∧ (wire.drop mine).take (nameWire m).length = nameWire m ∧
    mine + (nameWire m).length ≤ len ∧ len ≤ 255

theorem getD_of_suffix {wire w : List U8} {mine i : Nat} (h : (wire.drop mine).take w.length = w)
    (hi : i < w.length) : wire.getD (mine + i) 0#u8 = w.getD i 0#u8 := by
  have := congrArg (fun x : List U8 => x.getD i 0#u8) h
  rw [← this]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ite_true, List.getElem?_drop]

theorem toU8_val (b : UInt8) : (toU8 b).val = b.toNat := by
  rw [toU8, natU8_val]
  exact Nat.mod_eq_of_lt b.toNat_lt

theorem slice_getD {msg : Dns.Bytes} {p b i : Nat} (hi : i < b) :
    Dns.octet msg (p + i) = ((Dns.slice msg p b).getD i 0).toNat := by
  simp only [Dns.octet, Dns.slice, List.getD_eq_getElem?_getD, List.getElem?_take, hi,
    ite_true, List.getElem?_drop]

theorem slice_length {msg : Dns.Bytes} {p b : Nat} (hfit : p + b ≤ msg.length) :
    (Dns.slice msg p b).length = b := by
  simp only [Dns.slice, List.length_take, List.length_drop]
  omega

/-- Two labels of the same length are equal without ASCII case iff their
octets are, one by one. -/
theorem canon_eq_iff {a c : Dns.Label} {b : Nat} (ha : a.length = b) (hc : c.length = b) :
    Dns.Label.canon a = Dns.Label.canon c ↔
      ∀ i < b, foldNat (a.getD i 0).toNat = foldNat (c.getD i 0).toNat := by
  rw [List.ext_getElem_iff]
  simp only [Dns.Label.canon, List.length_map, ha, hc, true_and, List.getElem_map]
  constructor
  · intro h i hi
    have := h i (by omega) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some, foldNat_eq, this]
  · intro h i h1 h2
    have := h i h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    simp only [Option.getD_some, foldNat_eq] at this
    exact UInt8.toNat_inj.mp this

theorem nameWire_ne_nil (m : Dns.Name) : 0 < (nameWire m).length := by
  cases m <;> simp [nameWire]

/-- The first octet of the engine's name: 0 for the root, the label's
length otherwise. -/
theorem first_octet {wire : List U8} {len mine : Nat} {m : Dns.Name} (h : SuffixAt wire len mine m) :
    (wire.getD mine 0#u8).val = match m with | [] => 0 | l :: _ => l.length := by
  have hg := getD_of_suffix (i := 0) h.2.1 (nameWire_ne_nil m)
  simp only [Nat.add_zero] at hg
  rw [hg]
  cases m with
  | nil => rfl
  | cons l ls =>
    have hl := h.1 l (List.mem_cons_self ..)
    simp only [nameWire, List.getD_cons_zero, natU8_val]
    exact Nat.mod_eq_of_lt (by have := hl.2; omega)

/-- The rest of the engine's name after its first label. -/
theorem suffix_tail {wire : List U8} {len mine : Nat} {l : Dns.Label} {ls : Dns.Name}
    (h : SuffixAt wire len mine (l :: ls)) : SuffixAt wire len (mine + l.length + 1) ls := by
  obtain ⟨hv, ht, hle, h255⟩ := h
  have hlen : (nameWire (l :: ls)).length = l.length + 1 + (nameWire ls).length := by
    simp [nameWire]; omega
  refine ⟨fun x hx => hv x (List.mem_cons_of_mem _ hx), ?_, by omega, h255⟩
  have hd := congrArg (List.drop (l.length + 1)) ht
  rw [List.drop_take, List.drop_drop, hlen,
    show l.length + 1 + (nameWire ls).length - (l.length + 1) = (nameWire ls).length by omega]
    at hd
  have hr : List.drop (l.length + 1) (nameWire (l :: ls)) = nameWire ls := by
    simp only [nameWire, List.drop_succ_cons]
    exact List.drop_left' (by simp)
  rw [hr] at hd
  rw [show mine + l.length + 1 = mine + (l.length + 1) by omega]
  exact hd

/-- The label octets of the engine's name, folded. -/
theorem our_label {wire : List U8} {len mine : Nat} {l : Dns.Label} {ls : Dns.Name}
    (h : SuffixAt wire len mine (l :: ls)) {i : Nat} (hi : i < l.length) :
    ourOctet wire (mine + (i + 1)) = foldNat (l.getD i 0).toNat := by
  have hlen : (nameWire (l :: ls)).length = l.length + 1 + (nameWire ls).length := by
    simp [nameWire]; omega
  have hg := getD_of_suffix (i := i + 1) h.2.1 (by omega)
  have h255 : mine + (i + 1) < 255 := by have := h.2.2.1; have := h.2.2.2; omega
  simp only [ourOctet, h255, ite_true, hg]
  simp only [nameWire, List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ (by simpa using hi), List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getD_eq_getElem?_getD]
  cases hx : l[i]? with
  | none => simp at hx; omega
  | some x => simp [toU8_val]

/-- The walk of `name_is` from a position where the octets read `n`
compares `n` with the engine's name, given at least as much fuel as the
read takes. -/
theorem walk_reads {msg : Dns.Bytes} {wire : List U8} {len : Nat} :
    ∀ {here : Nat} {n : Dns.Name} {k : Nat}, Reads msg here n k →
    ∀ fuel, k ≤ fuel → ∀ mine m, SuffixAt wire len mine m →
      walk msg wire len fuel here mine = decide (Dns.Name.canon n = Dns.Name.canon m) := by
  intro here n k hr
  induction hr with
  | @root p h0 =>
    intro fuel hf mine m hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hfo := first_octet hs
    have hpos := nameWire_ne_nil m
    have hmine : mine < len := by have := hs.2.2.1; omega
    rw [walk, h0]
    cases m with
    | nil =>
      simp only at hfo
      have hm : LabelMatch msg wire len p mine :=
        ⟨hmine, by rw [hfo, h0], fun j h1 h2 => by omega⟩
      simp [hm, Dns.Name.canon]
    | cons l ls =>
      simp only at hfo
      have hl := hs.1 l (List.mem_cons_self ..)
      have hm : ¬ LabelMatch msg wire len p mine := by
        intro hm
        have := hm.2.1
        rw [hfo, h0] at this
        have := hl.1
        omega
      simp [hm, Dns.Name.canon]
  | @label p n k hb0 hb64 hfit hr ih =>
    intro fuel hf mine m hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hfo := first_octet hs
    have hmine : mine < len := by have := hs.2.2.1; have := nameWire_ne_nil m; omega
    have hsl := slice_length (p := p + 1) (b := Dns.octet msg p) (by omega)
    rw [walk]
    have hnp : ¬ 192 ≤ Dns.octet msg p := by omega
    have hn0 : ¬ Dns.octet msg p = 0 := by omega
    simp only [hnp, ite_false, hn0]
    cases m with
    | nil =>
      simp only at hfo
      have hm : ¬ LabelMatch msg wire len p mine := by
        intro hm
        have := hm.2.1
        rw [hfo] at this
        omega
      simp [hm, Dns.Name.canon]
    | cons l ls =>
      simp only at hfo
      by_cases hlen : l.length = Dns.octet msg p
      · have hiff : LabelMatch msg wire len p mine ↔
            Dns.Label.canon (Dns.slice msg (p + 1) (Dns.octet msg p)) = Dns.Label.canon l := by
          rw [canon_eq_iff hsl hlen]
          constructor
          · intro hm i hi
            have := hm.2.2 (i + 1) (by omega) (by omega)
            rw [our_label hs (by omega)] at this
            simp only [theirOctet] at this
            rw [show p + (i + 1) = p + 1 + i by omega, slice_getD hi] at this
            exact this
          · intro hall
            refine ⟨hmine, by rw [hfo]; exact hlen, ?_⟩
            intro j h1 h2
            obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
            rw [our_label hs (by omega)]
            simp only [theirOctet]
            rw [show p + (i + 1) = p + 1 + i by omega, slice_getD (b := Dns.octet msg p) (by omega)]
            exact hall i (by omega)
        by_cases hc : Dns.Label.canon (Dns.slice msg (p + 1) (Dns.octet msg p)) =
            Dns.Label.canon l
        · have hm := hiff.mpr hc
          simp only [hm, ite_true]
          have hrest := ih f (by omega) (mine + l.length + 1) ls (suffix_tail hs)
          rw [show p + Dns.octet msg p + 1 = p + 1 + Dns.octet msg p by omega,
            show mine + Dns.octet msg p + 1 = mine + l.length + 1 by omega, hrest]
          simp only [Dns.Name.canon, List.map_cons, List.cons.injEq, hc, true_and]
          exact decide_eq_decide.mpr Iff.rfl
        · have hm : ¬ LabelMatch msg wire len p mine := fun h => hc (hiff.mp h)
          simp [hm, Dns.Name.canon, hc]
      · have hm : ¬ LabelMatch msg wire len p mine := by
          intro hm
          have := hm.2.1
          rw [hfo] at this
          exact hlen this
        have hc : Dns.Label.canon (Dns.slice msg (p + 1) (Dns.octet msg p)) ≠
            Dns.Label.canon l := by
          intro he
          have := congrArg List.length he
          simp only [Dns.Label.canon, List.length_map, hsl] at this
          exact hlen this.symm
        simp [hm, Dns.Name.canon, hc]
  | @pointer p n k h192 hr ih =>
    intro fuel hf mine m hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [walk]
    simp only [h192, ite_true]
    have hlt := octet_lt msg p
    rw [show Dns.octet msg p % 64 = Dns.octet msg p - 192 by omega]
    exact ih f (by omega) mine m hs

/-- A valid name, as a lookup carries it into the engine (`encodeName`),
is held as `SuffixAt` requires, and its view is the name. -/
theorem suffixAt_encodeName {n : Dns.Name} (h : Dns.Name.Valid n) :
    SuffixAt (encodeName n).wire.val (encodeName n).len.val 0 n ∧
      nameView (encodeName n) = n := by
  have hle := nameWire_le (Or.inl h)
  have hlen : (natU8 (nameWire n).length).val = (nameWire n).length := by
    rw [natU8_val, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨h.1, ?_, ?_, ?_⟩, nameView_encode (Or.inl h)⟩
  · simp only [encodeName, Array.from_val, List.drop_zero]
    exact pad_take rfl hle
  · simp only [encodeName, hlen]
    omega
  · simp only [encodeName, hlen]
    exact hle

theorem decodeWith_length {opq : Bool} {msg : Dns.Bytes} {dm : Dns.Message}
    (hd : Dns.decodeWith opq msg = .ok dm) : 12 ≤ msg.length := by
  simp only [Dns.decodeWith, Bind.bind, Except.bind] at hd
  split at hd
  · cases hd
  · omega

/-- `name_is` at any position where the octets read a name within the
message length in steps (a decoded record's owner name, `RowsAt`, or a
name in its RDATA, `RDataReads`) compares that name with the engine's. -/
theorem name_is_reads {B : Type} {R : Usize} (inst : message.Octets B)
    (msg : message.Message B R) {bytes : Slice U8} (hb : inst.octets msg.octets = ok bytes)
    (hlen : bytes.length < 2 ^ 16) (at' : Usize) (hat : at'.val ≤ bytes.length) {n : Dns.Name}
    {k : Nat} (hk : Reads (octetsView bytes) at'.val n k) (hkl : k ≤ bytes.length)
    (nm : names.Name) {m : Dns.Name} (hs : SuffixAt nm.wire.val nm.len.val 0 m) :
    message.Message.name_is inst msg at' nm =
      ok (decide (Dns.Name.canon n = Dns.Name.canon m)) := by
  rw [name_is_spec inst msg hb hlen at' (by omega) nm, walk_reads hk bytes.length hkl 0 m hs]

/-- `name_is` at the position of a name field (`NameAt`: a record's owner
name in `RowsAt`, a question's name in `QuestionsAt`, a name in RDATA in
`RDataReads`) compares that field's name with the engine's. -/
theorem name_is_at {B : Type} {R : Usize} (inst : message.Octets B)
    (msg : message.Message B R) {bytes : Slice U8} (hb : inst.octets msg.octets = ok bytes)
    (hlen : bytes.length < 2 ^ 16) (at' : Usize) {n : Dns.Name} {f : Nat}
    (hn : NameAt (octetsView bytes) at'.val n f)
    (nm : names.Name) {m : Dns.Name} (hs : SuffixAt nm.wire.val nm.len.val 0 m) :
    message.Message.name_is inst msg at' nm =
      ok (decide (Dns.Name.canon n = Dns.Name.canon m)) := by
  obtain ⟨⟨k, hk, hkl⟩, hend⟩ := hn
  have hbd := hend.bounds
  rw [octetsView_length] at hkl hbd
  exact name_is_reads inst msg hb hlen at' (by omega) hk hkl nm hs

/-- `name_is` at offset 12 of a decoded message (the first question's
name, RFC 1035 section 4.1.2) is `Dns.Name.Equiv` of that name and the
engine's name: equal labels without ASCII case. The message is at most
65,535 octets (RFC 1035 section 4.2.2). -/
theorem name_is_question {B : Type} {R : Usize} (inst : message.Octets B)
    (msg : message.Message B R) {bytes : Slice U8} (hb : inst.octets msg.octets = ok bytes)
    (hlen : bytes.length < 2 ^ 16) {opq : Bool} {dm : Dns.Message}
    (hd : Dns.decodeWith opq (octetsView bytes) = .ok dm) {q : Dns.Question}
    (hq : dm.question.head? = some q) (nm : names.Name) {m : Dns.Name}
    (hs : SuffixAt nm.wire.val nm.len.val 0 m) :
    message.Message.name_is inst msg 12#usize nm =
      ok (decide (Dns.Name.canon q.qname = Dns.Name.canon m)) := by
  obtain ⟨f, hat⟩ := decodeWith_question hd hq
  have h12v : (12#usize : Usize).val = 12 := by simp
  exact name_is_at inst msg hb hlen 12#usize (by rw [h12v]; exact hat) nm hs

end DnsEngineRust

#print axioms DnsEngineRust.walk_reads
#print axioms DnsEngineRust.name_is_reads
#print axioms DnsEngineRust.name_is_at
#print axioms DnsEngineRust.name_is_question
#print axioms DnsEngineRust.suffixAt_encodeName
