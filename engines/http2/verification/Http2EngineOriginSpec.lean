import Http2EngineSpec
import Http2EngineSplit

/-! # The spec's `originKey` on octet lists

`Http2Spec.Interface.originKey` (RFC 3986 sections 3.2, 6.2.2 and 6.2.3)
reads the normalized authority as a Lean `String` (`uriString`: each octet
is one character, so octets past 127 are Latin-1 characters), splits it
with `String.splitOn`, reads ports with `String.toNat?`, and writes the key
back with `ascii` (UTF-8). This file states the same function on octet
lists, with no strings: `keyB`, and proves `originKey_eq`:
`originKey scheme a = (lower scheme, keyB scheme a)`.

Parts, each against its string counterpart: `splitOn_uriString`
(`splitL`), `startsWith_uriString`, `endsWith_uriString`, `portNumber_eq`
(`decimal`), `hexWord_eq` (`hexB`), `ipv4Words_eq` (`ipv4B`),
`ipv6Side_eq` (`ipv6SideB`), `ipv6Words_eq` (`ipv6B`), `canonicalHost_eq`
(`hostB`). No translation is imported.
-/

namespace Http2EngineOriginSpec

open Http2Spec.Interface Http2EngineSplit

/-! ## Octets as characters -/

/-- The character `uriString` makes of an octet. -/
def chr (b : UInt8) : Char := Char.ofNat b.toNat

theorem chr_toNat : ∀ b : UInt8, (chr b).toNat = b.toNat := by decide

theorem chr_inj {a b : UInt8} (h : chr a = chr b) : a = b := by
  have := congrArg Char.toNat h
  rw [chr_toNat, chr_toNat] at this
  exact UInt8.toNat_inj.1 this

theorem chr_injective : Function.Injective chr := fun _ _ h => chr_inj h

theorem uriString_eq (bs : List UInt8) : uriString bs = String.ofList (bs.map chr) := rfl

theorem uriString_toList (bs : List UInt8) : (uriString bs).toList = bs.map chr := by
  simp [uriString, chr]

theorem uriString_append (a b : List UInt8) : uriString (a ++ b) = uriString a ++ uriString b := by
  simp [uriString, String.ofList_append]

/-- The UTF-8 octets of the character an octet stands for. -/
def latin1 (b : UInt8) : List UInt8 :=
  if b < 128 then [b] else [(0xC0 : UInt8) ||| (b >>> 6), (0x80 : UInt8) ||| (b &&& 0x3F)]

theorem utf8_chr : ∀ b : UInt8, String.utf8EncodeChar (chr b) = latin1 b := by decide

theorem byteArray_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  suffices h : ∀ i r, ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i by
    rw [ByteArray.toList]; simpa using h 0 []
  have hs : bs.size = bs.data.toList.length := by rw [Array.length_toList]; rfl
  intro i r
  induction h : bs.size - i generalizing i r with
  | zero =>
    rw [ByteArray.toList.loop]
    have hn : ¬ i < bs.size := by omega
    simp only [hn, ↓reduceIte]
    have hl : bs.data.toList.length ≤ i := by omega
    rw [List.drop_eq_nil_of_le hl, List.append_nil]
  | succ n ih =>
    rw [ByteArray.toList.loop]
    have hi : i < bs.size := by omega
    simp only [hi, ↓reduceIte]
    rw [ih (i + 1) _ (by omega)]
    have hd : i < bs.data.toList.length := by omega
    rw [List.drop_eq_getElem_cons hd]
    have hg : bs.get! i = bs.data.toList[i] := by
      obtain ⟨a⟩ := bs
      simp only [ByteArray.get!, Array.getElem_toList]
      exact getElem!_pos a i (by simpa using hd)
    rw [hg]
    simp

theorem ascii_ofList (cs : List Char) : ascii (String.ofList cs) = cs.flatMap String.utf8EncodeChar := by
  simp [ascii, byteArray_toList, String.toByteArray_ofList, List.utf8Encode]

theorem ascii_append (s t : String) : ascii (s ++ t) = ascii s ++ ascii t := by
  rw [← String.ofList_toList (s := s), ← String.ofList_toList (s := t), ← String.ofList_append,
    ascii_ofList, ascii_ofList, ascii_ofList, List.flatMap_append]

theorem ascii_uriString (bs : List UInt8) : ascii (uriString bs) = bs.flatMap latin1 := by
  rw [uriString, ascii_ofList, List.flatMap_map]
  congr 1; funext b; exact utf8_chr b

/-! ## Splitting, prefixes and suffixes -/

theorem isPrefixOf_map {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (f : α → β)
    (hf : Function.Injective f) :
    ∀ (p l : List α), (p.map f).isPrefixOf (l.map f) = p.isPrefixOf l
  | [], _ => by simp [List.isPrefixOf]
  | _ :: _, [] => by simp [List.isPrefixOf]
  | a :: p, b :: l => by
    simp only [List.map_cons, List.isPrefixOf, isPrefixOf_map f hf p l]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact hf.eq_iff

theorem modifyHead_map {α β : Type} (f : α → β) (c : α) (L : List (List α)) :
    (L.map (List.map f)).modifyHead (f c :: ·) = (L.modifyHead (c :: ·)).map (List.map f) := by
  cases L <;> rfl

/-- `splitL` commutes with an injective map of the elements. -/
theorem splitL_map {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (f : α → β)
    (hf : Function.Injective f) (sep : List α) :
    ∀ (n : Nat) (l : List α), l.length < n →
      splitL (sep.map f) (l.map f) = (splitL sep l).map (List.map f) := by
  intro n
  induction n with
  | zero => intro l h; omega
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simp [splitL_nil]
    | cons c cs =>
      rw [List.map_cons, splitL_cons, splitL_cons, ← List.map_cons, isPrefixOf_map f hf]
      by_cases h : sep ≠ [] ∧ sep.isPrefixOf (c :: cs) = true
      · have h' : sep.map f ≠ [] ∧ sep.isPrefixOf (c :: cs) = true := by simpa using h
        have h0 : sep.length ≠ 0 := by simpa using h.1
        simp only [show (sep.map f ≠ [] ∧ sep.isPrefixOf (c :: cs) = true) = True from eq_true h',
          show (sep ≠ [] ∧ sep.isPrefixOf (c :: cs) = true) = True from eq_true h, ↓reduceIte, List.map_cons]
        rw [show f c :: List.map f cs = (c :: cs).map f from rfl, List.length_map, ← List.map_drop,
          ih _ (by simp at hl ⊢; omega)]
        rfl
      · have h' : ¬ (sep.map f ≠ [] ∧ sep.isPrefixOf (c :: cs) = true) := by simpa using h
        simp only [h, h', ↓reduceIte]
        rw [ih cs (by simp at hl; omega), modifyHead_map]

/-- `String.splitOn` of `uriString` at a separator of octets. -/
theorem splitOn_uriString (bs sep : List UInt8) (s : String) (hs : s.toList = sep.map chr)
    (hne : sep ≠ []) : (uriString bs).splitOn s = (splitL sep bs).map uriString := by
  rw [splitOn_eq _ _ (by rw [hs]; simpa using hne), uriString_toList, hs,
    splitL_map chr chr_injective sep (bs.length + 1) bs (by omega), List.map_map]
  rfl

theorem startsWith_uriString (bs : List UInt8) :
    (uriString bs).startsWith "[" = (bs.head? == some 91) := by
  rw [Bool.eq_iff_iff, String.startsWith_string_iff, uriString_toList]
  cases bs with
  | nil => simp
  | cons b bs =>
    simp only [List.map_cons, List.head?_cons, beq_iff_eq, Option.some.injEq]
    rw [show "[".toList = [chr 91] from rfl, List.cons_prefix_cons]
    simp only [List.nil_prefix, and_true]
    exact ⟨fun h => (chr_inj h).symm, fun h => by rw [h]⟩

theorem endsWith_uriString (bs : List UInt8) :
    (uriString bs).endsWith "]" = (bs.getLast? == some 93) := by
  rw [Bool.eq_iff_iff, show (uriString bs).endsWith "]" = (uriString bs).toSlice.endsWith "]" from rfl,
    String.Slice.endsWith_string_iff, String.copy_toSlice, uriString_toList]
  rw [show "]".toList = [chr 93] from rfl, List.suffix_iff_eq_drop, List.getLast?_eq_getElem?]
  constructor
  · intro h
    have hl : bs.length ≠ 0 := by
      intro h0; rw [List.length_eq_zero_iff.1 h0] at h; simp at h
    have := congrArg List.head? h
    simp [List.head?_drop, List.getElem?_map] at this
    obtain ⟨x, hx, hxc⟩ := this
    simp only [beq_iff_eq]
    rw [show bs.length - 1 = bs.length - 1 from rfl, hx, chr_inj hxc]
  · intro h
    simp only [beq_iff_eq] at h
    have hl : bs.length ≠ 0 := by intro h0; rw [List.length_eq_zero_iff.1 h0] at h; simp at h
    have hlast : bs[bs.length - 1]? = some 93 := h
    rw [List.length_map]
    apply List.ext_getElem?
    intro k
    rcases k with _ | k
    · simp [List.getElem?_drop, List.getElem?_map, hlast]
    · simp [List.getElem?_drop, List.getElem?_map]
      omega


/-! ## Ports: `String.toNat?` on digits -/

theorem chr_isDigit : ∀ b : UInt8, (chr b).isDigit = decide (48 ≤ b.toNat ∧ b.toNat ≤ 57) := by
  decide

/-- The state of `String.Slice.isNat` after a list of digits. -/
theorem isNat_loop : ∀ (l : List Char) (b : Bool), l.all Char.isDigit = true →
    forIn (m := Id) l ((none : Option Bool), b) (fun c (st : Option Bool × Bool) =>
      if c = '_' then
        if (!st.2) = true then pure (ForInStep.done (some false, st.2))
        else pure (ForInStep.yield (none, false))
      else if c.isDigit = true then pure (ForInStep.yield (none, true))
      else pure (ForInStep.done (some false, st.2))) = ((none : Option Bool), b || l ≠ [])
  | [], b, _ => by simp; rfl
  | c :: l, b, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hc : c ≠ '_' := by intro e; subst e; simp at h
    simp only [List.forIn_cons, hc, ↓reduceIte, h.1, pure_bind]
    rw [isNat_loop l true h.2]
    simp

theorem foldl_digits (l : List Char) (h : l.all Char.isDigit = true) (acc : Nat) :
    l.foldl (fun n c => if c = '_' then n else n * 10 + (c.toNat - 48)) acc =
      l.foldl (fun n c => n * 10 + (c.toNat - 48)) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons c l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hc : c ≠ '_' := by intro e; subst e; simp at h
    simp only [List.foldl_cons, hc, ↓reduceIte]
    exact ih h.2 _

theorem toNat?_digits (l : List Char) (h0 : l ≠ []) (hd : l.all Char.isDigit = true) :
    (String.ofList l).toNat? = some (l.foldl (fun n c => n * 10 + (c.toNat - 48)) 0) := by
  simp only [String.toNat?, String.Slice.toNat?, String.Slice.isNat]
  simp only [String.Slice.forIn_eq_forIn_toList, String.Slice.foldl_eq_foldl_toList,
    String.copy_toSlice, String.toList_ofList]
  rw [isNat_loop l false hd]
  have h48 : '0'.toNat = 48 := rfl
  simp [h0, h48, foldl_digits l hd]
  rfl

theorem foldl_chr (p : List UInt8) (h : p.all (fun b => 48 ≤ b.toNat && b.toNat ≤ 57) = true)
    (acc : Nat) :
    (p.map chr).foldl (fun n c => n * 10 + (c.toNat - 48)) acc =
      p.foldl (fun n b => n * 10 + b.toNat - 48) acc := by
  induction p generalizing acc with
  | nil => rfl
  | cons b p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, List.foldl_cons, chr_toNat]
    rw [show acc * 10 + (b.toNat - 48) = acc * 10 + b.toNat - 48 by omega]
    exact ih h.2 _

theorem all_chr_isDigit (p : List UInt8) :
    (p.map chr).all Char.isDigit = p.all (fun b => 48 ≤ b.toNat && b.toNat ≤ 57) := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [chr_isDigit, ih]

/-- RFC 3986 section 3.2.3: the spec's `portNumber` is `decimal` of the octets. -/
theorem portNumber_eq (p : List UInt8) : portNumber (uriString p) = decimal p := by
  unfold portNumber decimal
  rw [uriString_toList, all_chr_isDigit]
  by_cases hd : p.all (fun b => 48 ≤ b.toNat && b.toNat ≤ 57) = true
  · cases p with
    | nil =>
      simp only [List.all_nil, ↓reduceIte, List.isEmpty_nil, Bool.true_or,
        uriString_eq, List.map_nil, String.toNat?, String.Slice.toNat?, String.Slice.isNat,
        String.Slice.forIn_eq_forIn_toList, String.copy_toSlice, String.toList_ofList]
      rfl
    | cons b p =>
      simp only [hd, ↓reduceIte, List.isEmpty_cons, Bool.not_true, Bool.or_self, Bool.false_eq_true]
      rw [uriString_eq, toNat?_digits _ (by simp) (by rw [all_chr_isDigit]; exact hd)]
      rw [foldl_chr _ hd]
  · simp only [Bool.not_eq_true] at hd
    simp [hd]


/-! ## Hexadecimal and decimal parts of hosts -/

theorem uriString_isEmpty (p : List UInt8) : (uriString p).isEmpty = p.isEmpty := by
  cases p with
  | nil => rfl
  | cons b p =>
    rw [Bool.eq_iff_iff, String.isEmpty_iff]
    simp only [List.isEmpty_cons, Bool.false_eq_true, iff_false]
    intro h
    have := congrArg String.toList h
    simp [uriString_toList] at this

theorem uriString_contains (p : List UInt8) : (uriString p).contains '.' = p.contains 46 := by
  rw [String.contains_char_eq, uriString_toList]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨b, hb, hc⟩
    have : b = 46 := chr_inj (by rw [hc]; rfl)
    rwa [← this]
  · intro h; exact ⟨46, h, rfl⟩

/-- One step of `hexWord`'s fold. -/
def hexStep (acc : Option Nat) (b : UInt8) : Option Nat :=
  acc.bind (fun n => (hexValue b).map (fun v => 16 * n + v))

/-- `hexWord` on octets: one to four hexadecimal digits. -/
def hexB (g : List UInt8) : Option Nat :=
  if g.isEmpty || 4 < g.length then none else g.foldl hexStep (some 0)

theorem foldl_hexStep_none (l : List UInt8) : l.foldl hexStep none = none := by
  induction l with
  | nil => rfl
  | cons b l ih => simpa [hexStep] using ih

theorem foldl_hexStep_bad (l : List UInt8) (h : ∃ b ∈ l, hexValue b = none) (acc : Option Nat) :
    l.foldl hexStep acc = none := by
  induction l generalizing acc with
  | nil => simp at h
  | cons b l ih =>
    rw [List.foldl_cons]
    by_cases hb : hexValue b = none
    · have : hexStep acc b = none := by simp [hexStep, hb]
      rw [this, foldl_hexStep_none]
    · obtain ⟨x, hx, hxv⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hxv hb
      · exact ih ⟨x, hx, hxv⟩ _

theorem hexValue_high (b : UInt8) (h : ¬ b < 128) : hexValue b = none := by
  have : 128 ≤ b.toNat := by
    rw [UInt8.lt_iff_toNat_lt] at h; simpa using h
  simp only [hexValue]
  split <;> rename_i h1
  · simp at h1; omega
  split <;> rename_i h2
  · simp at h2; omega
  split <;> rename_i h3
  · simp at h3; omega
  rfl

theorem latin1_high : ∀ b : UInt8, ¬ b < 128 → ∀ x ∈ latin1 b, ¬ x < 128 := by decide

theorem flatMap_latin1_low (g : List UInt8) (h : ∀ b ∈ g, b < 128) : g.flatMap latin1 = g := by
  induction g with
  | nil => rfl
  | cons b g ih =>
    rw [List.flatMap_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [latin1, h b List.mem_cons_self]

/-- RFC 3986 section 3.2.2: `hexWord` of a host part is `hexB` of its octets. -/
theorem hexWord_eq (g : List UInt8) : hexWord (uriString g) = hexB g := by
  unfold hexWord hexB
  rw [ascii_uriString]
  by_cases hlow : ∀ b ∈ g, b < 128
  · rw [flatMap_latin1_low g hlow]; rfl
  · obtain ⟨b, hb, hbh⟩ : ∃ b ∈ g, ¬ b < 128 := by
      by_contra hn; apply hlow; intro b hb; by_contra h; exact hn ⟨b, hb, h⟩
    have hx : ∃ x ∈ latin1 b, ¬ x < 128 := by
      have := latin1_high b hbh
      refine ⟨(latin1 b).head (by simp [latin1]; split <;> simp), List.head_mem _, ?_⟩
      exact this _ (List.head_mem _)
    obtain ⟨x, hx, hxh⟩ := hx
    have hl : (g.flatMap latin1).foldl hexStep (some 0) = none :=
      foldl_hexStep_bad _ ⟨x, List.mem_flatMap.2 ⟨b, hb, hx⟩, hexValue_high x hxh⟩ _
    have hr : g.foldl hexStep (some 0) = none :=
      foldl_hexStep_bad _ ⟨b, hb, hexValue_high b hbh⟩ _
    dsimp only
    delta hexStep at hl
    rw [hl, hr]
    simp

/-- A decimal part of an IPv4 address (`ipv4Words`'s test) is `decimal`. -/
theorem decimalPart_eq (p : List UInt8) :
    (if (uriString p).isEmpty || !(uriString p).toList.all Char.isDigit then none
      else (uriString p).toNat?) = decimal p := by
  cases p with
  | nil => rw [uriString_isEmpty]; rfl
  | cons b p =>
    rw [← portNumber_eq, uriString_isEmpty]
    unfold portNumber
    simp only [List.isEmpty_cons, Bool.false_or]
    cases (uriString (b :: p)).toList.all Char.isDigit <;> rfl

/-- `ipv4Words` on octets. -/
def ipv4B (q : List UInt8) : Option (List Nat) := do
  let values ← (splitL [46] q).mapM decimal
  match values with
  | [a, b, c, d] => if values.all (· < 256) then some [256 * a + b, 256 * c + d] else none
  | _ => none

theorem ipv4Words_eq (q : List UInt8) : ipv4Words (uriString q) = ipv4B q := by
  unfold ipv4Words ipv4B
  rw [splitOn_uriString q [46] "." rfl (by simp), List.mapM_map]
  have : ((fun p => if p.isEmpty || !p.toList.all Char.isDigit then none else p.toNat?) ∘
      uriString) = decimal := funext decimalPart_eq
  rw [this]
  rfl

/-- `ipv6Side` on octets. -/
def ipv6SideB (allowIPv4 : Bool) (z : List UInt8) : Option (List Nat) := do
  if z.isEmpty then return []
  let groups := splitL [58] z
  let words ← groups.zipIdx.mapM (fun (part, i) =>
    if part.contains 46 then
      if allowIPv4 && i + 1 == groups.length then ipv4B part else none
    else (hexB part).map List.singleton)
  return words.flatten

theorem ipv6Side_eq (allowIPv4 : Bool) (z : List UInt8) :
    ipv6Side allowIPv4 (uriString z) = ipv6SideB allowIPv4 z := by
  unfold ipv6Side ipv6SideB
  rw [uriString_isEmpty, splitOn_uriString z [58] ":" rfl (by simp)]
  simp only [List.zipIdx_map, List.mapM_map, List.length_map, Function.comp_def, Prod.map,
    id, uriString_contains, ipv4Words_eq, hexWord_eq]

/-- `ipv6Words` on octets. -/
def ipv6B (y : List UInt8) : Option (List Nat) :=
  match splitL [58, 58] y with
  | [full] => do
    let words ← ipv6SideB true full
    if words.length == 8 then some words else none
  | [left, right] => do
    let left ← ipv6SideB false left
    let right ← ipv6SideB true right
    if left.length + right.length < 8 then
      some (left ++ List.replicate (8 - left.length - right.length) 0 ++ right)
    else none
  | _ => none

theorem ipv6Words_eq (y : List UInt8) : ipv6Words (uriString y) = ipv6B y := by
  unfold ipv6Words ipv6B
  rw [splitOn_uriString y [58, 58] "::" rfl (by simp)]
  rcases splitL [58, 58] y with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;>
    simp [ipv6Side_eq]

/-- `ascii` of `canonicalHost` on octets. -/
def hostB (x : List UInt8) : List UInt8 :=
  if x.head? == some 91 && x.getLast? == some 93 then
    match ipv6B ((x.drop 1).dropLast) with
    | some ws => ascii ("[" ++ String.intercalate ":" (ws.map toString) ++ "]")
    | none => x.flatMap latin1
  else x.flatMap latin1

theorem canonicalHost_eq (x : List UInt8) : ascii (canonicalHost (uriString x)) = hostB x := by
  unfold canonicalHost hostB
  rw [startsWith_uriString, endsWith_uriString]
  have hin : String.ofList ((uriString x).toList.drop 1 |>.dropLast) =
      uriString ((x.drop 1).dropLast) := by
    simp [uriString_eq, List.map_dropLast]
  dsimp only
  rw [hin, ipv6Words_eq]
  split
  · cases ipv6B (List.drop 1 x).dropLast <;> simp [ascii_uriString]
  · exact ascii_uriString x

/-! ## The origin key -/

/-- The second half of `originKey` (RFC 3986 sections 3.2 and 6.2.3) on
octets: the normalized authority split at its port, the host made
canonical, the scheme's default port dropped. -/
def keyB (scheme a : List UInt8) : List UInt8 :=
  let n := lower (percentNormalize a)
  let bracket := n.head? == some 91
  match splitL (if bracket then [93, 58] else [58]) n with
  | [h, p] =>
    let defaultPort := p.isEmpty || (lower scheme == ascii "http" && decimal p == some 80) ||
      (lower scheme == ascii "https" && decimal p == some 443)
    let host := hostB (if bracket then h ++ [93] else h)
    if defaultPort then host else
      match decimal p with
      | some k => host ++ ascii ":" ++ ascii (toString k)
      | none => n
  | _ => hostB n

/-- RFC 3986 sections 3.2 and 6.2.3: the spec's `originKey` is the folded
scheme and `keyB`. -/
theorem originKey_eq (scheme a : List UInt8) :
    originKey scheme a = (lower scheme, keyB scheme a) := by
  unfold originKey keyB
  dsimp only
  rw [startsWith_uriString]
  congr 1
  have hsplit : ∀ n : List UInt8, (if (n.head? == some 91) = true then (uriString n).splitOn "]:"
      else (uriString n).splitOn ":") =
      (splitL (if (n.head? == some 91) = true then [93, 58] else [58]) n).map uriString := by
    intro n; split <;> exact splitOn_uriString _ _ _ rfl (by simp)
  rw [hsplit]
  generalize splitL (if (lower (percentNormalize a)).head? == some 91 then ([93, 58] : List UInt8)
    else [58]) (lower (percentNormalize a)) = P
  rcases P with _ | ⟨h, _ | ⟨p, _ | ⟨q, t⟩⟩⟩
  · exact canonicalHost_eq _
  · exact canonicalHost_eq _
  · simp only [List.map_nil, List.map_cons]
    have hb : ∀ c : Bool, (if c = true then uriString h ++ "]" else uriString h) =
        uriString (if c = true then h ++ [93] else h) := by
      intro c; cases c <;> simp [uriString_append]; rfl
    rw [hb, uriString_isEmpty, portNumber_eq, canonicalHost_eq]
    cases decimal p <;> simp [ascii_append, canonicalHost_eq]
  · exact canonicalHost_eq _

end Http2EngineOriginSpec

#print axioms Http2EngineOriginSpec.originKey_eq
