import DnsEncode

/-!
# The DNS wire format reads back, and means one thing

* One meaning: the octets of a message decode to one message, and two
  messages encoded by the same octets are the same message up to the case
  a pointer may lose (`decode_one_meaning`, `encodes_one_meaning`).
* Reads back: every message of the RFC 1035 and RFC 3596 record formats,
  records of unknown type (RFC 3597), the parsed extension formats (SRV,
  RRSIG, NSEC, SVCB, TSIG and the others `decodeExtension` reads, within
  their RFCs' layouts, `ExtFits`), and the OPT pseudo-RR of RFC 6891, that
  meets the RFCs' field limits (`MessageFits`) is written by
  `Encode.message` to octets both receiver profiles decode to exactly that
  message (`decode_message`).
* What decodes is well formed: every name field the decoder reads, through
  pointers too, is a valid name (RFC 1035 2.3.4, `decodeName_valid`), so
  every question name of a decoded message is (`decode_question_names`).
-/

namespace Dns.Wire

open Dns.Encode

/-! ## One meaning -/

/-- A message's octets decode to one message (RFC 1035 4.1). -/
theorem decode_one_meaning {opq : Bool} {b : Bytes} {m m' : Message}
    (h : decodeWith opq b = .ok m) (h' : decodeWith opq b = .ok m') : m = m' := by
  rw [h] at h'
  cases h'
  rfl

/-- Two messages the same octets encode are the same message, up to the
ASCII case of names replaced by pointers (RFC 1035 2.3.3, 4.1.4). -/
theorem encodes_one_meaning {m m' : Message} {b : Bytes} (h : Encodes m b) (h' : Encodes m' b) :
    m.canon = m'.canon := by
  obtain ⟨⟨a, ha, hc⟩, -, -⟩ := h
  obtain ⟨⟨a', ha', hc'⟩, -, -⟩ := h'
  rw [ha] at ha'
  cases ha'
  rw [← hc, hc']

theorem ite_of_pos {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem dite_of_pos {α : Type} {c : Prop} [Decidable c] (h : c) (a : c → α) (b : ¬ c → α) :
    dite c a b = a h := by simp [h]

theorem ite_of_not {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-! ## Octets at a position -/

/-- The octets `x` sit at offset `p` of `msg`. -/
def At (msg : Bytes) (p : Nat) (x : Bytes) : Prop := ∃ post, msg.drop p = x ++ post

theorem at_slice {msg : Bytes} {p : Nat} {x : Bytes} (h : At msg p x) :
    slice msg p x.length = x := by
  obtain ⟨post, h⟩ := h
  simp [slice, h]

theorem at_append {msg : Bytes} {p : Nat} {x y : Bytes} :
    At msg p (x ++ y) ↔ At msg p x ∧ At msg (p + x.length) y := by
  constructor
  · rintro ⟨post, h⟩
    refine ⟨⟨y ++ post, by rw [h, List.append_assoc]⟩, ⟨post, ?_⟩⟩
    rw [← List.drop_drop, h, List.append_assoc, List.drop_left]
  · rintro ⟨⟨p1, h1⟩, ⟨p2, h2⟩⟩
    refine ⟨p2, ?_⟩
    rw [← List.drop_drop, h1, List.drop_left] at h2
    rw [h1, h2, List.append_assoc]

theorem at_octet {msg : Bytes} {p : Nat} {x : Bytes} (h : At msg p x) {i : Nat} (hi : i < x.length) :
    octet msg (p + i) = (x[i]'hi).toNat := by
  obtain ⟨post, h⟩ := h
  have : msg.getD (p + i) 0 = (msg.drop p).getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  simp only [octet, this, h, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem at_length {msg : Bytes} {p : Nat} {x : Bytes} (h : At msg p x) (hx : x ≠ []) :
    p + x.length ≤ msg.length := by
  have hx : 0 < x.length := List.length_pos_iff.mpr hx
  obtain ⟨post, h⟩ := h
  have := congrArg List.length h
  simp only [List.length_drop, List.length_append] at this
  omega

theorem at_cons {msg : Bytes} {p : Nat} {a : UInt8} {x : Bytes} :
    At msg p (a :: x) ↔ At msg p [a] ∧ At msg (p + 1) x := at_append (x := [a]) (y := x)

theorem at_whole (msg : Bytes) : At msg 0 msg := ⟨[], by simp⟩

/-! ## Numbers in network order (RFC 1035 2.3.2) -/

theorem length_beBytes (k v : Nat) : (beBytes k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [beBytes, ih]

theorem foldl_beNat (c : Bytes) (acc : Nat) :
    c.foldl (fun acc b => acc * 256 + b.toNat) acc = acc * 256 ^ c.length + beNat c := by
  induction c generalizing acc with
  | nil => simp [beNat]
  | cons x c ih =>
    simp only [List.foldl_cons, beNat, List.length_cons]
    rw [ih, ih (0 * 256 + x.toNat), Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_comm 256 (256 ^ c.length)]
    omega

theorem beNat_append (a c : Bytes) : beNat (a ++ c) = beNat a * 256 ^ c.length + beNat c := by
  unfold beNat
  rw [List.foldl_append]
  exact foldl_beNat c _

theorem beNat_beBytes (k v : Nat) : beNat (beBytes k v) = v % 256 ^ k := by
  induction k generalizing v with
  | zero => simp [beBytes, beNat, Nat.mod_one]
  | succ k ih =>
    rw [beBytes, beNat_append, ih]
    simp only [beNat, List.foldl_cons, List.foldl_nil, List.length_singleton, Nat.pow_one,
      Nat.zero_mul, Nat.zero_add]
    have : ((v % 256).toUInt8).toNat = v % 256 := by
      simp only [Nat.toUInt8, UInt8.toNat_ofNat']
      omega
    rw [this, Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]
    omega

theorem at_beNat {msg : Bytes} {p k v : Nat} (h : At msg p (beBytes k v)) (hv : v < 256 ^ k) :
    beNat (slice msg p k) = v := by
  have := at_slice h
  rw [length_beBytes] at this
  rw [this, beNat_beBytes, Nat.mod_eq_of_lt hv]

theorem at_be16 {msg : Bytes} {p v : Nat} (h : At msg p (beBytes 2 v)) (hv : v < 2 ^ 16) :
    be16 msg p = v := at_beNat h (by simpa using hv)

theorem at_be32 {msg : Bytes} {p v : Nat} (h : At msg p (beBytes 4 v)) (hv : v < 2 ^ 32) :
    be32 msg p = v := at_beNat h (by simpa using hv)

theorem beBytes_ne_nil {k : Nat} (v : Nat) (hk : 0 < k) : beBytes k v ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [length_beBytes] at this
  simp at this
  omega

theorem bits_val {k : Nat} (x : Fin (2 ^ k)) : bits k x.val = x := by
  apply Fin.ext
  simp [bits, Nat.mod_eq_of_lt x.isLt]

/-! ## Names (RFC 1035 3.1, 4.1.4) -/

theorem flat_cons (l : Label) (n : Name) : Name.flat (l :: n) = (l.length.toUInt8 :: l) ++ n.flat := by
  simp [Name.flat]

theorem length_flat (n : Name) : n.flat.length = n.wireLength := by
  induction n with
  | nil => rfl
  | cons l n ih =>
    rw [flat_cons, List.length_append, ih]
    simp [Name.wireLength, List.foldr_cons]

theorem toUInt8_toNat {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by
  simp only [Nat.toUInt8, UInt8.toNat_ofNat']
  omega

/-- A name written in full is read back label by label, with no table
lookup (RFC 1035 3.1). -/
theorem readLabels_flat (msg : Bytes) (tbl : Table) (n : Name) (hv : ∀ l ∈ n, Label.Valid l) :
    ∀ {p limit : Nat}, At msg p n.flat → p + n.flat.length ≤ limit →
    ∃ ls, readLabels msg tbl limit p = .ok (ls, p + n.flat.length - 1, [], p + n.flat.length) ∧
      ls.map Prod.snd = n := by
  induction n with
  | nil =>
    intro p limit h hl
    have h0 : octet msg (p + 0) = 0 := by
      rw [at_octet h (by simp [Name.flat])]
      rfl
    simp only [Nat.add_zero] at h0
    refine ⟨[], ?_, rfl⟩
    rw [readLabels]
    have hp : p < limit := by simp [Name.flat] at hl; omega
    simp [hp, h0, Name.flat]
  | cons l n ih =>
    intro p limit h hl
    have hlv := hv l (List.mem_cons_self ..)
    obtain ⟨h1, hrest⟩ := at_append.mp (by rw [← flat_cons]; exact h)
    obtain ⟨hlen, hlab⟩ := at_cons.mp h1
    have hb : octet msg p = l.length := by
      have := at_octet hlen (i := 0) (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at this
      rw [this, toUInt8_toNat (by unfold Label.Valid at hlv; omega)]
    have hflat : (Name.flat (l :: n)).length = 1 + l.length + (Name.flat n).length := by
      rw [flat_cons]; simp; omega
    obtain ⟨ls, hls, hmap⟩ := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      (p := p + 1 + l.length) (limit := limit)
      (by simp only [List.length_cons] at hrest; rwa [Nat.add_assoc, Nat.add_comm 1])
      (by rw [hflat] at hl; omega)
    refine ⟨(p, l) :: ls, ?_, by simp [hmap]⟩
    unfold Label.Valid at hlv
    rw [readLabels]
    have hp : p < limit := by rw [hflat] at hl; omega
    have hsl : slice msg (p + 1) l.length = l := at_slice hlab
    simp only [hp, ↓reduceDIte, hb]
    have hne : l.length ≠ 0 := by omega
    have hlt : l.length < 64 := by omega
    have hle : p + 1 + l.length ≤ limit := by rw [hflat] at hl; omega
    simp only [hne, ↓reduceIte, hlt, hle, hls, hsl, hflat]
    rw [show p + (1 + l.length + (Name.flat n).length) = p + 1 + l.length + (Name.flat n).length by
      omega]

theorem decodeName_flat (msg : Bytes) (tbl : Table) {n : Name} (hv : n.Valid) {p limit : Nat}
    (h : At msg p n.flat) (hl : p + n.flat.length ≤ limit) :
    ∃ tbl', decodeName msg tbl limit p = .ok (n, p + n.flat.length, tbl') := by
  obtain ⟨ls, hls, hmap⟩ := readLabels_flat msg tbl n hv.1 h hl
  have hw : ¬ n.wireLength > 255 := Nat.not_lt.mpr hv.2
  refine ⟨suffixEntries ls [] ++ (p + n.flat.length - 1, []) :: tbl, ?_⟩
  simp only [decodeName, hls, bind, Except.bind, pure, Except.pure, List.append_nil, hmap]
  rw [ite_of_not hw]

/-! ## Questions (RFC 1035 4.1.2) -/

theorem decodeQuestion_enc (msg : Bytes) (tbl : Table) {q : Question} (hv : q.qname.Valid) {p : Nat}
    (h : At msg p (question q)) :
    ∃ tbl', decodeQuestion msg tbl p = .ok (q, p + (question q).length, tbl') := by
  unfold question at h
  obtain ⟨h12, h3⟩ := at_append.mp h
  obtain ⟨h1, h2⟩ := at_append.mp h12
  have hlen : p + q.qname.flat.length + 4 ≤ msg.length := by
    have := at_length h3 (beBytes_ne_nil _ (by decide))
    simp only [List.length_append, length_beBytes] at this
    omega
  obtain ⟨tbl', hn⟩ := decodeName_flat msg tbl hv h1 (limit := msg.length) (by omega)
  refine ⟨tbl', ?_⟩
  have ht := at_be16 h2 q.qtype.isLt
  have hc := at_be16 h3 q.qclass.isLt
  simp only [List.length_append, length_beBytes] at hc
  simp only [decodeQuestion, hn, bind, Except.bind, pure, Except.pure]
  rw [ite_of_not (by omega)]
  simp only [ht, Nat.add_assoc, hc, bits_val, question, List.length_append, length_beBytes]

theorem decodeQuestions_enc (msg : Bytes) :
    ∀ (qs : List Question), (∀ q ∈ qs, q.qname.Valid) → ∀ (tbl : Table) {p : Nat},
    At msg p (qs.flatMap question) →
    ∃ tbl', decodeQuestions msg qs.length tbl p = .ok (qs, p + (qs.flatMap question).length, tbl')
  | [], _, tbl, p, _ => ⟨tbl, by simp [decodeQuestions, pure, Except.pure]⟩
  | q :: qs, hv, tbl, p, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := at_append.mp h
    obtain ⟨t1, hq⟩ := decodeQuestion_enc msg tbl (hv q (List.mem_cons_self ..)) h1
    obtain ⟨t2, hqs⟩ := decodeQuestions_enc msg qs (fun x hx => hv x (List.mem_cons_of_mem _ hx)) t1 h2
    refine ⟨t2, ?_⟩
    simp only [decodeQuestions, List.length_cons, hq, hqs, bind, Except.bind, pure, Except.pure,
      List.flatMap_cons, List.length_append, Nat.add_assoc]

/-! ## RDATA (RFC 1035 3.3, 3.4; RFC 3596 2.2; RFC 3597) -/

theorem decodeCharString_enc {msg : Bytes} {x : Bytes} (hx : x.length < 256) {p limit : Nat}
    (h : At msg p (x.length.toUInt8 :: x)) (hl : p + 1 + x.length ≤ limit) :
    decodeCharString msg limit p = .ok (x, p + 1 + x.length) := by
  obtain ⟨h0, h1⟩ := at_cons.mp h
  have ho : octet msg p = x.length := by
    have := at_octet h0 (i := 0) (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at this
    rw [this, toUInt8_toNat hx]
  unfold decodeCharString
  rw [ho, at_slice h1, ite_of_pos ⟨by omega, hl⟩]

theorem decodeCharStrings_enc {msg : Bytes} :
    ∀ (ss : List Bytes), (∀ x ∈ ss, x.length < 256) → ∀ {p : Nat},
    At msg p (ss.flatMap fun x => x.length.toUInt8 :: x) →
    decodeCharStrings msg (p + (ss.flatMap fun x => x.length.toUInt8 :: x).length) p = .ok ss
  | [], _, p, _ => by
    rw [decodeCharStrings]
    simp
  | x :: ss, hv, p, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := at_append.mp h
    have hx := hv x (List.mem_cons_self ..)
    obtain ⟨h0, hb⟩ := at_cons.mp h1
    have ho : octet msg p = x.length := by
      have := at_octet h0 (i := 0) (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at this
      rw [this, toUInt8_toNat hx]
    have ih := decodeCharStrings_enc ss (fun y hy => hv y (List.mem_cons_of_mem _ hy)) h2
    simp only [List.length_cons] at ih
    rw [decodeCharStrings]
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hlt : p < p + (x.length + 1 + (ss.flatMap fun x => x.length.toUInt8 :: x).length) := by
      omega
    rw [dite_of_pos hlt, ho, ite_of_pos (by omega)]
    have hlim : p + (x.length + 1 + (ss.flatMap fun x => x.length.toUInt8 :: x).length) =
        p + 1 + x.length + (ss.flatMap fun x => x.length.toUInt8 :: x).length := by omega
    have hp : p + (x.length + 1) = p + 1 + x.length := by omega
    rw [hp] at ih
    rw [hlim, ih, at_slice hb]

/-! ## Reading inside a window -/

theorem at_octet_in {msg : Bytes} {s : Nat} {x : Bytes} (h : At msg s x) {i : Nat}
    (hi : i < x.length) : octet msg (s + i) = octet x i := by
  rw [at_octet h hi]
  simp [octet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem at_slice_in {msg : Bytes} {s : Nat} {x : Bytes} (h : At msg s x) {i k : Nat}
    (hk : i + k ≤ x.length) : slice msg (s + i) k = slice x i k := by
  obtain ⟨post, h⟩ := h
  simp only [slice, ← List.drop_drop, h, List.drop_append_of_le_length (by omega : i ≤ x.length)]
  rw [List.take_append_of_le_length (by simp; omega)]

theorem at_be16_in {msg : Bytes} {s : Nat} {x : Bytes} (h : At msg s x) {i : Nat}
    (hi : i + 2 ≤ x.length) : be16 msg (s + i) = be16 x i := by
  simp only [be16, at_slice_in h hi]

theorem beq_add_left (s a b : Nat) : (s + a == s + b) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have : s + a ≠ s + b := by omega
    rw [beq_false_of_ne h, beq_false_of_ne this]

theorem typeBitmaps_in {msg : Bytes} {s : Nat} {x : Bytes} (h : At msg s x) :
    ∀ (n q : Nat), x.length - q = n → ∀ (prev : Option Nat),
    typeBitmaps msg (s + x.length) (s + q) prev = typeBitmaps x x.length q prev := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro q hn prev
    rw [typeBitmaps, typeBitmaps]
    by_cases hq : q < x.length
    · have hq' : s + q < s + x.length := by omega
      simp only [hq, hq', ↓reduceDIte]
      by_cases h2 : q + 2 ≤ x.length
      · have o1 : octet msg (s + q + 1) = octet x (q + 1) := by
          rw [Nat.add_assoc]; exact at_octet_in h (by omega)
        have o0 : octet msg (s + q) = octet x q := at_octet_in h (by omega)
        rw [o1, o0]
        by_cases hc : 1 ≤ octet x (q + 1) ∧ octet x (q + 1) ≤ 32 ∧ q + 2 + octet x (q + 1) ≤ x.length
        · have c1 : s + q + 2 ≤ s + x.length ∧ 1 ≤ octet x (q + 1) ∧ octet x (q + 1) ≤ 32 ∧
              s + q + 2 + octet x (q + 1) ≤ s + x.length := by omega
          have c2 : q + 2 ≤ x.length ∧ 1 ≤ octet x (q + 1) ∧ octet x (q + 1) ≤ 32 ∧
              q + 2 + octet x (q + 1) ≤ x.length := by omega
          rw [ite_of_pos c1, ite_of_pos c2]
          have o2 : octet msg (s + q + 1 + octet x (q + 1)) = octet x (q + 1 + octet x (q + 1)) := by
            rw [Nat.add_assoc s q, Nat.add_assoc s (q + 1)]; exact at_octet_in h (by omega)
          rw [o2, show s + q + 2 + octet x (q + 1) = s + (q + 2 + octet x (q + 1)) by omega,
            ih _ (by omega) _ rfl]
        · have c1 : ¬ (s + q + 2 ≤ s + x.length ∧ 1 ≤ octet x (q + 1) ∧ octet x (q + 1) ≤ 32 ∧
              s + q + 2 + octet x (q + 1) ≤ s + x.length) := by omega
          have c2 : ¬ (q + 2 ≤ x.length ∧ 1 ≤ octet x (q + 1) ∧ octet x (q + 1) ≤ 32 ∧
              q + 2 + octet x (q + 1) ≤ x.length) := by omega
          rw [ite_of_not c1, ite_of_not c2]
      · rw [ite_of_not (by omega), ite_of_not (by omega)]
    · have hq' : ¬ s + q < s + x.length := by omega
      simp only [hq, hq', ↓reduceDIte]
      exact beq_add_left s q x.length

theorem svcParams_in {msg : Bytes} {s : Nat} {x : Bytes} (h : At msg s x) :
    ∀ (n q : Nat), x.length - q = n → ∀ (prev : Option Nat),
    svcParams msg (s + x.length) (s + q) prev = svcParams x x.length q prev := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro q hn prev
    rw [svcParams, svcParams]
    by_cases hq : q < x.length
    · have hq' : s + q < s + x.length := by omega
      simp only [hq, hq', ↓reduceDIte]
      by_cases h4 : q + 4 ≤ x.length
      · have b2 : be16 msg (s + q + 2) = be16 x (q + 2) := by
          rw [Nat.add_assoc]; exact at_be16_in h (by omega)
        have b0 : be16 msg (s + q) = be16 x q := at_be16_in h (by omega)
        rw [b2, b0]
        by_cases hc : q + 4 + be16 x (q + 2) ≤ x.length
        · rw [ite_of_pos (by omega), ite_of_pos (by omega),
            show s + q + 4 + be16 x (q + 2) = s + (q + 4 + be16 x (q + 2)) by omega,
            ih _ (by omega) _ rfl]
        · rw [ite_of_not (by omega), ite_of_not (by omega)]
      · rw [ite_of_not (by omega), ite_of_not (by omega)]
    · have hq' : ¬ s + q < s + x.length := by omega
      simp only [hq, hq', ↓reduceDIte]
      exact beq_add_left s q x.length

/-! ## The parsed extension formats (RFC 3597 4 and the RFCs `extensionLayout` cites) -/

/-- RFC 1035 3.3 `<character-string>`: a length octet, then that many octets. -/
def charString (x : Bytes) : Bytes := x.length.toUInt8 :: x

/-- The fixed octets before the name fields of an extension format, and the
number of name fields, as `extensionLayout` reads them: RP has two names
(RFC 1183 2.2); AFSDB, RT and KX a 16-bit field and one name (RFC 1183 1 and
3.3, RFC 2230 3.1); PX a 16-bit preference and two names (RFC 2163 4); SIG
and RRSIG 18 octets and the signer's name (RFC 2535 4.1, RFC 4034 3.1); NXT,
NSEC, DNAME and TSIG one name first (RFC 2535 5.2, RFC 4034 4.1, RFC 6672
2.1, RFC 8945 4.2); SRV priority, weight and port and the target (RFC 2782);
SVCB SvcPriority and TargetName (RFC 9460 2.2); KEY, DNSKEY, CDNSKEY, DS and
CDS four fixed octets and no name (RFC 2535 3.1, RFC 4034 2.1 and 5.1, RFC
7344 3.1 and 3.2); CAA flags, a tag length of at least 1 and the tag (RFC
8659 4.1); A6 a prefix length of at most 128, the address suffix, and a
prefix name only when the prefix length is not zero (RFC 2874 3.1.1); NAPTR
order, preference, flags, services and regexp, then the replacement (RFC
3403 4.1). -/
def ExtLayout : RDataFormat → Bytes → Nat → Prop
  | .rp, f, k => f = [] ∧ k = 2
  | .afsdb, f, k | .rt, f, k | .kx, f, k => f.length = 2 ∧ k = 1
  | .px, f, k => f.length = 2 ∧ k = 2
  | .sig, f, k | .rrsig, f, k => f.length = 18 ∧ k = 1
  | .nxt, f, k | .nsec, f, k | .dname, f, k | .tsig, f, k => f = [] ∧ k = 1
  | .srv, f, k => f.length = 6 ∧ k = 1
  | .svcb, f, k => f.length = 2 ∧ k = 1
  | .key, f, k | .ds, f, k => f.length = 4 ∧ k = 0
  | .caa, f, k => 2 ≤ f.length ∧ octet f 1 ≠ 0 ∧ f.length = 2 + octet f 1 ∧ k = 0
  | .a6, f, k => f ≠ [] ∧ octet f 0 ≤ 128 ∧ f.length = 1 + (128 - octet f 0 + 7) / 8 ∧
      k = (if octet f 0 = 0 then 0 else 1)
  | .naptr, f, k => ∃ head a b c, head.length = 4 ∧ a.length < 256 ∧ b.length < 256 ∧
      c.length < 256 ∧ f = head ++ charString a ++ charString b ++ charString c ∧ k = 1
  | _, _, _ => False

/-- What follows the names of an extension format, as `decodeExtension`
checks it: nothing for the formats that end with their names; the type bit
maps of NSEC (RFC 4034 4.1.2) and NXT (RFC 2535 5.2); the SvcParams of SVCB
(RFC 9460 2.2); the MAC and Other Data lengths of TSIG (RFC 8945 4.2); a CAA
tag of letters and digits (RFC 8659 4.1); and any octets after the signer's
name or the key and digest fields. -/
def ExtTail : RDataFormat → Bytes → Bytes → Prop
  | .sig, _, _ | .rrsig, _, _ | .key, _, _ | .ds, _, _ => True
  | .nxt, _, t => t ≠ [] ∧ (octet t 0 < 128 → 4 ≤ t.length ∧ t.length ≤ 16 ∧
      octet t (t.length - 1) ≠ 0 ∧ octet t 3 / 2 % 2 = 1)
  | .nsec, _, t => t ≠ [] ∧ typeBitmaps t t.length 0 = true
  | .svcb, _, t => svcParams t t.length 0 = true
  | .tsig, _, t => 10 ≤ t.length ∧ 10 + be16 t 8 + 6 ≤ t.length ∧
      10 + be16 t 8 + 6 + be16 t (10 + be16 t 8 + 4) = t.length
  | .caa, f, _ => (slice f 2 (f.length - 2)).all (fun b =>
      (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
      (97 ≤ b.toNat && b.toNat ≤ 122)) = true
  | _, _, t => t = []

/-- Parsed extension RDATA within its RFC's layout: valid names (RFC 1035
2.3.4), the layout of `ExtLayout` and the tail of `ExtTail`. -/
def ExtFits (fmt : RDataFormat) (f : Bytes) (ns : List Name) (t : Bytes) : Prop :=
  (∀ n ∈ ns, n.Valid) ∧ ExtLayout fmt f ns.length ∧ ExtTail fmt f t

theorem decodeRDataNames_enc (msg : Bytes) (c : Bool) (e : Nat) :
    ∀ (ns : List Name), (∀ n ∈ ns, n.Valid) → ∀ (tbl : Table) {p : Nat},
    At msg p (ns.flatMap Name.flat) → p + (ns.flatMap Name.flat).length ≤ e →
    ∃ tbl', decodeRDataNames msg c e ns.length p tbl =
      .ok (ns, p + (ns.flatMap Name.flat).length, tbl')
  | [], _, tbl, p, _, _ => ⟨tbl, by simp [decodeRDataNames, pure, Except.pure]⟩
  | n :: ns, hv, tbl, p, h, he => by
    rw [List.flatMap_cons] at h he
    obtain ⟨h1, h2⟩ := at_append.mp h
    simp only [List.length_append] at he
    obtain ⟨t1, hn⟩ := decodeName_flat msg (if c then tbl else []) (hv n (List.mem_cons_self ..))
      h1 (limit := e) (by omega)
    obtain ⟨t2, hns⟩ := decodeRDataNames_enc msg c e ns (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      (if c then t1 else t1 ++ tbl) h2 (by omega)
    refine ⟨t2, ?_⟩
    simp only [decodeRDataNames, List.length_cons, hn, hns, bind, Except.bind, pure, Except.pure,
      List.flatMap_cons, List.length_append, Nat.add_assoc]

theorem extensionLayout_enc {msg : Bytes} {s e : Nat} {fmt : RDataFormat} {f : Bytes} {k : Nat}
    (hl : ExtLayout fmt f k) (h : At msg s f) (he : s + f.length ≤ e) :
    extensionLayout msg fmt s e = .ok (f.length, k) := by
  cases fmt <;> simp only [ExtLayout] at hl
  all_goals first
    | (obtain ⟨hf, rfl⟩ := hl; subst hf; rfl)
    | (obtain ⟨hf, rfl⟩ := hl; rw [hf]; rfl)
    | skip
  case caa =>
    obtain ⟨h2, h0, hf, rfl⟩ := hl
    have o1 : octet msg (s + 1) = octet f 1 := at_octet_in h (by omega)
    simp only [extensionLayout, bind, Except.bind, o1]
    rw [ite_of_not (by omega)]
    simp [pure, Except.pure, hf]
  case a6 =>
    obtain ⟨hne, h128, hf, rfl⟩ := hl
    have hpos : 0 < f.length := List.length_pos_iff.mpr hne
    have o0 : octet msg s = octet f 0 := by simpa using at_octet_in h (i := 0) hpos
    simp only [extensionLayout, bind, Except.bind, o0]
    rw [ite_of_not (by omega)]
    simp [pure, Except.pure, hf]
  case naptr =>
    obtain ⟨hd, a, b, c, h4, ha, hb, hc, rfl, rfl⟩ := hl
    simp only [List.append_assoc] at h he ⊢
    obtain ⟨-, h⟩ := at_append.mp h
    obtain ⟨h1, h⟩ := at_append.mp h
    obtain ⟨h2, h3⟩ := at_append.mp h
    simp only [charString, List.length_append, List.length_cons, h4] at h1 h2 h3 he ⊢
    have d1 := decodeCharString_enc ha h1 (limit := e) (by omega)
    have d2 := decodeCharString_enc hb (p := s + 4 + (a.length + 1)) h2 (limit := e) (by omega)
    have d3 := decodeCharString_enc hc (p := s + 4 + (a.length + 1) + (b.length + 1)) h3
      (limit := e) (by omega)
    rw [show s + 4 + 1 + a.length = s + 4 + (a.length + 1) by omega] at d1
    rw [show s + 4 + (a.length + 1) + 1 + b.length = s + 4 + (a.length + 1) + (b.length + 1) by
      omega] at d2
    simp only [extensionLayout, bind, Except.bind]
    rw [ite_of_not (by omega)]
    simp only [d1, d2, d3, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, and_true]
    omega

theorem decodeExtension_enc (msg : Bytes) (opq : Bool) (tbl : Table) {fmt : RDataFormat}
    {f : Bytes} {ns : List Name} {t : Bytes} (hf : ExtFits fmt f ns t) {s : Nat}
    (h : At msg s (f ++ ns.flatMap Name.flat ++ t)) :
    ∃ tbl', decodeExtension msg opq tbl fmt s (s + (f ++ ns.flatMap Name.flat ++ t).length) =
      .ok (.fields f ns t, tbl') := by
  obtain ⟨hv, hl, ht⟩ := hf
  obtain ⟨hfn, htt⟩ := at_append.mp h
  obtain ⟨hff, hnn⟩ := at_append.mp hfn
  simp only [List.length_append] at htt ⊢
  have hL := extensionLayout_enc (e := s + (f.length + (ns.flatMap Name.flat).length + t.length))
    hl hff (by omega)
  obtain ⟨t2, hN⟩ := decodeRDataNames_enc msg (opq && fmt.legacy)
    (s + (f.length + (ns.flatMap Name.flat).length + t.length)) ns hv tbl hnn (by omega)
  have hsf : slice msg s f.length = f := at_slice hff
  have hst : slice msg (s + f.length + (ns.flatMap Name.flat).length)
      (s + (f.length + (ns.flatMap Name.flat).length + t.length) -
        (s + f.length + (ns.flatMap Name.flat).length)) = t := by
    rw [show s + (f.length + (ns.flatMap Name.flat).length + t.length) -
      (s + f.length + (ns.flatMap Name.flat).length) = t.length by omega]
    exact at_slice (by rwa [Nat.add_assoc])
  have htt' : At msg (s + f.length + (ns.flatMap Name.flat).length) t := by rwa [Nat.add_assoc]
  have hE : s + (f.length + (ns.flatMap Name.flat).length + t.length) =
      s + f.length + (ns.flatMap Name.flat).length + t.length := by omega
  refine ⟨t2, ?_⟩
  unfold decodeExtension
  simp only [hL, bind, Except.bind]
  rw [ite_of_not (by omega)]
  simp only [hN, hsf, hst]
  cases fmt <;> simp only [ExtLayout, ExtTail] at hl ht
  all_goals rw [hE]
  all_goals rw [hE] at hst
  all_goals dsimp only
  all_goals first
    | rfl
    | (subst ht
       simp only [List.length_nil, Nat.add_zero, expectEnd, ↓reduceIte, pure,
         Except.pure])
    | skip
  case nsec =>
    have tb := typeBitmaps_in htt' _ 0 rfl none
    simp only [Nat.add_zero] at tb
    have hne : t.length ≠ 0 := by simpa using ht.1
    rw [ite_of_not (by rw [tb, ht.2]; simp only [Bool.not_true, Bool.false_eq_true, or_false]; omega)]
    rfl
  case svcb =>
    have sp := svcParams_in htt' _ 0 rfl none
    simp only [Nat.add_zero] at sp
    rw [ite_of_not (by rw [sp, ht]; simp)]
    rfl
  case tsig =>
    obtain ⟨h10, h16, hend⟩ := ht
    have b8 : be16 msg (s + f.length + (ns.flatMap Name.flat).length + 8) = be16 t 8 :=
      at_be16_in htt' (by omega)
    have b4 : be16 msg (s + f.length + (ns.flatMap Name.flat).length + 10 + be16 t 8 + 4) =
        be16 t (10 + be16 t 8 + 4) := by
      rw [show s + f.length + (ns.flatMap Name.flat).length + 10 + be16 t 8 + 4 =
        s + f.length + (ns.flatMap Name.flat).length + (10 + be16 t 8 + 4) by omega]
      exact at_be16_in htt' (by omega)
    rw [ite_of_not (by omega)]
    rw [b8, ite_of_not (by omega)]
    rw [b4]
    simp only [expectEnd]
    rw [ite_of_pos (by omega)]
    rfl
  case caa =>
    have sl : slice msg (s + 2) (f.length - 2) = slice f 2 (f.length - 2) :=
      at_slice_in hff (by omega)
    rw [sl, ht]
    rfl
  case nxt =>
    obtain ⟨hne, hlow⟩ := ht
    have hpos : 0 < t.length := List.length_pos_iff.mpr hne
    have o0 : octet msg (s + f.length + (ns.flatMap Name.flat).length) = octet t 0 := by
      simpa using at_octet_in htt' (i := 0) hpos
    rw [ite_of_not (by omega), o0]
    by_cases hl : octet t 0 < 128
    · obtain ⟨h4, h16, hlast, hbit⟩ := hlow hl
      have olast : octet msg (s + f.length + (ns.flatMap Name.flat).length + t.length - 1) =
          octet t (t.length - 1) := by
        rw [show s + f.length + (ns.flatMap Name.flat).length + t.length - 1 =
          s + f.length + (ns.flatMap Name.flat).length + (t.length - 1) by omega]
        exact at_octet_in htt' (by omega)
      have o3 : octet msg (s + f.length + (ns.flatMap Name.flat).length + 3) = octet t 3 :=
        at_octet_in htt' (by omega)
      rw [ite_of_pos hl, olast, o3, ite_of_not (by omega)]
      rfl
    · rw [ite_of_not hl]
      rfl

/-- RDATA of the format its TYPE and CLASS select, within the RFCs' field
limits: names valid (RFC 1035 2.3.4), character-strings at most 255 octets
and TXT at least one (RFC 1035 3.3, 3.3.14). The RFC 1035 and RFC 3596
formats, opaque RDATA of unknown types (RFC 3597), and the parsed extension
formats within their RFCs' layouts (`ExtFits`). -/
def RData.Fits : RDataFormat → RData → Prop
  | .a, .a _ => True
  | .ns, .ns n => n.Valid
  | .md, .md n => n.Valid
  | .mf, .mf n => n.Valid
  | .cname, .cname n => n.Valid
  | .mb, .mb n => n.Valid
  | .mg, .mg n => n.Valid
  | .mr, .mr n => n.Valid
  | .ptr, .ptr n => n.Valid
  | .soa, .soa mn rn _ _ _ _ _ => mn.Valid ∧ rn.Valid
  | .minfo, .minfo a b => a.Valid ∧ b.Valid
  | .mx, .mx _ n => n.Valid
  | .hinfo, .hinfo c o => c.length < 256 ∧ o.length < 256
  | .txt, .txt ss => ss ≠ [] ∧ ∀ x ∈ ss, x.length < 256
  | .wks, .wks _ _ _ => True
  | .aaaa, .aaaa _ => True
  | .null, .null _ => True
  | .unknown, .unknown _ => True
  | fmt, .fields f ns t => ExtFits fmt f ns t
  | _, _ => False

/-- `decodeRData` hands the extension formats to `decodeExtension`. -/
theorem decodeRData_ext {msg : Bytes} {opq : Bool} {tbl : Table} {fmt : RDataFormat} {f : Bytes}
    {k s e : Nat} (h : ExtLayout fmt f k) :
    decodeRData msg opq tbl fmt s e = decodeExtension msg opq tbl fmt s e := by
  cases fmt <;> simp only [ExtLayout] at h <;> rfl

theorem decodeRData_enc (msg : Bytes) (opq : Bool) (tbl : Table) (fmt : RDataFormat) (rd : RData)
    (hf : RData.Fits fmt rd) {s : Nat} (h : At msg s (flatRData rd)) :
    ∃ tbl', decodeRData msg opq tbl fmt s (s + (flatRData rd).length) = .ok (rd, tbl') := by
  cases rd
  case fields f ns t =>
    have hx : ExtFits fmt f ns t := by cases fmt <;> exact hf
    rw [decodeRData_ext hx.2.1]
    exact decodeExtension_enc msg opq tbl hx h
  all_goals cases fmt
  all_goals try simp only [RData.Fits] at hf
  case a.a x =>
    have h4 := at_be32 h x.isLt
    exact ⟨tbl, by simp [decodeRData, flatRData, length_beBytes, expectEnd, h4, bits_val, bind,
      Except.bind, pure, Except.pure]⟩
  case ns.ns x =>
    obtain ⟨t, hn⟩ := decodeName_flat msg tbl hf h (Nat.le_refl _)
    exact ⟨t, by simp [decodeRData, flatRData, hn, bind, Except.bind, expectEnd, pure, Except.pure]⟩
  case md.md x =>
    obtain ⟨t, hn⟩ := decodeName_flat msg tbl hf h (Nat.le_refl _)
    exact ⟨t, by simp [decodeRData, flatRData, hn, bind, Except.bind, expectEnd, pure, Except.pure]⟩
  case mf.mf x =>
    obtain ⟨t, hn⟩ := decodeName_flat msg tbl hf h (Nat.le_refl _)
    exact ⟨t, by simp [decodeRData, flatRData, hn, bind, Except.bind, expectEnd, pure, Except.pure]⟩
  case cname.cname x =>
    obtain ⟨t, hn⟩ := decodeName_flat msg tbl hf h (Nat.le_refl _)
    exact ⟨t, by simp [decodeRData, flatRData, hn, bind, Except.bind, expectEnd, pure, Except.pure]⟩
  case mb.mb x =>
    obtain ⟨t, hn⟩ := decodeName_flat msg tbl hf h (Nat.le_refl _)
    exact ⟨t, by simp [decodeRData, flatRData, hn, bind, Except.bind, expectEnd, pure, Except.pure]⟩
  case mg.mg x =>
    obtain ⟨t, hn⟩ := decodeName_flat msg tbl hf h (Nat.le_refl _)
    exact ⟨t, by simp [decodeRData, flatRData, hn, bind, Except.bind, expectEnd, pure, Except.pure]⟩
  case mr.mr x =>
    obtain ⟨t, hn⟩ := decodeName_flat msg tbl hf h (Nat.le_refl _)
    exact ⟨t, by simp [decodeRData, flatRData, hn, bind, Except.bind, expectEnd, pure, Except.pure]⟩
  case ptr.ptr x =>
    obtain ⟨t, hn⟩ := decodeName_flat msg tbl hf h (Nat.le_refl _)
    exact ⟨t, by simp [decodeRData, flatRData, hn, bind, Except.bind, expectEnd, pure, Except.pure]⟩
  case null.null d =>
    exact ⟨tbl, by simp [decodeRData, flatRData, at_slice (show At msg s d from h), pure,
      Except.pure]⟩
  case unknown.unknown d =>
    exact ⟨tbl, by simp [decodeRData, flatRData, at_slice (show At msg s d from h), pure,
      Except.pure]⟩
  case minfo.minfo a c =>
    simp only [flatRData] at h ⊢
    obtain ⟨ha, hc⟩ := at_append.mp h
    obtain ⟨t1, h1⟩ := decodeName_flat msg tbl hf.1 ha
      (limit := s + (a.flat ++ c.flat).length) (by simp)
    obtain ⟨t2, h2⟩ := decodeName_flat msg t1 hf.2 hc
      (limit := s + (a.flat ++ c.flat).length) (by simp; omega)
    simp only [List.length_append] at h1 h2
    exact ⟨t2, by simp [decodeRData, h1, h2, bind, Except.bind, expectEnd, pure, Except.pure,
      Nat.add_assoc]⟩
  case mx.mx pref x =>
    simp only [flatRData] at h ⊢
    obtain ⟨hp, hx⟩ := at_append.mp h
    rw [length_beBytes] at hx
    obtain ⟨t1, h1⟩ := decodeName_flat msg tbl hf hx
      (limit := s + (beBytes 2 pref.val ++ x.flat).length) (by simp [length_beBytes]; omega)
    have h2 := at_be16 hp pref.isLt
    simp only [List.length_append, length_beBytes] at h1
    have hn : ¬ (2 + x.flat.length < 2) := by omega
    exact ⟨t1, by simp [decodeRData, h1, h2, hn, bits_val, bind, Except.bind, expectEnd, pure,
      Except.pure, length_beBytes, Nat.add_assoc]⟩
  case hinfo.hinfo c o =>
    simp only [flatRData] at h ⊢
    obtain ⟨hc, ho⟩ := at_append.mp h
    simp only [List.length_cons] at ho
    have he : s + ((c.length.toUInt8 :: c) ++ (o.length.toUInt8 :: o)).length =
        s + (c.length + 1 + (o.length + 1)) := by simp; omega
    rw [he]
    have ho' : At msg (s + 1 + c.length) (o.length.toUInt8 :: o) := by
      rwa [show s + 1 + c.length = s + (c.length + 1) by omega]
    have d1 := decodeCharString_enc hf.1 hc (limit := s + (c.length + 1 + (o.length + 1)))
      (by omega)
    have d2 := decodeCharString_enc hf.2 ho' (limit := s + (c.length + 1 + (o.length + 1)))
      (by omega)
    have hend : s + 1 + c.length + 1 + o.length = s + (c.length + 1 + (o.length + 1)) := by omega
    refine ⟨tbl, ?_⟩
    simp only [decodeRData, d1, d2, bind, Except.bind, expectEnd, hend, ↓reduceIte, pure,
      Except.pure]
  case aaaa.aaaa x =>
    have h16 := at_beNat h x.isLt
    exact ⟨tbl, by simp [decodeRData, flatRData, length_beBytes, expectEnd, h16, bits_val, bind,
      Except.bind, pure, Except.pure]⟩
  case soa.soa mn rn a b c d e =>
    simp only [flatRData, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h ⊢
    obtain ⟨hmr, h5⟩ := at_append.mp h
    obtain ⟨hm, hr⟩ := at_append.mp hmr
    obtain ⟨ha, h4⟩ := at_append.mp h5
    obtain ⟨hb, h3⟩ := at_append.mp h4
    obtain ⟨hc, h2⟩ := at_append.mp h3
    obtain ⟨hd, he⟩ := at_append.mp h2
    simp only [List.length_append, length_beBytes] at ha hb hc hd he
    have hlen : s + (mn.flat ++ rn.flat ++ (beBytes 4 a.val ++ (beBytes 4 b.val ++
        (beBytes 4 c.val ++ (beBytes 4 d.val ++ beBytes 4 e.val))))).length =
        s + mn.flat.length + rn.flat.length + 20 := by
      simp [length_beBytes]; omega
    rw [hlen]
    obtain ⟨t1, h1⟩ := decodeName_flat msg tbl hf.1 hm
      (limit := s + mn.flat.length + rn.flat.length + 20) (by omega)
    obtain ⟨t2, h2'⟩ := decodeName_flat msg t1 hf.2 hr
      (limit := s + mn.flat.length + rn.flat.length + 20) (by omega)
    have va := at_be32 ha a.isLt
    have vb := at_be32 hb b.isLt
    have vc := at_be32 hc c.isLt
    have vd := at_be32 hd d.isLt
    have ve := at_be32 he e.isLt
    refine ⟨t2, ?_⟩
    simp only [decodeRData, h1, h2', bind, Except.bind, expectEnd, ↓reduceIte, pure, Except.pure]
    simp only [Nat.add_assoc] at va vb vc vd ve ⊢
    simp [va, vb, vc, vd, ve, bits_val]
  case wks.wks a pr bm =>
    simp only [flatRData] at h ⊢
    obtain ⟨hap, hbm⟩ := at_append.mp h
    obtain ⟨ha, hp⟩ := at_append.mp hap
    simp only [List.length_append, length_beBytes, List.length_singleton] at hp hbm
    have va := at_be32 ha a.isLt
    have vp : octet msg (s + 4) = pr.val := by
      have := at_octet hp (i := 0) (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at this
      rw [this, toUInt8_toNat pr.isLt]
    have hlen : (beBytes 4 a.val ++ [pr.val.toUInt8] ++ bm).length = 5 + bm.length := by
      simp [length_beBytes]; omega
    rw [hlen]
    have hn : ¬ (s + 5 > s + (5 + bm.length)) := by omega
    have hsl : slice msg (s + 5) (s + (5 + bm.length) - (s + 5)) = bm := by
      rw [show s + (5 + bm.length) - (s + 5) = bm.length by omega]
      exact at_slice (by simpa [Nat.add_assoc] using hbm)
    refine ⟨tbl, ?_⟩
    simp only [decodeRData, hn, ↓reduceIte, va, vp, hsl, bits_val, pure, Except.pure]
  case txt.txt ss =>
    simp only [flatRData] at h ⊢
    have hne : (ss.flatMap fun x => x.length.toUInt8 :: x).length ≠ 0 := by
      obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hf.1
      simp
    have d := decodeCharStrings_enc ss hf.2 h
    refine ⟨tbl, ?_⟩
    simp only [decodeRData, d, show ¬ (s = s + (ss.flatMap fun x => x.length.toUInt8 :: x).length)
      by omega, ↓reduceIte, bind, Except.bind, pure, Except.pure]

/-! ## Records (RFC 1035 4.1.3; RFC 6891 6.1.2, 6.1.3) -/

/-- An RR within the RFCs' limits: a valid owner (RFC 1035 2.3.4), not TYPE
41 (that is the OPT pseudo-RR, RFC 6891 6.1.1), RDATA of the format its TYPE
and CLASS select (`RData.Fits`), and RDLENGTH fits sixteen bits (RFC 1035
4.1.3). -/
def RRFits (r : RR) : Prop :=
  r.name.Valid ∧ r.type.val ≠ RRType.opt ∧
  RData.Fits (rdataFormat r.type.val r.rclass.val) r.rdata ∧ (flatRData r.rdata).length < 2 ^ 16

/-- An OPT record whose options and RDATA fit their sixteen-bit lengths
(RFC 6891 6.1.2). -/
def OptFits (o : Opt) : Prop :=
  (∀ op ∈ o.options, op.data.length < 2 ^ 16) ∧ (o.options.flatMap option).length < 2 ^ 16

theorem decodeRecord_rr (msg : Bytes) (opq : Bool) (tbl : Table) {r : RR} (hr : RRFits r) {p : Nat}
    (h : At msg p (rr r)) : ∃ tbl', decodeRecord msg opq tbl p = .ok (.rr r, p + (rr r).length, tbl') := by
  obtain ⟨hv, h41, hf, hd⟩ := hr
  unfold rr at h
  simp only at h
  obtain ⟨h5, hdata⟩ := at_append.mp h
  obtain ⟨h4, hrl⟩ := at_append.mp h5
  obtain ⟨h3, httl⟩ := at_append.mp h4
  obtain ⟨h2, hcls⟩ := at_append.mp h3
  obtain ⟨hn, htype⟩ := at_append.mp h2
  simp only [List.length_append, length_beBytes] at htype hcls httl hrl hdata
  have hlen : p + (rr r).length ≤ msg.length := by
    have := at_length h (by simp [List.append_eq_nil_iff, Name.flat])
    simpa [rr] using this
  have hrlen : (rr r).length = r.name.flat.length + 10 + (flatRData r.rdata).length := by
    simp [rr, length_beBytes]; omega
  obtain ⟨t1, hname⟩ := decodeName_flat msg tbl hv hn (limit := msg.length) (by omega)
  have vt : be16 msg (p + r.name.flat.length) = r.type.val := at_be16 htype r.type.isLt
  have vc : be16 msg (p + r.name.flat.length + 2) = r.rclass.val :=
    at_be16 (by simpa [Nat.add_assoc] using hcls) r.rclass.isLt
  have vl : be32 msg (p + r.name.flat.length + 4) = r.ttlRaw.val :=
    at_be32 (by simpa [Nat.add_assoc] using httl) r.ttlRaw.isLt
  have vr : be16 msg (p + r.name.flat.length + 8) = (flatRData r.rdata).length :=
    at_be16 (by simpa [Nat.add_assoc] using hrl) hd
  have hdata' : At msg (p + r.name.flat.length + 10) (flatRData r.rdata) := by
    simpa [Nat.add_assoc] using hdata
  obtain ⟨t2, hrd⟩ := decodeRData_enc msg opq t1 _ _ hf hdata'
  refine ⟨t2, ?_⟩
  have hfit1 : ¬ (p + r.name.flat.length + 10 > msg.length) := by omega
  have hfit2 : ¬ (p + r.name.flat.length + 10 + (flatRData r.rdata).length > msg.length) := by
    omega
  simp only [decodeRecord, hname, bind, Except.bind]
  rw [ite_of_not hfit1]
  simp only [vt, vc, vl, vr]
  rw [ite_of_not hfit2, ite_of_not h41, hrd]
  simp only [pure, Except.pure, bits_val, hrlen, Nat.add_assoc]

theorem decodeOptions_enc {msg : Bytes} :
    ∀ (ops : List EdnsOption), (∀ op ∈ ops, op.data.length < 2 ^ 16) → ∀ {p : Nat},
    At msg p (ops.flatMap option) →
    decodeOptions msg (p + (ops.flatMap option).length) p = .ok ops
  | [], _, p, _ => by
    rw [decodeOptions]
    simp
  | op :: ops, hv, p, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := at_append.mp h
    have hd := hv op (List.mem_cons_self ..)
    unfold option at h1
    obtain ⟨hcl, hdata⟩ := at_append.mp h1
    obtain ⟨hc, hl⟩ := at_append.mp hcl
    simp only [option, length_beBytes, List.length_append] at hl hdata h2
    have vc : be16 msg p = op.code.val := at_be16 hc op.code.isLt
    have vl : be16 msg (p + 2) = op.data.length := at_be16 hl hd
    have hsl : slice msg (p + 4) op.data.length = op.data := at_slice (by simpa using hdata)
    have ih := decodeOptions_enc ops (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      (p := p + 4 + op.data.length) (by simpa [Nat.add_assoc] using h2)
    rw [decodeOptions]
    simp only [List.flatMap_cons, List.length_append, option, length_beBytes]
    have hlt : p < p + (2 + 2 + op.data.length + (ops.flatMap option).length) := by omega
    rw [dite_of_pos hlt, vl, ite_of_pos (by omega)]
    have hlim : p + (2 + 2 + op.data.length + (ops.flatMap option).length) =
        p + 4 + op.data.length + (ops.flatMap option).length := by omega
    rw [hlim, ih, vc, hsl, bits_val]

theorem decodeRecord_opt (msg : Bytes) (opq : Bool) (tbl : Table) {o : Opt} (ho : OptFits o)
    {p : Nat} (h : At msg p (opt o)) :
    ∃ tbl', decodeRecord msg opq tbl p = .ok (.opt o, p + (opt o).length, tbl') := by
  obtain ⟨hv, hd⟩ := ho
  unfold opt at h
  simp only at h
  obtain ⟨h5, hdata⟩ := at_append.mp h
  obtain ⟨h4, hrl⟩ := at_append.mp h5
  obtain ⟨h3, httl⟩ := at_append.mp h4
  obtain ⟨h2, hcls⟩ := at_append.mp h3
  obtain ⟨hn, htype⟩ := at_append.mp h2
  simp only [List.length_append, length_beBytes, List.length_singleton] at htype hcls httl hrl hdata
  have hlen : p + (opt o).length ≤ msg.length := by
    have := at_length h (by simp)
    simpa [opt] using this
  have holen : (opt o).length = 11 + (o.options.flatMap option).length := by
    simp [opt, length_beBytes]; omega
  have hroot : Name.flat ([] : Name) = [0] := rfl
  obtain ⟨t1, hname⟩ := decodeName_flat msg tbl (n := []) ⟨(fun _ h => nomatch h), by decide⟩
    (by rw [hroot]; exact hn) (limit := msg.length) (by rw [hroot]; simp; omega)
  rw [hroot] at hname
  simp only [List.length_singleton] at hname
  have ttlv : o.extendedRcode.val * 2 ^ 24 + o.version.val * 2 ^ 16 + bit o.dnssecOk * 2 ^ 15 +
      o.z.val < 2 ^ 32 := by
    have := o.extendedRcode.isLt
    have := o.version.isLt
    have := o.z.isLt
    have : bit o.dnssecOk ≤ 1 := by
      unfold bit
      split <;> omega
    omega
  have vt : be16 msg (p + 1) = RRType.opt := at_be16 htype (by decide)
  have vc : be16 msg (p + 1 + 2) = o.udpPayloadSize.val :=
    at_be16 (by simpa [Nat.add_assoc] using hcls) o.udpPayloadSize.isLt
  have vl : be32 msg (p + 1 + 4) = o.extendedRcode.val * 2 ^ 24 + o.version.val * 2 ^ 16 +
      bit o.dnssecOk * 2 ^ 15 + o.z.val :=
    at_be32 (by simpa [Nat.add_assoc] using httl) ttlv
  have vr : be16 msg (p + 1 + 8) = (o.options.flatMap option).length :=
    at_be16 (by simpa [Nat.add_assoc] using hrl) hd
  have hopts := decodeOptions_enc o.options hv (p := p + 1 + 10) (by simpa [Nat.add_assoc] using hdata)
  have h0 : octet msg p = 0 := by
    have := at_octet hn (i := 0) (by simp)
    simpa using this
  refine ⟨t1, ?_⟩
  have hfit1 : ¬ (p + 1 + 10 > msg.length) := by omega
  have hfit2 : ¬ (p + 1 + 10 + (o.options.flatMap option).length > msg.length) := by omega
  simp only [decodeRecord, hname, bind, Except.bind]
  rw [ite_of_not hfit1]
  simp only [vt, vc, vl, vr]
  rw [ite_of_not hfit2]
  simp only [↓reduceIte, h0, ne_eq, not_true_eq_false, hopts, pure, Except.pure, bits_val]
  have he := o.extendedRcode.isLt
  have hv' := o.version.isLt
  have hz := o.z.isLt
  have hb : bit o.dnssecOk ≤ 1 := by
    unfold bit
    split <;> omega
  have f1 : bits 8 ((o.extendedRcode.val * 2 ^ 24 + o.version.val * 2 ^ 16 + bit o.dnssecOk * 2 ^ 15 +
      o.z.val) / 2 ^ 24) = o.extendedRcode := by
    apply Fin.ext
    simp only [bits]
    omega
  have f2 : bits 8 ((o.extendedRcode.val * 2 ^ 24 + o.version.val * 2 ^ 16 + bit o.dnssecOk * 2 ^ 15 +
      o.z.val) / 2 ^ 16) = o.version := by
    apply Fin.ext
    simp only [bits]
    omega
  have f3 : ((o.extendedRcode.val * 2 ^ 24 + o.version.val * 2 ^ 16 + bit o.dnssecOk * 2 ^ 15 +
      o.z.val) / 2 ^ 15 % 2 == 1) = o.dnssecOk := by
    cases hd : o.dnssecOk <;> simp only [bit] <;> simp <;> omega
  have f4 : bits 15 (o.extendedRcode.val * 2 ^ 24 + o.version.val * 2 ^ 16 + bit o.dnssecOk * 2 ^ 15 +
      o.z.val) = o.z := by
    apply Fin.ext
    simp only [bits]
    omega
  rw [f1, f2, f3, f4, holen, show p + 1 + 10 + (o.options.flatMap option).length =
    p + (11 + (o.options.flatMap option).length) by omega]

/-- An entry of the additional section within the RFCs' limits. -/
def AddFits : AdditionalRecord → Prop
  | .rr r => RRFits r
  | .opt o => OptFits o

theorem decodeRecord_enc (msg : Bytes) (opq : Bool) (tbl : Table) {a : AdditionalRecord}
    (ha : AddFits a) {p : Nat} (h : At msg p (additional a)) :
    ∃ tbl', decodeRecord msg opq tbl p = .ok (a, p + (additional a).length, tbl') := by
  cases a with
  | rr r => exact decodeRecord_rr msg opq tbl ha h
  | opt o => exact decodeRecord_opt msg opq tbl ha h

theorem decodeRecords_enc (msg : Bytes) (opq : Bool) :
    ∀ (as : List AdditionalRecord), (∀ a ∈ as, AddFits a) → ∀ (tbl : Table) {p : Nat},
    At msg p (as.flatMap additional) →
    ∃ tbl', decodeRecords msg opq as.length tbl p = .ok (as, p + (as.flatMap additional).length, tbl')
  | [], _, tbl, p, _ => ⟨tbl, by simp [decodeRecords, pure, Except.pure]⟩
  | a :: as, hv, tbl, p, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := at_append.mp h
    obtain ⟨t1, hr⟩ := decodeRecord_enc msg opq tbl (hv a (List.mem_cons_self ..)) h1
    obtain ⟨t2, hrs⟩ := decodeRecords_enc msg opq as (fun x hx => hv x (List.mem_cons_of_mem _ hx)) t1 h2
    refine ⟨t2, ?_⟩
    simp only [decodeRecords, List.length_cons, hr, hrs, bind, Except.bind, pure, Except.pure,
      List.flatMap_cons, List.length_append, Nat.add_assoc]

theorem plainRRs_map (rs : List RR) : plainRRs (rs.map .rr) = .ok rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [plainRRs, ih, bind, Except.bind, pure, Except.pure]

theorem flatMap_rr (rs : List RR) : rs.flatMap rr = (rs.map AdditionalRecord.rr).flatMap additional := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [ih, additional]

/-! ## The header (RFC 1035 4.1.1) -/

theorem bit_le (b : Bool) : bit b ≤ 1 := by
  cases b <;> decide

theorem beq_bit {x : Nat} {b : Bool} (h : x % 2 = bit b) : (x % 2 == 1) = b := by
  cases b <;> simp [bit] at h <;> simp [h]

theorem decodeHeader_at {msg : Bytes} (h : Header) (qd an ns ar : Nat)
    (hall : At msg 0 (header h qd an ns ar)) : decodeHeader msg = h := by
  have hq := bit_le h.qr
  have ha := bit_le h.aa
  have ht := bit_le h.tc
  have hr := bit_le h.rd
  have hra := bit_le h.ra
  have ho := h.opcode.isLt
  have hz := h.z.isLt
  have hc := h.rcode.isLt
  have hid := h.id.isLt
  unfold header at hall
  obtain ⟨h1, -⟩ := at_append.mp hall
  obtain ⟨h1, -⟩ := at_append.mp h1
  obtain ⟨h1, -⟩ := at_append.mp h1
  obtain ⟨h1, -⟩ := at_append.mp h1
  obtain ⟨hidb, hflags⟩ := at_append.mp h1
  rw [length_beBytes] at hflags
  have vid : be16 msg 0 = h.id.val := at_be16 hidb hid
  have b2 : octet msg 2 =
      bit h.qr * 128 + h.opcode.val * 8 + bit h.aa * 4 + bit h.tc * 2 + bit h.rd := by
    have := at_octet hflags (i := 0) (by simp)
    simp only [Nat.zero_add, Nat.add_zero, List.getElem_cons_zero] at this
    rw [this, toUInt8_toNat (by omega)]
  have b3 : octet msg 3 =
      bit h.ra * 128 + h.z.val * 16 + h.rcode.val := by
    have := at_octet hflags (i := 1) (by simp)
    simp only [Nat.zero_add, Nat.reduceAdd, List.getElem_cons_succ, List.getElem_cons_zero] at this
    rw [this, toUInt8_toNat (by omega)]
  simp only [decodeHeader, b2, b3, vid, bits_val]
  have eqr : ((bit h.qr * 128 + h.opcode.val * 8 + bit h.aa * 4 + bit h.tc * 2 + bit h.rd) / 128 % 2
      == 1) = h.qr := beq_bit (by omega)
  have eaa : ((bit h.qr * 128 + h.opcode.val * 8 + bit h.aa * 4 + bit h.tc * 2 + bit h.rd) / 4 % 2
      == 1) = h.aa := beq_bit (by omega)
  have etc : ((bit h.qr * 128 + h.opcode.val * 8 + bit h.aa * 4 + bit h.tc * 2 + bit h.rd) / 2 % 2
      == 1) = h.tc := beq_bit (by omega)
  have erd : ((bit h.qr * 128 + h.opcode.val * 8 + bit h.aa * 4 + bit h.tc * 2 + bit h.rd) % 2
      == 1) = h.rd := beq_bit (by omega)
  have era : ((bit h.ra * 128 + h.z.val * 16 + h.rcode.val) / 128 % 2 == 1) = h.ra :=
    beq_bit (by omega)
  rw [eqr, eaa, etc, erd, era]
  have fo : bits 4 ((bit h.qr * 128 + h.opcode.val * 8 + bit h.aa * 4 + bit h.tc * 2 + bit h.rd) / 8) =
      h.opcode := by
    apply Fin.ext; simp only [bits]; omega
  have fz : bits 3 ((bit h.ra * 128 + h.z.val * 16 + h.rcode.val) / 16) = h.z := by
    apply Fin.ext; simp only [bits]; omega
  have fc : bits 4 (bit h.ra * 128 + h.z.val * 16 + h.rcode.val) = h.rcode := by
    apply Fin.ext; simp only [bits]; omega
  rw [fo, fz, fc]

theorem header_counts {msg : Bytes} (h : Header) {qd an ns ar : Nat}
    (hq : qd < 2 ^ 16) (ha : an < 2 ^ 16) (hn : ns < 2 ^ 16) (hr : ar < 2 ^ 16)
    (hall : At msg 0 (header h qd an ns ar)) :
    be16 msg 4 = qd ∧ be16 msg 6 = an ∧ be16 msg 8 = ns ∧ be16 msg 10 = ar := by
  unfold header at hall
  obtain ⟨h1, har⟩ := at_append.mp hall
  obtain ⟨h1, hns⟩ := at_append.mp h1
  obtain ⟨h1, han⟩ := at_append.mp h1
  obtain ⟨h1, hqd⟩ := at_append.mp h1
  simp only [List.length_append, length_beBytes, List.length_cons, List.length_nil] at hqd han hns har
  exact ⟨at_be16 hqd hq, at_be16 han ha, at_be16 hns hn, at_be16 har hr⟩

/-- A message within the RFCs' limits: valid question names, records and
OPT records that fit (`RRFits`, `OptFits`), at most one OPT record (RFC 6891
6.1.1), each section count within sixteen bits (RFC 1035 4.1.1,
`CountsFit`). -/
def MessageFits (m : Message) : Prop :=
  (∀ q ∈ m.question, q.qname.Valid) ∧ (∀ r ∈ m.answer, RRFits r) ∧
  (∀ r ∈ m.authority, RRFits r) ∧ (∀ a ∈ m.additional, AddFits a) ∧
  optCount m.additional ≤ 1 ∧ CountsFit m

/-- Encoding then decoding gives back the message (RFC 1035 4.1, 4.1.1-4.1.3;
RFC 3596 2.2; RFC 3597; RFC 6891 6.1.2), with either receiver profile. -/
theorem decode_message (opq : Bool) {m : Message} (hm : MessageFits m) :
    decodeWith opq (message m) = .ok m := by
  obtain ⟨hq, han, hns, har, hopt, hqc, hac, hnc, hrc⟩ := hm
  have hall : At (message m) 0 (header m.header m.question.length m.answer.length
      m.authority.length m.additional.length ++ m.question.flatMap question ++
      m.answer.flatMap rr ++ m.authority.flatMap rr ++ m.additional.flatMap additional) :=
    ⟨[], by rw [List.drop_zero, List.append_nil]; rfl⟩
  obtain ⟨h1, hR⟩ := at_append.mp hall
  obtain ⟨h1, hN⟩ := at_append.mp h1
  obtain ⟨hHQ, hA⟩ := at_append.mp h1
  obtain ⟨hH, hQ⟩ := at_append.mp hHQ
  have hhl : (header m.header m.question.length m.answer.length m.authority.length
      m.additional.length).length = 12 := by simp [header, length_beBytes]
  simp only [List.length_append, hhl, Nat.zero_add] at hQ hA hN hR
  obtain ⟨c4, c6, c8, c10⟩ := header_counts m.header hqc hac hnc hrc hH
  have hdh : decodeHeader (message m) = m.header := decodeHeader_at m.header _ _ _ _ hH
  obtain ⟨t1, dq⟩ := decodeQuestions_enc (message m) m.question hq [] hQ
  have hA' : At (message m) (12 + (m.question.flatMap question).length)
      ((m.answer.map .rr).flatMap additional) := by rw [← flatMap_rr]; exact hA
  have hN' : At (message m) (12 + (m.question.flatMap question).length +
      ((m.answer.map .rr).flatMap additional).length) ((m.authority.map .rr).flatMap additional) := by
    rw [← flatMap_rr, ← flatMap_rr]; exact hN
  have hR' : At (message m) (12 + (m.question.flatMap question).length +
      ((m.answer.map .rr).flatMap additional).length +
      ((m.authority.map .rr).flatMap additional).length) (m.additional.flatMap additional) := by
    rw [← flatMap_rr, ← flatMap_rr]; exact hR
  obtain ⟨t2, da⟩ := decodeRecords_enc (message m) opq (m.answer.map .rr)
    (fun a ha => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha; exact han r hr) t1 hA'
  obtain ⟨t3, dn⟩ := decodeRecords_enc (message m) opq (m.authority.map .rr)
    (fun a ha => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha; exact hns r hr) t2 hN'
  obtain ⟨t4, dr⟩ := decodeRecords_enc (message m) opq m.additional har t3 hR'
  simp only [List.length_map] at da dn
  have hlen : (message m).length = 12 + (m.question.flatMap question).length +
      ((m.answer.map AdditionalRecord.rr).flatMap additional).length +
      ((m.authority.map AdditionalRecord.rr).flatMap additional).length +
      (m.additional.flatMap additional).length := by
    simp only [message, List.length_append, hhl, flatMap_rr]
  have hopt' : ¬ (optCount m.additional > 1) := by omega
  simp only [decodeWith, c4, c6, c8, c10, ↓reduceIte, dq, da, dn, dr, bind, Except.bind,
    plainRRs_map, pure, Except.pure, hopt', hlen, ne_eq, not_true_eq_false, hdh]
  rw [ite_of_not (by omega)]

/-- Encoded messages are valid octet strings: `Valid` holds of every message
that fits. -/
theorem valid_message {m : Message} (hm : MessageFits m) : Valid (message m) :=
  ⟨m, decode_message false hm⟩

/-! ## What decodes is well formed (RFC 1035 2.3.4) -/

/-- Every name a table holds has labels of 1 to 63 octets. -/
def TableValid (tbl : Table) : Prop := ∀ e ∈ tbl, ∀ l ∈ e.2, Label.Valid l

theorem lookup_mem {k : Nat} {v : Name} : ∀ {tbl : Table}, List.lookup k tbl = some v → (k, v) ∈ tbl
  | [], h => by simp at h
  | (a, b) :: t, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i heq
      cases h
      simp only [beq_iff_eq] at heq
      rw [heq]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem readLabels_valid {msg : Bytes} {tbl : Table} (ht : TableValid tbl) {limit : Nat}
    (hlim : limit ≤ msg.length) :
    ∀ (n pos : Nat), limit - pos ≤ n → ∀ {ls : List (Nat × Label)} {tpos : Nat} {tail : Name}
    {e : Nat}, readLabels msg tbl limit pos = .ok (ls, tpos, tail, e) →
    (∀ x ∈ ls, Label.Valid x.2) ∧ (∀ l ∈ tail, Label.Valid l) := by
  intro n
  induction n with
  | zero =>
    intro pos hn ls tpos tail e hr
    rw [readLabels] at hr
    dsimp only at hr
    split at hr
    · omega
    · cases hr
  | succ n ih =>
  intro pos hn ls tpos tail e hr
  rw [readLabels] at hr
  dsimp only at hr
  split at hr
  · rename_i hlt
    split at hr
    · cases hr
      exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
    · rename_i hb
      split at hr
      · rename_i hb64
        split at hr
        · rename_i hle
          split at hr
          · rename_i ls' tp' tl' e' hrec
            cases hr
            obtain ⟨h1, h2⟩ := ih (pos + 1 + octet msg pos) (by omega) hrec
            refine ⟨fun x hx => ?_, h2⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · unfold Label.Valid
              simp only [slice, List.length_take, List.length_drop]
              omega
            · exact h1 x hx
          · cases hr
        · cases hr
      · split at hr
        · split at hr
          · split at hr
            · rename_i tl hl
              cases hr
              exact ⟨fun _ h => absurd h List.not_mem_nil, ht _ (lookup_mem hl)⟩
            · cases hr
          · cases hr
        · split at hr <;> cases hr
  · cases hr

theorem suffixEntries_valid {ls : List (Nat × Label)} {tail : Name}
    (hl : ∀ x ∈ ls, Label.Valid x.2) (ht : ∀ l ∈ tail, Label.Valid l) :
    TableValid (suffixEntries ls tail) := by
  induction ls with
  | nil => intro e he; cases he
  | cons x ls ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · intro l hl'
      rcases List.mem_cons.mp hl' with rfl | hl'
      · exact hl x (List.mem_cons_self ..)
      · rcases List.mem_append.mp hl' with hl' | hl'
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl'
          exact hl y (List.mem_cons_of_mem _ hy)
        · exact ht l hl'
    · exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) e he

/-- What `decodeName` accepts is a valid name (RFC 1035 2.3.4: labels of 63
octets or less, names of 255 octets or less), and the table it leaves holds
only valid names. -/
theorem decodeName_valid {msg : Bytes} {tbl : Table} (ht : TableValid tbl) {limit pos : Nat}
    (hlim : limit ≤ msg.length)
    {n : Name} {e : Nat} {tbl' : Table} (h : decodeName msg tbl limit pos = .ok (n, e, tbl')) :
    n.Valid ∧ TableValid tbl' := by
  unfold decodeName at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hr
    obtain ⟨ls, tpos, tail, e'⟩ := v
    obtain ⟨hl, htail⟩ := readLabels_valid ht hlim _ pos (Nat.le_refl _) hr
    simp only at h
    split at h
    · cases h
    · rename_i hw
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      refine ⟨⟨fun l hl' => ?_, Nat.le_of_not_lt hw⟩, ?_⟩
      · rcases List.mem_append.mp hl' with hl' | hl'
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl'
          exact hl y hy
        · exact htail l hl'
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact suffixEntries_valid hl htail x hx
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact htail
          · exact ht x hx

/-- Every question name the decoder accepts is valid (RFC 1035 2.3.4,
4.1.2), whatever the octets. -/
theorem decodeQuestions_valid {msg : Bytes} :
    ∀ (k : Nat) {tbl : Table} {pos : Nat} {qs : List Question} {p : Nat} {tbl' : Table},
    TableValid tbl → decodeQuestions msg k tbl pos = .ok (qs, p, tbl') →
    (∀ q ∈ qs, q.qname.Valid) ∧ TableValid tbl'
  | 0, tbl, pos, qs, p, tbl', ht, h => by
    simp only [decodeQuestions, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨fun _ h => absurd h List.not_mem_nil, ht⟩
  | k + 1, tbl, pos, qs, p, tbl', ht, h => by
    simp only [decodeQuestions, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i v hq
      obtain ⟨q, p1, t1⟩ := v
      unfold decodeQuestion at hq
      simp only [bind, Except.bind] at hq
      split at hq
      · cases hq
      · rename_i w hn
        obtain ⟨n, e, t0⟩ := w
        obtain ⟨hnv, ht0⟩ := decodeName_valid ht (Nat.le_refl _) hn
        simp only at hq
        split at hq
        · cases hq
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hq
          obtain ⟨rfl, -, rfl⟩ := hq
          simp only at h
          split at h
          · cases h
          · rename_i w hrest
            obtain ⟨qs', p2, t2⟩ := w
            obtain ⟨hqs, ht2⟩ := decodeQuestions_valid k ht0 hrest
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, rfl⟩ := h
            refine ⟨fun x hx => ?_, ht2⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hnv
            · exact hqs x hx

/-- The question names of every message the decoder accepts are valid. -/
theorem decode_question_names {opq : Bool} {b : Bytes} {m : Message}
    (h : decodeWith opq b = .ok m) : ∀ q ∈ m.question, q.qname.Valid := by
  unfold decodeWith at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i v hq
  obtain ⟨qs, p, t⟩ := v
  have hv := (decodeQuestions_valid _ (fun _ h => absurd h List.not_mem_nil) hq).1
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  rw [← h]
  exact hv

end Dns.Wire
