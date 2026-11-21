import Http1Reference.Token

/-!
# The chunk-size line (RFC 9112 7.1, 7.1.1)

`chunk-size [ chunk-ext ]`, the line before CRLF that starts a chunk, read by one
automaton in one forward pass. Run to the end of a line it gives the size and the
extensions (`parseChunkLine`); run on the octets received so far it says whether
they can still start a line (`chunkLinePrefixB`). A recipient accepts BWS around
";" and "=" (RFC 9110 5.6.3); a sender writes none (`renderChunkSize`).
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-! ## The automaton -/

/-- Where in `chunk-size [ chunk-ext ]` the octets read so far end, with the
extension being read. -/
inductive Spot where
  /-- Nothing read. -/
  | start
  /-- In chunk-size. -/
  | size
  /-- In BWS before ";". -/
  | gap
  /-- After ";" and BWS, before chunk-ext-name. -/
  | semi
  /-- In chunk-ext-name. -/
  | name (nm : Bytes)
  /-- In BWS after chunk-ext-name. -/
  | nameGap (nm : Bytes)
  /-- After "=" and BWS, before chunk-ext-val. -/
  | equals (nm : Bytes)
  /-- In a token chunk-ext-val. -/
  | word (nm v : Bytes)
  /-- Inside a quoted-string chunk-ext-val. -/
  | quoted (nm v : Bytes)
  /-- After "\" inside a quoted-string. -/
  | escape (nm v : Bytes)
  /-- After the closing DQUOTE. -/
  | closed
deriving DecidableEq, Repr

/-- The reader's state: the size so far, the finished extensions, and the spot. -/
structure LineSt where
  size : Nat
  exts : List ChunkExt
  spot : Spot
deriving DecidableEq, Repr

def chunkInit : LineSt := ⟨0, [], .start⟩

/-- The state after one more octet; `none` when no chunk-size line starts with
the octets read. -/
def chunkStep (s : LineSt) (x : Byte) : Option LineSt :=
  match s.spot with
  | .start =>
    if isHexdig x then some ⟨s.size * 16 + hexDigitVal x, s.exts, .size⟩ else none
  | .size =>
    if isHexdig x then some ⟨s.size * 16 + hexDigitVal x, s.exts, .size⟩
    else if isWsp x then some ⟨s.size, s.exts, .gap⟩
    else if x == bSemi then some ⟨s.size, s.exts, .semi⟩
    else none
  | .gap =>
    if isWsp x then some ⟨s.size, s.exts, .gap⟩
    else if x == bSemi then some ⟨s.size, s.exts, .semi⟩
    else none
  | .semi =>
    if isWsp x then some ⟨s.size, s.exts, .semi⟩
    else if isTchar x then some ⟨s.size, s.exts, .name [x]⟩
    else none
  | .name nm =>
    if isTchar x then some ⟨s.size, s.exts, .name (nm ++ [x])⟩
    else if isWsp x then some ⟨s.size, s.exts, .nameGap nm⟩
    else if x == bSemi then some ⟨s.size, s.exts ++ [⟨nm, none⟩], .semi⟩
    else if x == bEq then some ⟨s.size, s.exts, .equals nm⟩
    else none
  | .nameGap nm =>
    if isWsp x then some ⟨s.size, s.exts, .nameGap nm⟩
    else if x == bSemi then some ⟨s.size, s.exts ++ [⟨nm, none⟩], .semi⟩
    else if x == bEq then some ⟨s.size, s.exts, .equals nm⟩
    else none
  | .equals nm =>
    if isWsp x then some ⟨s.size, s.exts, .equals nm⟩
    else if isTchar x then some ⟨s.size, s.exts, .word nm [x]⟩
    else if x == bDQUOTE then some ⟨s.size, s.exts, .quoted nm []⟩
    else none
  | .word nm v =>
    if isTchar x then some ⟨s.size, s.exts, .word nm (v ++ [x])⟩
    else if isWsp x then some ⟨s.size, s.exts ++ [⟨nm, some v⟩], .gap⟩
    else if x == bSemi then some ⟨s.size, s.exts ++ [⟨nm, some v⟩], .semi⟩
    else none
  | .quoted nm v =>
    if x == bDQUOTE then some ⟨s.size, s.exts ++ [⟨nm, some v⟩], .closed⟩
    else if x == bBackslash then some ⟨s.size, s.exts, .escape nm v⟩
    else if isQdtext x then some ⟨s.size, s.exts, .quoted nm (v ++ [x])⟩
    else none
  | .escape nm v =>
    if isQuotedPairChar x then some ⟨s.size, s.exts, .quoted nm (v ++ [x])⟩ else none
  | .closed =>
    if isWsp x then some ⟨s.size, s.exts, .gap⟩
    else if x == bSemi then some ⟨s.size, s.exts, .semi⟩
    else none

/-- The line a state stands for when the octets end there: the size and the
extensions. `none` when a line cannot end there. -/
def chunkOut (s : LineSt) : Option (Nat × List ChunkExt) :=
  match s.spot with
  | .size => some (s.size, s.exts)
  | .closed => some (s.size, s.exts)
  | .name nm => some (s.size, s.exts ++ [⟨nm, none⟩])
  | .word nm v => some (s.size, s.exts ++ [⟨nm, some v⟩])
  | _ => none

/-- The automaton over a run of octets. -/
def chunkRun (s : LineSt) : Bytes → Option LineSt
  | [] => some s
  | x :: r =>
    match chunkStep s x with
    | some s' => chunkRun s' r
    | none => none

/-- chunk-size [ chunk-ext ] (the line before CRLF), read in one pass as a recipient reads
it, BWS accepted: the size and the extensions. -/
def parseChunkLine (line : Bytes) : Option (Nat × List ChunkExt) :=
  match chunkRun chunkInit line with
  | some s => chunkOut s
  | none => none

/-- The octets are the start of some chunk-size line: the same pass has not failed yet.
Once this is false, no further octets make the chunk-size line. -/
def chunkLinePrefixB (p : Bytes) : Bool := (chunkRun chunkInit p).isSome

/-! ## What a sender writes -/

/-- The hex digit of a value below 16, lowercase. -/
def hexDigit (d : Nat) : Byte := if d < 10 then UInt8.ofNat (0x30 + d) else UInt8.ofNat (0x57 + d)

/-- The hex digits of `n` in front of `acc`, most significant first. `fuel` bounds
the number of digits; any `fuel` above `n` is enough. -/
def hexDigitsAux : Nat → Nat → Bytes → Bytes
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n < 16 then hexDigit n :: acc else hexDigitsAux fuel (n / 16) (hexDigit (n % 16) :: acc)

/-- The same line as a sender writes it (no BWS): the size in lowercase hex, at least
one digit, no leading zeros except for 0, and no extensions. -/
def renderChunkSize (n : Nat) : Bytes := hexDigitsAux (n + 1) n []

/-! ## Octet classes the automaton tells apart -/

theorem wsp_cls : ∀ x : Byte, isWsp x = true →
    isHexdig x = false ∧ isTchar x = false ∧ (x == bSemi) = false ∧ (x == bEq) = false := by
  decide

theorem tchar_cls : ∀ x : Byte, isTchar x = true →
    isWsp x = false ∧ (x == bSemi) = false ∧ (x == bEq) = false ∧ (x == bDQUOTE) = false := by
  decide

theorem semi_cls : isHexdig bSemi = false ∧ isWsp bSemi = false ∧ isTchar bSemi = false := by
  decide

theorem eq_cls : isWsp bEq = false ∧ isTchar bEq = false ∧ (bEq == bSemi) = false := by decide

theorem dquote_cls : isWsp bDQUOTE = false ∧ isTchar bDQUOTE = false := by decide

/-- Every octet the automaton can take. -/
def lineOctet (x : Byte) : Bool :=
  isHexdig x || isWsp x || x == bSemi || isTchar x || x == bEq || x == bDQUOTE ||
    x == bBackslash || isQdtext x || isQuotedPairChar x

theorem lineOctet_no_crlf : ∀ x : Byte, lineOctet x = true → x ≠ bCR ∧ x ≠ bLF := by decide

/-! ## Facts about the spec's relations -/

theorem hexValue_snoc (s : Bytes) (x : Byte) :
    hexValue (s ++ [x]) = hexValue s * 16 + hexDigitVal x := by
  simp [hexValue, List.foldl_append]

theorem quotedBody_snoc_qdtext {b v : Bytes} {x : Byte} (h : QuotedBody b v)
    (hx : isQdtext x = true) : QuotedBody (b ++ [x]) (v ++ [x]) := by
  induction h with
  | nil => exact .qdtext hx .nil
  | qdtext hy _ ih => exact .qdtext hy ih
  | pair hy _ ih => exact .pair hy ih

theorem quotedBody_snoc_pair {b v : Bytes} {x : Byte} (h : QuotedBody b v)
    (hx : isQuotedPairChar x = true) : QuotedBody (b ++ [bBackslash, x]) (v ++ [x]) := by
  induction h with
  | nil => exact .pair hx .nil
  | qdtext hy _ ih => exact .qdtext hy ih
  | pair hy _ ih => exact .pair hy ih

theorem each2_snoc {α β : Type} {r : α → β → Prop} {as : List α} {bs : List β} {a : α} {b : β}
    (h : Each2 r as bs) (hab : r a b) : Each2 r (as ++ [a]) (bs ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h1 _ ih => exact .cons h1 ih

theorem concat_append (a b : List Bytes) : concat (a ++ b) = concat a ++ concat b := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    show x ++ concat (a ++ b) = x ++ concat a ++ concat b
    rw [ih, List.append_assoc]

theorem chunkExts_snoc {bws : Lang} {ext t : Bytes} {es : List ChunkExt} {e : ChunkExt}
    (h : ChunkExts bws ext es) (ht : ChunkExtItem bws t e) :
    ChunkExts bws (ext ++ t) (es ++ [e]) := by
  obtain ⟨parts, rfl, he⟩ := h
  refine ⟨parts ++ [t], ?_, each2_snoc he ht⟩
  rw [concat_append]
  simp [concat]

/-! ## What the octets read so far look like at each spot -/

/-- `BWS ";" BWS chunk-ext-name`, the name read so far. -/
def NamePart (nm t : Bytes) : Prop :=
  ∃ w1 w2, t = w1 ++ bSemi :: (w2 ++ nm) ∧ w1.all isWsp = true ∧ w2.all isWsp = true ∧
    nm ≠ [] ∧ nm.all isTchar = true

/-- `BWS ";" BWS chunk-ext-name BWS "=" BWS`. -/
def EqPart (nm t : Bytes) : Prop :=
  ∃ t0 w3 w4, NamePart nm t0 ∧ t = t0 ++ (w3 ++ bEq :: w4) ∧ w3.all isWsp = true ∧
    w4.all isWsp = true

theorem NamePart.item {nm t : Bytes} (h : NamePart nm t) : ChunkExtItem BWS t ⟨nm, none⟩ := by
  obtain ⟨w1, w2, rfl, h1, h2, hne, hall⟩ := h
  exact ⟨w1, w2, [], by simp, (ows_iff w1).mpr h1, (ows_iff w2).mpr h2,
    (token_iff nm).mpr ⟨hne, hall⟩, .inl ⟨rfl, rfl⟩⟩

theorem EqPart.item {nm t raw v : Bytes} (h : EqPart nm t) (hr : TokenOrQuoted raw v) :
    ChunkExtItem BWS (t ++ raw) ⟨nm, some v⟩ := by
  obtain ⟨t0, w3, w4, ⟨w1, w2, rfl, h1, h2, hne, hall⟩, rfl, h3, h4⟩ := h
  exact ⟨w1, w2, w3 ++ [bEq] ++ w4 ++ raw, by simp, (ows_iff w1).mpr h1, (ows_iff w2).mpr h2,
    (token_iff nm).mpr ⟨hne, hall⟩,
    .inr ⟨w3, w4, raw, v, rfl, (ows_iff w3).mpr h3, (ows_iff w4).mpr h4, hr, rfl⟩⟩

/-- The octets after the finished extensions `ext`, by spot. -/
def Shape : Spot → Bytes → Bytes → Prop
  | .start, ext, tail => ext = [] ∧ tail = []
  | .size, ext, tail => ext = [] ∧ tail = []
  | .gap, _, tail => tail.all isWsp = true
  | .semi, _, tail => ∃ w1 w2, tail = w1 ++ bSemi :: w2 ∧ w1.all isWsp = true ∧ w2.all isWsp = true
  | .name nm, _, tail => NamePart nm tail
  | .nameGap nm, _, tail => ∃ t0 w3, NamePart nm t0 ∧ tail = t0 ++ w3 ∧ w3.all isWsp = true
  | .equals nm, _, tail => EqPart nm tail
  | .word nm v, _, tail => ∃ t0, EqPart nm t0 ∧ tail = t0 ++ v ∧ v ≠ [] ∧ v.all isTchar = true
  | .quoted nm v, _, tail =>
    ∃ t0 body, EqPart nm t0 ∧ tail = t0 ++ bDQUOTE :: body ∧ QuotedBody body v
  | .escape nm v, _, tail =>
    ∃ t0 body, EqPart nm t0 ∧ tail = t0 ++ bDQUOTE :: (body ++ [bBackslash]) ∧ QuotedBody body v
  | .closed, _, tail => tail = []

/-- The invariant: the octets read are the size digits, the finished extensions,
and the part of the next extension the spot stands for. -/
def Inv (s : LineSt) (p : Bytes) : Prop :=
  ∃ sz ext tail, p = sz ++ ext ++ tail ∧ sz.all isHexdig = true ∧ hexValue sz = s.size ∧
    ChunkExts BWS ext s.exts ∧ (s.spot ≠ .start → sz ≠ []) ∧ Shape s.spot ext tail

theorem inv_init : Inv chunkInit [] :=
  ⟨[], [], [], rfl, rfl, rfl, ⟨[], rfl, .nil⟩, fun h => absurd rfl h, rfl, rfl⟩

theorem step_inv {s s' : LineSt} {p : Bytes} {x : Byte} (hi : Inv s p)
    (hs : chunkStep s x = some s') : Inv s' (p ++ [x]) := by
  obtain ⟨sz, ext, tail, rfl, hhex, hval, hexts, hne, hsh⟩ := hi
  obtain ⟨n, es, spot⟩ := s
  dsimp only at hval hexts hne hsh
  cases spot with
  | start =>
    obtain ⟨rfl, rfl⟩ := hsh
    simp only [chunkStep] at hs
    split at hs
    · rename_i hx
      cases hs
      exact ⟨sz ++ [x], [], [], by simp, by simp [hhex, hx], by simp [hexValue_snoc, hval],
        hexts, fun _ => by simp, rfl, rfl⟩
    · cases hs
  | size =>
    have hsz : sz ≠ [] := hne nofun
    obtain ⟨rfl, rfl⟩ := hsh
    simp only [chunkStep] at hs
    split at hs
    · rename_i hx
      cases hs
      exact ⟨sz ++ [x], [], [], by simp, by simp [hhex, hx], by simp [hexValue_snoc, hval],
        hexts, fun _ => by simp, rfl, rfl⟩
    · split at hs
      · rename_i hx
        cases hs
        exact ⟨sz, [], [x], by simp, hhex, hval, hexts, fun _ => hsz, by simp [Shape, hx]⟩
      · split at hs
        · rename_i hx
          have hx' : x = bSemi := by simpa using hx
          cases hs
          exact ⟨sz, [], [x], by simp, hhex, hval, hexts, fun _ => hsz,
            [], [], by simp [hx'], rfl, rfl⟩
        · cases hs
  | gap =>
    have hsz : sz ≠ [] := hne nofun
    have hsh : tail.all isWsp = true := hsh
    simp only [chunkStep] at hs
    split at hs
    · rename_i hx
      cases hs
      exact ⟨sz, ext, tail ++ [x], by simp, hhex, hval, hexts, fun _ => hsz,
        by simp [Shape, hsh, hx]⟩
    · split at hs
      · rename_i hx
        have hx' : x = bSemi := by simpa using hx
        cases hs
        exact ⟨sz, ext, tail ++ [x], by simp, hhex, hval, hexts, fun _ => hsz,
          tail, [], by simp [hx'], hsh, rfl⟩
      · cases hs
  | semi =>
    have hsz : sz ≠ [] := hne nofun
    obtain ⟨w1, w2, rfl, h1, h2⟩ := hsh
    simp only [chunkStep] at hs
    split at hs
    · rename_i hx
      cases hs
      exact ⟨sz, ext, w1 ++ bSemi :: w2 ++ [x], by simp, hhex, hval, hexts, fun _ => hsz,
        w1, w2 ++ [x], by simp, h1, by simp [h2, hx]⟩
    · split at hs
      · rename_i hx
        cases hs
        exact ⟨sz, ext, w1 ++ bSemi :: w2 ++ [x], by simp, hhex, hval, hexts, fun _ => hsz,
          w1, w2, by simp, h1, h2, by simp, by simp [hx]⟩
      · cases hs
  | name nm =>
    have hsz : sz ≠ [] := hne nofun
    have hnp : NamePart nm tail := hsh
    simp only [chunkStep] at hs
    split at hs
    · rename_i hx
      cases hs
      obtain ⟨w1, w2, rfl, h1, h2, hnm, hall⟩ := hnp
      exact ⟨sz, ext, w1 ++ bSemi :: (w2 ++ nm) ++ [x], by simp, hhex, hval, hexts,
        fun _ => hsz, w1, w2, by simp, h1, h2, by simp, by simp [hall, hx]⟩
    · split at hs
      · rename_i hx
        cases hs
        exact ⟨sz, ext, tail ++ [x], by simp, hhex, hval, hexts, fun _ => hsz,
          tail, [x], hnp, rfl, by simp [hx]⟩
      · split at hs
        · rename_i hx
          have hx' : x = bSemi := by simpa using hx
          cases hs
          exact ⟨sz, ext ++ tail, [x], by simp, hhex, hval, chunkExts_snoc hexts hnp.item,
            fun _ => hsz, [], [], by simp [hx'], rfl, rfl⟩
        · split at hs
          · rename_i hx
            have hx' : x = bEq := by simpa using hx
            cases hs
            exact ⟨sz, ext, tail ++ [x], by simp, hhex, hval, hexts, fun _ => hsz,
              tail, [], [], hnp, by simp [hx'], rfl, rfl⟩
          · cases hs
  | nameGap nm =>
    have hsz : sz ≠ [] := hne nofun
    obtain ⟨t0, w3, hnp, rfl, h3⟩ := hsh
    simp only [chunkStep] at hs
    split at hs
    · rename_i hx
      cases hs
      exact ⟨sz, ext, t0 ++ w3 ++ [x], by simp, hhex, hval, hexts, fun _ => hsz,
        t0, w3 ++ [x], hnp, by simp, by simp [h3, hx]⟩
    · split at hs
      · rename_i hx
        have hx' : x = bSemi := by simpa using hx
        cases hs
        exact ⟨sz, ext ++ t0, w3 ++ [x], by simp, hhex, hval, chunkExts_snoc hexts hnp.item,
          fun _ => hsz, w3, [], by simp [hx'], h3, rfl⟩
      · split at hs
        · rename_i hx
          have hx' : x = bEq := by simpa using hx
          cases hs
          exact ⟨sz, ext, t0 ++ w3 ++ [x], by simp, hhex, hval, hexts, fun _ => hsz,
            t0, w3, [], hnp, by simp [hx'], h3, rfl⟩
        · cases hs
  | equals nm =>
    have hsz : sz ≠ [] := hne nofun
    have heq : EqPart nm tail := hsh
    simp only [chunkStep] at hs
    split at hs
    · rename_i hx
      cases hs
      obtain ⟨t0, w3, w4, hnp, rfl, h3, h4⟩ := heq
      exact ⟨sz, ext, t0 ++ (w3 ++ bEq :: w4) ++ [x], by simp, hhex, hval, hexts,
        fun _ => hsz, t0, w3, w4 ++ [x], hnp, by simp, h3, by simp [h4, hx]⟩
    · split at hs
      · rename_i hx
        cases hs
        exact ⟨sz, ext, tail ++ [x], by simp, hhex, hval, hexts, fun _ => hsz,
          tail, heq, rfl, by simp, by simp [hx]⟩
      · split at hs
        · rename_i hx
          have hx' : x = bDQUOTE := by simpa using hx
          cases hs
          exact ⟨sz, ext, tail ++ [x], by simp, hhex, hval, hexts, fun _ => hsz,
            tail, [], heq, by simp [hx'], .nil⟩
        · cases hs
  | word nm v =>
    have hsz : sz ≠ [] := hne nofun
    obtain ⟨t0, heq, rfl, hv, hall⟩ := hsh
    have hitem : ChunkExtItem BWS (t0 ++ v) ⟨nm, some v⟩ :=
      heq.item (.inl ⟨(token_iff v).mpr ⟨hv, hall⟩, rfl⟩)
    simp only [chunkStep] at hs
    split at hs
    · rename_i hx
      cases hs
      exact ⟨sz, ext, t0 ++ v ++ [x], by simp, hhex, hval, hexts, fun _ => hsz,
        t0, heq, by simp, by simp, by simp [hall, hx]⟩
    · split at hs
      · rename_i hx
        cases hs
        exact ⟨sz, ext ++ (t0 ++ v), [x], by simp, hhex, hval, chunkExts_snoc hexts hitem,
          fun _ => hsz, by simp [Shape, hx]⟩
      · split at hs
        · rename_i hx
          have hx' : x = bSemi := by simpa using hx
          cases hs
          exact ⟨sz, ext ++ (t0 ++ v), [x], by simp, hhex, hval, chunkExts_snoc hexts hitem,
            fun _ => hsz, [], [], by simp [hx'], rfl, rfl⟩
        · cases hs
  | quoted nm v =>
    have hsz : sz ≠ [] := hne nofun
    obtain ⟨t0, body, heq, rfl, hb⟩ := hsh
    simp only [chunkStep] at hs
    split at hs
    · rename_i hx
      have hx' : x = bDQUOTE := by simpa using hx
      cases hs
      have hitem : ChunkExtItem BWS (t0 ++ ([bDQUOTE] ++ body ++ [bDQUOTE])) ⟨nm, some v⟩ :=
        heq.item (.inr ⟨body, rfl, hb⟩)
      exact ⟨sz, ext ++ (t0 ++ ([bDQUOTE] ++ body ++ [bDQUOTE])), [], by simp [hx'], hhex, hval,
        chunkExts_snoc hexts hitem, fun _ => hsz, rfl⟩
    · split at hs
      · rename_i hx
        have hx' : x = bBackslash := by simpa using hx
        cases hs
        exact ⟨sz, ext, t0 ++ bDQUOTE :: body ++ [x], by simp, hhex, hval, hexts,
          fun _ => hsz, t0, body, heq, by simp [hx'], hb⟩
      · split at hs
        · rename_i hx
          cases hs
          exact ⟨sz, ext, t0 ++ bDQUOTE :: body ++ [x], by simp, hhex, hval, hexts,
            fun _ => hsz, t0, body ++ [x], heq, by simp, quotedBody_snoc_qdtext hb hx⟩
        · cases hs
  | escape nm v =>
    have hsz : sz ≠ [] := hne nofun
    obtain ⟨t0, body, heq, rfl, hb⟩ := hsh
    simp only [chunkStep] at hs
    split at hs
    · rename_i hx
      cases hs
      exact ⟨sz, ext, t0 ++ bDQUOTE :: (body ++ [bBackslash]) ++ [x], by simp, hhex, hval,
        hexts, fun _ => hsz, t0, body ++ [bBackslash, x], heq, by simp,
        quotedBody_snoc_pair hb hx⟩
    · cases hs
  | closed =>
    have hsz : sz ≠ [] := hne nofun
    have hsh : tail = [] := hsh
    subst hsh
    simp only [chunkStep] at hs
    split at hs
    · rename_i hx
      cases hs
      exact ⟨sz, ext, [x], by simp, hhex, hval, hexts, fun _ => hsz, by simp [Shape, hx]⟩
    · split at hs
      · rename_i hx
        have hx' : x = bSemi := by simpa using hx
        cases hs
        exact ⟨sz, ext, [x], by simp, hhex, hval, hexts, fun _ => hsz,
          [], [], by simp [hx'], rfl, rfl⟩
      · cases hs

theorem run_inv : ∀ (l : Bytes) {s s' : LineSt} {p : Bytes}, Inv s p → chunkRun s l = some s' →
    Inv s' (p ++ l)
  | [], s, s', p, hi, hr => by
    simp only [chunkRun, Option.some.injEq] at hr
    subst hr
    simpa using hi
  | x :: l, s, s', p, hi, hr => by
    rw [chunkRun] at hr
    split at hr
    · rename_i s1 hs
      have := run_inv l (step_inv hi hs) hr
      simpa using this
    · cases hr

/-- A line that ends at an accepting spot is the spec's line. -/
theorem out_sound {s : LineSt} {p : Bytes} {n : Nat} {es : List ChunkExt} (hi : Inv s p)
    (ho : chunkOut s = some (n, es)) : ChunkSizeLine BWS p n es := by
  obtain ⟨sz, ext, tail, rfl, hhex, hval, hexts, hne, hsh⟩ := hi
  obtain ⟨n0, es0, spot⟩ := s
  dsimp only at hval hexts hne hsh
  have hsize : spot ≠ .start → repMin 1 HEXDIG sz := fun h =>
    (repMin_oneOf_iff isHexdig 1 sz).mpr
      ⟨by have := hne h; cases sz with
          | nil => exact absurd rfl this
          | cons _ _ => simp, hhex⟩
  cases spot <;> simp only [chunkOut, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ho
  case size =>
    obtain ⟨rfl, rfl⟩ := ho
    obtain ⟨rfl, rfl⟩ := hsh
    exact ⟨sz, [], by simp, hsize nofun, hval, hexts⟩
  case closed =>
    obtain ⟨rfl, rfl⟩ := ho
    have hsh : tail = [] := hsh
    subst hsh
    exact ⟨sz, ext, by simp, hsize nofun, hval, hexts⟩
  case name nm =>
    obtain ⟨rfl, rfl⟩ := ho
    have hnp : NamePart nm tail := hsh
    exact ⟨sz, ext ++ tail, by simp, hsize nofun, hval, chunkExts_snoc hexts hnp.item⟩
  case word nm v =>
    obtain ⟨rfl, rfl⟩ := ho
    obtain ⟨t0, heq, rfl, hv, hall⟩ := hsh
    exact ⟨sz, ext ++ (t0 ++ v), by simp, hsize nofun, hval,
      chunkExts_snoc hexts (heq.item (.inl ⟨(token_iff v).mpr ⟨hv, hall⟩, rfl⟩))⟩

/-! ## The automaton reads every line of the grammar -/

theorem chunkRun_append : ∀ (a b : Bytes) (s : LineSt),
    chunkRun s (a ++ b) = (chunkRun s a).bind (fun s' => chunkRun s' b)
  | [], _, _ => rfl
  | x :: a, b, s => by
    rw [List.cons_append, chunkRun, chunkRun]
    cases chunkStep s x with
    | none => rfl
    | some s1 => exact chunkRun_append a b s1

theorem run_cons {s s1 : LineSt} {x : Byte} (h : chunkStep s x = some s1) (r : Bytes) :
    chunkRun s (x :: r) = chunkRun s1 r := by
  rw [chunkRun.eq_def]
  simp [h]

/-- A spot that stays put on whitespace reads a run of it. -/
theorem run_ws_loop (s : LineSt) (hs : ∀ x, isWsp x = true → chunkStep s x = some s) :
    ∀ (w rest : Bytes), w.all isWsp = true → chunkRun s (w ++ rest) = chunkRun s rest
  | [], _, _ => rfl
  | x :: w, rest, hw => by
    simp only [List.all_cons, Bool.and_eq_true] at hw
    rw [List.cons_append, run_cons (hs x hw.1)]
    exact run_ws_loop s hs w rest hw.2

theorem loop_gap (n : Nat) (es : List ChunkExt) (x : Byte) (hx : isWsp x = true) :
    chunkStep ⟨n, es, .gap⟩ x = some ⟨n, es, .gap⟩ := by simp [chunkStep, hx]

theorem loop_semi (n : Nat) (es : List ChunkExt) (x : Byte) (hx : isWsp x = true) :
    chunkStep ⟨n, es, .semi⟩ x = some ⟨n, es, .semi⟩ := by simp [chunkStep, hx]

theorem loop_nameGap (n : Nat) (es : List ChunkExt) (nm : Bytes) (x : Byte)
    (hx : isWsp x = true) : chunkStep ⟨n, es, .nameGap nm⟩ x = some ⟨n, es, .nameGap nm⟩ := by
  simp [chunkStep, hx]

theorem loop_equals (n : Nat) (es : List ChunkExt) (nm : Bytes) (x : Byte)
    (hx : isWsp x = true) : chunkStep ⟨n, es, .equals nm⟩ x = some ⟨n, es, .equals nm⟩ := by
  simp [chunkStep, hx]

theorem run_hex (es : List ChunkExt) : ∀ (h rest : Bytes) (n : Nat), h.all isHexdig = true →
    chunkRun ⟨n, es, .size⟩ (h ++ rest) =
      chunkRun ⟨h.foldl (fun acc x => acc * 16 + hexDigitVal x) n, es, .size⟩ rest
  | [], _, _, _ => rfl
  | x :: h, rest, n, hh => by
    simp only [List.all_cons, Bool.and_eq_true] at hh
    have hs : chunkStep ⟨n, es, .size⟩ x = some ⟨n * 16 + hexDigitVal x, es, .size⟩ := by
      simp [chunkStep, hh.1]
    rw [List.cons_append, run_cons hs]
    exact run_hex es h rest _ hh.2

theorem run_name (n : Nat) (es : List ChunkExt) : ∀ (t rest nm : Bytes), t.all isTchar = true →
    chunkRun ⟨n, es, .name nm⟩ (t ++ rest) = chunkRun ⟨n, es, .name (nm ++ t)⟩ rest
  | [], _, _, _ => by simp
  | x :: t, rest, nm, ht => by
    simp only [List.all_cons, Bool.and_eq_true] at ht
    have hs : chunkStep ⟨n, es, .name nm⟩ x = some ⟨n, es, .name (nm ++ [x])⟩ := by
      simp [chunkStep, ht.1]
    rw [List.cons_append, run_cons hs, run_name n es t rest _ ht.2]
    simp

theorem run_word (n : Nat) (es : List ChunkExt) (nm : Bytes) :
    ∀ (t rest v : Bytes), t.all isTchar = true →
      chunkRun ⟨n, es, .word nm v⟩ (t ++ rest) = chunkRun ⟨n, es, .word nm (v ++ t)⟩ rest
  | [], _, _, _ => by simp
  | x :: t, rest, v, ht => by
    simp only [List.all_cons, Bool.and_eq_true] at ht
    have hs : chunkStep ⟨n, es, .word nm v⟩ x = some ⟨n, es, .word nm (v ++ [x])⟩ := by
      simp [chunkStep, ht.1]
    rw [List.cons_append, run_cons hs, run_word n es nm t rest _ ht.2]
    simp

theorem run_quoted (n : Nat) (es : List ChunkExt) (nm : Bytes) {body v : Bytes}
    (h : QuotedBody body v) : ∀ (rest v0 : Bytes),
      chunkRun ⟨n, es, .quoted nm v0⟩ (body ++ rest) =
        chunkRun ⟨n, es, .quoted nm (v0 ++ v)⟩ rest := by
  induction h with
  | nil => intro rest v0; simp
  | @qdtext x r v hx _ ih =>
    intro rest v0
    obtain ⟨h1, h2⟩ := isQdtext_plain x hx
    have hs : chunkStep ⟨n, es, .quoted nm v0⟩ x = some ⟨n, es, .quoted nm (v0 ++ [x])⟩ := by
      simp [chunkStep, h1, h2, hx]
    rw [List.cons_append, run_cons hs, ih]
    simp
  | @pair x r v hx _ ih =>
    intro rest v0
    have hs1 : chunkStep ⟨n, es, .quoted nm v0⟩ bBackslash = some ⟨n, es, .escape nm v0⟩ := by
      simp [chunkStep, show (bBackslash == bDQUOTE) = false by decide]
    have hs2 : chunkStep ⟨n, es, .escape nm v0⟩ x = some ⟨n, es, .quoted nm (v0 ++ [x])⟩ := by
      simp [chunkStep, hx]
    rw [List.cons_append, List.cons_append, run_cons hs1, run_cons hs2, ih]
    simp

/-- From a spot where a line may end, `BWS ";"` starts the next extension. -/
theorem run_to_semi {s : LineSt} {n : Nat} {es : List ChunkExt}
    (ho : chunkOut s = some (n, es)) (w rest : Bytes) (hw : w.all isWsp = true) :
    chunkRun s (w ++ bSemi :: rest) = chunkRun ⟨n, es, .semi⟩ rest := by
  obtain ⟨n0, es0, spot⟩ := s
  cases spot <;> simp only [chunkOut, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ho
  case size =>
    obtain ⟨rfl, rfl⟩ := ho
    cases w with
    | nil => simp [chunkRun, chunkStep, semi_cls]
    | cons y w =>
      simp only [List.all_cons, Bool.and_eq_true] at hw
      have hs : chunkStep ⟨n0, es0, .size⟩ y = some ⟨n0, es0, .gap⟩ := by
        simp [chunkStep, hw.1, wsp_cls y hw.1]
      rw [List.cons_append, run_cons hs, run_ws_loop _ (loop_gap n0 es0) w _ hw.2]
      simp [chunkRun, chunkStep, semi_cls]
  case closed =>
    obtain ⟨rfl, rfl⟩ := ho
    cases w with
    | nil => simp [chunkRun, chunkStep, semi_cls]
    | cons y w =>
      simp only [List.all_cons, Bool.and_eq_true] at hw
      have hs : chunkStep ⟨n0, es0, .closed⟩ y = some ⟨n0, es0, .gap⟩ := by
        simp [chunkStep, hw.1]
      rw [List.cons_append, run_cons hs, run_ws_loop _ (loop_gap n0 es0) w _ hw.2]
      simp [chunkRun, chunkStep, semi_cls]
  case name nm =>
    obtain ⟨rfl, rfl⟩ := ho
    cases w with
    | nil => simp [chunkRun, chunkStep, semi_cls]
    | cons y w =>
      simp only [List.all_cons, Bool.and_eq_true] at hw
      have hs : chunkStep ⟨n0, es0, .name nm⟩ y = some ⟨n0, es0, .nameGap nm⟩ := by
        simp [chunkStep, hw.1, wsp_cls y hw.1]
      rw [List.cons_append, run_cons hs, run_ws_loop _ (loop_nameGap n0 es0 nm) w _ hw.2]
      simp [chunkRun, chunkStep, semi_cls]
  case word nm v =>
    obtain ⟨rfl, rfl⟩ := ho
    cases w with
    | nil => simp [chunkRun, chunkStep, semi_cls]
    | cons y w =>
      simp only [List.all_cons, Bool.and_eq_true] at hw
      have hs : chunkStep ⟨n0, es0, .word nm v⟩ y =
          some ⟨n0, es0 ++ [⟨nm, some v⟩], .gap⟩ := by
        simp [chunkStep, hw.1, wsp_cls y hw.1]
      rw [List.cons_append, run_cons hs, run_ws_loop _ (loop_gap n0 _) w _ hw.2]
      simp [chunkRun, chunkStep, semi_cls]

/-- After the extension name, `BWS "="` starts the value. -/
theorem run_to_equals (n : Nat) (es : List ChunkExt) (nm w rest : Bytes)
    (hw : w.all isWsp = true) :
    chunkRun ⟨n, es, .name nm⟩ (w ++ bEq :: rest) = chunkRun ⟨n, es, .equals nm⟩ rest := by
  cases w with
  | nil => simp [chunkRun, chunkStep, eq_cls]
  | cons y w =>
    simp only [List.all_cons, Bool.and_eq_true] at hw
    have hs : chunkStep ⟨n, es, .name nm⟩ y = some ⟨n, es, .nameGap nm⟩ := by
      simp [chunkStep, hw.1, wsp_cls y hw.1]
    rw [List.cons_append, run_cons hs, run_ws_loop _ (loop_nameGap n es nm) w _ hw.2]
    simp [chunkRun, chunkStep, eq_cls]

/-- From a spot where a line may end, one more extension is read whole and the
line may end again, with the extension added. -/
theorem run_item {s : LineSt} {n : Nat} {es : List ChunkExt} {t : Bytes} {e : ChunkExt}
    (ho : chunkOut s = some (n, es)) (ht : ChunkExtItem BWS t e) :
    ∃ s', chunkRun s t = some s' ∧ chunkOut s' = some (n, es ++ [e]) := by
  obtain ⟨nm, val⟩ := e
  obtain ⟨w1, w2, vpart, rfl, h1, h2, hn, hv⟩ := ht
  dsimp only at hn hv
  have h1 := (ows_iff w1).mp h1
  have h2 := (ows_iff w2).mp h2
  obtain ⟨hne, hall⟩ := (token_iff nm).mp hn
  cases nm with
  | nil => exact absurd rfl hne
  | cons y nm' =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have e1 : chunkRun s (w1 ++ [bSemi] ++ w2 ++ y :: nm' ++ vpart) =
        chunkRun ⟨n, es, .name (y :: nm')⟩ vpart := by
      have hs : chunkStep ⟨n, es, .semi⟩ y = some ⟨n, es, .name [y]⟩ := by
        simp [chunkStep, hall.1, tchar_cls y hall.1]
      rw [show w1 ++ [bSemi] ++ w2 ++ y :: nm' ++ vpart =
          w1 ++ bSemi :: (w2 ++ y :: (nm' ++ vpart)) by simp,
        run_to_semi ho w1 _ h1, run_ws_loop _ (loop_semi n es) w2 _ h2, run_cons hs,
        run_name n es nm' vpart _ hall.2]
      rfl
    rw [e1]
    rcases hv with ⟨rfl, rfl⟩ | ⟨w3, w4, raw, v, rfl, h3, h4, hr, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · have h3 := (ows_iff w3).mp h3
      have h4 := (ows_iff w4).mp h4
      rw [show w3 ++ [bEq] ++ w4 ++ raw = w3 ++ bEq :: (w4 ++ raw) by simp,
        run_to_equals n es _ w3 _ h3, run_ws_loop _ (loop_equals n es _) w4 _ h4]
      rcases hr with ⟨htk, rfl⟩ | ⟨body, rfl, hb⟩
      · obtain ⟨hvne, hvall⟩ := (token_iff v).mp htk
        cases v with
        | nil => exact absurd rfl hvne
        | cons z r =>
          simp only [List.all_cons, Bool.and_eq_true] at hvall
          have hs : chunkStep ⟨n, es, .equals (y :: nm')⟩ z =
              some ⟨n, es, .word (y :: nm') [z]⟩ := by
            simp [chunkStep, hvall.1, tchar_cls z hvall.1]
          have hrun := run_word n es (y :: nm') r [] [z] hvall.2
          rw [List.append_nil] at hrun
          rw [run_cons hs, hrun]
          exact ⟨_, rfl, rfl⟩
      · have hs1 : chunkStep ⟨n, es, .equals (y :: nm')⟩ bDQUOTE =
            some ⟨n, es, .quoted (y :: nm') []⟩ := by
          simp [chunkStep, dquote_cls]
        have hs2 : chunkStep ⟨n, es, .quoted (y :: nm') ([] ++ v)⟩ bDQUOTE =
            some ⟨n, es ++ [⟨y :: nm', some v⟩], .closed⟩ := by
          simp [chunkStep]
        rw [show [bDQUOTE] ++ body ++ [bDQUOTE] = bDQUOTE :: (body ++ [bDQUOTE]) by simp,
          run_cons hs1, run_quoted n es (y :: nm') hb, run_cons hs2]
        exact ⟨_, rfl, rfl⟩

theorem run_exts {parts : List Bytes} {es' : List ChunkExt}
    (h : Each2 (ChunkExtItem BWS) parts es') : ∀ {s : LineSt} {n : Nat} {es : List ChunkExt},
      chunkOut s = some (n, es) →
      ∃ s', chunkRun s (concat parts) = some s' ∧ chunkOut s' = some (n, es ++ es') := by
  induction h with
  | nil => intro s n es ho; exact ⟨s, rfl, by simpa using ho⟩
  | @cons a b as bs hab _ ih =>
    intro s n es ho
    obtain ⟨s1, hr1, ho1⟩ := run_item ho hab
    obtain ⟨s2, hr2, ho2⟩ := ih ho1
    refine ⟨s2, ?_, by simpa using ho2⟩
    show chunkRun s (a ++ concat as) = some s2
    rw [chunkRun_append, hr1]
    exact hr2

theorem parse_complete {line : Bytes} {n : Nat} {es : List ChunkExt}
    (h : ChunkSizeLine BWS line n es) : parseChunkLine line = some (n, es) := by
  obtain ⟨sz, ext, rfl, hsz, rfl, parts, rfl, hparts⟩ := h
  obtain ⟨hlen, hhex⟩ := (repMin_oneOf_iff isHexdig 1 sz).mp hsz
  cases sz with
  | nil => simp at hlen
  | cons y r =>
    simp only [List.all_cons, Bool.and_eq_true] at hhex
    have hs : chunkStep chunkInit y = some ⟨0 * 16 + hexDigitVal y, [], .size⟩ := by
      simp [chunkStep, chunkInit, hhex.1]
    have ho : chunkOut ⟨hexValue (y :: r), [], .size⟩ = some (hexValue (y :: r), []) := rfl
    obtain ⟨s', hr, ho'⟩ := run_exts hparts ho
    have hrun : chunkRun chunkInit (y :: r ++ concat parts) = some s' := by
      rw [List.cons_append, run_cons hs, run_hex [] r _ _ hhex.2]
      exact hr
    simp only [parseChunkLine, hrun]
    simpa using ho'

/-! ## Statements -/

theorem parseChunkLine_iff (line : Bytes) (n : Nat) (es : List ChunkExt) :
    parseChunkLine line = some (n, es) ↔ ChunkSizeLine BWS line n es := by
  constructor
  · intro h
    unfold parseChunkLine at h
    split at h
    · rename_i s hr
      have := run_inv line inv_init hr
      exact out_sound (by simpa using this) h
    · cases h
  · exact parse_complete

/-- Every spot the automaton can be at still leads to the end of a line. -/
theorem spot_completes (s : LineSt) :
    ∃ c s', chunkRun s c = some s' ∧ (chunkOut s').isSome = true := by
  obtain ⟨n, es, spot⟩ := s
  cases spot with
  | start => exact ⟨[bZero], _, rfl, rfl⟩
  | size => exact ⟨[], _, rfl, rfl⟩
  | gap => exact ⟨[bSemi, bZero], _, rfl, rfl⟩
  | semi => exact ⟨[bZero], _, rfl, rfl⟩
  | name nm => exact ⟨[], _, rfl, rfl⟩
  | nameGap nm => exact ⟨[bSemi, bZero], _, rfl, rfl⟩
  | equals nm => exact ⟨[bZero], _, rfl, rfl⟩
  | word nm v => exact ⟨[], _, rfl, rfl⟩
  | quoted nm v => exact ⟨[bDQUOTE], _, rfl, rfl⟩
  | escape nm v => exact ⟨[bSP, bDQUOTE], _, rfl, rfl⟩
  | closed => exact ⟨[], _, rfl, rfl⟩

theorem chunkLinePrefixB_iff (p : Bytes) :
    chunkLinePrefixB p = true ↔ ∃ x n es, ChunkSizeLine BWS (p ++ x) n es := by
  unfold chunkLinePrefixB
  constructor
  · intro h
    cases hr : chunkRun chunkInit p with
    | none => simp [hr] at h
    | some s =>
      obtain ⟨c, s', hc, ho⟩ := spot_completes s
      cases ho' : chunkOut s' with
      | none => simp [ho'] at ho
      | some r =>
        obtain ⟨n, es⟩ := r
        refine ⟨c, n, es, (parseChunkLine_iff _ n es).mp ?_⟩
        simp [parseChunkLine, chunkRun_append, hr, hc, ho']
  · rintro ⟨x, n, es, h⟩
    have hp := (parseChunkLine_iff _ n es).mpr h
    unfold parseChunkLine at hp
    rw [chunkRun_append] at hp
    cases hr : chunkRun chunkInit p with
    | none => simp [hr] at hp
    | some s => rfl

theorem hexValue_zeros : ∀ zs : Bytes, zs.all (· == bZero) = true →
    zs.all isHexdig = true ∧ hexValue zs = 0
  | [], _ => ⟨rfl, rfl⟩
  | x :: zs, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hz⟩ := h
    obtain ⟨h1, h2⟩ := hexValue_zeros zs (by simpa using hz)
    refine ⟨by simp [h1, show isHexdig bZero = true by decide], ?_⟩
    simpa [hexValue, show hexDigitVal bZero = 0 by decide] using h2

theorem hexdig_zero : ∀ x : Byte, isHexdig x = true → hexDigitVal x = 0 → (x == bZero) = true := by
  decide

theorem zeros_of_hexValue : ∀ (sz : Bytes) (a : Nat), sz.all isHexdig = true →
    sz.foldl (fun acc x => acc * 16 + hexDigitVal x) a = 0 → a = 0 ∧ sz.all (· == bZero) = true
  | [], a, _, h => ⟨h, rfl⟩
  | x :: sz, a, hh, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hh
    obtain ⟨h1, h2⟩ := zeros_of_hexValue sz _ hh.2 h
    have h1 : a * 16 + hexDigitVal x = 0 := h1
    refine ⟨by omega, ?_⟩
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨hexdig_zero x hh.1 (by omega), h2⟩

/-- last-chunk is a chunk-size line of size 0 (RFC 9112 7.1). -/
theorem lastChunkLine_iff (line : Bytes) (es : List ChunkExt) :
    LastChunkLine BWS line es ↔ ChunkSizeLine BWS line 0 es := by
  constructor
  · rintro ⟨zs, ext, rfl, hne, hz, he⟩
    obtain ⟨h1, h2⟩ := hexValue_zeros zs hz
    refine ⟨zs, ext, rfl, (repMin_oneOf_iff isHexdig 1 zs).mpr ⟨?_, h1⟩, h2, he⟩
    cases zs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  · rintro ⟨sz, ext, rfl, hsz, hv, he⟩
    obtain ⟨hlen, hhex⟩ := (repMin_oneOf_iff isHexdig 1 sz).mp hsz
    refine ⟨sz, ext, rfl, ?_, (zeros_of_hexValue sz 0 hhex hv).2, he⟩
    rintro rfl
    simp at hlen

theorem step_octet {s s' : LineSt} {x : Byte} (h : chunkStep s x = some s') :
    lineOctet x = true := by
  obtain ⟨n, es, spot⟩ := s
  cases spot <;> simp only [chunkStep] at h <;> (repeat' split at h) <;>
    simp_all [lineOctet]

theorem run_octets : ∀ (l : Bytes) (s s' : LineSt), chunkRun s l = some s' →
    ∀ x ∈ l, lineOctet x = true
  | [], _, _, _, _, hx => by cases hx
  | y :: l, s, s', h, x, hx => by
    rw [chunkRun] at h
    split at h
    · rename_i s1 hs
      rcases List.mem_cons.mp hx with rfl | hx
      · exact step_octet hs
      · exact run_octets l s1 s' h x hx
    · cases h

/-- A chunk-size line holds no CR and no LF. -/
theorem chunkSizeLine_no_crlf {line : Bytes} {n : Nat} {es : List ChunkExt}
    (h : ChunkSizeLine BWS line n es) : bCR ∉ line ∧ bLF ∉ line := by
  have hp := (parseChunkLine_iff line n es).mpr h
  unfold parseChunkLine at hp
  split at hp
  · rename_i s hr
    have ho := run_octets line _ _ hr
    exact ⟨fun hm => (lineOctet_no_crlf _ (ho _ hm)).1 rfl,
      fun hm => (lineOctet_no_crlf _ (ho _ hm)).2 rfl⟩
  · cases hp

theorem hexDigit_ok : ∀ d : Nat, d < 16 →
    isHexdig (hexDigit d) = true ∧ hexDigitVal (hexDigit d) = d := by
  decide

theorem hexDigitsAux_spec : ∀ (fuel n : Nat) (acc : Bytes), n ≤ fuel →
    ∃ ds, hexDigitsAux (fuel + 1) n acc = ds ++ acc ∧ ds ≠ [] ∧ ds.all isHexdig = true ∧
      hexValue ds = n
  | fuel, n, acc, hle => by
    by_cases hn : n < 16
    · obtain ⟨h1, h2⟩ := hexDigit_ok n hn
      exact ⟨[hexDigit n], by simp [hexDigitsAux, hn], by simp, by simp [h1],
        by simp [hexValue, h2]⟩
    · cases fuel with
      | zero => omega
      | succ f =>
        obtain ⟨h1, h2⟩ := hexDigit_ok (n % 16) (Nat.mod_lt _ (by decide))
        obtain ⟨ds, hds, _, hall, hv⟩ :=
          hexDigitsAux_spec f (n / 16) (hexDigit (n % 16) :: acc) (by omega)
        refine ⟨ds ++ [hexDigit (n % 16)], ?_, by simp, by simp [hall, h1], ?_⟩
        · rw [hexDigitsAux]
          simp only [hn, ↓reduceIte]
          rw [hds]
          simp
        · rw [hexValue_snoc, hv, h2]
          omega

/-- The same line as a sender writes it (no BWS): the size in hex, no extensions. -/
theorem renderChunkSize_ok (n : Nat) : ChunkSizeLine (lit []) (renderChunkSize n) n [] := by
  obtain ⟨ds, hds, hne, hall, hv⟩ := hexDigitsAux_spec n n [] (Nat.le_refl n)
  refine ⟨ds, [], by simp [renderChunkSize, hds], (repMin_oneOf_iff isHexdig 1 ds).mpr ⟨?_, hall⟩,
    hv, ⟨[], rfl, .nil⟩⟩
  cases ds with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

theorem renderChunkSize_last : LastChunkLine (lit []) (renderChunkSize 0) [] :=
  ⟨[bZero], [], rfl, by simp, by decide, ⟨[], rfl, .nil⟩⟩

/-! ## Checks (RFC 9112 7.1, 7.1.1) -/

example : parseChunkLine (str "A") = some (10, []) := by decide
example : parseChunkLine (str "1a") = some (26, []) := by decide
example : parseChunkLine (str "1A") = some (26, []) := by decide
example : parseChunkLine (str "0") = some (0, []) := by decide
example : parseChunkLine (str "000") = some (0, []) := by decide
example : parseChunkLine (str "4;name=value") =
    some (4, [⟨str "name", some (str "value")⟩]) := by decide
/-- BWS around ";" and "=", and a quoted-pair in the value. -/
example : parseChunkLine (str "4 ; a = \"b\\\"c\"") =
    some (4, [⟨str "a", some (str "b\"c")⟩]) := by decide
example : parseChunkLine (str "0;x") = some (0, [⟨str "x", none⟩]) := by decide

example : parseChunkLine [] = none := by decide
example : parseChunkLine (str "g") = none := by decide
example : parseChunkLine (str "4;") = none := by decide
example : parseChunkLine (str "4;a=") = none := by decide
/-- A line cannot end in whitespace. -/
example : parseChunkLine (str "4 ") = none := by decide
/-- An unclosed quoted-string. -/
example : parseChunkLine (str "4;a=\"b") = none := by decide

example : chunkLinePrefixB (str "4;a=\"b") = true := by decide
example : chunkLinePrefixB (str "4 ") = true := by decide
example : chunkLinePrefixB (str "4;") = true := by decide
example : chunkLinePrefixB [] = true := by decide

example : chunkLinePrefixB (str "g") = false := by decide
example : chunkLinePrefixB (str "4x") = false := by decide
example : chunkLinePrefixB (str "4;=") = false := by decide

example : renderChunkSize 0 = str "0" := by decide
example : renderChunkSize 26 = str "1a" := by decide
example : renderChunkSize 4096 = str "1000" := by decide

end Http1Spec.Ref
