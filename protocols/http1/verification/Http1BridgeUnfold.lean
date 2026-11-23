import Http1BridgeFieldLine
import Http1BridgeHead
import Http1Reference.FieldSection

/-! # Bridge: `head.rs`, `unfold`

`head::unfold` replaces each obs-fold of a response head or trailer section
with one SP, in place (RFC 9112 5.2). Over the rows of a section's lines, each
closed by CRLF, it leaves rows that hold the reference's `unfoldLines` of the
lines: each line that starts with whitespace is joined to the line before it
with one SP (`unfold_spec`).

The lines `unfold` has gone through are tracked as a `Built`: the logical
lines it has finished, and the last one as what earlier joins wrote into it
(`acc`, up to the row's `floor`) and the line it ends with (`cur`), whose
closing whitespace the next join takes. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes by_octet if_t if_f)
open Http1Spec Http1Spec.Ref
open Http1Bridge.Field (seg seg_eq seg_length seg_self seg_drop seg_take seg_cons range_eq
  trimEnd_eq cast_usize_u32 cast_u32_usize)

set_option autoImplicit false

namespace Http1Bridge.Unfold

/-! ## The logical lines, one physical line at a time -/

/-- The logical lines built so far: those finished, and the last one as the
part earlier joins wrote (`acc`) and the line it ends with (`cur`). -/
structure Built where
  done : List Bytes
  acc : Bytes
  cur : Bytes

/-- One more physical line: joined onto the last logical line when it starts
with whitespace, else the start of a new one. -/
def Built.step (b : Built) (l : Bytes) : Built :=
  if startsWs l then ⟨b.done, b.acc ++ dropWsRight b.cur ++ [bSP], dropWsLeft l⟩
  else ⟨b.done ++ [b.acc ++ b.cur], [], l⟩

/-- The logical lines of a `Built`. -/
def Built.lines (b : Built) : List Bytes := b.done ++ [b.acc ++ b.cur]

theorem built_go : ∀ (ls : List Bytes) (b : Built),
    b.done ++ unfoldGo b.acc b.cur ls = (ls.foldl Built.step b).lines
  | [], b => by simp [unfoldGo, Built.lines]
  | l :: ls, b => by
    simp only [List.foldl_cons]
    rw [← built_go ls (b.step l)]
    unfold Built.step
    cases h : startsWs l
    · simp [unfoldGo, h]
    · simp [unfoldGo, h]

theorem unfoldLines_built (l : Bytes) (ls : List Bytes) :
    unfoldLines (l :: ls) = (ls.foldl Built.step ⟨[], [], l⟩).lines := by
  have := built_go ls ⟨[], [], l⟩
  simpa [unfoldLines] using this

/-! ## Octets and ranges -/

theorem seg_congr {l l' : List U8} {a b : Nat} (hab : a ≤ b) (hb : b ≤ l.length)
    (hb' : b ≤ l'.length) (h : ∀ p, a ≤ p → p < b → l'[p]? = l[p]?) :
    seg l' a b = seg l a b := by
  rw [seg_eq l' hab hb', seg_eq l hab hb]
  apply List.ext_getElem?
  intro n
  simp only [List.getElem?_drop, specBytes, List.getElem?_map, List.getElem?_take]
  split_ifs with hn
  · rw [h (a + n) (by omega) hn]
  · rfl

theorem seg_shift {l l' : List U8} {i j n : Nat} (hi : i + n ≤ l.length) (hj : j + n ≤ l'.length)
    (h : ∀ t, t < n → l'[j + t]? = l[i + t]?) : seg l' j (j + n) = seg l i (i + n) := by
  rw [seg_eq l' (by omega) hj, seg_eq l (by omega) hi]
  apply List.ext_getElem?
  intro m
  simp only [List.getElem?_drop, specBytes, List.getElem?_map, List.getElem?_take]
  split_ifs with h1 h2 h2
  · rw [h m (by omega)]
  · omega
  · omega
  · rfl

theorem seg_split (l : List U8) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ l.length) :
    seg l a c = seg l a b ++ seg l b c := by
  have h1 := seg_take l (by omega : a ≤ c) hc (b - a) (by omega)
  have h2 := seg_drop l (by omega : a ≤ c) hc (b - a) (by omega)
  rw [show a + (b - a) = b by omega] at h1 h2
  rw [← h1, ← h2, List.take_append_drop]

theorem seg_one {l : List U8} {j : Nat} {x : U8} (h : l[j]? = some x) :
    seg l j (j + 1) = [specByte x] := by
  obtain ⟨hj, hx⟩ := List.getElem?_eq_some_iff.mp h
  rw [seg_cons l (by omega) (by omega), seg_self, hx]

/-- The first octet of a line closed by CR is SP or HTAB exactly when the
line starts with whitespace. -/
theorem ws_first (l : List U8) {s e : Nat} (hse : s ≤ e) (he : e < l.length)
    (hcr : l[e]? = some 13#u8) :
    (at16 l s = UScalar.cast .U16 32#u8 ∨ at16 l s = UScalar.cast .U16 9#u8) ↔
      startsWs (seg l s e) = true := by
  by_cases hlt : s < e
  · rw [at16_lt l s (by omega), seg_cons l hlt (by omega), cast16_eq_iff, cast16_eq_iff]
    have hb := by_octet (fun b => (b = 32#u8) || (b = 9#u8)) isWsp (by decide) (l[s]'(by omega))
    simp only [startsWs]
    rw [← hb]
    simp
  · have hs : s = e := by omega
    subst hs
    obtain ⟨_, hx⟩ := List.getElem?_eq_some_iff.mp hcr
    rw [at16_lt l s he, hx, cast16_eq_iff, cast16_eq_iff, seg_self]
    simp [startsWs]

theorem all_dropWsRight (l : Bytes) : (dropWsRight l).all valueOctet = l.all valueOctet := by
  obtain ⟨W, hW, hWs⟩ := Http1Spec.Ref.dropWsRight_split l
  conv => rhs; rw [hW]
  rw [List.all_append, ws_valueOctet hWs, Bool.and_true]

theorem all_dropWsLeft (l : Bytes) : (dropWsLeft l).all valueOctet = l.all valueOctet := by
  have hl : l = l.takeWhile isWsp ++ l.dropWhile isWsp := (List.takeWhile_append_dropWhile).symm
  conv => rhs; rw [hl]
  rw [List.all_append, ws_valueOctet (takeWhile_all isWsp l), Bool.true_and]
  rfl

theorem take_dropWsRight (l : Bytes) : l.take (dropWsRight l).length = dropWsRight l := by
  obtain ⟨W, hW, -⟩ := Http1Spec.Ref.dropWsRight_split l
  have h : l.take (dropWsRight l).length = (dropWsRight l ++ W).take (dropWsRight l).length := by
    rw [← hW]
  rw [h]
  simp

theorem dropWsLeft_eq (l : Bytes) : dropWsLeft l = l.drop (l.takeWhile isWsp).length := by
  unfold dropWsLeft
  rw [Field.dropWhile_eq_drop]

theorem dropWsLeft_length (l : Bytes) :
    (dropWsLeft l).length = l.length - (l.takeWhile isWsp).length := by
  rw [dropWsLeft_eq, List.length_drop]

/-! ## `move_down` -/

theorem one_val : (1#usize : Usize).val = 1 := by simp

theorem move_down_loop_spec (e : Usize) :
    ∀ (n : Nat) (bytes : Slice U8) (i j : Usize), e.val - i.val = n → j.val ≤ i.val →
      e.val ≤ bytes.val.length →
      ∃ out, http1.head.move_down_loop bytes e i j = ok out ∧
        out.val.length = bytes.val.length ∧
        (∀ p, (p < j.val ∨ j.val + (e.val - i.val) ≤ p) → out.val[p]? = bytes.val[p]?) ∧
        (∀ t, t < e.val - i.val → out.val[j.val + t]? = bytes.val[i.val + t]?) := by
  intro n
  induction n with
  | zero =>
    intro bytes i j hn hji he
    rw [http1.head.move_down_loop]
    have hc : ¬ (i < e) := by
      intro h
      have : i.val < e.val := h
      omega
    simp only [hc, ↓reduceIte]
    exact ⟨bytes, rfl, rfl, fun _ _ => rfl, fun t ht => by omega⟩
  | succ n ih =>
    intro bytes i j hn hji he
    have hie : i.val < e.val := by omega
    have hlt : i.val < bytes.val.length := by omega
    have hjlt : j.val < bytes.val.length := by omega
    have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
    have hc : i < e := hie
    rw [http1.head.move_down_loop]
    simp only [hc, ↓reduceIte, lift, bind_ok, at_lt bytes i hlt, cast8_cast16]
    obtain ⟨b1, hb1, hb1v⟩ := put_spec bytes j (bytes.val[i.val]'hlt)
    rw [hb1, bind_ok]
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      wadd_val _ _ (by rw [one_val]; omega)
    have hj1 : (core.num.Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      wadd_val _ _ (by rw [one_val]; omega)
    have hl1 : b1.val.length = bytes.val.length := by rw [hb1v, List.length_set]
    obtain ⟨out, ho, h1, h2, h3⟩ := ih b1 (core.num.Usize.wrapping_add i 1#usize)
      (core.num.Usize.wrapping_add j 1#usize) (by rw [hi1]; omega) (by rw [hi1, hj1]; omega)
      (by rw [hl1]; omega)
    rw [hi1, hj1] at h2 h3
    refine ⟨out, ho, by rw [h1, hl1], ?_, ?_⟩
    · intro p hp
      have hpj : j.val ≠ p := by omega
      rw [h2 p (by omega), hb1v, List.getElem?_set_ne hpj]
    · intro t ht
      cases t with
      | zero =>
        rw [Nat.add_zero, Nat.add_zero, h2 j.val (by omega), hb1v,
          List.getElem?_set_self hjlt, List.getElem?_eq_getElem hlt]
      | succ t =>
        rw [show j.val + (t + 1) = j.val + 1 + t by omega,
          show i.val + (t + 1) = i.val + 1 + t by omega, h3 t (by omega), hb1v,
          List.getElem?_set_ne (by omega)]

/-- `move_down`: `bytes[from..end]` moved down to start at `to`; the octets
before `to` and from `to + (end - from)` on are left as they were. -/
theorem move_down_spec (bytes : Slice U8) (frm e dst : Usize) (hto : dst.val ≤ frm.val)
    (he : e.val ≤ bytes.val.length) :
    ∃ out, http1.head.move_down bytes frm e dst = ok out ∧
      out.val.length = bytes.val.length ∧
      (∀ p, (p < dst.val ∨ dst.val + (e.val - frm.val) ≤ p) → out.val[p]? = bytes.val[p]?) ∧
      (∀ t, t < e.val - frm.val → out.val[dst.val + t]? = bytes.val[frm.val + t]?) := by
  unfold http1.head.move_down
  split
  · rename_i h
    subst h
    exact ⟨bytes, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · exact move_down_loop_spec e _ bytes frm dst rfl hto he

/-! ## What `unfold` reads and leaves -/

/-- The lines of a section as the scanner leaves them: row `k` holds line `k`
of `fls` and is followed by a CR, the next row starts at least two octets
(CRLF) after it ends, and the clean flag says whether every octet is a
field-value octet. -/
structure Lines (B0 : List U8) (R0 : List http1.lines.Row) (count : Nat) (fls : List Bytes) :
    Prop where
  count_le : count ≤ R0.length
  len : fls.length = count
  row : ∀ k, k < count → ∃ r, R0[k]? = some r ∧ r.start.val ≤ r.end.val ∧
    r.end.val < B0.length ∧ B0[r.end.val]? = some 13#u8 ∧ r.next.val = 0 ∧
    fls[k]? = some (seg B0 r.start.val r.end.val) ∧
    r.clean = (seg B0 r.start.val r.end.val).all valueOctet
  apart : ∀ k, k + 1 < count → ∃ r r', R0[k]? = some r ∧ R0[k + 1]? = some r' ∧
    r.end.val + 2 ≤ r'.start.val
  big : B0.length + 2 ≤ Usize.max

/-- Before the first line. -/
def Start (B0 : List U8) (R0 : List http1.lines.Row) (count : Nat) (bytes : List U8)
    (rows : List http1.lines.Row) (kept next floor : Nat) : Prop :=
  bytes = B0 ∧ rows = R0 ∧ kept = 0 ∧
    (0 < count → ∃ r0, R0[0]? = some r0 ∧ next = r0.start.val ∧ floor = r0.start.val)

/-- After `i ≥ 1` lines: the built lines `b` are those of the first `i` lines;
the rows before the last one hold the finished logical lines; the last row
holds `acc` then `cur`, `floor` between them; the next line goes two octets
after the last row; the octets from two after the end of line `i - 1` on are
the section's own, and the rows from `i` on are the scanner's. -/
def Inv (B0 : List U8) (R0 : List http1.lines.Row) (fls : List Bytes) (i : Nat)
    (bytes : List U8) (rows : List http1.lines.Row) (kept next floor : Nat) (b : Built) :
    Prop :=
  b = ((fls.drop 1).take (i - 1)).foldl Built.step ⟨[], [], fls[0]?.getD []⟩ ∧
  bytes.length = B0.length ∧ rows.length = R0.length ∧
  kept = b.done.length + 1 ∧ kept ≤ i ∧
  (∀ j, i ≤ j → rows[j]? = R0[j]?) ∧
  ∃ lr ri, rows[b.done.length]? = some lr ∧ R0[i - 1]? = some ri ∧
    lr.start.val + b.acc.length = floor ∧ lr.end.val = floor + b.cur.length ∧
    lr.end.val ≤ ri.end.val ∧ next = lr.end.val + 2 ∧
    seg bytes lr.start.val floor = b.acc ∧ seg bytes floor lr.end.val = b.cur ∧
    lr.next.val = 0 ∧ lr.clean = (b.acc ++ b.cur).all valueOctet ∧
    (∀ k, k < b.done.length → ∃ r, rows[k]? = some r ∧ r.start.val ≤ r.end.val ∧
      r.end.val ≤ lr.start.val ∧ b.done[k]? = some (seg bytes r.start.val r.end.val) ∧
      r.next.val = 0 ∧ r.clean = (seg bytes r.start.val r.end.val).all valueOctet) ∧
    (∀ j, ri.end.val + 2 ≤ j → bytes[j]? = B0[j]?)

/-- What `unfold` leaves: the octets keep their number, and the first `kept`
rows hold the logical lines `unfoldLines fls`. -/
def Done (B0 : List U8) (fls : List Bytes) (kept : Nat) (bytes : List U8)
    (rows : List http1.lines.Row) : Prop :=
  bytes.length = B0.length ∧ kept = (unfoldLines fls).length ∧
  ∀ k, k < kept → ∃ r, rows[k]? = some r ∧ r.start.val ≤ r.end.val ∧
    r.end.val ≤ bytes.length ∧ r.next.val = 0 ∧
    (unfoldLines fls)[k]? = some (seg bytes r.start.val r.end.val) ∧
    r.clean = (seg bytes r.start.val r.end.val).all valueOctet

/-- The row table `unfold` leaves keeps its length, and its rows end no later
than the last line it read: it only moves octets down. -/
def Below (R0 : List http1.lines.Row) (count kept : Nat) (rows : List http1.lines.Row) : Prop :=
  rows.length = R0.length ∧
    ∀ k, k < kept → ∃ r ri, rows[k]? = some r ∧ R0[count - 1]? = some ri ∧ r.end.val ≤ ri.end.val

theorem then_spec {α β : Type} {m : Result α} {P : α → Prop} (hm : ∃ x, m = ok x ∧ P x)
    {k : α → Result β} {Q : β → Prop} (h : ∀ x, P x → ∃ res, k x = ok res ∧ Q res) :
    ∃ res, Aeneas.Std.bind m k = ok res ∧ Q res := by
  obtain ⟨x, hx, hp⟩ := hm
  rw [hx, bind_ok]
  exact h x hp

theorem built_succ {fls : List Bytes} {i : Nat} {b : Built} {fl : Bytes} (h1 : 1 ≤ i)
    (hb : b = ((fls.drop 1).take (i - 1)).foldl Built.step ⟨[], [], fls[0]?.getD []⟩)
    (hfl : fls[i]? = some fl) :
    b.step fl = ((fls.drop 1).take (i + 1 - 1)).foldl Built.step ⟨[], [], fls[0]?.getD []⟩ := by
  have hd : (fls.drop 1)[i - 1]? = some fl := by
    rw [List.getElem?_drop, show 1 + (i - 1) = i by omega, hfl]
  rw [show i + 1 - 1 = (i - 1) + 1 by omega, List.take_add_one, hd]
  simp [List.foldl_append, hb]

theorem specByte_32 : specByte 32#u8 = bSP := rfl

theorem valueOctet_sp : valueOctet bSP = true := by decide

/-- What either state says about line `i`: its row is the scanner's, the next
line goes no later than its start, and its octets are the section's own. -/
theorem state_common {B0 : List U8} {R0 : List http1.lines.Row} {count : Nat}
    {fls : List Bytes} (hL : Lines B0 R0 count fls) {i : Nat} (hi : i < count)
    {bytes : List U8} {rows : List http1.lines.Row} {kept next floor : Nat} {b : Built}
    (hst : (i = 0 ∧ Start B0 R0 count bytes rows kept next floor) ∨
      (1 ≤ i ∧ Inv B0 R0 fls i bytes rows kept next floor b))
    {r : http1.lines.Row} (hr : R0[i]? = some r) :
    rows[i]? = some r ∧ next ≤ r.start.val ∧ (∀ j, r.start.val ≤ j → bytes[j]? = B0[j]?) ∧
      bytes.length = B0.length ∧ rows.length = R0.length ∧ kept ≤ i ∧
      (kept = 0 ↔ i = 0) := by
  rcases hst with ⟨hi0, hb, hrw, hk, h0⟩ | ⟨hi1, hb, hbl, hrl, hkept, hkle, hragree, lr, ri, hlr,
      hri, hfl, hel, hle, hnext, -, -, -, -, -, hagree⟩
  · subst hb hrw hi0
    obtain ⟨r0, hr0, hn, -⟩ := h0 (by omega)
    rw [hr0] at hr
    cases hr
    exact ⟨hr0, by omega, fun _ _ => rfl, rfl, rfl, by omega, by omega⟩
  · obtain ⟨ra, rb, hra, hrb, hab⟩ := hL.apart (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega, hr] at hrb
    cases hrb
    rw [hri] at hra
    cases hra
    refine ⟨by rw [hragree i (Nat.le_refl _), hr], by omega, fun j hj => hagree j (by omega), hbl,
      hrl, hkle, by omega⟩

/-! ## One line -/

/-- The first line: it starts the first logical line, moved nowhere. -/
theorem plain_inv0 {B0 : List U8} {R0 : List http1.lines.Row} {count : Nat} {fls : List Bytes}
    (hL : Lines B0 R0 count fls) (hc : 0 < count) {next : Nat}
    {r : http1.lines.Row} (hr : R0[0]? = some r) (hnext : next = r.start.val)
    {bytes2 : List U8} (hl2 : bytes2.length = B0.length)
    (hf2 : ∀ p, (p < next ∨ next + (r.end.val - r.start.val) ≤ p) → bytes2[p]? = B0[p]?)
    (hm2 : ∀ t, t < r.end.val - r.start.val → bytes2[next + t]? = B0[r.start.val + t]?)
    (row' : http1.lines.Row) (hs' : row'.start.val = next)
    (he' : row'.end.val = next + (r.end.val - r.start.val)) (hn' : row'.next = r.next)
    (hc' : row'.clean = r.clean) :
    Inv B0 R0 fls (0 + 1) bytes2 (R0.set 0 row') (0 + 1) (row'.end.val + 2) next
      ⟨[], [], seg B0 r.start.val r.end.val⟩ := by
  obtain ⟨r1, hr1, hse, hrel, -, hrn, hrfl, hrc⟩ := hL.row 0 hc
  rw [hr] at hr1
  cases hr1
  have hR : 0 < R0.length := by have := hL.count_le; omega
  have hn : (seg B0 r.start.val r.end.val).length = r.end.val - r.start.val :=
    seg_length B0 hse hrel.le
  refine ⟨by simp [hrfl], hl2, by simp, rfl, le_rfl, ?_, row', r, ?_, hr, ?_, ?_, ?_, rfl, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [List.getElem?_set_ne (by omega)]
  · exact List.getElem?_set_self hR
  · simp [hs']
  · rw [he', hn]
  · omega
  · rw [hs', seg_self]
  · rw [he', seg_shift (l := B0) (by omega) (by omega) hm2,
      show r.start.val + (r.end.val - r.start.val) = r.end.val by omega]
  · rw [hn']
    exact hrn
  · rw [hc', hrc]
    simp
  · intro k hk
    simp at hk
  · intro j hj
    exact hf2 j (Or.inr (by omega))

/-- A line that does not start with whitespace ends the last logical line and
starts a new one, moved down to two octets after the last row. -/
theorem plain_inv {B0 : List U8} {R0 : List http1.lines.Row} {count : Nat} {fls : List Bytes}
    (hL : Lines B0 R0 count fls) {i : Nat} (hi : i < count) (h1 : 1 ≤ i)
    {bytes : List U8} {rows : List http1.lines.Row} {kept next floor : Nat} {b : Built}
    (hinv : Inv B0 R0 fls i bytes rows kept next floor b)
    {r : http1.lines.Row} (hr : R0[i]? = some r)
    (hws : startsWs (seg B0 r.start.val r.end.val) = false)
    {bytes2 : List U8} (hl2 : bytes2.length = bytes.length)
    (hf2 : ∀ p, (p < next ∨ next + (r.end.val - r.start.val) ≤ p) → bytes2[p]? = bytes[p]?)
    (hm2 : ∀ t, t < r.end.val - r.start.val → bytes2[next + t]? = bytes[r.start.val + t]?)
    (row' : http1.lines.Row) (hs' : row'.start.val = next)
    (he' : row'.end.val = next + (r.end.val - r.start.val)) (hn' : row'.next = r.next)
    (hc' : row'.clean = r.clean) :
    Inv B0 R0 fls (i + 1) bytes2 (rows.set kept row') (kept + 1) (row'.end.val + 2) next
      (b.step (seg B0 r.start.val r.end.val)) := by
  obtain ⟨hb, hbl, hrl, hkept, hkle, hragree, lr, ri, hlr, hri, hfl, hel, hle, hnext, hacc, hcur,
    hlrn, hlrc, hdone, hagree⟩ := hinv
  obtain ⟨r1, hr1, hse, hrel, -, hrn, hrfl, hrc⟩ := hL.row i hi
  rw [hr] at hr1
  cases hr1
  obtain ⟨ra, rb, hra, hrb, hab⟩ := hL.apart (i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega, hr] at hrb
  cases hrb
  rw [hri] at hra
  cases hra
  have hstep : b.step (seg B0 r.start.val r.end.val) =
      ⟨b.done ++ [b.acc ++ b.cur], [], seg B0 r.start.val r.end.val⟩ := by
    simp [Built.step, hws]
  have hn : (seg B0 r.start.val r.end.val).length = r.end.val - r.start.val :=
    seg_length B0 hse hrel.le
  have hsegb : seg bytes r.start.val r.end.val = seg B0 r.start.val r.end.val :=
    seg_congr hse (by omega) (by omega) (fun p hp _ => hagree p (by omega))
  have hkl : kept < rows.length := by have := hL.count_le; omega
  have hlrb : lr.end.val < bytes.length := by omega
  rw [hstep]
  refine ⟨?_, by rw [hl2, hbl], by rw [List.length_set, hrl], by simp [hkept], by omega, ?_, row',
    r, ?_, by simpa using hr, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hstep]
    exact built_succ h1 hb hrfl
  · intro j hj
    rw [List.getElem?_set_ne (by omega), hragree j (by omega)]
  · rw [List.length_append, List.length_singleton, ← hkept]
    exact List.getElem?_set_self hkl
  · simp [hs']
  · rw [he', hn]
  · omega
  · rw [hs', seg_self]
  · rw [he', seg_shift (l := bytes) (by omega) (by omega) hm2,
      show r.start.val + (r.end.val - r.start.val) = r.end.val by omega, hsegb]
  · rw [hn']
    exact hrn
  · rw [hc', hrc]
    simp
  · intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    rw [List.getElem?_set_ne (by omega)]
    by_cases hkd : k < b.done.length
    · obtain ⟨rk, hrk, h1', h2', h3', h4', h5'⟩ := hdone k hkd
      have hseg : seg bytes2 rk.start.val rk.end.val = seg bytes rk.start.val rk.end.val :=
        seg_congr h1' (by omega) (by omega) (fun p _ hp => hf2 p (Or.inl (by omega)))
      refine ⟨rk, hrk, h1', by omega, ?_, h4', by rw [hseg]; exact h5'⟩
      rw [List.getElem?_append_left hkd, hseg]
      exact h3'
    · have hk' : k = b.done.length := by omega
      subst hk'
      have hseg : seg bytes2 lr.start.val lr.end.val = b.acc ++ b.cur := by
        rw [seg_congr (l := bytes) (by omega) (by omega) (by omega)
          (fun p _ hp => hf2 p (Or.inl (by omega))),
          seg_split bytes (b := floor) (by omega) (by omega) (by omega), hacc, hcur]
      refine ⟨lr, hlr, by omega, by omega, ?_, hlrn, by rw [hseg]; exact hlrc⟩
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hseg]
      rfl
  · intro j hj
    rw [hf2 j (Or.inr (by omega)), hagree j (by omega)]

/-- A line that starts with whitespace is joined onto the last logical line:
its closing whitespace trimmed back to `floor`, one SP, and the line without
its leading whitespace. -/
theorem fold_inv {B0 : List U8} {R0 : List http1.lines.Row} {count : Nat} {fls : List Bytes}
    (hL : Lines B0 R0 count fls) {i : Nat} (hi : i < count) (h1 : 1 ≤ i)
    {bytes : List U8} {rows : List http1.lines.Row} {kept next floor : Nat} {b : Built}
    (hinv : Inv B0 R0 fls i bytes rows kept next floor b)
    {r : http1.lines.Row} (hr : R0[i]? = some r)
    (hws : startsWs (seg B0 r.start.val r.end.val) = true)
    {lr : http1.lines.Row} (hlr : rows[b.done.length]? = some lr)
    {join w : Nat} (hjoin : join = floor + (dropWsRight b.cur).length)
    (hw : w = ((seg B0 r.start.val r.end.val).takeWhile isWsp).length)
    {bytes3 : List U8} (hl3 : bytes3.length = bytes.length)
    (hf3 : ∀ p, (p < join + 1 ∨ join + 1 + (r.end.val - (r.start.val + w)) ≤ p) →
      bytes3[p]? = (bytes.set join 32#u8)[p]?)
    (hm3 : ∀ t, t < r.end.val - (r.start.val + w) →
      bytes3[join + 1 + t]? = (bytes.set join 32#u8)[r.start.val + w + t]?)
    (row' : http1.lines.Row) (hs' : row'.start = lr.start)
    (he' : row'.end.val = join + 1 + (r.end.val - (r.start.val + w)))
    (hn' : row'.next = lr.next) (hc' : row'.clean = (lr.clean && r.clean)) :
    Inv B0 R0 fls (i + 1) bytes3 (rows.set b.done.length row') kept (row'.end.val + 2) (join + 1)
      (b.step (seg B0 r.start.val r.end.val)) := by
  obtain ⟨hb, hbl, hrl, hkept, hkle, hragree, lr0, ri, hlr0, hri, hfl, hel, hle, hnext, hacc,
    hcur, hlrn, hlrc, hdone, hagree⟩ := hinv
  rw [hlr] at hlr0
  cases hlr0
  obtain ⟨r1, hr1, hse, hrel, -, -, hrfl, hrc⟩ := hL.row i hi
  rw [hr] at hr1
  cases hr1
  obtain ⟨ra, rb, hra, hrb, hab⟩ := hL.apart (i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega, hr] at hrb
  cases hrb
  rw [hri] at hra
  cases hra
  have hstep : b.step (seg B0 r.start.val r.end.val) =
      ⟨b.done, b.acc ++ dropWsRight b.cur ++ [bSP], dropWsLeft (seg B0 r.start.val r.end.val)⟩ := by
    simp [Built.step, hws]
  have hn : (seg B0 r.start.val r.end.val).length = r.end.val - r.start.val :=
    seg_length B0 hse hrel.le
  have hwle : w ≤ r.end.val - r.start.val := by
    rw [hw, ← hn]
    exact Field.takeWhile_length_le _ _
  have hdr := Field.dropWsRight_length b.cur
  have hcl : b.cur.length = lr.end.val - floor := by omega
  have hlrl : b.done.length < rows.length := (List.getElem?_eq_some_iff.mp hlr).1
  have hjl : join < bytes.length := by omega
  have hb' : ∀ p, p ≠ join → (bytes.set join 32#u8)[p]? = bytes[p]? :=
    fun p hp => List.getElem?_set_ne (Ne.symm hp)
  have hbj : (bytes.set join 32#u8)[join]? = some 32#u8 := List.getElem?_set_self hjl
  have hsegb : seg bytes r.start.val r.end.val = seg B0 r.start.val r.end.val :=
    seg_congr hse (by omega) (by omega) (fun p hp _ => hagree p (by omega))
  rw [hstep]
  refine ⟨?_, by rw [hl3, hbl], by rw [List.length_set, hrl], hkept, by omega, ?_, row', r,
    List.getElem?_set_self hlrl, by simpa using hr, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hstep]
    exact built_succ h1 hb hrfl
  · intro j hj
    rw [List.getElem?_set_ne (by omega), hragree j (by omega)]
  · rw [hs']
    simp only [List.length_append, List.length_singleton]
    omega
  · rw [he', dropWsLeft_length, hn, ← hw]
    omega
  · omega
  · have e1 : seg bytes3 lr.start.val floor = b.acc := by
      rw [seg_congr (l := bytes) (by omega) (by omega) (by omega)
        (fun p _ hp => by rw [hf3 p (Or.inl (by omega)), hb' p (by omega)])]
      exact hacc
    have e2 : seg bytes3 floor join = dropWsRight b.cur := by
      rw [seg_congr (l := bytes) (by omega) (by omega) (by omega)
        (fun p _ hp => by rw [hf3 p (Or.inl (by omega)), hb' p (by omega)])]
      have := seg_take bytes (a := floor) (b := lr.end.val) (by omega) (by omega)
        (dropWsRight b.cur).length (by omega)
      rw [hcur, take_dropWsRight, ← hjoin] at this
      exact this.symm
    have e3 : seg bytes3 join (join + 1) = [bSP] := by
      rw [seg_one (x := 32#u8) (by rw [hf3 join (Or.inl (by omega)), hbj])]
      rfl
    rw [hs', seg_split bytes3 (b := floor) (by omega) (by omega) (by omega),
      seg_split bytes3 (a := floor) (b := join) (by omega) (by omega) (by omega), e1, e2, e3]
    simp [List.append_assoc]
  · rw [he', seg_shift (l := bytes.set join 32#u8) (i := r.start.val + w) (by simp; omega)
      (by omega) hm3, show r.start.val + w + (r.end.val - (r.start.val + w)) = r.end.val by omega,
      seg_congr (l := bytes) (l' := bytes.set join 32#u8) (by omega) (by omega) (by simp; omega)
        (fun p hp _ => hb' p (by omega)),
      seg_congr (l := B0) (l' := bytes) (by omega) (by omega) (by omega)
        (fun p hp _ => hagree p (by omega)),
      dropWsLeft_eq, ← hw, seg_drop B0 hse hrel.le w (by omega)]
  · rw [hn']
    exact hlrn
  · rw [hc', hlrc, hrc]
    simp only [List.all_append, all_dropWsRight, all_dropWsLeft, List.all_cons, List.all_nil,
      valueOctet_sp, Bool.and_true, Bool.and_assoc]
  · intro k hk
    have hk' : k < b.done.length := hk
    rw [List.getElem?_set_ne (by omega)]
    obtain ⟨rk, hrk, h1', h2', h3', h4', h5'⟩ := hdone k hk'
    have hseg : seg bytes3 rk.start.val rk.end.val = seg bytes rk.start.val rk.end.val :=
      seg_congr h1' (by omega) (by omega)
        (fun p _ hp => by rw [hf3 p (Or.inl (by omega)), hb' p (by omega)])
    refine ⟨rk, hrk, h1', by rw [hs']; exact h2', by rw [hseg]; exact h3', h4', by rw [hseg]; exact h5'⟩
  · intro j hj
    rw [hf3 j (Or.inr (by omega)), hb' j (by omega), hagree j (by omega)]

/-- After the last line, the rows hold the logical lines. -/
theorem inv_done {B0 : List U8} {R0 : List http1.lines.Row} {count : Nat} {fls : List Bytes}
    (hL : Lines B0 R0 count fls) (h1 : 1 ≤ count)
    {bytes : List U8} {rows : List http1.lines.Row} {kept next floor : Nat} {b : Built}
    (hinv : Inv B0 R0 fls count bytes rows kept next floor b) :
    Done B0 fls kept bytes rows := by
  obtain ⟨hb, hbl, hrl, hkept, hkle, hragree, lr, ri, hlr, hri, hfl, hel, hle, hnext, hacc, hcur,
    hlrn, hlrc, hdone, hagree⟩ := hinv
  obtain ⟨ri2, hri2, -, hriel, -⟩ := hL.row (count - 1) (by omega)
  rw [hri] at hri2
  cases hri2
  have hlen := hL.len
  obtain ⟨f, t, rfl⟩ : ∃ f t, fls = f :: t := by
    cases fls with
    | nil => simp at hlen; omega
    | cons f t => exact ⟨f, t, rfl⟩
  have ht : t.length = count - 1 := by simp at hlen; omega
  have hb' : b = t.foldl Built.step ⟨[], [], f⟩ := by
    rw [hb]
    simp [List.take_of_length_le (by omega : t.length ≤ count - 1)]
  have hlines : unfoldLines (f :: t) = b.lines := by rw [unfoldLines_built, hb']
  unfold Done
  rw [hlines]
  refine ⟨hbl, by simp [Built.lines, hkept], ?_⟩
  intro k hk
  by_cases hkd : k < b.done.length
  · obtain ⟨rk, hrk, h1', h2', h3', h4', h5'⟩ := hdone k hkd
    refine ⟨rk, hrk, h1', by omega, h4', ?_, h5'⟩
    rw [Built.lines, List.getElem?_append_left hkd]
    exact h3'
  · have hk' : k = b.done.length := by omega
    subst hk'
    have hseg : seg bytes lr.start.val lr.end.val = b.acc ++ b.cur := by
      rw [seg_split bytes (b := floor) (by omega) (by omega) (by omega), hacc, hcur]
    refine ⟨lr, hlr, by omega, by omega, hlrn, ?_, by rw [hseg]; exact hlrc⟩
    rw [Built.lines, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hseg]
    rfl

theorem inv_below {B0 : List U8} {R0 : List http1.lines.Row} {count : Nat} {fls : List Bytes}
    {bytes : List U8} {rows : List http1.lines.Row} {kept next floor : Nat} {b : Built}
    (hinv : Inv B0 R0 fls count bytes rows kept next floor b) :
    Below R0 count kept rows := by
  obtain ⟨-, -, hrl, hkept, -, -, lr, ri, hlr, hri, hfl, hel, hle, -, -, -, -, -, hdone, -⟩ := hinv
  refine ⟨hrl, fun k hk => ?_⟩
  by_cases hkd : k < b.done.length
  · obtain ⟨rk, hrk, -, h2, -⟩ := hdone k hkd
    exact ⟨rk, ri, hrk, hri, by omega⟩
  · have hk' : k = b.done.length := by omega
    subst hk'
    exact ⟨lr, ri, hlr, hri, hle⟩

/-! ## The loop -/

theorem usize_le_max (x : Usize) : x.val ≤ Usize.max := by scalar_tac

theorem u32_lt (x : U32) : x.val < 2 ^ 32 := by
  have := x.hBounds
  simpa [UScalarTy.numBits] using this

theorem unfold_loop_spec {B0 : List U8} {R0 : List http1.lines.Row} {fls : List Bytes}
    (count : Usize) (hL : Lines B0 R0 count.val fls) :
    ∀ (n : Nat) (bytes : Slice U8) (rows : Slice http1.lines.Row) (kept next floor i : Usize)
      (b : Built), count.val - i.val = n → i.val ≤ count.val →
      ((i.val = 0 ∧ Start B0 R0 count.val bytes.val rows.val kept.val next.val floor.val) ∨
        (1 ≤ i.val ∧ Inv B0 R0 fls i.val bytes.val rows.val kept.val next.val floor.val b)) →
      ∃ res, http1.head.unfold_loop bytes rows count kept next floor i = ok res ∧
        Done B0 fls res.1.val res.2.1.val res.2.2.val ∧ Below R0 count.val res.1.val res.2.2.val := by
  intro n
  induction n with
  | zero =>
    intro bytes rows kept next floor i b hn hic hst
    have hc : ¬ (i < count) := by
      intro h
      have : i.val < count.val := h
      omega
    rw [http1.head.unfold_loop]
    simp only [hc, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rcases hst with ⟨hi0, hb, hrw, hk, -⟩ | ⟨hi1, hinv⟩
    · have hc0 : count.val = 0 := by omega
      have hf : fls = [] := List.eq_nil_of_length_eq_zero (by rw [hL.len, hc0])
      subst hf
      exact ⟨⟨by rw [hb], by rw [hk]; rfl, fun k hk' => by simp [hk] at hk'⟩,
        by rw [hrw], fun k hk' => by simp [hk] at hk'⟩
    · rw [show i.val = count.val by omega] at hinv
      exact ⟨inv_done hL (by omega) hinv, inv_below hinv⟩
  | succ n ih =>
    intro bytes rows kept next floor i b hn hic hst
    have hi : i.val < count.val := by omega
    obtain ⟨r, hr, hse, hrel, hcr, hrn, hrfl, hrc⟩ := hL.row i.val hi
    obtain ⟨hrow, hnx, hagr, hbl, hrl, hkle, hk0⟩ := state_common hL hi hst hr
    have hmax : B0.length + 2 ≤ Usize.max := hL.big
    have hcm := usize_le_max count
    have hsv : (UScalar.cast .Usize r.start : Usize).val = r.start.val := cast_usize_u32 _
    have hev : (UScalar.cast .Usize r.end : Usize).val = r.end.val := cast_usize_u32 _
    have hre := u32_lt r.end
    have hc : i < count := hi
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      wadd_val _ _ (by rw [one_val]; omega)
    have hcr' : bytes.val[r.end.val]? = some 13#u8 := by rw [hagr _ hse]; exact hcr
    have hfl' : seg bytes.val r.start.val r.end.val = seg B0 r.start.val r.end.val :=
      seg_congr hse (by omega) (by omega) (fun p hp _ => hagr p hp)
    have hwsi := ws_first bytes.val hse (by omega) hcr'
    rw [http1.head.unfold_loop]
    simp only [hc, ↓reduceIte, Head.row_eq, hrow, Option.getD_some, lift, bind_ok, at_eq]
    split
    · -- a line that starts with whitespace, after the first: joined to the last row
      rename_i hcnd
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
        hsv] at hcnd
      obtain ⟨hwsc, hkn⟩ := hcnd
      rcases hst with ⟨hi0, -, -, hk, -⟩ | ⟨h1, hinv⟩
      · exact absurd (UScalar.eq_of_val_eq (by rw [hk]; rfl)) hkn
      · obtain ⟨-, -, -, hkept, -, -, lr, ri, hlr, hri, hfl, hel, hle, hnext, -, hcur, -, -, -,
          -⟩ := id hinv
        obtain ⟨ri2, hri2, -, hriel, -⟩ := hL.row (i.val - 1) (by omega)
        rw [hri] at hri2
        cases hri2
        obtain ⟨ra, rb, hra, hrb, hab⟩ := hL.apart (i.val - 1) (by omega)
        rw [show i.val - 1 + 1 = i.val by omega, hr] at hrb
        cases hrb
        rw [hri] at hra
        cases hra
        have hws : startsWs (seg B0 r.start.val r.end.val) = true := by
          rw [← hfl']
          exact hwsi.mp hwsc
        have hlastv : (core.num.Usize.wrapping_sub kept 1#usize).val = b.done.length := by
          rw [wsub_val _ _ (by simp; omega)]
          simp
          omega
        have hlev : (UScalar.cast .Usize lr.end : Usize).val = lr.end.val := cast_usize_u32 _
        simp only [hlastv, hlr, Option.getD_some, Std.bind_assoc]
        refine then_spec (trimmed_spec _ _ _) (fun join hjv => ?_)
        refine then_spec (part_spec _ _ _) (fun s' hs'v => ?_)
        refine then_spec (spaces_spec _ _) (fun w hwv => ?_)
        refine then_spec (put_spec _ _ _) (fun bytes2 hb2v => ?_)
        have hjoin : join.val = floor.val + (dropWsRight b.cur).length := by
          rw [hjv, hlev, trimEnd_eq bytes.val (by omega) (by omega), hcur]
        have hdr := Field.dropWsRight_length b.cur
        have hw : w.val = ((seg B0 r.start.val r.end.val).takeWhile isWsp).length := by
          have h00 : (0#usize : Usize).val = 0 := by simp
          rw [hwv, hs'v, hsv, hev, h00, range_eq bytes.val (by omega) (by omega), List.drop_zero,
            ← hfl', Field.seg, range_eq bytes.val hse (by omega)]
          exact cnt_specBytes isWsp _
        have hwle : w.val ≤ r.end.val - r.start.val := by
          rw [hw, ← seg_length B0 hse hrel.le]
          exact Field.takeWhile_length_le _ _
        have hfrom : (core.num.Usize.wrapping_add (UScalar.cast .Usize r.start) w).val =
            r.start.val + w.val := by
          rw [wadd_val _ _ (by rw [hsv]; omega), hsv]
        have hj1 : (core.num.Usize.wrapping_add join 1#usize).val = join.val + 1 :=
          wadd_val _ _ (by rw [one_val]; omega)
        have hl2 : bytes2.val.length = bytes.val.length := by rw [hb2v, List.length_set]
        refine then_spec (move_down_spec _ _ _ _ (by rw [hj1, hfrom]; omega)
          (by rw [hev, hl2]; omega)) (fun bytes3 hb3 => ?_)
        obtain ⟨hl3, hf3, hm3⟩ := hb3
        rw [hj1, hfrom, hev, hb2v] at hf3 hm3
        rw [hl2] at hl3
        refine then_spec (Head.set_row_eq _ _ _) (fun rows2 hr2v => ?_)
        simp only [bind_ok]
        generalize hX : core.num.Usize.wrapping_add (core.num.Usize.wrapping_add join 1#usize)
          (core.num.Usize.wrapping_sub (UScalar.cast .Usize r.end)
            (core.num.Usize.wrapping_add (UScalar.cast .Usize r.start) w)) = X at hr2v ⊢
        have hsub : (core.num.Usize.wrapping_sub (UScalar.cast .Usize r.end)
            (core.num.Usize.wrapping_add (UScalar.cast .Usize r.start) w)).val =
            r.end.val - (r.start.val + w.val) := by
          rw [wsub_val _ _ (by rw [hev, hfrom]; omega), hev, hfrom]
        have hXv : X.val = join.val + 1 + (r.end.val - (r.start.val + w.val)) := by
          rw [← hX, wadd_val _ _ (by rw [hj1, hsub]; omega), hj1, hsub]
        have hX32 : (UScalar.cast .U32 X : U32).val = X.val := cast_u32_usize X (by omega)
        have hn2 : (core.num.Usize.wrapping_add (UScalar.cast .Usize (UScalar.cast .U32 X : U32))
            2#usize).val = (UScalar.cast .U32 X : U32).val + 2 := by
          rw [wadd_val _ _ (by rw [cast_usize_u32]; simp; omega), cast_usize_u32]
          simp
        refine ih bytes3 rows2 kept _ _ _ (b.step (seg B0 r.start.val r.end.val))
          (by rw [hi1]; omega) (by rw [hi1]; omega) (Or.inr ⟨by rw [hi1]; omega, ?_⟩)
        rw [hi1, hn2, hj1, hr2v, hlastv]
        exact fold_inv hL hi h1 hinv hr hws hlr hjoin hw hl3 hf3 hm3 _ rfl (by rw [hX32, hXv])
          rfl rfl
    · -- a line that does not: it starts a new row
      rename_i hcnd
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
        hsv] at hcnd
      have hk1 : (core.num.Usize.wrapping_add kept 1#usize).val = kept.val + 1 :=
        wadd_val _ _ (by rw [one_val]; omega)
      simp only [Std.bind_assoc]
      refine then_spec (move_down_spec bytes (UScalar.cast .Usize r.start) (UScalar.cast .Usize r.end)
        next (by rw [hsv]; exact hnx) (by rw [hev]; omega))
        (fun bytes2 hb2 => ?_)
      obtain ⟨hl2, hf2, hm2⟩ := hb2
      rw [hsv, hev] at hf2 hm2
      refine then_spec (Head.set_row_eq _ _ _) (fun rows2 hr2v => ?_)
      simp only [bind_ok]
      generalize hY : core.num.Usize.wrapping_add next (core.num.Usize.wrapping_sub
        (UScalar.cast .Usize r.end) (UScalar.cast .Usize r.start)) = Y at hr2v ⊢
      have hsub : (core.num.Usize.wrapping_sub (UScalar.cast .Usize r.end)
          (UScalar.cast .Usize r.start)).val = r.end.val - r.start.val := by
        rw [wsub_val _ _ (by rw [hev, hsv]; omega), hev, hsv]
      have hYv : Y.val = next.val + (r.end.val - r.start.val) := by
        rw [← hY, wadd_val _ _ (by rw [hsub]; omega), hsub]
      have hY32 : (UScalar.cast .U32 Y : U32).val = Y.val := cast_u32_usize Y (by omega)
      have hN32 : (UScalar.cast .U32 next : U32).val = next.val := cast_u32_usize next (by omega)
      have hn2 : (core.num.Usize.wrapping_add (UScalar.cast .Usize (UScalar.cast .U32 Y : U32))
          2#usize).val = (UScalar.cast .U32 Y : U32).val + 2 := by
        rw [wadd_val _ _ (by rw [cast_usize_u32]; simp; omega), cast_usize_u32]
        simp
      rcases hst with ⟨hi0, hb, hrw, hk, h0⟩ | ⟨h1, hinv⟩
      · have hr' : R0[0]? = some r := hi0 ▸ hr
        have hnr : next.val = r.start.val := by
          obtain ⟨r0, hr0, hn0, -⟩ := h0 (by omega)
          rw [hr0] at hr'
          cases hr'
          exact hn0
        clear h0
        refine ih bytes2 rows2 _ _ _ _ ⟨[], [], seg B0 r.start.val r.end.val⟩
          (by rw [hi1]; omega) (by rw [hi1]; omega) (Or.inr ⟨by rw [hi1]; omega, ?_⟩)
        rw [hi1, hn2, hk1, hr2v, hk, hi0, hrw]
        rw [hb] at hl2 hf2 hm2
        exact plain_inv0 (next := next.val) hL (by omega) hr' hnr hl2 hf2 hm2 _ hN32
          (by rw [hY32, hYv]) rfl rfl
      · have hws : startsWs (seg B0 r.start.val r.end.val) = false := by
          rw [← hfl']
          cases h : startsWs (seg bytes.val r.start.val r.end.val)
          · rfl
          · exact absurd ⟨hwsi.mpr h, fun h0 => by
              have : kept.val = 0 := by rw [h0]; rfl
              omega⟩ hcnd
        refine ih bytes2 rows2 _ _ _ _ (b.step (seg B0 r.start.val r.end.val))
          (by rw [hi1]; omega) (by rw [hi1]; omega) (Or.inr ⟨by rw [hi1]; omega, ?_⟩)
        rw [hi1, hn2, hk1, hr2v]
        exact plain_inv hL hi h1 hinv hr hws hl2 hf2 hm2 _ hN32 (by rw [hY32, hYv]) rfl rfl

/-- `head::unfold` over the rows of a section's lines, each closed by CR and
apart from the next by CRLF: the rows it leaves hold the logical lines of the
reference's `unfoldLines`, each obs-fold replaced by one SP (RFC 9112 5.2). -/
theorem unfold_spec_below (bytes : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (fls : List Bytes) (hL : Lines bytes.val rows.val count.val fls) :
    ∃ kept bytes' rows', http1.head.unfold bytes rows count = ok (kept, bytes', rows') ∧
      Done bytes.val fls kept.val bytes'.val rows'.val ∧
      Below rows.val count.val kept.val rows'.val := by
  unfold http1.head.unfold
  simp only [Head.row_eq, lift, bind_ok]
  have h00 : (0#usize : Usize).val = 0 := by simp
  generalize hN : (UScalar.cast .Usize (rows.val[(0#usize : Usize).val]?.getD
    http1.lines.Row.EMPTY).start : Usize) = N
  have hstart : 0 < count.val → ∃ r0, rows.val[0]? = some r0 ∧ N.val = r0.start.val ∧
      N.val = r0.start.val := by
    intro h
    obtain ⟨r0, hr0, -⟩ := hL.row 0 h
    have hv : N.val = r0.start.val := by
      rw [← hN, h00, hr0, Option.getD_some, cast_usize_u32]
    exact ⟨r0, hr0, hv, hv⟩
  obtain ⟨⟨kept, bytes', rows'⟩, hres, hd⟩ := unfold_loop_spec count hL _ bytes rows 0#usize N N
    0#usize ⟨[], [], []⟩ rfl (by simp) (Or.inl ⟨h00, rfl, rfl, h00, hstart⟩)
  exact ⟨kept, bytes', rows', hres, hd⟩

/-- `head::unfold` over the rows of a section's lines, each closed by CR and
apart from the next by CRLF: the rows it leaves hold the logical lines of the
reference's `unfoldLines`, each obs-fold replaced by one SP (RFC 9112 5.2). -/
theorem unfold_spec (bytes : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (fls : List Bytes) (hL : Lines bytes.val rows.val count.val fls) :
    ∃ kept bytes' rows', http1.head.unfold bytes rows count = ok (kept, bytes', rows') ∧
      Done bytes.val fls kept.val bytes'.val rows'.val := by
  obtain ⟨kept, bytes', rows', hres, hd, -⟩ := unfold_spec_below bytes rows count fls hL
  exact ⟨kept, bytes', rows', hres, hd⟩

#print axioms move_down_spec
#print axioms plain_inv0
#print axioms plain_inv
#print axioms fold_inv
#print axioms inv_done
#print axioms unfold_loop_spec
#print axioms unfold_spec_below
#print axioms unfold_spec


end Http1Bridge.Unfold
