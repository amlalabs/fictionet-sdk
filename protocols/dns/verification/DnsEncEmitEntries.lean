import DnsEncEmitDefs
import DnsEncName
import DnsRData

/-! # The pieces of one question or record

From the start of a question, `Pieces::advance` gives its name, written in
full, as one span, then its TYPE and CLASS (`adv_question`). From the
start of a record whose RDATA `rdata_walk` passes, it gives the owner,
the fixed fields with RDLENGTH the walk's size, then RDATA: the octets
before its name fields, each name field, and the octets after them; for
RDATA written in full these are the RDATA's own octets (`adv_record`).
Past a section's last entry it moves to the next section (`adv_end`). -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncEmit

open DnsEncWalk

/-- The span `[a, b)` as the piece `nonempty` gives for it: one piece when
it is not empty, none when it is. -/
def nonemptyList (a b : Usize) : List dns_message.Piece :=
  if a < b then [.Bytes { start := a, «end» := b }] else []

/-- The cursor `Cursor::new x e`. -/
abbrev freshCur (x e : Usize) : dns_message.Cursor :=
  { «at» := x, start := x, limit := e, size := 0#usize, inline := true,
    «end» := x, done := false }

/-- The state after a record's or question's owner is set (`Pieces::advance`
at `Part::Start`). -/
abbrev ownerSt (P : dns_message.Pieces) (r : dns_message.Record) : dns_message.Pieces :=
  { P with part := .Owner, cursor := freshCur r.name.wire.start r.name.wire.end, record := r }

/-- The record of a question, as `Pieces::entry` gives it. -/
abbrev entryRec (q : dns_message.Question) : dns_message.Record :=
  { «name» := q.name, kind := q.kind, «class» := q.class, ttl := 0#u32, data := fictionet_codec.parse.Span.EMPTY }

/-- The owner's state with the fixed fields next. -/
abbrev fixedState (P : dns_message.Pieces) (c : dns_message.Cursor) : dns_message.Pieces :=
  { P with cursor := c, part := .Fixed }

/-- The state after the fixed fields of a record: its RDATA's names next. -/
abbrev recPrefix (P : dns_message.Pieces) (w : dns_message.Walk) : dns_message.Pieces :=
  { P with part := .Prefix, names_at := w.names, names := w.count }

/-! ## Moves of `advance` as `Adv` steps -/

theorem adv_skip' {qs : Slice dns_message.Question} {an ns ar : Slice dns_message.Record}
    {bytes : Slice U8} {ch : dns_message.Chains} {p p1 p2 : dns_message.Pieces}
    {ps : List dns_message.Piece} (hs : p.section.val < 4)
    (h : dns_message.Pieces.advance p qs an ns ar bytes ch = ok (.Ok none, p1))
    (h' : Adv qs an ns ar bytes ch p1 ps p2) : Adv qs an ns ar bytes ch p ps p2 :=
  Adv.skip p p1 p2 ps hs h h'

theorem adv_give' {qs : Slice dns_message.Question} {an ns ar : Slice dns_message.Record}
    {bytes : Slice U8} {ch : dns_message.Chains} {p p1 p2 : dns_message.Pieces}
    {x : dns_message.Piece} {ps : List dns_message.Piece} (hs : p.section.val < 4)
    (h : dns_message.Pieces.advance p qs an ns ar bytes ch = ok (.Ok (some x), p1))
    (h' : Adv qs an ns ar bytes ch p1 ps p2) : Adv qs an ns ar bytes ch p (x :: ps) p2 :=
  Adv.give p p1 p2 x ps hs h h'

theorem adv_nonempty {qs : Slice dns_message.Question} {an ns ar : Slice dns_message.Record}
    {bytes : Slice U8} {ch : dns_message.Chains} {p p1 p2 : dns_message.Pieces}
    {a b : Usize} {ps : List dns_message.Piece} (hs : p.section.val < 4)
    (h : dns_message.Pieces.advance p qs an ns ar bytes ch =
      ok (.Ok (if a < b then some (.Bytes { start := a, «end» := b }) else none), p1))
    (h' : Adv qs an ns ar bytes ch p1 ps p2) :
    Adv qs an ns ar bytes ch p (nonemptyList a b ++ ps) p2 := by
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte] at h
    simp only [nonemptyList, hab, ↓reduceIte, List.singleton_append]
    exact adv_give' hs h h'
  · simp only [hab, ↓reduceIte] at h
    simp only [nonemptyList, hab, ↓reduceIte, List.nil_append]
    exact adv_skip' hs h h'

theorem adv_append {qs : Slice dns_message.Question} {an ns ar : Slice dns_message.Record}
    {bytes : Slice U8} {ch : dns_message.Chains} {P P1 P2 : dns_message.Pieces}
    {ps1 ps2 : List dns_message.Piece}
    (h1 : Adv qs an ns ar bytes ch P ps1 P1) :
    Adv qs an ns ar bytes ch P1 ps2 P2 → Adv qs an ns ar bytes ch P (ps1 ++ ps2) P2 := by
  induction h1 with
  | refl p => intro h2; simpa using h2
  | skip p p1 p2 ps hs h h' ih => intro h2; exact adv_skip' hs h (ih h2)
  | give p p1 p2 x ps hs h h' ih => intro h2; exact adv_give' hs h (ih h2)

/-! ## Octets, slices and indices -/

theorem get_elem_some_gen {T : Type} (s : Slice T) (i : Usize) (x : T)
    (h : s.val[i.val]? = some x) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok (some x) := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, h]

theorem get_elem_none_gen {T : Type} (s : Slice T) (i : Usize) (h : s.val.length ≤ i.val) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok none := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
    List.getElem?_eq_none h]

theorem idx_succ_le {T : Type} (s : Slice T) (i : Usize) {x : T}
    (h : s.val[i.val]? = some x) : i.val + 1 ≤ Usize.max := by
  have hlt : i.val < s.val.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  have := Slice.length_ineq s
  omega

theorem idx_succ_le_ite (p : dns_message.Pieces) (an ns ar : Slice dns_message.Record)
    (r : dns_message.Record)
    (hr : (if p.section.val = 1 then an else if p.section.val = 2 then ns else ar).val[p.index.val]?
      = some r) : p.index.val + 1 ≤ Usize.max := by
  split_ifs at hr with h1 h2
  · exact idx_succ_le _ _ hr
  · exact idx_succ_le _ _ hr
  · exact idx_succ_le _ _ hr

theorem usize_succ (x : Usize) (h : x.val + 1 ≤ Usize.max) :
    ∃ y : Usize, x + 1#usize = ok y ∧ y.val = x.val + 1 := by
  have h1 : (1#usize).val = 1 := rfl
  obtain ⟨z, hz, hv⟩ := Library.ok_of_spec (Usize.add_spec (x := x) (y := 1#usize) (by omega))
  exact ⟨z, hz, by omega⟩

theorem u8_sat_one (x : U8) : (core.num.U8.saturating_sub x 1#u8).val = x.val - 1 := by
  have hb := x.hBounds
  have h1 : (1#u8).val = 1 := rfl
  have h : (core.num.U8.saturating_sub x 1#u8).val =
      (max 0 (x.val - (1#u8).val)) % 2 ^ UScalarTy.U8.numBits := by
    simp only [core.num.U8.saturating_sub, UScalar.saturating_sub, UScalar.val,
      BitVec.toNat_ofNat]
  rw [h, h1]
  have hm : max 0 (x.val - 1) < 2 ^ UScalarTy.U8.numBits := by
    have hb8 : x.val < 2 ^ UScalarTy.U8.numBits := hb
    omega
  rw [Nat.mod_eq_of_lt hm]
  omega

theorem slice_split (M : Dns.Bytes) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    Dns.slice M a (b - a) ++ Dns.slice M b (c - b) = Dns.slice M a (c - a) := by
  unfold Dns.slice
  have h1 : M.drop b = (M.drop a).drop (b - a) := by
    rw [List.drop_drop]
    congr 1
    omega
  have h2 : c - a = (b - a) + (c - b) := by omega
  rw [h1, h2, List.take_add]

theorem nonemptyList_flat (bytes : Slice U8) (a b : Usize) (h : a.val ≤ b.val) :
    (nonemptyList a b).flatMap (pieceOcts bytes) =
      Dns.slice (spec bytes) a.val (b.val - a.val) := by
  by_cases hab : a < b
  · simp only [nonemptyList, hab, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, pieceOcts]
  · have hz : b.val - a.val = 0 := by
      have : ¬ a.val < b.val := hab
      omega
    simp only [nonemptyList, hab, ↓reduceIte, hz, Dns.slice, List.take_zero,
      List.flatMap_nil]

theorem nonemptyList_ok (bytes : Slice U8) (a b : Usize) (hb : b.val ≤ bytes.length) :
    ∀ y ∈ nonemptyList a b, PieceOk bytes y := by
  unfold nonemptyList
  by_cases hab : a < b
  · intro y hy
    simp only [hab, ↓reduceIte, List.mem_singleton] at hy
    subst hy
    exact ⟨le_of_lt hab, hb⟩
  · intro y hy
    simp only [hab, ↓reduceIte] at hy
    simp at hy

/-- A decoded name ends after it starts and within its limit. -/
theorem dn_bounds {M : Dns.Bytes} {lim s : Nat} {n : Dns.Name} {e : Nat} {t : Dns.Table}
    (h : Dns.decodeName M [] lim s = .ok (n, e, t)) : s < e ∧ e ≤ lim := by
  obtain ⟨ls, tpos, tail, hr, -, -⟩ := DnsEncName.decodeName_split h
  have := DnsRData.readLabels_bounds M [] lim (lim - s) s rfl ls tpos tail e hr
  exact ⟨this.1, this.2.1⟩

/-! ## Entries -/

theorem entry_q (P : dns_message.Pieces) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (q : dns_message.Question)
    (hs : P.section = 0#usize) (hq : qs.val[P.index.val]? = some q) :
    dns_message.Pieces.entry P qs an ns ar = ok (some (entryRec q)) := by
  have h0 : P.section.val = 0 := by rw [hs]; rfl
  unfold dns_message.Pieces.entry
  simp only [h0]
  rw [get_elem_some_gen qs P.index q hq]
  simp [entryRec, dns_message.Pieces.entry.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QuestionRecord,
    dns_message.Pieces.entry.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QuestionRecord.call_once]

theorem entry_rec (P : dns_message.Pieces) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (r : dns_message.Record)
    (hs : 1 ≤ P.section.val ∧ P.section.val ≤ 3)
    (hr : (if P.section.val = 1 then an else if P.section.val = 2 then ns else ar).val[P.index.val]?
      = some r) :
    dns_message.Pieces.entry P qs an ns ar = ok (some r) := by
  unfold dns_message.Pieces.entry
  rcases (show P.section.val = 1 ∨ P.section.val = 2 ∨ P.section.val = 3 by omega) with h | h | h
  · simp only [h] at hr ⊢
    rw [get_elem_some_gen an P.index r hr]
    simp
  · simp only [h, ↓reduceIte] at hr ⊢
    rw [get_elem_some_gen ns P.index r hr]
    simp
  · simp only [h] at hr ⊢
    rw [get_elem_some_gen ar P.index r hr]
    simp

theorem entry_none (P : dns_message.Pieces) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (hs : P.section.val < 4)
    (hlen : (if P.section.val = 0 then qs.length else if P.section.val = 1 then an.length
      else if P.section.val = 2 then ns.length else ar.length) ≤ P.index.val) :
    dns_message.Pieces.entry P qs an ns ar = ok none := by
  unfold dns_message.Pieces.entry
  rcases (show P.section.val = 0 ∨ P.section.val = 1 ∨ P.section.val = 2 ∨ P.section.val = 3 by
    omega) with h | h | h | h
  · simp only [h] at hlen ⊢
    rw [get_elem_none_gen qs P.index hlen]
    simp
  · simp only [h, ↓reduceIte] at hlen ⊢
    rw [get_elem_none_gen an P.index hlen]
    simp
  · simp only [h, ↓reduceIte] at hlen ⊢
    rw [get_elem_none_gen ns P.index hlen]
    simp
  · simp only [h] at hlen ⊢
    rw [get_elem_none_gen ar P.index hlen]
    simp

/-! ## Steps of `advance` -/

theorem advance_start (P : dns_message.Pieces) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (r : dns_message.Record) (hp : P.part = .Start)
    (he : dns_message.Pieces.entry P qs an ns ar = ok (some r)) :
    dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok none, ownerSt P r) := by
  unfold dns_message.Pieces.advance
  simp [hp, he, ownerSt, dns_message.Cursor.new]

theorem advance_start_none (P : dns_message.Pieces) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (hp : P.part = .Start) (he : dns_message.Pieces.entry P qs an ns ar = ok none)
    (i : Usize) (hz : P.section + 1#usize = ok i) :
    dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok none,
      { P with «section» := i, index := 0#usize }) := by
  unfold dns_message.Pieces.advance
  simp [hp, he, hz]

theorem advance_owner (P : dns_message.Pieces) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (hp : P.part = .Owner) :
    dns_message.Pieces.advance P qs an ns ar bytes ch =
      dns_message.Pieces.name P bytes ch .Fixed := by
  unfold dns_message.Pieces.advance
  simp [hp]

theorem advance_fixed_q (P : dns_message.Pieces) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (hp : P.part = .Fixed) (hsec : P.section = 0#usize) (i : Usize)
    (hz : P.index + 1#usize = ok i) :
    dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok (some (.Question
      P.record.kind P.record.class)), { P with index := i, part := .Start }) := by
  unfold dns_message.Pieces.advance
  simp [hp, dns_message.Pieces.fixed_piece, dns_message.Pieces.finished, hsec, hz]

theorem advance_fixed_rec (P : dns_message.Pieces) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (w : dns_message.Walk) (hp : P.part = .Fixed) (hsec : P.section ≠ 0#usize)
    (hw : dns_message.rdata_walk P.record bytes ch = ok (.Ok w)) (hsz : w.size.val < 2 ^ 16) :
    dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok (some (.Record P.record.kind
      P.record.class P.record.ttl ⟨BitVec.ofNat _ w.size.val⟩)),
      { P with part := .Prefix, names_at := w.names, names := w.count }) := by
  have hc : UScalar.cast .U16 w.size = ⟨BitVec.ofNat _ w.size.val⟩ :=
    UScalar.eq_of_val_eq (by
      rw [UScalar.cast_val_eq]
      show w.size.val % 2 ^ 16 = (BitVec.ofNat 16 w.size.val).toNat
      rw [BitVec.toNat_ofNat])
  have hi : (core.convert.num.FromUsizeU16.from core.num.U16.MAX).val = 65535 := by
    rw [core.convert.num.FromUsizeU16.from_val_eq]
    rfl
  have hlt : ¬ (U16.rMax < w.size.val) := by
    have hr : U16.rMax = 65535 := rfl
    omega
  unfold dns_message.Pieces.advance
  simp [hp, dns_message.Pieces.fixed_piece, hsec, hw, lift, bind_ok, Library.result_branch_ok,
    hc, hlt]

/-- The state after the octets before the name fields: the name fields follow
when there are some, the tail otherwise. -/
abbrev prefSt (P : dns_message.Pieces) : dns_message.Pieces :=
  { P with part := (if P.names = 0#u8 then .Tail else .Names), cursor := freshCur P.names_at P.record.data.end }

theorem advance_prefix (P : dns_message.Pieces) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (hp : P.part = .Prefix) :
    dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok
      (if P.record.data.start < P.names_at then
        some (.Bytes { start := P.record.data.start, «end» := P.names_at }) else none),
      prefSt P) := by
  unfold dns_message.Pieces.advance
  by_cases hA : P.record.data.start < P.names_at <;> by_cases hB : P.names = 0#u8 <;>
    simp [hp, prefSt, hA, hB, dns_message.nonempty, dns_message.Cursor.new, freshCur]

theorem advance_tail (P : dns_message.Pieces) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (hp : P.part = .Tail) (i : Usize) (hz : P.index + 1#usize = ok i) :
    dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok
      (if P.cursor.end < P.record.data.end then
        some (.Bytes { start := P.cursor.end, «end» := P.record.data.end }) else none),
      { P with index := i, part := .Start }) := by
  unfold dns_message.Pieces.advance
  simp [hp, dns_message.Pieces.finished, hz, dns_message.nonempty]
  split <;> simp_all

/-- The owner's name: one span, then the move to the fixed fields. -/
theorem owner_step (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (P : dns_message.Pieces) (bytes : Slice U8) (ch : dns_message.Chains)
    (s lim : Usize) {n : Dns.Name} {e : Nat} {t : Dns.Table}
    (hp : P.part = .Owner) (hc : P.cursor = freshCur s lim)
    (hd : Dns.decodeName (spec bytes) [] lim.val s.val = .ok (n, e, t))
    (hl : lim.val ≤ bytes.val.length) :
    ∃ (ev : Usize) (c1 : dns_message.Cursor), ev.val = e ∧ c1.done = true ∧ c1.end = ev ∧
      dns_message.Pieces.advance P qs an ns ar bytes ch =
        ok (.Ok (some (.Bytes { start := s, «end» := ev })), { P with cursor := c1 }) ∧
      dns_message.Pieces.advance { P with cursor := c1 } qs an ns ar bytes ch =
        ok (.Ok none, { P with cursor := c1, part := .Fixed }) := by
  obtain ⟨ev, c1, hev, hdone, hend, hname, hnext⟩ :=
    DnsEncName.pieces_name_flat P bytes ch .Fixed s lim hc hd hl
  refine ⟨ev, c1, hev, hdone, hend, ?_, ?_⟩
  · rw [advance_owner P qs an ns ar bytes ch hp]
    exact hname
  · rw [advance_owner { P with cursor := c1 } qs an ns ar bytes ch hp]
    exact hnext _ rfl

/-- The last name field of a run: its move past the name leaves the tail. -/
theorem adv_names_last (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P : dns_message.Pieces)
    (hp : P.part = .Names) (hd : P.cursor.done = true) (h1 : P.names.val = 1) :
    ∃ P2 : dns_message.Pieces,
      dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok none, P2) ∧
      P2.part = .Tail ∧ P2.cursor = P.cursor ∧ P2.section = P.section ∧
      P2.index = P.index ∧ P2.header = P.header ∧ P2.record = P.record := by
  have hn : core.num.U8.saturating_sub P.names 1#u8 = 0#u8 :=
    UScalar.eq_of_val_eq (by rw [u8_sat_one, h1]; rfl)
  refine ⟨{ P with part := .Tail, names := core.num.U8.saturating_sub P.names 1#u8 },
    ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold dns_message.Pieces.advance
  simp only [hp]
  rw [DnsEncName.pieces_name_after P bytes ch .Names P.cursor rfl hd]
  simp [hn, lift, bind_ok, Library.result_branch_ok, dns_message.Cursor.new]

/-- A name field of a run with more to come: its move past the name starts
the cursor of the next. -/
theorem adv_names_mid (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P : dns_message.Pieces)
    (hp : P.part = .Names) (hd : P.cursor.done = true) (h2 : 2 ≤ P.names.val) :
    ∃ P2 : dns_message.Pieces,
      dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok none, P2) ∧
      P2.part = .Names ∧ P2.cursor = freshCur P.cursor.end P.record.data.end ∧
      P2.names.val = P.names.val - 1 ∧ P2.section = P.section ∧
      P2.index = P.index ∧ P2.header = P.header ∧ P2.record = P.record := by
  have hne : core.num.U8.saturating_sub P.names 1#u8 ≠ 0#u8 := by
    intro h
    have h3 := congrArg UScalar.val h
    rw [u8_sat_one] at h3
    have h0 : (0#u8).val = 0 := rfl
    omega
  refine ⟨{ P with cursor := freshCur P.cursor.end P.record.data.end, names := core.num.U8.saturating_sub P.names 1#u8 }, ?_, hp, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · unfold dns_message.Pieces.advance
    simp only [hp]
    rw [DnsEncName.pieces_name_after P bytes ch .Names P.cursor rfl hd]
    simp [hne, lift, bind_ok, Library.result_branch_ok, dns_message.Cursor.new]
  · show (core.num.U8.saturating_sub P.names 1#u8).val = P.names.val - 1
    exact u8_sat_one _

/-- The name fields of a record's RDATA written in full, from the first one
to the tail: one span per field, and the last move to the tail. -/
theorem names_run (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (e : Usize) (he : e.val ≤ bytes.val.length)
    (k q p0 : Nat) (h : NamesSeq bytes e.val k p0 q) :
    1 ≤ k → ∀ (P : dns_message.Pieces) (x : Usize), x.val = p0 → P.part = .Names →
      P.cursor = freshCur x e → P.names.val = k → P.record.data.end = e →
      P.section.val < 4 →
      ∃ (ps : List dns_message.Piece) (P' : dns_message.Pieces),
        Adv qs an ns ar bytes ch P ps P' ∧ (∀ y ∈ ps, PieceOk bytes y) ∧
        ps.flatMap (pieceOcts bytes) = Dns.slice (spec bytes) p0 (q - p0) ∧
        x.val ≤ q ∧ q ≤ e.val ∧
        P'.part = .Tail ∧ P'.cursor.end.val = q ∧ P'.section = P.section ∧
        P'.index = P.index ∧ P'.header = P.header ∧ P'.record = P.record := by
  induction h with
  | nil p => intro hk; omega
  | cons k p p1 q n t hd h ih =>
    intro _ P x hx hpart hcur hnames hrec hsec
    have hd' : Dns.decodeName (spec bytes) [] e.val x.val = .ok (n, p1, t) := by
      rw [hx]; exact hd
    obtain ⟨hpl, hp1e⟩ := dn_bounds hd'
    obtain ⟨ev, c1, hev, hdone, hend, hname, -⟩ :=
      DnsEncName.pieces_name_flat P bytes ch .Names x e hcur hd' he
    have hadv1 : dns_message.Pieces.advance P qs an ns ar bytes ch =
        ok (.Ok (some (.Bytes { start := x, «end» := ev })), { P with cursor := c1 }) := by
      unfold dns_message.Pieces.advance
      simp only [hpart]
      rw [hname]
      simp [bind_ok, Library.result_branch_ok, hpart]
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      have hq : p1 = q := by
        cases h
        rfl
      obtain ⟨P2, hP2, hP2part, hP2cur, hP2sec, hP2idx, hP2hdr, hP2rec⟩ :=
        adv_names_last qs an ns ar bytes ch { P with cursor := c1 } hpart hdone
          (by show P.names.val = 1; omega)
      refine ⟨[.Bytes { start := x, «end» := ev }], P2,
        adv_give' hsec hadv1 (adv_skip' hsec hP2 (Adv.refl P2)), ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro y hy
        rw [List.mem_singleton] at hy
        subst hy
        show x.val ≤ ev.val ∧ ev.val ≤ bytes.val.length
        exact ⟨by omega, by omega⟩
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pieceOcts]
        rw [hev, hq, hx]
      · omega
      · omega
      · exact hP2part
      · rw [hP2cur]
        show c1.end.val = q
        rw [hend, hev]
        exact hq
      · exact hP2sec
      · exact hP2idx
      · exact hP2hdr
      · exact hP2rec
    · obtain ⟨P2, hP2, hP2part, hP2cur, hP2names, hP2sec, hP2idx, hP2hdr, hP2rec⟩ :=
        adv_names_mid qs an ns ar bytes ch { P with cursor := c1 } hpart hdone
          (by show 2 ≤ P.names.val; omega)
      have hcur2 : P2.cursor = freshCur ev e := by
        rw [hP2cur]
        show freshCur c1.end P.record.data.end = freshCur ev e
        rw [hend, hrec]
      obtain ⟨ps', P', hA', hO', hF', hxq', hqe', hP'part, hP'end, hP'sec, hP'idx, hP'hdr,
        hP'rec⟩ := ih hkpos P2 ev hev hP2part hcur2
          (by rw [hP2names]; show P.names.val - 1 = k; omega)
          (by rw [hP2rec]; exact hrec) (by rw [hP2sec]; exact hsec)
      refine ⟨.Bytes { start := x, «end» := ev } :: ps', P',
        adv_give' hsec hadv1 (adv_skip' hsec hP2 hA'), ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.1 hy with h' | h'
        · subst h'
          show x.val ≤ ev.val ∧ ev.val ≤ bytes.val.length
          exact ⟨by omega, by omega⟩
        · exact hO' y h'
      · simp only [List.flatMap_cons, pieceOcts]
        rw [hF', ← hx, hev]
        exact slice_split (spec bytes) x.val p1 q (by omega) (by omega)
      · omega
      · exact hqe'
      · exact hP'part
      · exact hP'end
      · exact hP'sec.trans hP2sec
      · exact hP'idx.trans hP2idx
      · exact hP'hdr.trans hP2hdr
      · exact hP'rec.trans hP2rec

/-- The name fields of a run starting at `x` in RDATA ending at `e`, with the
state before them, or none at all when the RDATA has none. -/
theorem names_seg (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P : dns_message.Pieces) (x e : Usize)
    (he : e.val ≤ bytes.val.length) (k q : Nat) (hseq : NamesSeq bytes e.val k x.val q)
    (hk : P.names.val = k) (hcur : P.cursor = freshCur x e) (hrec : P.record.data.end = e)
    (hsec : P.section.val < 4) (hz : k = 0 → x.val = e.val ∧ P.part = .Tail)
    (hpos : 1 ≤ k → P.part = .Names) :
    ∃ (ps : List dns_message.Piece) (P' : dns_message.Pieces),
      Adv qs an ns ar bytes ch P ps P' ∧ (∀ y ∈ ps, PieceOk bytes y) ∧
      ps.flatMap (pieceOcts bytes) = Dns.slice (spec bytes) x.val (q - x.val) ∧
      x.val ≤ q ∧ q ≤ e.val ∧
      P'.part = .Tail ∧ P'.cursor.end.val = q ∧ P'.section = P.section ∧
      P'.index = P.index ∧ P'.header = P.header ∧ P'.record = P.record := by
  by_cases hk0 : k = 0
  · subst hk0
    have hq : q = x.val := by
      cases hseq
      rfl
    obtain ⟨hxe, hpt⟩ := hz rfl
    refine ⟨[], P, Adv.refl P, by simp, ?_, by omega, by omega, hpt, ?_, rfl, rfl, rfl, rfl⟩
    · simp [hq, Dns.slice]
    · rw [hcur]
      exact hq.symm
  · obtain ⟨ps, P', hA, hO, hF, hxq, hqe, hpt, hend, hsP, hi, hh, hr⟩ :=
      names_run qs an ns ar bytes ch e he k q x.val hseq (by omega) P x rfl (hpos (by omega))
        hcur hk hrec hsec
    exact ⟨ps, P', hA, hO, hF, hxq, hqe, hpt, hend, hsP, hi, hh, hr⟩

/-- The tail of a record: its last octets, then the move to the next entry. -/
theorem tail_adv (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P : dns_message.Pieces)
    (hs : P.section.val < 4) (hp : P.part = .Tail) (hi : P.index.val + 1 ≤ Usize.max) :
    ∃ P1 : dns_message.Pieces,
      Adv qs an ns ar bytes ch P (nonemptyList P.cursor.end P.record.data.end ++ []) P1 ∧
      P1.section = P.section ∧ P1.index.val = P.index.val + 1 ∧ P1.part = .Start ∧
      P1.header = P.header := by
  obtain ⟨i, hz, hv⟩ := usize_succ P.index hi
  exact ⟨{ P with index := i, part := .Start },
    adv_nonempty hs (advance_tail P qs an ns ar bytes ch hp i hz) (Adv.refl _), rfl, hv, rfl, rfl⟩

theorem adv_question (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (p : dns_message.Pieces)
    (q : dns_message.Question) {n : Dns.Name} {t : Dns.Table}
    (hsec : p.section = 0#usize) (hpart : p.part = .Start) (hq : qs.val[p.index.val]? = some q)
    (hd : Dns.decodeName (spec bytes) [] q.name.wire.end.val q.name.wire.start.val =
      .ok (n, q.name.wire.end.val, t))
    (hl : q.name.wire.end.val ≤ bytes.length) (hmax : bytes.length + 65600 ≤ Usize.max) :
    ∃ p', Adv qs an ns ar bytes ch p [.Bytes q.name.wire, .Question q.kind q.class] p' ∧
      p'.section = 0#usize ∧ p'.index.val = p.index.val + 1 ∧ p'.part = .Start ∧
      p'.header = p.header := by
  have h0 : p.section.val = 0 := by rw [hsec]; rfl
  have hs0 : p.section.val < 4 := by omega
  have hi : p.index.val + 1 ≤ Usize.max := idx_succ_le qs p.index hq
  have hent := entry_q p qs an ns ar q hsec hq
  have hA := advance_start p qs an ns ar bytes ch (entryRec q) hpart hent
  obtain ⟨ev, c1, hev, hdone, hend, hB, hC⟩ :=
    owner_step qs an ns ar (ownerSt p (entryRec q)) bytes ch q.name.wire.start q.name.wire.end
      rfl rfl hd hl
  have hevr : ev = q.name.wire.end := UScalar.eq_of_val_eq hev
  subst hevr
  obtain ⟨i, hz, hv⟩ := usize_succ p.index hi
  have hF := advance_fixed_q (fixedState (ownerSt p (entryRec q)) c1) qs an ns ar bytes ch rfl hsec
    i hz
  have _hmx := hmax
  refine ⟨_, adv_skip' hs0 hA (adv_give' hs0 hB
    (adv_skip' hs0 hC (adv_give' hs0 hF (Adv.refl _)))), ?_, ?_, rfl, rfl⟩
  · exact hsec
  · exact hv

theorem adv_record (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (p : dns_message.Pieces)
    (r : dns_message.Record) (w : dns_message.Walk) {n : Dns.Name} {t : Dns.Table} {q : Nat}
    (hsec : 1 ≤ p.section.val ∧ p.section.val ≤ 3) (hpart : p.part = .Start)
    (hr : (if p.section.val = 1 then an else if p.section.val = 2 then ns else ar).val[p.index.val]? =
      some r)
    (hd : Dns.decodeName (spec bytes) [] r.name.wire.end.val r.name.wire.start.val =
      .ok (n, r.name.wire.end.val, t))
    (hl : r.name.wire.end.val ≤ bytes.length)
    (hw : dns_message.rdata_walk r bytes ch = ok (.Ok w))
    (hsz : w.size.val = r.data.end.val - r.data.start.val) (h16 : w.size.val < 2 ^ 16)
    (hse : r.data.start.val ≤ r.data.end.val) (he : r.data.end.val ≤ bytes.length)
    (hnm : r.data.start.val ≤ w.names.val) (hk : w.count.val ≤ 2)
    (hseq : NamesSeq bytes r.data.end.val w.count.val w.names.val q)
    (hnone : w.count.val = 0 → w.names.val = r.data.end.val)
    (hmax : bytes.length + 65600 ≤ Usize.max) :
    ∃ ps p', Adv qs an ns ar bytes ch p (.Bytes r.name.wire :: .Record r.kind r.class r.ttl
        ⟨BitVec.ofNat _ w.size.val⟩ :: ps) p' ∧
      (∀ x ∈ ps, PieceOk bytes x) ∧
      ps.flatMap (pieceOcts bytes) =
        Dns.slice (spec bytes) r.data.start.val (r.data.end.val - r.data.start.val) ∧
      p'.section = p.section ∧ p'.index.val = p.index.val + 1 ∧ p'.part = .Start ∧
      p'.header = p.header := by
  have _hsz := hsz
  have _hse := hse
  have _hmx := hmax
  have hs3 : p.section.val < 4 := by omega
  have hsne : p.section ≠ 0#usize := by
    intro h
    have h0 : p.section.val = 0 := by rw [h]; rfl
    omega
  have hi : p.index.val + 1 ≤ Usize.max := idx_succ_le_ite p an ns ar r hr
  have hent := entry_rec p qs an ns ar r hsec hr
  have hA := advance_start p qs an ns ar bytes ch r hpart hent
  obtain ⟨ev, c1, hev, hdone, hend, hB, hC⟩ :=
    owner_step qs an ns ar (ownerSt p r) bytes ch r.name.wire.start r.name.wire.end rfl rfl hd hl
  have hevr : ev = r.name.wire.end := UScalar.eq_of_val_eq hev
  subst hevr
  have hdsna : r.data.start.val ≤ w.names.val := hnm
  have hF := advance_fixed_rec (fixedState (ownerSt p r) c1) qs an ns ar bytes ch w rfl hsne hw h16
  have hP := advance_prefix (recPrefix (fixedState (ownerSt p r) c1) w) qs an ns ar bytes ch rfl
  have hs4 : (recPrefix (fixedState (ownerSt p r) c1) w).section.val < 4 := hs3
  have hzc : w.count.val = 0 → w.names.val = r.data.end.val ∧
      (prefSt (recPrefix (fixedState (ownerSt p r) c1) w)).part = .Tail := by
    intro h0
    have hc0 : w.count = 0#u8 := UScalar.eq_of_val_eq h0
    refine ⟨hnone h0, ?_⟩
    show (if w.count = 0#u8 then dns_message.Part.Tail else dns_message.Part.Names) = _
    simp [hc0]
  have hpos : 1 ≤ w.count.val → (prefSt (recPrefix (fixedState (ownerSt p r) c1) w)).part = .Names := by
    intro h1
    have h0v : (0#u8).val = 0 := rfl
    have hc : ¬ (w.count = 0#u8) := by
      intro h
      have := congrArg UScalar.val h
      omega
    show (if w.count = 0#u8 then dns_message.Part.Tail else dns_message.Part.Names) = _
    simp [hc]
  obtain ⟨psn, P', hn, hnO, hnF, hnxq, hnqe, hnpt, hnend, hnsec, hnidx, hnhdr, hnrec⟩ :=
    names_seg qs an ns ar bytes ch (prefSt (recPrefix (fixedState (ownerSt p r) c1) w)) w.names
      r.data.end he w.count.val q hseq rfl rfl rfl hs3 hzc hpos
  have hP'sec : P'.section.val < 4 := by rw [hnsec]; exact hs3
  have hi' : P'.index.val + 1 ≤ Usize.max := by rw [hnidx]; exact hi
  obtain ⟨P6, hT, hT1, hT2, hT3, hT4⟩ := tail_adv qs an ns ar bytes ch P' hP'sec hnpt hi'
  have hnaq : w.names.val ≤ q := hnxq
  have hqde : q ≤ r.data.end.val := hnqe
  have hdsq : r.data.start.val ≤ q := le_trans hdsna hnaq
  have hT' : P'.record.data.end.val = r.data.end.val :=
    congrArg (fun z : dns_message.Record => z.data.end.val) hnrec
  have htail : P'.cursor.end.val ≤ P'.record.data.end.val := by
    rw [hnend, hT']
    exact hqde
  refine ⟨nonemptyList r.data.start w.names ++
      (psn ++ (nonemptyList P'.cursor.end P'.record.data.end ++ [])), P6,
    adv_skip' hs3 hA (adv_give' hs3 hB (adv_skip' hs3 hC (adv_give' hs3 hF
      (adv_nonempty hs4 hP (adv_append hn hT))))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases List.mem_append.1 hy with h' | h'
    · exact nonemptyList_ok bytes r.data.start w.names (by omega) y h'
    · rcases List.mem_append.1 h' with h'' | h''
      · exact hnO y h''
      · rw [List.append_nil] at h''
        exact nonemptyList_ok bytes P'.cursor.end P'.record.data.end (by omega) y h''
  · simp only [List.flatMap_append, List.append_nil]
    rw [nonemptyList_flat bytes r.data.start w.names hdsna, hnF,
      nonemptyList_flat bytes P'.cursor.end P'.record.data.end htail, hnend, hT',
      ← List.append_assoc, slice_split (spec bytes) _ _ _ hdsna hnaq,
      slice_split (spec bytes) _ _ _ hdsq hqde]
  · exact hT1.trans hnsec
  · have h := hT2
    rw [hnidx] at h
    exact h
  · exact hT3
  · exact hT4.trans hnhdr


theorem adv_end (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (p : dns_message.Pieces)
    (hs : p.section.val < 4) (hpart : p.part = .Start)
    (hlen : (if p.section.val = 0 then qs.length else if p.section.val = 1 then an.length
      else if p.section.val = 2 then ns.length else ar.length) ≤ p.index.val) :
    ∃ p', Adv qs an ns ar bytes ch p [] p' ∧ p'.section.val = p.section.val + 1 ∧
      p'.index = 0#usize ∧ p'.part = .Start ∧ p'.header = p.header := by
  have hent := entry_none p qs an ns ar hs hlen
  obtain ⟨i, hz, hv⟩ := usize_succ p.section (by scalar_tac)
  exact ⟨{ p with «section» := i, index := 0#usize },
    adv_skip' hs (advance_start_none p qs an ns ar bytes ch hpart hent i hz) (Adv.refl _),
    hv, rfl, hpart, rfl⟩

end DnsEncEmit
