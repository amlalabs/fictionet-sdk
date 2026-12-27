import DnsEncEmitDefs
import DnsEncEmitCopy
import DnsEncBackCursor

/-! # `Pieces::next` from the moves of `Adv`

`Pieces::advance` moves the writer one step: it gives a piece or none, or
changes part or section. Each move keeps the header (`advance_hdr`).
`Pieces::next` runs the moves until one gives a piece or the sections are
done (`next_loop`). From a run `Adv P ps P2` that ends at section 4, the
loop gives the first piece of `ps` and leaves the rest as the run from
there, or gives none and stops at `P2` (`next_of_adv`). -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncEmit

open DnsEncWalk

theorem fin_hdr (P P1 : dns_message.Pieces) (h : dns_message.Pieces.finished P = ok P1) :
    P1.header = P.header := by
  unfold dns_message.Pieces.finished at h
  obtain ⟨i, -, h⟩ := bind_inv _ _ _ h
  simp only [Result.ok.injEq] at h
  subst h
  rfl



theorem fixed_hdr (P : dns_message.Pieces) (bytes : Slice U8) (ch : dns_message.Chains)
    (r : core.result.Result (Option dns_message.Piece) dns_message.Error)
    (P1 : dns_message.Pieces) (h : dns_message.Pieces.fixed_piece P bytes ch = ok (r, P1)) :
    P1.header = P.header := by
  unfold dns_message.Pieces.fixed_piece at h
  split at h
  · obtain ⟨self1, hf, h⟩ := bind_inv _ _ _ h
    change ok _ = ok _ at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact fin_hdr _ _ hf
  · obtain ⟨r1, -, h⟩ := bind_inv _ _ _ h
    obtain ⟨cf, -, h⟩ := bind_inv _ _ _ h
    cases cf with
    | Continue val =>
      obtain ⟨i, -, h⟩ := bind_inv _ _ _ h
      split at h
      · change ok _ = ok _ at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        rfl
      · obtain ⟨i1, -, h⟩ := bind_inv _ _ _ h
        change ok _ = ok _ at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        rfl
    | Break residual =>
      obtain ⟨r2, -, h⟩ := bind_inv _ _ _ h
      change ok _ = ok _ at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rfl



theorem advance_hdr (P : dns_message.Pieces) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (r : core.result.Result (Option dns_message.Piece) dns_message.Error)
    (P1 : dns_message.Pieces)
    (h : dns_message.Pieces.advance P qs an ns ar bytes ch = ok (r, P1)) :
    P1.header = P.header := by
  unfold dns_message.Pieces.advance at h
  split at h
  · obtain ⟨o, -, h⟩ := bind_inv _ _ _ h
    cases o with
    | none =>
      obtain ⟨i, -, h⟩ := bind_inv _ _ _ h
      change ok _ = ok _ at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rfl
    | some record =>
      obtain ⟨c, -, h⟩ := bind_inv _ _ _ h
      change ok _ = ok _ at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rfl
  · exact name_hdr _ _ _ _ _ _ h
  · exact fixed_hdr _ _ _ _ _ h
  · obtain ⟨c, -, h⟩ := bind_inv _ _ _ h
    obtain ⟨p, -, h⟩ := bind_inv _ _ _ h
    obtain ⟨o, -, h⟩ := bind_inv _ _ _ h
    change ok _ = ok _ at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · obtain ⟨⟨r', self1⟩, hn, h⟩ := bind_inv _ _ _ h
    have hh1 : self1.header = P.header := name_hdr _ _ _ _ _ _ hn
    obtain ⟨cf, -, h⟩ := bind_inv _ _ _ h
    cases cf with
    | Continue val =>
      dsimp only at h
      split at h
      · obtain ⟨i, -, h⟩ := bind_inv _ _ _ h
        split at h
        · change ok _ = ok _ at h
          simp only [Result.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact hh1
        · obtain ⟨c, -, h⟩ := bind_inv _ _ _ h
          change ok _ = ok _ at h
          simp only [Result.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact hh1
      · change ok _ = ok _ at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact hh1
    | Break residual =>
      obtain ⟨r2, -, h⟩ := bind_inv _ _ _ h
      change ok _ = ok _ at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hh1
  · obtain ⟨self1, hf, h⟩ := bind_inv _ _ _ h
    obtain ⟨o, -, h⟩ := bind_inv _ _ _ h
    change ok _ = ok _ at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact fin_hdr _ _ hf

/-! ## The loop and one move -/

theorem nl_stop (P : dns_message.Pieces) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (hs : 4 ≤ P.section.val) :
    dns_message.Pieces.next_loop P qs an ns ar bytes ch none none = ok (P, none, none) := by
  rw [dns_message.Pieces.next_loop]
  have hn : ¬ P.section < 4#usize := by
    rw [UScalar.lt_equiv]
    simp only [show (4#usize).val = 4 from rfl]
    omega
  simp [hn]

theorem nl_skip (P P1 : dns_message.Pieces) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (hs : P.section.val < 4)
    (h : dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok none, P1)) :
    dns_message.Pieces.next_loop P qs an ns ar bytes ch none none =
      dns_message.Pieces.next_loop P1 qs an ns ar bytes ch none none := by
  rw [dns_message.Pieces.next_loop]
  have hl : P.section < 4#usize := by
    rw [UScalar.lt_equiv]
    simp only [show (4#usize).val = 4 from rfl]
    omega
  simp only [core.option.Option.is_none, hl, ↓reduceIte]
  rw [h, bind_pair_ok]
  simp

theorem nl_some (P : dns_message.Pieces) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (x : dns_message.Piece) :
    dns_message.Pieces.next_loop P qs an ns ar bytes ch (some x) none = ok (P, some x, none) := by
  rw [dns_message.Pieces.next_loop]
  simp

theorem nl_give (P P1 : dns_message.Pieces) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (x : dns_message.Piece) (hs : P.section.val < 4)
    (h : dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok (some x), P1)) :
    dns_message.Pieces.next_loop P qs an ns ar bytes ch none none =
      ok (P1, some x, none) := by
  rw [dns_message.Pieces.next_loop]
  have hl : P.section < 4#usize := by
    rw [UScalar.lt_equiv]
    simp only [show (4#usize).val = 4 from rfl]
    omega
  simp only [core.option.Option.is_none, Option.isNone_none, hl, ↓reduceIte]
  rw [h, bind_pair_ok]
  exact nl_some P1 qs an ns ar bytes ch x

/-- The loop from a run of moves: the first piece of the run is the loop's
first piece, and the rest is the run from the state the piece leaves. -/
theorem next_of_adv (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P P2 : dns_message.Pieces)
    (ps : List dns_message.Piece) (hadv : Adv qs an ns ar bytes ch P ps P2) :
    4 ≤ P2.section.val →
      (ps = [] → dns_message.Pieces.next_loop P qs an ns ar bytes ch none none =
        ok (P2, none, none)) ∧
      (∀ x ps', ps = x :: ps' → ∃ P1, dns_message.Pieces.next_loop P qs an ns ar bytes ch none none =
        ok (P1, some x, none) ∧ Adv qs an ns ar bytes ch P1 ps' P2 ∧ P1.header = P.header) := by
  induction hadv with
  | refl p =>
    intro hend
    refine ⟨fun _ => nl_stop p qs an ns ar bytes ch hend, fun x ps' hx => ?_⟩
    exact absurd hx (List.cons_ne_nil _ _).symm
  | skip p p1 p2 ps hs h h' ih =>
    intro hend
    obtain ⟨ih1, ih2⟩ := ih hend
    refine ⟨fun hn => ?_, fun x ps' hx => ?_⟩
    · rw [nl_skip p p1 qs an ns ar bytes ch hs h]
      exact ih1 hn
    · rw [nl_skip p p1 qs an ns ar bytes ch hs h]
      obtain ⟨P1, hP1, hA, hH⟩ := ih2 x ps' hx
      exact ⟨P1, hP1, hA, hH.trans (advance_hdr p qs an ns ar bytes ch _ p1 h)⟩
  | give p p1 p2 x ps hs h h' ih =>
    intro hend
    refine ⟨fun hn => absurd hn (List.cons_ne_nil _ _), fun x' ps' hx => ?_⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj hx
    exact ⟨p1, nl_give p p1 qs an ns ar bytes ch x hs h, h', advance_hdr p qs an ns ar bytes ch _ p1 h⟩

/-- A triple bound from `ok` is the body at its components. -/
theorem bind_triple_ok {α β γ δ : Type} (x : α) (y : β) (z : γ) (f : α → β → γ → Result δ) :
    (do let (a, b, c) ← ok (x, y, z); f a b c : Result δ) = f x y z := by
  simp only [bind_ok]
  rfl

/-- `Pieces::next` with no header left is the loop's result. -/
theorem next_of_loop (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P P' : dns_message.Pieces)
    (found : Option dns_message.Piece) (hh : P.header = none)
    (h : dns_message.Pieces.next_loop P qs an ns ar bytes ch none none =
      ok (P', found, none)) :
    dns_message.Pieces.next P qs an ns ar bytes ch = ok (.Ok found, P') := by
  have hP : ({ P with header := none } : dns_message.Pieces) = P := by
    cases P
    simp_all
  unfold dns_message.Pieces.next
  rw [hh, Library.option_take]
  change (do let (self1, found', failed) ← dns_message.Pieces.next_loop { P with header := none } qs an ns ar bytes ch none none; (match failed with | none => ok (core.result.Result.Ok found', self1) | some error => ok (core.result.Result.Err error, self1)) : Result _) = _
  rw [hP, h, bind_triple_ok]

theorem pieces_new_fields (h : dns_message.Header) (p : dns_message.Pieces)
    (hp : dns_message.Pieces.new h = ok p) :
    p.section = 0#usize ∧ p.index = 0#usize ∧ p.part = .Start ∧ p.header = some h := by
  unfold dns_message.Pieces.new at hp
  rw [DnsEncName.cursor_new_eq, bind_ok, Result.ok.injEq] at hp
  subst hp
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem pieces_new_ok (h : dns_message.Header) : ∃ p, dns_message.Pieces.new h = ok p := by
  unfold dns_message.Pieces.new
  rw [DnsEncName.cursor_new_eq, bind_ok]
  exact ⟨_, rfl⟩

/-- With a header, `Pieces::next` gives the header piece and the pieces with
no header. -/
theorem next_header (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P : dns_message.Pieces)
    (h : dns_message.Header) (hh : P.header = some h) :
    dns_message.Pieces.next P qs an ns ar bytes ch =
      ok (.Ok (some (.Header h)), { P with header := none }) := by
  unfold dns_message.Pieces.next
  rw [hh, Library.option_take]
  rfl

theorem next_skip (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P P1 : dns_message.Pieces)
    (hh : P.header = none) (hs : P.section.val < 4)
    (h : dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok none, P1)) :
    dns_message.Pieces.next P qs an ns ar bytes ch = dns_message.Pieces.next P1 qs an ns ar bytes ch := by
  have hh1 : P1.header = none := (advance_hdr P qs an ns ar bytes ch _ P1 h).trans hh
  have hP : ∀ Q : dns_message.Pieces, Q.header = none → ({ Q with header := none } : dns_message.Pieces) = Q := by
    intro Q hq; cases Q; simp_all
  unfold dns_message.Pieces.next
  rw [hh, hh1, Library.option_take]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [hP P hh, hP P1 hh1, nl_skip P P1 qs an ns ar bytes ch hs h]

theorem next_give (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P P1 : dns_message.Pieces)
    (x : dns_message.Piece) (hh : P.header = none) (hs : P.section.val < 4)
    (h : dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok (some x), P1)) :
    dns_message.Pieces.next P qs an ns ar bytes ch = ok (.Ok (some x), P1) :=
  next_of_loop qs an ns ar bytes ch P P1 (some x) hh (nl_give P P1 qs an ns ar bytes ch x hs h)

theorem next_err (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P P1 : dns_message.Pieces)
    (e : dns_message.Error) (hh : P.header = none) (hs : P.section.val < 4)
    (h : dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Err e, P1)) :
    dns_message.Pieces.next P qs an ns ar bytes ch = ok (.Err e, P1) := by
  have hl : dns_message.Pieces.next_loop P qs an ns ar bytes ch none none = ok (P1, none, some e) := by
    rw [dns_message.Pieces.next_loop]
    have hlt : P.section < 4#usize := by
      rw [UScalar.lt_equiv]; simp only [show (4#usize).val = 4 from rfl]; omega
    simp [hlt, h, core.option.Option.is_none]
    rw [dns_message.Pieces.next_loop]
    simp [core.option.Option.is_none]
  have hP : ({ P with header := none } : dns_message.Pieces) = P := by cases P; simp_all
  unfold dns_message.Pieces.next
  rw [hh, Library.option_take]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [hP, hl]
  simp

theorem advance_ok_of_next (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P : dns_message.Pieces)
    (hh : P.header = none) (hs : P.section.val < 4) (v : _)
    (h : dns_message.Pieces.next P qs an ns ar bytes ch = ok v) :
    ∃ r P1, dns_message.Pieces.advance P qs an ns ar bytes ch = ok (r, P1) := by
  have hP : ({ P with header := none } : dns_message.Pieces) = P := by cases P; simp_all
  unfold dns_message.Pieces.next at h
  rw [hh, Library.option_take] at h
  simp only [Aeneas.Std.uncurry_apply_pair, hP] at h
  obtain ⟨t, ht, -⟩ := bind_inv _ _ _ h
  rw [dns_message.Pieces.next_loop] at ht
  have hlt : P.section < 4#usize := by
    rw [UScalar.lt_equiv]; simp only [show (4#usize).val = 4 from rfl]; omega
  simp only [core.option.Option.is_none, Option.isNone_none, hlt, ↓reduceIte] at ht
  obtain ⟨⟨r, P1⟩, ha, -⟩ := bind_inv _ _ _ ht
  exact ⟨r, P1, ha⟩

theorem name_ok_of_next (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P : dns_message.Pieces)
    (hp : P.part = .Names) (hh : P.header = none) (hs : P.section.val < 4) (v : _)
    (h : dns_message.Pieces.next P qs an ns ar bytes ch = ok v) :
    ∃ r P1, dns_message.Pieces.name P bytes ch .Names = ok (r, P1) := by
  obtain ⟨r', P1', ha⟩ := advance_ok_of_next qs an ns ar bytes ch P hh hs v h
  unfold dns_message.Pieces.advance at ha
  simp only [hp] at ha
  obtain ⟨⟨r, P1⟩, hn, -⟩ := bind_inv _ _ _ ha
  exact ⟨r, P1, hn⟩

/-- The state after a record's or question's owner is set (`Pieces::advance`
at `Part::Start`). -/
abbrev ownerSt (P : dns_message.Pieces) (r : dns_message.Record) : dns_message.Pieces :=
  { P with part := .Owner, cursor := freshCur r.name.wire.start r.name.wire.end, record := r }

/-- The state after the fixed fields of a record: its RDATA's names next. -/
abbrev recPrefix (P : dns_message.Pieces) (w : dns_message.Walk) : dns_message.Pieces :=
  { P with part := .Prefix, names_at := w.names, names := w.count }

/-- The state after the octets before the name fields: the name fields follow
when there are some, the tail otherwise. -/
abbrev prefSt (P : dns_message.Pieces) : dns_message.Pieces :=
  { P with part := (if P.names = 0#u8 then .Tail else .Names), cursor := freshCur P.names_at P.record.data.end }

private theorem u8_sat_one_next (x : U8) : (core.num.U8.saturating_sub x 1#u8).val = x.val - 1 := by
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

theorem advance_start (P : dns_message.Pieces) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (r : dns_message.Record) (hp : P.part = .Start)
    (he : dns_message.Pieces.entry P qs an ns ar = ok (some r)) :
    dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok none, ownerSt P r) := by
  unfold dns_message.Pieces.advance
  simp [hp, he, ownerSt, DnsEncName.cursor_new_eq]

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

theorem advance_prefix (P : dns_message.Pieces) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (hp : P.part = .Prefix) :
    dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok
      (if P.record.data.start < P.names_at then
        some (.Bytes { start := P.record.data.start, «end» := P.names_at }) else none),
      prefSt P) := by
  unfold dns_message.Pieces.advance
  by_cases hA : P.record.data.start < P.names_at <;> by_cases hB : P.names = 0#u8 <;>
    simp [hp, prefSt, hA, hB, dns_message.nonempty, DnsEncName.cursor_new_eq, freshCur]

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

theorem adv_names_last (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P : dns_message.Pieces)
    (hp : P.part = .Names) (hd : P.cursor.done = true) (h1 : P.names.val = 1) :
    ∃ P2 : dns_message.Pieces,
      dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok none, P2) ∧
      P2.part = .Tail ∧ P2.cursor = P.cursor ∧ P2.section = P.section ∧
      P2.index = P.index ∧ P2.header = P.header ∧ P2.record = P.record := by
  have hn : core.num.U8.saturating_sub P.names 1#u8 = 0#u8 :=
    UScalar.eq_of_val_eq (by rw [u8_sat_one_next, h1]; rfl)
  refine ⟨{ P with part := .Tail, names := core.num.U8.saturating_sub P.names 1#u8 },
    ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold dns_message.Pieces.advance
  simp only [hp]
  rw [DnsEncName.pieces_name_after P bytes ch .Names P.cursor rfl hd]
  simp [hn, lift, bind_ok, Library.result_branch_ok, DnsEncName.cursor_new_eq]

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
    rw [u8_sat_one_next] at h3
    have h0 : (0#u8).val = 0 := rfl
    omega
  refine ⟨{ P with cursor := freshCur P.cursor.end P.record.data.end, names := core.num.U8.saturating_sub P.names 1#u8 }, ?_, hp, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · unfold dns_message.Pieces.advance
    simp only [hp]
    rw [DnsEncName.pieces_name_after P bytes ch .Names P.cursor rfl hd]
    simp [hne, lift, bind_ok, Library.result_branch_ok, DnsEncName.cursor_new_eq]
  · show (core.num.U8.saturating_sub P.names 1#u8).val = P.names.val - 1
    exact u8_sat_one_next _

theorem advance_names (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P : dns_message.Pieces) (hp : P.part = .Names)
    (r : core.result.Result (Option dns_message.Piece) dns_message.Error) (P1 : dns_message.Pieces)
    (h : dns_message.Pieces.name P bytes ch .Names = ok (r, P1)) :
    (∀ x, r = .Ok (some x) →
      dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok (some x), P1)) ∧
    (∀ e, r = .Err e → ∃ e', dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Err e', P1)) := by
  refine ⟨fun x hx => ?_, fun e he => ?_⟩
  · subst hx
    unfold dns_message.Pieces.advance
    simp only [hp]
    rw [h]
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_none]
  · subst he
    unfold dns_message.Pieces.advance
    simp only [hp]
    rw [h]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- `Pieces::advance` at a record's fixed fields: the walk passed and its
size fits RDLENGTH, and the piece is the fixed fields; or an error. -/
theorem fixed_inv (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P : dns_message.Pieces)
    (hp : P.part = .Fixed) (hsec : P.section ≠ 0#usize)
    (r : core.result.Result (Option dns_message.Piece) dns_message.Error) (P1 : dns_message.Pieces)
    (h : dns_message.Pieces.advance P qs an ns ar bytes ch = ok (r, P1)) :
    (∃ e, r = .Err e) ∨ ∃ w : dns_message.Walk,
      dns_message.rdata_walk P.record bytes ch = ok (.Ok w) ∧ w.size.val < 2 ^ 16 ∧
      r = .Ok (some (.Record P.record.kind P.record.class P.record.ttl ⟨BitVec.ofNat _ w.size.val⟩)) ∧
      P1 = recPrefix P w := by
  unfold dns_message.Pieces.advance at h
  simp only [hp] at h
  unfold dns_message.Pieces.fixed_piece at h
  simp only [hsec, ↓reduceIte] at h
  obtain ⟨rw, hrw, h⟩ := bind_inv _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_inv _ _ _ h
  cases rw with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨r1, hr1, h⟩ := bind_inv _ _ _ h
    obtain ⟨e', rfl⟩ := residual_err _ _ hr1
    simp only [ok.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨e', h.1.symm⟩
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨i, hi, h⟩ := bind_inv _ _ _ h
    simp only [lift, ok.injEq] at hi
    subst hi
    have hiv : (core.convert.num.FromUsizeU16.from core.num.U16.MAX).val = 65535 := by
      rw [core.convert.num.FromUsizeU16.from_val_eq]; rfl
    split at h
    · simp only [ok.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨_, h.1.symm⟩
    · rename_i hgt
      have hsz : w.size.val < 2 ^ 16 := by
        rw [gt_iff_lt, UScalar.lt_equiv, hiv] at hgt; omega
      obtain ⟨i1, hi1, h⟩ := bind_inv _ _ _ h
      simp only [lift, ok.injEq] at hi1
      subst hi1
      simp only [ok.injEq, Prod.mk.injEq] at h
      have hc : UScalar.cast .U16 w.size = ⟨BitVec.ofNat _ w.size.val⟩ :=
        UScalar.eq_of_val_eq (by
          rw [UScalar.cast_val_eq]
          show w.size.val % 2 ^ 16 = (BitVec.ofNat 16 w.size.val).toNat
          rw [BitVec.toNat_ofNat])
      refine Or.inr ⟨w, hrw, hsz, ?_, h.2.symm⟩
      rw [← h.1, hc]

end DnsEncEmit
