import DnsEncEmitDefs
import DnsEncEmitCopy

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

/-- A bind of a `Result` that is `ok` gives its first step `ok`. -/
theorem bind_inv {α β : Type} (x : Result α) (f : α → Result β) (y : β)
    (h : (x >>= f) = ok y) : ∃ v, x = ok v ∧ f v = ok y := by
  cases x with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem fin_hdr (P P1 : dns_message.Pieces) (h : dns_message.Pieces.finished P = ok P1) :
    P1.header = P.header := by
  unfold dns_message.Pieces.finished at h
  obtain ⟨i, -, h⟩ := bind_inv _ _ _ h
  simp only [Result.ok.injEq] at h
  subst h
  rfl

theorem name_hdr (P : dns_message.Pieces) (bytes : Slice U8) (ch : dns_message.Chains)
    (t : dns_message.Part) (r : core.result.Result (Option dns_message.Piece) dns_message.Error)
    (P1 : dns_message.Pieces) (h : dns_message.Pieces.name P bytes ch t = ok (r, P1)) :
    P1.header = P.header := by
  unfold dns_message.Pieces.name at h
  obtain ⟨⟨a, c⟩, -, h⟩ := bind_inv _ _ _ h
  obtain ⟨cf, -, h⟩ := bind_inv _ _ _ h
  cases cf with
  | Continue val =>
    cases val with
    | none =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rfl
    | some first =>
      obtain ⟨⟨r1, c1⟩, -, h⟩ := bind_inv _ _ _ h
      change ok _ = ok _ at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rfl
  | Break residual =>
    obtain ⟨r1, -, h⟩ := bind_inv _ _ _ h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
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

end DnsEncEmit
