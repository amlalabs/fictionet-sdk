import FictionetProtoDns
import FictionetProtoDnsPz
import Library
import Dns.Facts.ProtoSpec
import DnsEncWalkDefs

/-! # What `WriteMessage` writes: pieces

`WriteMessage::emit` writes the message as a run of pieces (`Piece`):
the header, the TYPE and CLASS of a question, the fixed fields of a
record, and spans of the caller's octets (names, label by label, and the
octets of RDATA outside them). `Pieces::next` gives them one after
another, each through some moves of `Pieces::advance` that give no piece
(a change of part or section). `pieceOcts` is what a piece stands for, as
the spec's octets; `Adv` is a run of `advance` moves giving these pieces. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncEmit

open DnsEncWalk

/-- The octets a piece stands for. -/
def pieceOcts (bytes : Slice U8) : dns_message.Piece → Dns.Bytes
  | .Header h => (dns_message.Header.bytes h).map (fun b : U8 => UInt8.ofBitVec b.bv)
  | .Question k c => Dns.beBytes 2 k.val ++ Dns.beBytes 2 c.val
  | .Record k c ttl len =>
    Dns.beBytes 2 k.val ++ Dns.beBytes 2 c.val ++ Dns.beBytes 4 ttl.val ++ Dns.beBytes 2 len.val
  | .Bytes sp => Dns.slice (spec bytes) sp.start.val (sp.end.val - sp.start.val)

/-- A piece `Piece::copy` can write whole: a span inside `bytes`. -/
def PieceOk (bytes : Slice U8) : dns_message.Piece → Prop
  | .Bytes sp => sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ bytes.length
  | _ => True

/-- The octets of data that the fixed fields of a record announce. -/
def announced : dns_message.Piece → Nat
  | .Record _ _ _ len => len.val
  | _ => 0

/-- Pieces that can each be written whole, and that give the data their records announce. -/
structure Whole (bytes : Slice U8) (ps : List dns_message.Piece) : Prop where
  ok : ∀ x ∈ ps, PieceOk bytes x
  given : (ps.map announced).sum ≤ (ps.flatMap (pieceOcts bytes)).length

theorem Whole.nil (bytes : Slice U8) : Whole bytes [] := ⟨by simp, by simp⟩

theorem Whole.append {bytes : Slice U8} {ps qs : List dns_message.Piece} (first : Whole bytes ps) (rest : Whole bytes qs) :
    Whole bytes (ps ++ qs) := by
  refine ⟨fun x hx => (List.mem_append.1 hx).elim (first.ok x) (rest.ok x), ?_⟩
  have := first.given
  have := rest.given
  simp only [List.map_append, List.sum_append, List.flatMap_append, List.length_append]
  omega

/-- A record: its name, its fixed fields, and spans of at least the octets these announce. -/
theorem Whole.record {bytes : Slice U8} {sp : fictionet_codec.parse.Span} {k c len : U16} {ttl : U32} {ps : List dns_message.Piece}
    (owner : PieceOk bytes (.Bytes sp)) (data : ∀ x ∈ ps, PieceOk bytes x ∧ announced x = 0)
    (long : len.val ≤ (ps.flatMap (pieceOcts bytes)).length) : Whole bytes (.Bytes sp :: .Record k c ttl len :: ps) := by
  have none' : (ps.map announced).sum = 0 := List.sum_eq_zero_iff.2 (by simpa using fun x hx => (data x hx).2)
  refine ⟨?_, ?_⟩
  · exact List.forall_mem_cons.2 ⟨owner, List.forall_mem_cons.2 ⟨trivial, fun x hx => (data x hx).1⟩⟩
  · simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, announced]
    omega

/-- Moves of `Pieces::advance` from `p` to `p2`, each from a section below
4, giving the pieces `ps` (moves giving no piece are skipped). -/
inductive Adv (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) :
    dns_message.Pieces → List dns_message.Piece → dns_message.Pieces → Prop
  | refl (p : dns_message.Pieces) : Adv qs an ns ar bytes ch p [] p
  | skip (p p1 p2 : dns_message.Pieces) (ps : List dns_message.Piece)
      (hs : p.section.val < 4)
      (h : dns_message.Pieces.advance p qs an ns ar bytes ch = ok (.Ok none, p1))
      (h' : Adv qs an ns ar bytes ch p1 ps p2) : Adv qs an ns ar bytes ch p ps p2
  | give (p p1 p2 : dns_message.Pieces) (x : dns_message.Piece) (ps : List dns_message.Piece)
      (hs : p.section.val < 4)
      (h : dns_message.Pieces.advance p qs an ns ar bytes ch = ok (.Ok (some x), p1))
      (h' : Adv qs an ns ar bytes ch p1 ps p2) : Adv qs an ns ar bytes ch p (x :: ps) p2

end DnsEncEmit

namespace DnsEncEmit

open DnsEncWalk

/-- `k` name fields in a row from `p`, each written in full (the spec reads
it with no table) inside `[p, e)`, the last ending at `q`. -/
inductive NamesSeq (bytes : Slice U8) (e : Nat) : Nat → Nat → Nat → Prop
  | nil (p : Nat) : NamesSeq bytes e 0 p p
  | cons (k p p1 q : Nat) (n : Dns.Name) (t : Dns.Table)
      (hd : Dns.decodeName (spec bytes) [] e p = .ok (n, p1, t))
      (h : NamesSeq bytes e k p1 q) : NamesSeq bytes e (k + 1) p q

/-- The cursor `Cursor::new x e`. -/
abbrev freshCur (x e : Usize) : dns_message.Cursor :=
  { «at» := x, start := x, limit := e, size := 0#usize, inline := true,
    «end» := x, done := false }

/-- Every `ok` result of `x` meets `P`. -/
def Ok {α : Type _} (x : Result α) (P : α → Prop) : Prop := ∀ a, x = ok a → P a

section
unseal Result

theorem returns_admissible {α : Type} (value : α) (property : Prop) :
    Lean.Order.admissible (fun call : Result α => call = ok value → property) := by
  intro chain isChain proved returns
  exact proved _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem (c := chain) (value := value) isChain
    returns) rfl

end

theorem Ok.admissible {α : Type} (P : α → Prop) :
    Lean.Order.admissible (fun call : Result α => Ok call P) := by
  apply Lean.Order.admissible_pi
  intro a
  exact returns_admissible a (P a)

theorem Ok.admissible1 {α : Sort _} {γ : Type} (P : α → γ → Prop) :
    Lean.Order.admissible (fun f : α → Result γ => ∀ a, Ok (f a) (P a)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply (fun a (call : Result γ) => Ok call (P a)) a
    (Ok.admissible (P a))

theorem Ok.admissible2 {α β : Sort _} {γ : Type} (P : α → β → γ → Prop) :
    Lean.Order.admissible (fun f : α → β → Result γ => ∀ a b, Ok (f a b) (P a b)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply (fun a (g : β → Result γ) => ∀ b, Ok (g b) (P a b)) a
    (Ok.admissible1 (P a))

theorem Ok.admissible3 {α β δ : Sort _} {γ : Type} (P : α → β → δ → γ → Prop) :
    Lean.Order.admissible (fun f : α → β → δ → Result γ => ∀ a b d, Ok (f a b d) (P a b d)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply (fun a (g : β → δ → Result γ) => ∀ b d, Ok (g b d) (P a b d))
    a (Ok.admissible2 (P a))

theorem Ok.admissible4 {α β δ ε : Sort _} {γ : Type} (P : α → β → δ → ε → γ → Prop) :
    Lean.Order.admissible
      (fun f : α → β → δ → ε → Result γ => ∀ a b d e, Ok (f a b d e) (P a b d e)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply
    (fun a (g : β → δ → ε → Result γ) => ∀ b d e, Ok (g b d e) (P a b d e)) a
    (Ok.admissible3 (P a))

theorem Ok.admissible5 {α β δ ε ζ : Sort _} {γ : Type} (P : α → β → δ → ε → ζ → γ → Prop) :
    Lean.Order.admissible
      (fun f : α → β → δ → ε → ζ → Result γ => ∀ a b d e z, Ok (f a b d e z) (P a b d e z)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply
    (fun a (g : β → δ → ε → ζ → Result γ) => ∀ b d e z, Ok (g b d e z) (P a b d e z)) a
    (Ok.admissible4 (P a))

/-- A bind of a `Result` that is `ok` gives its first step `ok`. -/
theorem bind_inv {α β : Type} (x : Result α) (f : α → Result β) (y : β)
    (h : (x >>= f) = ok y) : ∃ v, x = ok v ∧ f v = ok y := by
  cases x with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem sat_val (x y : Usize) :
    (core.num.Usize.saturating_add x y).val = min (x.val + y.val) Usize.max := by
  rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, Nat.min_comm]

theorem ord_usize_min_val (a b : Usize) :
    (core.cmp.impls.OrdUsize.min a b).val = min a.val b.val := by
  simp only [core.cmp.impls.OrdUsize.min]
  split <;> rename_i h
  · rw [UScalar.lt_equiv] at h; omega
  · rw [UScalar.lt_equiv] at h; omega

theorem residual_err {α : Type} (err : dns_message.Error) (r1 : core.result.Result α dns_message.Error)
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame dns_message.Error) (core.result.Result.Err err) = ok r1) :
    ∃ e, r1 = .Err e := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  obtain ⟨v, -, h⟩ := bind_inv _ _ _ h
  rw [ok.injEq] at h
  exact ⟨v, h.symm⟩

end DnsEncEmit
