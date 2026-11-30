import FictionetProtoIp
import IpCodecWire
import Ip.Facts.ProtoSpec
import Ip.Facts.Receive4
import Ipv4Options

/-! # The IPv4 options area, octet by octet, against RFC 791 3.1

A walk over an options area left to right (`orun`), and its agreement with
the spec's framing (`frameIpv4Options`, `frame_iff`); the shapes of the
errors the framing and one option's rules give (`frame_error_shape`,
`content_shape`); and the octets of translated bytes as the spec reads them.
`Ipv4Encode` and `Ipv4Decode` build on them. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

namespace Ipv4HeaderRfc

/-! ## The options area, octet by octet

The reader walks the options area left to right; the spec frames it
recursively (`frameIpv4Options`). The walk, with the count of octets of the
area still to come, and its agreement with the framing. -/

/-- Where the walk is: after End of Option List (`padding`), after a
multi-octet option's type (`pending`), or inside an option's data (`left`
octets of it still to come). -/
structure OSt where
  padding : Bool
  pending : Bool
  left : Nat
  deriving DecidableEq

def normal : OSt := ⟨false, false, 0⟩

/-- One octet `x` of the area, with `rem` octets of the area after it. -/
def ostep (σ : OSt) (x rem : Nat) : Option OSt :=
  if σ.padding then (if x = 0 then some σ else none)
  else if σ.pending then
    (if x < 2 then none else if x - 2 > rem then none else some ⟨false, false, x - 2⟩)
  else if 0 < σ.left then some ⟨false, false, σ.left - 1⟩
  else if x = 0 then some ⟨true, false, 0⟩
  else if x = 1 then some σ
  else some ⟨false, true, 0⟩

/-- The walk over `l`, with `n` octets of the area from the start of `l`. -/
def orun : OSt → List Nat → Nat → Option OSt
  | σ, [], _ => some σ
  | σ, x :: l, n => (ostep σ x (n - 1)).bind (fun τ => orun τ l (n - 1))

def Clean (σ : OSt) : Prop := σ.pending = false ∧ σ.left = 0

theorem orun_append (σ : OSt) (l₁ l₂ : List Nat) (n : Nat) :
    orun σ (l₁ ++ l₂) n = (orun σ l₁ n).bind (fun τ => orun τ l₂ (n - l₁.length)) := by
  induction l₁ generalizing σ n with
  | nil => simp [orun]
  | cons x l ih =>
    simp only [List.cons_append, orun, List.length_cons]
    cases ostep σ x (n - 1) with
    | none => rfl
    | some τ =>
      simp only [Option.bind_some, ih]
      congr 1
      funext ρ
      congr 1
      omega

/-- After End of Option List: every octet must be zero. -/
theorem orun_padding (l : List Nat) (n : Nat) :
    orun ⟨true, false, 0⟩ l n = if l.all (· = 0) then some ⟨true, false, 0⟩ else none := by
  induction l generalizing n with
  | nil => simp [orun]
  | cons x l ih =>
    simp only [orun, ostep, ↓reduceIte, List.all_cons]
    by_cases hx : x = 0
    · simp [hx, ih]
    · simp [hx]

/-- Inside an option's data. -/
theorem orun_left (k : Nat) (l : List Nat) (n : Nat) (hk : k ≤ l.length) :
    orun ⟨false, false, k⟩ l n = orun normal (l.drop k) (n - k) := by
  induction k generalizing l n with
  | zero => rfl
  | succ k ih =>
    match l, hk with
    | x :: l, hk =>
      simp only [orun, ostep, Bool.false_eq_true, ↓reduceIte, Nat.zero_lt_succ,
        Nat.add_sub_cancel, Option.bind_some, List.drop_succ_cons]
      rw [ih l (n - 1) (by simp at hk; omega)]
      congr 1
      omega

theorem orun_left_short (k : Nat) (l : List Nat) (n : Nat) (hk : l.length < k) :
    ∃ τ, orun ⟨false, false, k⟩ l n = some τ ∧ ¬ Clean τ := by
  induction l generalizing k n with
  | nil => exact ⟨_, rfl, fun h => by simp [Clean] at h; omega⟩
  | cons x l ih =>
    simp only [List.length_cons] at hk
    simp only [orun, ostep, Bool.false_eq_true, ↓reduceIte, show 0 < k by omega,
      Option.bind_some]
    exact ih (k - 1) (n - 1) (by omega)

/-- The octets of the prelude's bytes. -/
def nats (l : Bytes) : List Nat := l.map UInt8.toNat

/-- The walk from the start of an area that runs to its end agrees with the
spec's framing: it ends in a clean state exactly when the framing finds no
error and the padding is zero. -/
theorem frame_iff (l : Bytes) (pos : Nat) :
    (∃ τ, orun normal (nats l) l.length = some τ ∧ Clean τ) ↔
      ((frameIpv4Options pos l).error = none ∧
        ∀ k, k < (frameIpv4Options pos l).padding.length →
          byteAt (frameIpv4Options pos l).padding k = 0) := by
  induction h : l.length using Nat.strong_induction_on generalizing l pos with
  | _ n ih =>
    match l with
    | [] =>
      simp at h
      subst h
      rw [frameIpv4Options.eq_def]
      exact ⟨fun _ => ⟨rfl, fun k hk => by simp at hk⟩, fun _ => ⟨normal, rfl, rfl, rfl⟩⟩
    | t :: rest =>
      have hn : n = rest.length + 1 := by simp at h; omega
      subst hn
      rw [frameIpv4Options.eq_def]
      by_cases t0 : t.toNat = 0
      · simp only [t0, ↓reduceIte]
        simp only [nats, List.map_cons, orun, Nat.add_sub_cancel, ostep, normal,
          Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl, t0, Option.bind_some, orun_padding]
        constructor
        · rintro ⟨τ, hτ, -⟩
          refine ⟨trivial, fun k hk => ?_⟩
          split at hτ
          · rename_i hall
            simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq, forall_exists_index,
              and_imp, forall_apply_eq_imp_iff₂] at hall
            simp [byteAt, List.getElem?_eq_getElem hk, hall _ (List.getElem_mem hk)]
          · cases hτ
        · rintro ⟨-, hz⟩
          refine ⟨⟨true, false, 0⟩, ?_, ⟨rfl, rfl⟩⟩
          have hall : (rest.map UInt8.toNat).all (· = 0) = true := by
            simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq, forall_exists_index,
              and_imp, forall_apply_eq_imp_iff₂]
            intro x hx
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
            have := hz k hk
            simpa [byteAt, List.getElem?_eq_getElem hk] using this
          simp [hall]
      by_cases t1 : t.toNat = 1
      · simp only [t1, ↓reduceIte]
        simp only [nats, List.map_cons, orun, Nat.add_sub_cancel, ostep, normal,
          Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl, t1]
        exact ih rest.length (by omega) rest (pos + 1) rfl
      · simp only [t0, t1, ↓reduceIte]
        match rest with
        | [] =>
          simp [nats, orun, ostep, normal, t0, t1, Clean]
        | len :: data =>
          by_cases bad : len.toNat < 2 ∨ len.toNat - 2 > data.length
          · simp only [bad, ↓reduceIte]
            simp only [reduceCtorEq, false_and, iff_false]
            rintro ⟨τ, hτ, -⟩
            simp only [nats, List.map_cons, orun, List.length_cons, Nat.add_sub_cancel, ostep,
              normal, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl, t0, t1, Option.bind_some] at hτ
            rcases bad with b | b
            · simp [b] at hτ
            · by_cases b2 : len.toNat < 2
              · simp [b2] at hτ
              · simp [b2, show len.toNat - 2 > data.length from b] at hτ
          · simp only [bad, ↓reduceIte]
            simp only [not_or, not_lt] at bad
            have step2 : orun normal (nats (t :: len :: data)) (data.length + 1 + 1) =
                orun ⟨false, false, len.toNat - 2⟩ (nats data) data.length := by
              simp only [nats, List.map_cons, orun, ostep, normal, Bool.false_eq_true, ↓reduceIte,
                Nat.lt_irrefl, t0, t1, Option.bind_some, Nat.add_sub_cancel]
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]
              simp
            simp only [List.length_cons] at step2 ⊢
            rw [step2, orun_left _ _ _ (by simp [nats]; omega)]
            have := ih (data.drop (len.toNat - 2)).length (by simp; omega)
              (data.drop (len.toNat - 2)) (pos + len.toNat) rfl
            simp only [nats, List.map_drop, List.length_drop] at this ⊢
            simpa using this

/-! ## The spec's reading of the octets -/

local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

theorem byteAt_w (m : List U8) (i : Nat) (h : i < m.length) : byteAt (wire m) i = m[i]!.val := by
  simp [byteAt, List.getElem?_eq_getElem h, getElem!_pos m i h]

theorem len_w (m : List U8) : (wire m).length = m.length := by simp

theorem cv_w (m : List U8) (L : Nat) :
    ChecksumVerifies ((wire m).take L) ↔ ChecksumVerifies (wire (m.take L)) := by
  rw [List.map_take]

/-- Framing stops only on a missing or a bad option length. -/
theorem frame_error_shape (pos : Nat) (l : Bytes) :
    ∀ e, (frameIpv4Options pos l).error = some e →
      ∃ p, e = .optionNoLength p ∨ e = .optionBadLength p := by
  induction pos, l using frameIpv4Options.induct with
  | case1 pos => intro e h; simp [frameIpv4Options] at h
  | case2 pos t rest h0 =>
    intro e h; rw [frameIpv4Options.eq_def] at h; simp only [h0, ↓reduceIte] at h; cases h
  | case3 pos t rest h0 h1 ih =>
    intro e h; rw [frameIpv4Options.eq_def] at h; simp only [h1, ↓reduceIte] at h
    exact ih e h
  | case4 pos t h0 h1 =>
    intro e h; rw [frameIpv4Options.eq_def] at h; simp only [h0, h1, ↓reduceIte] at h
    cases h; exact ⟨pos, Or.inl rfl⟩
  | case5 pos t h0 h1 len data bad =>
    intro e h; rw [frameIpv4Options.eq_def] at h; simp only [h0, h1, bad, ↓reduceIte] at h
    cases h; exact ⟨pos + 1, Or.inr rfl⟩
  | case6 pos t h0 h1 len data good ih =>
    intro e h; rw [frameIpv4Options.eq_def] at h; simp only [h0, h1, good, ↓reduceIte] at h
    exact ih e h

def contentKind : Ipv4Error → Bool
  | .optionBadLength _ | .optionBadPointer _ | .optionBadFlag _ | .optionNoRoom _ => true
  | _ => false

/-- An option breaks a rule of its definition only with a bad length, a bad
pointer, a bad flag or no room for an entry. -/
theorem content_shape (pos : Nat) (r : RawOption) (s : Bool) (e : Ipv4Error)
    (h : e ∈ ipv4OptionErrors pos r s) :
    ∃ p, e = .optionBadLength p ∨ e = .optionBadPointer p ∨ e = .optionBadFlag p ∨
      e = .optionNoRoom p := by
  have all : (ipv4OptionErrors pos r s).all contentKind = true := by
    unfold ipv4OptionErrors
    split
    · rfl
    · split_ifs <;> (try simp only [List.all_append]) <;> (try split_ifs) <;> simp [contentKind]
  have k := List.all_eq_true.mp all e h
  cases e <;> simp [contentKind] at k <;> simp

end Ipv4HeaderRfc
