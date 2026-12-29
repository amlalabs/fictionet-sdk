import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Names.ReadOctet

/-! # `names::Name::from_ascii`, the one place proofs read it

`from_ascii` writes the wire form of the name a text spells, label by label.
`Reads` is its walk over the text; `from_ascii_reads` is the only proof that
unfolds `names.Name.from_ascii` or its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Names

private theorem label_max_val : names.LABEL_MAX.val = 63 := by
  unfold names.LABEL_MAX; rfl

private theorem name_max_val : names.NAME_MAX.val = 255 := by
  unfold names.NAME_MAX; rfl

/-- The walk of `from_ascii` to the name `nm`, with `wire` written so far, the
length octet of the open label at `start` and its next octet at `stop`. -/
inductive Reads : Array U8 255#usize → Usize → Usize → names.Name → Prop
  /-- A dot closes the open label, which has octets. -/
  | dot {wire : Array U8 255#usize} {start stop next : Usize} {nm : names.Name}
      (some_ : stop.val ≠ start.val + 1) (step : next.val = stop.val + 1) (rest : Reads wire stop next nm) :
      Reads wire start stop nm
  /-- An octet goes into the open label, which has room, as has the name. -/
  | octet {wire grown : Array U8 255#usize} {start stop next : Usize} {nm : names.Name} {octet tag tag1 : U8}
      (short : stop.val - start.val ≤ 63) (room : stop.val + 1 < 255)
      (read : (wire.val.set stop.val octet)[start.val]? = some tag) (count : tag1.val = tag.val + 1)
      (write : grown.val = (wire.val.set stop.val octet).set start.val tag1)
      (step : next.val = stop.val + 1) (rest : Reads grown start next nm) : Reads wire start stop nm
  /-- The text ends in a label with octets: the root octet follows it. -/
  | label {wire : Array U8 255#usize} {start stop : Usize} {len : U8} (some_ : start.val + 1 < stop.val)
      (root : len.val = (UScalar.cast .U8 stop).val + 1) : Reads wire start stop { len, wire }
  /-- The text ends in a dot: the open label is the root. -/
  | root {wire : Array U8 255#usize} {start stop : Usize} (none_ : ¬ start.val + 1 < stop.val) :
      Reads wire start stop { len := UScalar.cast .U8 stop, wire }

private theorem from_ascii_loop_reads (text : Slice U8) :
    ∀ (left : Nat) (at_ : Usize) (wire : Array U8 255#usize) (start stop : Usize) (nm : names.Name),
      text.length - at_.val = left →
      names.Name.from_ascii_loop text wire start stop at_ = ok (.Ok nm) → Reads wire start stop nm := by
  intro left
  induction left using Nat.strong_induction_on with
  | _ left ih =>
  intro at_ wire start stop nm size run
  unfold names.Name.from_ascii_loop at run
  by_cases more : at_ < Slice.len text
  · simp only [more, ↓reduceIte] at run
    obtain ⟨c, -, run⟩ := Library.bind_eq_ok.mp run
    by_cases dot : c = 46#u8
    · simp only [dot, ↓reduceIte] at run
      obtain ⟨first, hfirst, run⟩ := Library.bind_eq_ok.mp run
      by_cases empty : stop = first
      · simp [empty] at run
      · simp only [empty, ↓reduceIte] at run
        obtain ⟨next, hnext, run⟩ := Library.bind_eq_ok.mp run
        obtain ⟨at1, hat1, run⟩ := Library.bind_eq_ok.mp run
        have := Library.add_val hfirst; have := Library.add_val hnext; have := Library.add_val hat1
        refine .dot (fun h => empty (UScalar.eq_of_val_eq ?_)) (by simp_all)
          (ih _ ?_ at1 wire stop next nm rfl run)
        · simp_all
        · simp at *; scalar_tac
    · simp only [dot, ↓reduceIte] at run
      obtain ⟨r, hread, run⟩ := Library.bind_eq_ok.mp run
      cases r with
      | Err e => simp at run
      | Ok p =>
        obtain ⟨octet, at1⟩ := p
        have forward := read_octet_forward hread
        simp only [] at run
        obtain ⟨size1, hsize1, run⟩ := Library.bind_eq_ok.mp run
        have := (usize_sub_iff _ _ _).mp hsize1
        by_cases long : size1 > names.LABEL_MAX
        · simp [long] at run
        · simp only [long, ↓reduceIte] at run
          obtain ⟨next, hnext, run⟩ := Library.bind_eq_ok.mp run
          have := Library.add_val hnext
          by_cases full : next >= names.NAME_MAX
          · simp [full] at run
          · simp only [full, ↓reduceIte] at run
            have := label_max_val; have := name_max_val
            obtain ⟨wire1, hwire1, run⟩ := Library.bind_eq_ok.mp run
            obtain ⟨tag, htag, run⟩ := Library.bind_eq_ok.mp run
            obtain ⟨tag1, htag1, run⟩ := Library.bind_eq_ok.mp run
            obtain ⟨grown, hgrown, run⟩ := Library.bind_eq_ok.mp run
            have inWire : stop.val < wire.val.length := by rw [wire.property]; scalar_tac
            obtain ⟨w1, hw1, hw1v⟩ := array_update_ok wire stop octet inWire
            rw [hwire1, ok.injEq] at hw1; subst hw1
            have startIn : start.val < wire1.val.length := by rw [wire1.property]; scalar_tac
            obtain ⟨w2, hw2, hw2v⟩ := array_update_ok wire1 start tag1 startIn
            rw [hgrown, ok.injEq] at hw2; subst hw2
            rw [hw1v] at hw2v
            exact .octet (by scalar_tac) (by simp at *; scalar_tac)
              (hw1v ▸ (array_index_iff wire1 start tag).mp htag) (by simpa using Library.add_val htag1) hw2v
              (by simp_all) (ih _ (by scalar_tac) at1 grown start next nm rfl run)
  · simp only [more, ↓reduceIte] at run
    obtain ⟨first, hfirst, run⟩ := Library.bind_eq_ok.mp run
    have := Library.add_val hfirst
    by_cases open_ : stop > first
    · simp only [open_, ↓reduceIte, lift, bind_ok] at run
      obtain ⟨len, hlen, run⟩ := Library.bind_eq_ok.mp run
      simp only [ok.injEq, core.result.Result.Ok.injEq] at run
      subst run
      exact .label (by simp at *; scalar_tac) (by simpa using Library.add_val hlen)
    · by_cases empty : start = 0#usize
      · simp [open_, empty] at run
      · simp only [open_, empty, ↓reduceIte, lift, bind_ok, ok.injEq, core.result.Result.Ok.injEq] at run
        subst run
        exact .root (by simp at *; scalar_tac)

/-- The effect lemma of `names::Name::from_ascii`. -/
theorem from_ascii_reads {text : Slice U8} {nm : names.Name}
    (run : names.Name.from_ascii text = ok (.Ok nm)) :
    Reads (Array.repeat 255#usize 0#u8) 0#usize 1#usize nm :=
  from_ascii_loop_reads text _ 0#usize _ 0#usize 1#usize nm rfl
    (by simpa only [names.Name.from_ascii] using run)

end DnsEffect.Names
