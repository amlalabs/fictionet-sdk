import FictionetEngineDns
import Library
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Lib.Bind

/-! # `Message::label_is`, the one place proofs read it

`label_is` compares the label at `here` in the message with the label at
`mine` in `name`'s wire under comparison mode `case` (`Case::Folded` for
RFC 1035 section 2.3.3 / RFC 4343 section 3, or `Case::Exact` for exact-case
echo): false when `mine` is past the name, or the two length octets differ;
else the walk `LabelWalk` over the label's octets, each mapped with
`message::compared` (our octet `0` past the 255-octet wire). `label_is_effect`
is the only proof that reads `message.Message.label_is` or
`message.Message.label_is_loop`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

/-- Our octet at `pos` of the wire, mapped under `case`: `0` past the wire's
255 octets. -/
inductive Ours (wire : Array Std.U8 255#usize) (case : message.Case) (pos : Std.Usize) :
    Std.U8 → Prop
  | inside {w o : Std.U8} (lt : pos.val < 255) (read : wire.val[pos.val]? = some w)
      (cmp : message.compared w case = ok o) : Ours wire case pos o
  | outside (ge : 255 ≤ pos.val) : Ours wire case pos 0#u8

private theorem ours_iff (wire : Array Std.U8 255#usize) (case : message.Case)
    (pos : Std.Usize) (o : Std.U8) :
    (if pos < 255#usize then
        (do let w ← Array.index_usize wire pos; message.compared w case)
      else ok 0#u8) = ok o ↔ Ours wire case pos o := by
  by_cases h : pos < 255#usize
  · simp only [h, ↓reduceIte, Library.bind_eq_ok, array_index_iff]
    have hlt : pos.val < 255 := by scalar_tac
    constructor
    · rintro ⟨w, hw, hf⟩
      exact .inside hlt hw hf
    · intro w
      match w with
      | .inside (read := read) (cmp := cmp) .. => exact ⟨_, read, cmp⟩
      | .outside (ge := ge) => omega
  · simp only [h, ↓reduceIte, ok.injEq]
    have hge : 255 ≤ pos.val := by scalar_tac
    constructor
    · intro e; subst e; exact .outside hge
    · intro w
      match w with
      | .inside (lt := lt) .. => omega
      | .outside .. => rfl

/-- The walk of `label_is` over a label of `tag` octets from octet `k`:
theirs at `here + k` and ours at `mine + k`, both mapped under `case`. -/
inductive LabelWalk (bytes : Slice Std.U8) (here : Std.Usize) (wire : Array Std.U8 255#usize)
    (mine : Std.Usize) (case : message.Case) (tag : Std.U8) : Std.Usize → Bool → Prop
  /-- Past the label: every octet matched. -/
  | done {k : Std.Usize} (past : tag.val < k.val) : LabelWalk bytes here wire mine case tag k true
  /-- Octet `k` differs. -/
  | differ {k theirsAt oursAt : Std.Usize} {b theirs ours : Std.U8} (inside : k.val ≤ tag.val)
      (atTheirs : theirsAt.val = here.val + k.val) (read : message.octet bytes theirsAt = ok b)
      (cmpTheirs : message.compared b case = ok theirs)
      (atOurs : oursAt.val = mine.val + k.val) (readOurs : Ours wire case oursAt ours)
      (ne : theirs ≠ ours) : LabelWalk bytes here wire mine case tag k false
  /-- Octet `k` matches: the walk goes on at `k + 1`. -/
  | same {k next theirsAt oursAt : Std.Usize} {b theirs : Std.U8} {r : Bool}
      (inside : k.val ≤ tag.val)
      (atTheirs : theirsAt.val = here.val + k.val) (read : message.octet bytes theirsAt = ok b)
      (cmpTheirs : message.compared b case = ok theirs)
      (atOurs : oursAt.val = mine.val + k.val) (readOurs : Ours wire case oursAt theirs)
      (succ : next.val = k.val + 1) (rest : LabelWalk bytes here wire mine case tag next r) :
      LabelWalk bytes here wire mine case tag k r

private theorem loop_iff (here : Std.Usize) (wire : Array Std.U8 255#usize) (mine : Std.Usize)
    (case : message.Case) (bytes : Slice Std.U8) (tag : Std.U8) :
    ∀ (n : Nat) (k : Std.Usize), tag.val + 1 - k.val = n → ∀ r,
      message.Message.label_is_loop here wire mine case bytes tag k = ok r ↔
        LabelWalk bytes here wire mine case tag k r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k hn r
  unfold message.Message.label_is_loop
  simp only [lift, bind_ok]
  by_cases hle : k <= UScalar.cast .Usize tag
  · have hk : k.val ≤ tag.val := by scalar_tac
    simp only [hle, ↓reduceIte]
    constructor
    · intro e
      obtain ⟨theirsAt, hta, e⟩ := Library.bind_eq_ok.mp e
      obtain ⟨b, hb, e⟩ := Library.bind_eq_ok.mp e
      obtain ⟨theirs, hth, e⟩ := Library.bind_eq_ok.mp e
      obtain ⟨oursAt, hoa, e⟩ := Library.bind_eq_ok.mp e
      obtain ⟨ours, hours, e⟩ := Library.bind_eq_ok.mp e
      have hO := (ours_iff wire case oursAt ours).mp hours
      by_cases hne : theirs = ours
      · subst hne
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at e
        obtain ⟨next, hnext, e⟩ := Library.bind_eq_ok.mp e
        exact .same hk ((Library.add_iff _ _ _).mp hta) hb hth ((Library.add_iff _ _ _).mp hoa) hO
          (by simpa using (Library.add_iff _ _ _).mp hnext)
          ((ih (tag.val + 1 - next.val) (by have := (Library.add_iff _ _ _).mp hnext; scalar_tac)
            next rfl r).mp e)
      · have hb' : (theirs != ours) = true := by simp [bne, hne]
        simp only [hb', ↓reduceIte, ok.injEq] at e
        subst e
        exact .differ hk ((Library.add_iff _ _ _).mp hta) hb hth ((Library.add_iff _ _ _).mp hoa)
          hO hne
    · intro w
      match w with
      | .done (past := past) => omega
      | .differ (atTheirs := atTheirs) (read := read) (cmpTheirs := cmpTheirs)
          (atOurs := atOurs) (readOurs := readOurs) (ne := ne) .. =>
        have hb' := bne_iff_ne.mpr ne
        rw [Library.bind_eq_ok]
        refine ⟨_, (Library.add_iff _ _ _).mpr atTheirs, ?_⟩
        rw [read, bind_ok, cmpTheirs, bind_ok, Library.bind_eq_ok]
        refine ⟨_, (Library.add_iff _ _ _).mpr atOurs, ?_⟩
        rw [Library.bind_eq_ok]
        refine ⟨_, (ours_iff _ _ _ _).mpr readOurs, ?_⟩
        simp only [hb', ↓reduceIte]
      | .same (next := next) (atTheirs := atTheirs) (read := read) (cmpTheirs := cmpTheirs)
          (atOurs := atOurs) (readOurs := readOurs) (succ := succ) (rest := rest) .. =>
        rw [Library.bind_eq_ok]
        refine ⟨_, (Library.add_iff _ _ _).mpr atTheirs, ?_⟩
        rw [read, bind_ok, cmpTheirs, bind_ok, Library.bind_eq_ok]
        refine ⟨_, (Library.add_iff _ _ _).mpr atOurs, ?_⟩
        rw [Library.bind_eq_ok]
        refine ⟨_, (ours_iff _ _ _ _).mpr readOurs, ?_⟩
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Library.bind_eq_ok]
        exact ⟨next, (Library.add_iff _ _ _).mpr (by simpa using succ),
          (ih (tag.val + 1 - next.val) (by scalar_tac) next rfl r).mpr rest⟩
  · have hk : tag.val < k.val := by scalar_tac
    simp only [hle, ↓reduceIte, ok.injEq]
    constructor
    · intro e; subst e; exact .done hk
    · intro w
      match w with
      | .done .. => rfl
      | .differ (inside := inside) .. => omega
      | .same (inside := inside) .. => omega

/-- What `label_is` answers. -/
inductive LabelIs (inst : message.Octets B) (self : message.Message B R) (here : Std.Usize)
    (nm : names.Name) (mine : Std.Usize) (case : message.Case) : Bool → Prop
  /-- `mine` is at or past the end of our name. -/
  | short {bytes : Slice Std.U8} (octets : inst.octets self.octets = ok bytes)
      (past : nm.len.val ≤ mine.val) : LabelIs inst self here nm mine case false
  /-- The two length octets differ. -/
  | otherLength {bytes : Slice Std.U8} {tag w : Std.U8}
      (octets : inst.octets self.octets = ok bytes) (inside : mine.val < nm.len.val)
      (read : message.octet bytes here = ok tag) (ours : nm.wire.val[mine.val]? = some w)
      (ne : w ≠ tag) : LabelIs inst self here nm mine case false
  /-- The same length octet `tag`: the walk over the label's octets answers. -/
  | walk {bytes : Slice Std.U8} {tag : Std.U8} {r : Bool}
      (octets : inst.octets self.octets = ok bytes) (inside : mine.val < nm.len.val)
      (read : message.octet bytes here = ok tag) (ours : nm.wire.val[mine.val]? = some tag)
      (labelWalk : LabelWalk bytes here nm.wire mine case tag 1#usize r) :
      LabelIs inst self here nm mine case r

/-- The effect lemma of `Message::label_is`. -/
theorem label_is_effect (inst : message.Octets B) (self : message.Message B R)
    (here : Std.Usize) (nm : names.Name) (mine : Std.Usize) (case : message.Case) (r : Bool) :
    message.Message.label_is inst self here nm mine case = ok r ↔
      LabelIs inst self here nm mine case r := by
  unfold message.Message.label_is
  simp only [lift, bind_ok]
  constructor
  · intro e
    obtain ⟨bytes, hb, e⟩ := Library.bind_eq_ok.mp e
    by_cases hge : mine >= UScalar.cast .Usize nm.len
    · simp only [hge, ↓reduceIte, ok.injEq] at e
      subst e
      exact .short hb (by scalar_tac)
    · simp only [hge, ↓reduceIte] at e
      have hin : mine.val < nm.len.val := by scalar_tac
      obtain ⟨tag, ht, e⟩ := Library.bind_eq_ok.mp e
      obtain ⟨w, hw, e⟩ := Library.bind_eq_ok.mp e
      have hw' := (array_index_iff _ _ _).mp hw
      by_cases hne : w = tag
      · subst hne
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at e
        exact .walk hb hin ht hw' ((loop_iff here nm.wire mine case bytes w _ _ rfl r).mp e)
      · have hb' : (w != tag) = true := by simp [bne, hne]
        simp only [hb', ↓reduceIte, ok.injEq] at e
        subst e
        exact .otherLength hb hin ht hw' hne
  · intro run
    match run with
    | .short (octets := octets) (past := past) .. =>
      have hge : mine >= UScalar.cast .Usize nm.len := by scalar_tac
      rw [octets, bind_ok]
      simp only [hge, ↓reduceIte]
    | .otherLength (octets := octets) (inside := inside) (read := read) (ours := ours)
        (ne := ne) .. =>
      have hge : ¬ mine >= UScalar.cast .Usize nm.len := by scalar_tac
      have hb' := bne_iff_ne.mpr ne
      rw [octets, bind_ok]
      simp only [hge, ↓reduceIte, read, bind_ok, (array_index_iff _ _ _).mpr ours, hb']
    | .walk (octets := octets) (inside := inside) (read := read) (ours := ours)
        (labelWalk := labelWalk) .. =>
      have hge : ¬ mine >= UScalar.cast .Usize nm.len := by scalar_tac
      rw [octets, bind_ok]
      simp only [hge, ↓reduceIte, read, bind_ok, (array_index_iff _ _ _).mpr ours, bne_self_eq_false,
        Bool.false_eq_true]
      exact (loop_iff here nm.wire mine case _ _ _ _ rfl r).mpr labelWalk

end DnsEffect.Message
