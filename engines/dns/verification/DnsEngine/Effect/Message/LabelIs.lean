import FictionetEngineDns

/-! # `Message::label_is`, the one place proofs read it

`label_is` compares the label at `here` in the message with the label at
`mine` in `name`'s wire, without ASCII case (RFC 1035 section 2.3.3, RFC
4343 section 3): false when `mine` is past the name, or the two length
octets differ; else the walk `LabelWalk` over the label's octets, each
folded with `fold_case` (our octet `0` past the 255-octet wire).
`label_is_effect` is the only proof that reads the function or its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]

private theorem add_iff (a b r : Std.Usize) : a + b = ok r ↔ r.val = a.val + b.val := by
  constructor
  · intro e
    have h := UScalar.add_equiv a b
    rw [e] at h
    simp at h
    exact h.2.1
  · intro e
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]

private theorem index_iff (a : Array Std.U8 255#usize) (i : Std.Usize) (t : Std.U8) :
    Array.index_usize a i = ok t ↔ a.val[i.val]? = some t := by
  unfold Array.index_usize
  simp only [Array.getElem?_Usize_eq]
  cases a.val[i.val]? with
  | none =>
    simp only [reduceCtorEq, iff_false]
    intro h
    have h1 : (ok t : Result Std.U8) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | some v => simp only [ok.injEq, Option.some.injEq]

/-- Our octet at `pos` of the wire, folded: `0` past the wire's 255 octets. -/
inductive Ours (wire : Array Std.U8 255#usize) (pos : Std.Usize) : Std.U8 → Prop
  | inside {w o : Std.U8} (lt : pos.val < 255) (read : wire.val[pos.val]? = some w)
      (fold : fictionet_proto_domain_names.fold_case w = ok o) : Ours wire pos o
  | outside (ge : 255 ≤ pos.val) : Ours wire pos 0#u8

private theorem ours_iff (wire : Array Std.U8 255#usize) (pos : Std.Usize) (o : Std.U8) :
    (if pos < 255#usize then
        (do let w ← Array.index_usize wire pos; fictionet_proto_domain_names.fold_case w)
      else ok 0#u8) = ok o ↔ Ours wire pos o := by
  by_cases h : pos < 255#usize
  · simp only [h, ↓reduceIte, bind_eq_ok, index_iff]
    have hlt : pos.val < 255 := by scalar_tac
    constructor
    · rintro ⟨w, hw, hf⟩
      exact .inside hlt hw hf
    · intro w
      cases w with
      | inside _ read fold => exact ⟨_, read, fold⟩
      | outside ge => omega
  · simp only [h, ↓reduceIte, ok.injEq]
    have hge : 255 ≤ pos.val := by scalar_tac
    constructor
    · intro e; subst e; exact .outside hge
    · intro w
      cases w with
      | inside lt _ _ => omega
      | outside _ => rfl

/-- The walk of `label_is` over a label of `tag` octets from octet `k`:
theirs at `here + k` and ours at `mine + k`, both folded. -/
inductive LabelWalk (bytes : Slice Std.U8) (here : Std.Usize) (wire : Array Std.U8 255#usize)
    (mine : Std.Usize) (tag : Std.U8) : Std.Usize → Bool → Prop
  /-- Past the label: every octet matched. -/
  | done {k : Std.Usize} (past : tag.val < k.val) : LabelWalk bytes here wire mine tag k true
  /-- Octet `k` differs. -/
  | differ {k theirsAt oursAt : Std.Usize} {b theirs ours : Std.U8} (inside : k.val ≤ tag.val)
      (atTheirs : theirsAt.val = here.val + k.val) (read : message.octet bytes theirsAt = ok b)
      (foldTheirs : fictionet_proto_domain_names.fold_case b = ok theirs)
      (atOurs : oursAt.val = mine.val + k.val) (readOurs : Ours wire oursAt ours)
      (ne : theirs ≠ ours) : LabelWalk bytes here wire mine tag k false
  /-- Octet `k` matches: the walk goes on at `k + 1`. -/
  | same {k next theirsAt oursAt : Std.Usize} {b theirs : Std.U8} {r : Bool}
      (inside : k.val ≤ tag.val)
      (atTheirs : theirsAt.val = here.val + k.val) (read : message.octet bytes theirsAt = ok b)
      (foldTheirs : fictionet_proto_domain_names.fold_case b = ok theirs)
      (atOurs : oursAt.val = mine.val + k.val) (readOurs : Ours wire oursAt theirs)
      (succ : next.val = k.val + 1) (rest : LabelWalk bytes here wire mine tag next r) :
      LabelWalk bytes here wire mine tag k r

private theorem loop_iff (here : Std.Usize) (wire : Array Std.U8 255#usize) (mine : Std.Usize)
    (bytes : Slice Std.U8) (tag : Std.U8) :
    ∀ (n : Nat) (k : Std.Usize), tag.val + 1 - k.val = n → ∀ r,
      message.Message.label_is_loop here wire mine bytes tag k = ok r ↔
        LabelWalk bytes here wire mine tag k r := by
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
      obtain ⟨theirsAt, hta, e⟩ := bind_eq_ok.mp e
      obtain ⟨b, hb, e⟩ := bind_eq_ok.mp e
      obtain ⟨theirs, hth, e⟩ := bind_eq_ok.mp e
      obtain ⟨oursAt, hoa, e⟩ := bind_eq_ok.mp e
      obtain ⟨ours, hours, e⟩ := bind_eq_ok.mp e
      have hO := (ours_iff wire oursAt ours).mp hours
      by_cases hne : theirs = ours
      · subst hne
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at e
        obtain ⟨next, hnext, e⟩ := bind_eq_ok.mp e
        exact .same hk ((add_iff _ _ _).mp hta) hb hth ((add_iff _ _ _).mp hoa) hO
          (by simpa using (add_iff _ _ _).mp hnext)
          ((ih (tag.val + 1 - next.val) (by have := (add_iff _ _ _).mp hnext; scalar_tac)
            next rfl r).mp e)
      · have hb' : (theirs != ours) = true := by simp [bne, hne]
        simp only [hb', ↓reduceIte, ok.injEq] at e
        subst e
        exact .differ hk ((add_iff _ _ _).mp hta) hb hth ((add_iff _ _ _).mp hoa) hO hne
    · intro w
      cases w with
      | done past => omega
      | differ _ atTheirs read foldTheirs atOurs readOurs ne =>
        have hb' := bne_iff_ne.mpr ne
        rw [bind_eq_ok]
        refine ⟨_, (add_iff _ _ _).mpr atTheirs, ?_⟩
        rw [read, bind_ok, foldTheirs, bind_ok, bind_eq_ok]
        refine ⟨_, (add_iff _ _ _).mpr atOurs, ?_⟩
        rw [bind_eq_ok]
        refine ⟨_, (ours_iff _ _ _).mpr readOurs, ?_⟩
        simp only [hb', ↓reduceIte]
      | @same _ next _ _ _ _ _ _ atTheirs read foldTheirs atOurs readOurs succ rest =>
        rw [bind_eq_ok]
        refine ⟨_, (add_iff _ _ _).mpr atTheirs, ?_⟩
        rw [read, bind_ok, foldTheirs, bind_ok, bind_eq_ok]
        refine ⟨_, (add_iff _ _ _).mpr atOurs, ?_⟩
        rw [bind_eq_ok]
        refine ⟨_, (ours_iff _ _ _).mpr readOurs, ?_⟩
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_eq_ok]
        exact ⟨next, (add_iff _ _ _).mpr (by simpa using succ),
          (ih (tag.val + 1 - next.val) (by scalar_tac) next rfl r).mpr rest⟩
  · have hk : tag.val < k.val := by scalar_tac
    simp only [hle, ↓reduceIte, ok.injEq]
    constructor
    · intro e; subst e; exact .done hk
    · intro w
      cases w with
      | done _ => rfl
      | differ inside => omega
      | same inside => omega

/-- What `label_is` answers. -/
inductive LabelIs (inst : message.Octets B) (self : message.Message B R) (here : Std.Usize)
    (nm : names.Name) (mine : Std.Usize) : Bool → Prop
  /-- `mine` is at or past the end of our name. -/
  | short {bytes : Slice Std.U8} (octets : inst.octets self.octets = ok bytes)
      (past : nm.len.val ≤ mine.val) : LabelIs inst self here nm mine false
  /-- The two length octets differ. -/
  | otherLength {bytes : Slice Std.U8} {tag w : Std.U8}
      (octets : inst.octets self.octets = ok bytes) (inside : mine.val < nm.len.val)
      (read : message.octet bytes here = ok tag) (ours : nm.wire.val[mine.val]? = some w)
      (ne : w ≠ tag) : LabelIs inst self here nm mine false
  /-- The same length octet `tag`: the walk over the label's octets answers. -/
  | walk {bytes : Slice Std.U8} {tag : Std.U8} {r : Bool}
      (octets : inst.octets self.octets = ok bytes) (inside : mine.val < nm.len.val)
      (read : message.octet bytes here = ok tag) (ours : nm.wire.val[mine.val]? = some tag)
      (labelWalk : LabelWalk bytes here nm.wire mine tag 1#usize r) :
      LabelIs inst self here nm mine r

/-- The effect lemma of `Message::label_is`. -/
theorem label_is_effect (inst : message.Octets B) (self : message.Message B R)
    (here : Std.Usize) (nm : names.Name) (mine : Std.Usize) (r : Bool) :
    message.Message.label_is inst self here nm mine = ok r ↔
      LabelIs inst self here nm mine r := by
  unfold message.Message.label_is
  simp only [lift, bind_ok]
  constructor
  · intro e
    obtain ⟨bytes, hb, e⟩ := bind_eq_ok.mp e
    by_cases hge : mine >= UScalar.cast .Usize nm.len
    · simp only [hge, ↓reduceIte, ok.injEq] at e
      subst e
      exact .short hb (by scalar_tac)
    · simp only [hge, ↓reduceIte] at e
      have hin : mine.val < nm.len.val := by scalar_tac
      obtain ⟨tag, ht, e⟩ := bind_eq_ok.mp e
      obtain ⟨w, hw, e⟩ := bind_eq_ok.mp e
      have hw' := (index_iff _ _ _).mp hw
      by_cases hne : w = tag
      · subst hne
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at e
        exact .walk hb hin ht hw' ((loop_iff here nm.wire mine bytes w _ _ rfl r).mp e)
      · have hb' : (w != tag) = true := by simp [bne, hne]
        simp only [hb', ↓reduceIte, ok.injEq] at e
        subst e
        exact .otherLength hb hin ht hw' hne
  · intro run
    cases run with
    | short octets past =>
      have hge : mine >= UScalar.cast .Usize nm.len := by scalar_tac
      rw [octets, bind_ok]
      simp only [hge, ↓reduceIte]
    | otherLength octets inside read ours ne =>
      have hge : ¬ mine >= UScalar.cast .Usize nm.len := by scalar_tac
      have hb' := bne_iff_ne.mpr ne
      rw [octets, bind_ok]
      simp only [hge, ↓reduceIte, read, bind_ok, (index_iff _ _ _).mpr ours, hb']
    | walk octets inside read ours labelWalk =>
      have hge : ¬ mine >= UScalar.cast .Usize nm.len := by scalar_tac
      rw [octets, bind_ok]
      simp only [hge, ↓reduceIte, read, bind_ok, (index_iff _ _ _).mpr ours, bne_self_eq_false,
        Bool.false_eq_true]
      exact (loop_iff here nm.wire mine _ _ _ _ rfl r).mpr labelWalk

end DnsEffect.Message
