import FictionetEngineDns

/-! # `responder::read::expand`, the one place proofs read it

`expand m at out to` copies the name at `at` in the message `m` into `out` at
`to`, uncompressed: it follows each compression pointer back (RFC 1035
section 4.1.4) and copies each label after its length octet (`names::copy`),
the root octet last. It answers the name's length, or nothing for a pointer
that does not point back, a label longer than 63 octets, a name longer than
`NAME_MAX`, a copy that does not fit, or more steps than the message has
octets. `Expand` is that walk, one constructor per step; `expand_effect` is
the only proof that reads the loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace DnsEffect.Responder.Read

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
private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all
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

/-- The pointer at `here`, whose first octet `tag` has its two high bits set:
the 14-bit offset `target` it names, read with the next octet. -/
inductive PointerTo (m : Slice Std.U8) (here : Std.Usize) (tag : Std.U8) : Std.Usize → Prop
  | read {next target : Std.Usize} {lo : Std.U8} (ptr : 192 ≤ tag.val)
      (after : next.val = here.val + 1) (low : responder.names.octet m next = ok lo)
      (value : target.val = tag.val % 64 * 256 + lo.val) : PointerTo m here tag target

/-- The label at `here` of length octet `tag`, copied with `names::copy` after
the `len` octets the name has so far: `total` octets in all, `size` (the
label and its length octet) copied to `dst + len`, `copied` whether it fit. -/
inductive Copy (m : Slice Std.U8) (dst here len : Std.Usize) (out : Slice Std.U8) (tag : Std.U8) :
    Std.Usize → Std.Usize → Bool → Slice Std.U8 → Prop
  | run {total size dest : Std.Usize} {copied : Bool} {out1 : Slice Std.U8}
      (short : tag.val ≤ 63) (sum : total.val = len.val + tag.val + 1)
      (within : total.val ≤ responder.names.NAME_MAX.val) (sized : size.val = tag.val + 1)
      (at_ : dest.val = dst.val + len.val)
      (copy : responder.names.copy m here size out dest = ok (copied, out1)) :
      Copy m dst here len out tag total size copied out1

/-- The walk of `expand` from `here`, with `len` octets copied so far and
`hops` steps taken, to its answer. -/
inductive Expand (m : Slice Std.U8) (dst : Std.Usize) :
    Std.Usize → Std.Usize → Std.Usize → Slice Std.U8 → Option Std.Usize × Slice Std.U8 → Prop
  /-- As many steps as the message has octets, and one: nothing. -/
  | spent {here len hops : Std.Usize} {out : Slice Std.U8} (outOf : m.length + 1 ≤ hops.val) :
      Expand m dst here len hops out (none, out)
  /-- A pointer that does not point back: nothing. -/
  | forward {here len hops target : Std.Usize} {out : Slice Std.U8} {tag : Std.U8}
      (fuel : hops.val < m.length + 1) (read : responder.names.octet m here = ok tag)
      (ptr : PointerTo m here tag target) (ahead : here.val ≤ target.val) :
      Expand m dst here len hops out (none, out)
  /-- A pointer back: the walk goes on at its target. -/
  | back {here len hops target hops1 : Std.Usize} {out : Slice Std.U8} {tag : Std.U8}
      {r : Option Std.Usize × Slice Std.U8}
      (fuel : hops.val < m.length + 1) (read : responder.names.octet m here = ok tag)
      (ptr : PointerTo m here tag target) (behind : target.val < here.val)
      (step : hops1.val = hops.val + 1) (rest : Expand m dst target len hops1 out r) :
      Expand m dst here len hops out r
  /-- A length octet of 64 to 191: nothing. -/
  | wide {here len hops : Std.Usize} {out : Slice Std.U8} {tag : Std.U8}
      (fuel : hops.val < m.length + 1) (read : responder.names.octet m here = ok tag)
      (notPtr : tag.val < 192) (long : 63 < tag.val) : Expand m dst here len hops out (none, out)
  /-- A label that makes the name longer than `NAME_MAX`: nothing. -/
  | long {here len hops total : Std.Usize} {out : Slice Std.U8} {tag : Std.U8}
      (fuel : hops.val < m.length + 1) (read : responder.names.octet m here = ok tag)
      (short : tag.val ≤ 63) (sum : total.val = len.val + tag.val + 1)
      (over : responder.names.NAME_MAX.val < total.val) : Expand m dst here len hops out (none, out)
  /-- A label `names::copy` does not copy: nothing. -/
  | unfit {here len hops total size : Std.Usize} {out out1 : Slice Std.U8} {tag : Std.U8}
      (fuel : hops.val < m.length + 1) (read : responder.names.octet m here = ok tag)
      (copied : Copy m dst here len out tag total size false out1) :
      Expand m dst here len hops out (none, out1)
  /-- The root octet, copied: the name's length. -/
  | root {here len hops total size : Std.Usize} {out out1 : Slice Std.U8} {tag : Std.U8}
      (fuel : hops.val < m.length + 1) (read : responder.names.octet m here = ok tag)
      (copied : Copy m dst here len out tag total size true out1) (zero : tag = 0#u8) :
      Expand m dst here len hops out (some total, out1)
  /-- A label, copied: the walk goes on after it. -/
  | label {here len hops total size here1 hops1 : Std.Usize} {out out1 : Slice Std.U8}
      {tag : Std.U8} {r : Option Std.Usize × Slice Std.U8}
      (fuel : hops.val < m.length + 1) (read : responder.names.octet m here = ok tag)
      (copied : Copy m dst here len out tag total size true out1) (nonzero : tag ≠ 0#u8)
      (next : here1.val = here.val + size.val) (step : hops1.val = hops.val + 1)
      (rest : Expand m dst here1 total hops1 out1 r) : Expand m dst here len hops out r

private theorem ptr_val (tag : Std.U8) :
    ∃ i4 : Std.Usize, (UScalar.cast .Usize (tag &&& 63#u8)) <<< 8#i32 = ok i4 ∧
      ∀ lo : Std.U8, (i4 ||| UScalar.cast .Usize lo).val = tag.val % 64 * 256 + lo.val := by
  obtain ⟨sh, hsh, hshv, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
    (x := UScalar.cast .Usize (tag &&& 63#u8)) (y := 8#i32) (size := UScalar.size .Usize)
    (by decide) (by
      have h := System.Platform.numBits_eq
      simp only [UScalarTy.numBits]
      rcases h with h | h <;> simp [h]) rfl)
  refine ⟨sh, hsh, fun lo => ?_⟩
  have hand : (tag &&& 63#u8).val = tag.val % 64 := by
    rw [UScalar.val_and, show (63#u8).val = 63 from rfl,
      show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hc0 : (UScalar.cast .Usize (tag &&& 63#u8)).val = tag.val % 64 := by
    rw [← hand]; scalar_tac
  have hlo : lo.val < 256 := by scalar_tac
  have hc1 : (UScalar.cast .Usize lo).val = lo.val := by scalar_tac
  have hsz : 2 ^ 16 ≤ UScalar.size .Usize := by
    have h := System.Platform.numBits_eq
    simp only [UScalar.size, UScalarTy.numBits]
    rcases h with h | h <;> simp [h]
  have hv : sh.val = tag.val % 64 * 256 := by
    rw [hshv, hc0, Nat.shiftLeft_eq, show (8#i32).toNat = 8 by decide]
    exact Nat.mod_eq_of_lt (by have := Nat.mod_lt tag.val (show 64 > 0 by decide); omega)
  rw [UScalar.val_or, hv, hc1]
  have hshift : tag.val % 64 * 256 = (tag.val % 64) <<< 8 := by rw [Nat.shiftLeft_eq]
  rw [hshift, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : lo.val < 2 ^ 8), Nat.shiftLeft_eq]

private theorem loop_iff (m : Slice Std.U8) (dst : Std.Usize) (hm : m.length < Usize.max) :
    ∀ (n : Nat) (here len hops : Std.Usize) (out : Slice Std.U8), m.length + 1 - hops.val = n →
      ∀ r, responder.read.expand_loop m out dst here len hops = ok r ↔
        Expand m dst here len hops out r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro here len hops out hn r
  obtain ⟨i1, hi1, -⟩ := ok_of_spec (UScalar.add_spec (x := Slice.len m) (y := 1#usize)
    (by scalar_tac))
  have vi1 : i1.val = m.length + 1 := by have := (add_iff _ _ _).mp hi1; simpa using this
  unfold responder.read.expand_loop
  simp only [hi1, bind_ok]
  by_cases hf : hops < i1
  · have fuel : hops.val < m.length + 1 := by scalar_tac
    simp only [hf, ↓reduceIte]
    constructor
    · intro e
      obtain ⟨tag, ht, e⟩ := bind_eq_ok.mp e
      by_cases hp : tag >= 192#u8
      · simp only [hp, ↓reduceIte, lift, bind_ok] at e
        obtain ⟨i4, hi4, hv⟩ := ptr_val tag
        rw [hi4, bind_ok] at e
        obtain ⟨h1, hh1, e⟩ := bind_eq_ok.mp e
        obtain ⟨lo, hlo, e⟩ := bind_eq_ok.mp e
        try simp only [lift, bind_ok] at e
        have ptr : PointerTo m here tag (i4 ||| UScalar.cast .Usize lo) :=
          .read (by scalar_tac) (by have := (add_iff _ _ _).mp hh1; simpa using this) hlo (hv lo)
        by_cases hge : (i4 ||| UScalar.cast .Usize lo) >= here
        · simp only [hge, ↓reduceIte, ok.injEq] at e
          subst e
          exact .forward fuel ht ptr (by scalar_tac)
        · simp only [hge, ↓reduceIte] at e
          obtain ⟨hops1, hh, e⟩ := bind_eq_ok.mp e
          have vh : hops1.val = hops.val + 1 := by have := (add_iff _ _ _).mp hh; simpa using this
          exact .back fuel ht ptr (by scalar_tac) vh
            ((ih (m.length + 1 - hops1.val) (by omega) _ len hops1 out rfl r).mp e)
      · simp only [hp, ↓reduceIte] at e
        by_cases hw : tag > 63#u8
        · simp only [hw, ↓reduceIte, ok.injEq] at e
          subst e
          exact .wide fuel ht (by scalar_tac) (by scalar_tac)
        · simp only [hw, ↓reduceIte, lift, bind_ok] at e
          obtain ⟨size, hsize, e⟩ := bind_eq_ok.mp e
          obtain ⟨total, htotal, e⟩ := bind_eq_ok.mp e
          have hc : (UScalar.cast .Usize tag).val = tag.val := by scalar_tac
          have vsize : size.val = tag.val + 1 := by
            have := (add_iff _ _ _).mp hsize; simp only [hc] at this; simpa using this
          have vtotal : total.val = len.val + tag.val + 1 := by
            have := (add_iff _ _ _).mp htotal; omega
          by_cases hover : total > responder.names.NAME_MAX
          · simp only [hover, ↓reduceIte, ok.injEq] at e
            subst e
            exact .long fuel ht (by scalar_tac) vtotal (by scalar_tac)
          · simp only [hover, ↓reduceIte] at e
            obtain ⟨dest, hdest, e⟩ := bind_eq_ok.mp e
            obtain ⟨⟨b, out1⟩, hcopy, e⟩ := bind_eq_ok.mp e
            have copied : Copy m dst here len out tag total size b out1 :=
              .run (by scalar_tac) vtotal (by scalar_tac) vsize ((add_iff _ _ _).mp hdest) hcopy
            cases b with
            | false =>
              change ok _ = _ at e
              rw [ok.injEq] at e
              subst e
              exact .unfit fuel ht copied
            | true =>
              change (if tag = 0#u8 then _ else _) = _ at e
              by_cases hz : tag = 0#u8
              · simp only [hz, ↓reduceIte, ok.injEq] at e
                subst e
                exact .root fuel ht copied hz
              · simp only [hz, ↓reduceIte] at e
                obtain ⟨here1, hh1, e⟩ := bind_eq_ok.mp e
                obtain ⟨hops1, hh, e⟩ := bind_eq_ok.mp e
                have vh : hops1.val = hops.val + 1 := by
                  have := (add_iff _ _ _).mp hh; simpa using this
                exact .label fuel ht copied hz ((add_iff _ _ _).mp hh1) vh
                  ((ih (m.length + 1 - hops1.val) (by omega) here1 total hops1 out1 rfl r).mp e)
    · intro w
      cases w with
      | spent outOf => exact absurd outOf (by omega)
      | @forward _ _ _ target _ tag _ read ptr ahead =>
        cases ptr with
        | @read next _ lo ptr after low value =>
        rw [read, bind_ok]
        simp only [show tag >= 192#u8 by scalar_tac, ↓reduceIte, lift, bind_ok]
        obtain ⟨i4, hi4, hv⟩ := ptr_val tag
        rw [hi4, bind_ok, (add_iff _ _ _).mpr (by rw [after]; rfl), bind_ok, low, bind_ok]
        try simp only [lift, bind_ok]
        have htg : (i4 ||| UScalar.cast .Usize lo) = target :=
          UScalar.eq_of_val_eq ((hv lo).trans value.symm)
        rw [htg]
        simp only [show target >= here by scalar_tac, ↓reduceIte]
      | @back _ _ _ target hops1 _ tag _ _ read ptr behind step rest =>
        cases ptr with
        | @read next _ lo ptr after low value =>
        rw [read, bind_ok]
        simp only [show tag >= 192#u8 by scalar_tac, ↓reduceIte, lift, bind_ok]
        obtain ⟨i4, hi4, hv⟩ := ptr_val tag
        rw [hi4, bind_ok, (add_iff _ _ _).mpr (by rw [after]; rfl), bind_ok, low, bind_ok]
        try simp only [lift, bind_ok]
        have htg : (i4 ||| UScalar.cast .Usize lo) = target :=
          UScalar.eq_of_val_eq ((hv lo).trans value.symm)
        rw [htg]
        simp only [show ¬ (target >= here) by scalar_tac, ↓reduceIte]
        rw [(add_iff _ _ _).mpr (by rw [step]; rfl), bind_ok]
        exact (ih (m.length + 1 - hops1.val) (by omega) target len hops1 out rfl r).mpr rest
      | @wide _ _ _ _ tag _ read notPtr long =>
        rw [read, bind_ok]
        simp only [show ¬ (tag >= 192#u8) by scalar_tac, show tag > 63#u8 by scalar_tac,
          ↓reduceIte]
      | @long _ _ _ total _ tag _ read short sum over =>
        rw [read, bind_ok]
        simp only [show ¬ (tag >= 192#u8) by scalar_tac, show ¬ (tag > 63#u8) by scalar_tac,
          ↓reduceIte, lift, bind_ok]
        have hc : (UScalar.cast .Usize tag).val = tag.val := by scalar_tac
        obtain ⟨size, hsize, -⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast .Usize tag)
          (y := 1#usize) (by scalar_tac))
        have vsize := (add_iff _ _ _).mp hsize
        rw [hsize, bind_ok, (add_iff len size total).mpr (by simp only [hc] at vsize; simp at vsize; omega),
          bind_ok]
        simp only [show total > responder.names.NAME_MAX by scalar_tac, ↓reduceIte]
      | @unfit _ _ _ total size _ out1 tag _ read copied =>
        rw [read, bind_ok]
        cases copied with
        | run short sum within sized at_ copy =>
        simp only [show ¬ (tag >= 192#u8) by scalar_tac, show ¬ (tag > 63#u8) by scalar_tac,
          ↓reduceIte, lift, bind_ok]
        have hc : (UScalar.cast .Usize tag).val = tag.val := by scalar_tac
        rw [(add_iff (UScalar.cast .Usize tag) 1#usize size).mpr (by simp only [hc]; simpa using sized),
          bind_ok, (add_iff len size total).mpr (by omega), bind_ok]
        simp only [show ¬ (total > responder.names.NAME_MAX) by scalar_tac, ↓reduceIte]
        refine bind_eq_ok.mpr ⟨_, (add_iff _ _ _).mpr at_, ?_⟩
        refine bind_eq_ok.mpr ⟨_, copy, ?_⟩
        rfl
      | @root _ _ _ total size _ out1 tag _ read copied zero =>
        rw [read, bind_ok]
        cases copied with
        | run short sum within sized at_ copy =>
        simp only [show ¬ (tag >= 192#u8) by scalar_tac, show ¬ (tag > 63#u8) by scalar_tac,
          ↓reduceIte, lift, bind_ok]
        have hc : (UScalar.cast .Usize tag).val = tag.val := by scalar_tac
        rw [(add_iff (UScalar.cast .Usize tag) 1#usize size).mpr (by simp only [hc]; simpa using sized),
          bind_ok, (add_iff len size total).mpr (by omega), bind_ok]
        simp only [show ¬ (total > responder.names.NAME_MAX) by scalar_tac, ↓reduceIte]
        refine bind_eq_ok.mpr ⟨_, (add_iff _ _ _).mpr at_, ?_⟩
        refine bind_eq_ok.mpr ⟨_, copy, ?_⟩
        change (if tag = 0#u8 then _ else _) = _
        simp only [zero, ↓reduceIte]
      | @label _ _ _ total size here1 hops1 _ out1 tag _ _ read copied nonzero next step rest =>
        rw [read, bind_ok]
        cases copied with
        | run short sum within sized at_ copy =>
        simp only [show ¬ (tag >= 192#u8) by scalar_tac, show ¬ (tag > 63#u8) by scalar_tac,
          ↓reduceIte, lift, bind_ok]
        have hc : (UScalar.cast .Usize tag).val = tag.val := by scalar_tac
        rw [(add_iff (UScalar.cast .Usize tag) 1#usize size).mpr (by simp only [hc]; simpa using sized),
          bind_ok, (add_iff len size total).mpr (by omega), bind_ok]
        simp only [show ¬ (total > responder.names.NAME_MAX) by scalar_tac, ↓reduceIte]
        refine bind_eq_ok.mpr ⟨_, (add_iff _ _ _).mpr at_, ?_⟩
        refine bind_eq_ok.mpr ⟨_, copy, ?_⟩
        change (if tag = 0#u8 then _ else _) = _
        simp only [↓reduceIte, nonzero, (add_iff _ _ _).mpr next, bind_ok,
          (add_iff _ _ _).mpr (show hops1.val = hops.val + (1#usize).val by rw [step]; rfl)]
        exact (ih (m.length + 1 - hops1.val) (by omega) here1 total hops1 out1 rfl r).mpr rest
  · have spent : m.length + 1 ≤ hops.val := by scalar_tac
    simp only [hf, ↓reduceIte, ok.injEq]
    constructor
    · intro e; subst e; exact .spent spent
    · intro w
      cases w with
      | spent _ => rfl
      | forward fuel => omega
      | back fuel => omega
      | wide fuel => omega
      | long fuel => omega
      | unfit fuel => omega
      | root fuel => omega
      | label fuel => omega

/-- The effect lemma of `read::expand`: it answers when the message is shorter
than the largest `usize`, and then what the walk from `at` answers. -/
theorem expand_effect (m : Slice Std.U8) (at_ : Std.Usize) (out : Slice Std.U8) (dst : Std.Usize)
    (r : Option Std.Usize × Slice Std.U8) :
    responder.read.expand m at_ out dst = ok r ↔
      m.length < Usize.max ∧ Expand m dst at_ 0#usize 0#usize out r := by
  constructor
  · intro e
    have hm : m.length < Usize.max := by
      unfold responder.read.expand responder.read.expand_loop at e
      obtain ⟨i1, hi1, -⟩ := bind_eq_ok.mp e
      have := (add_iff _ _ _).mp hi1
      have := i1.hBounds
      scalar_tac
    exact ⟨hm, (loop_iff m dst hm _ at_ 0#usize 0#usize out rfl r).mp e⟩
  · rintro ⟨hm, w⟩
    exact (loop_iff m dst hm _ at_ 0#usize 0#usize out rfl r).mpr w

end DnsEffect.Responder.Read
