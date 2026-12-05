import FictionetEngineDns
import DnsEngine.Record.Responder

/-! # `responder::write::Server::stage_again`, the one place proofs read it

`stage_again from len` copies `len` octets the reply has already staged, from
`from` on, to the end of the staged octets, and when they fit answers where
the copy starts and grows the reply's staged length by `len`. It fails when
`from` is past the staged length or the staged length past the arena.
`AgainCopy` is its loop, one octet a step; `StageAgainRun` names the two
outcomes; `stage_again_keeps` and `stage_again_reply_keeps` are its frames. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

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

private theorem sub_iff (a b r : Std.Usize) : a - b = ok r ↔ b.val ≤ a.val ∧ r.val = a.val - b.val := by
  constructor
  · intro e
    have h := UScalar.sub_equiv a b
    rw [e] at h
    simp at h
    omega
  · rintro ⟨hle, e⟩
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]

private theorem index_iff {α : Type} (x : Slice α) (i : Std.Usize) (t : α) :
    Slice.index_usize x i = ok t ↔ x.val[i.val]? = some t := by
  unfold Slice.index_usize
  simp only [Slice.getElem?_Usize_eq]
  cases x.val[i.val]? with
  | none =>
    simp only [reduceCtorEq, iff_false]
    intro h
    have h1 : (ok t : Result α) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | some v => simp only [ok.injEq, Option.some.injEq]

private theorem update_iff {α : Type} (v : Slice α) (i : Std.Usize) (x : α) (v' : Slice α) :
    Slice.update v i x = ok v' ↔ i.val < v.length ∧ v' = v.set i x := by
  constructor
  · intro h
    by_cases hi : i.val < v.length
    · obtain ⟨w, hw, hwv⟩ := ok_of_spec (Slice.update_spec v i x hi)
      rw [hw, ok.injEq] at h
      exact ⟨hi, h ▸ hwv⟩
    · exfalso
      unfold Slice.update at h
      have hn : v.val[i.val]? = none := List.getElem?_eq_none (by simp [Slice.length] at hi ⊢; omega)
      rw [hn] at h
      have h1 : (ok v' : Result (Slice α)) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨hi, rfl⟩
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (Slice.update_spec v i x hi)
    rw [hw, hwv]

open DnsResponderRecord

variable {M Z R B O S X : Type} (mem : responder.Memory M Z R B O S X)

/-- The copy loop from index `i`: octet `from + i` written at `at + i`, for
each `i` below `len`, reading the arena as the earlier steps left it. -/
inductive AgainCopy (from_ len at_ : Std.Usize) : Std.Usize → Slice Std.U8 → Slice Std.U8 → Prop
  /-- Every octet copied. -/
  | done {i : Std.Usize} {out : Slice Std.U8} (stop : len.val ≤ i.val) :
      AgainCopy from_ len at_ i out out
  /-- Octet `i` copied, then the rest. -/
  | step {i next : Std.Usize} {out out1 r : Slice Std.U8} {b : Std.U8} (more : i.val < len.val)
      (read : out.val[from_.val + i.val]? = some b) (inside : at_.val + i.val < out.length)
      (write : out1.val = out.val.set (at_.val + i.val) b) (succ : next.val = i.val + 1)
      (rest : AgainCopy from_ len at_ next out1 r) :
      AgainCopy from_ len at_ i out r

private theorem loop_iff (from_ len at_ : Std.Usize) :
    ∀ (n : Nat) (i : Std.Usize) (out r : Slice Std.U8), len.val - i.val = n →
      (responder.write.Server.stage_again_loop from_ len at_ out i = ok r ↔
        AgainCopy from_ len at_ i out r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i out r hn
  unfold responder.write.Server.stage_again_loop
  by_cases hlt : i < len
  · have hil : i.val < len.val := hlt
    simp only [hlt, ↓reduceIte]
    constructor
    · intro h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
      obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
      obtain ⟨out1, hu, h⟩ := bind_eq_ok.mp h
      obtain ⟨i4, hi4, h⟩ := bind_eq_ok.mp h
      have hi1v := (add_iff _ _ _).mp hi1
      have hi3v := (add_iff _ _ _).mp hi3
      have hi4v := (add_iff _ _ _).mp hi4
      have hread := (index_iff _ _ _).mp hb
      obtain ⟨hin, rfl⟩ := (update_iff _ _ _ _).mp hu
      rw [hi1v] at hread
      have hi4v' : i4.val = i.val + 1 := by simpa using hi4v
      refine .step hil hread (by rw [← hi3v]; exact hin) (by rw [Slice.set_val_eq, hi3v]) hi4v'
        ((ih (len.val - i4.val) (by omega) i4 _ r rfl).mp h)
    · intro w
      cases w with
      | done stop => omega
      | @step _ next _ out1 _ b _ read inside write succ rest =>
        have hrl := (List.getElem?_eq_some_iff.mp read).1
        have hol : out.length ≤ Usize.max := by scalar_tac
        obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := from_) (y := i) (by
          scalar_tac))
        obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := i) (by
          scalar_tac))
        have hset : out1 = out.set i3 b := by
          apply Slice.ext
          rw [write, Slice.set_val_eq, hi3v]
        rw [bind_eq_ok]
        refine ⟨i1, hi1, ?_⟩
        rw [bind_eq_ok]
        refine ⟨b, (index_iff _ _ _).mpr (by rw [hi1v]; exact read), ?_⟩
        rw [bind_eq_ok]
        refine ⟨i3, hi3, ?_⟩
        rw [bind_eq_ok]
        refine ⟨out1, (update_iff _ _ _ _).mpr ⟨by rw [hi3v]; exact inside, hset⟩, ?_⟩
        rw [bind_eq_ok]
        exact ⟨next, (add_iff _ _ _).mpr succ, (ih (len.val - next.val) (by omega) next _ r rfl).mpr rest⟩
  · simp only [hlt, ↓reduceIte, ok.injEq]
    have hge : len.val ≤ i.val := by scalar_tac
    constructor
    · rintro rfl; exact .done hge
    · intro w
      cases w with
      | done _ => rfl
      | step more _ _ _ _ _ => omega

/-- A run of `Server::stage_again`. -/
inductive StageAgainRun (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (from_ len : Std.Usize) :
    Option Std.Usize → responder.Server M Z R B O S X → responder.write.Reply → Prop
  /-- The octets fit: copied, the staged length grown by `len`. -/
  | copied {out out' : Slice Std.U8} {back : Slice Std.U8 → S} {i : Std.Usize}
      (view : mem.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s.arenas.stage = ok (out, back))
      (source : from_.val + len.val ≤ rp.staged.val)
      (room : rp.staged.val + len.val ≤ out.length)
      (copy : AgainCopy from_ len rp.staged 0#usize out out')
      (grown : i.val = rp.staged.val + len.val) :
      StageAgainRun s rp from_ len (some rp.staged)
        { s with arenas := { s.arenas with stage := back out' } } { rp with staged := i }
  /-- They do not: nothing staged. -/
  | refused {out : Slice Std.U8} {back : Slice Std.U8 → S}
      (view : mem.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s.arenas.stage = ok (out, back))
      (below : from_.val ≤ rp.staged.val) (staged : rp.staged.val ≤ out.length)
      (tooLong : rp.staged.val < from_.val + len.val ∨ out.length < rp.staged.val + len.val) :
      StageAgainRun s rp from_ len none { s with arenas := { s.arenas with stage := back out } } rp

/-- The effect lemma of `Server::stage_again`. -/
theorem stage_again_effect (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (from_ len : Std.Usize) (o : Option Std.Usize)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) :
    responder.write.Server.stage_again mem s rp from_ len = ok (o, s', rp') ↔
      StageAgainRun mem s rp from_ len o s' rp' := by
  unfold responder.write.Server.stage_again
  constructor
  · intro h
    obtain ⟨⟨out, back⟩, hv, h⟩ := bind_eq_ok.mp h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
    obtain ⟨hle, hiv⟩ := (sub_iff _ _ _).mp hi
    obtain ⟨hle3, hi3v⟩ := (sub_iff _ _ _).mp hi3
    simp only [Slice.len_val] at hle3 hi3v
    split at h
    · rename_i hg
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine .refused hv hle hle3 ?_
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hg
      rcases hg with ((hg | hg) | hg) | hg
      · exfalso; have : rp.staged.val < from_.val := hg; omega
      · left; have : i.val < len.val := hg; omega
      · exfalso; have : out.length < rp.staged.val := by scalar_tac
        omega
      · right; have : i3.val < len.val := hg; omega
    · rename_i hg
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hg
      obtain ⟨⟨⟨-, hg2⟩, -⟩, hg4⟩ := hg
      have h2 : len.val ≤ i.val := hg2
      have h4 : len.val ≤ i3.val := hg4
      obtain ⟨out1, hl, h⟩ := bind_eq_ok.mp h
      obtain ⟨i4, hi4, h⟩ := bind_eq_ok.mp h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .copied hv (by omega) (by omega)
        ((loop_iff from_ len rp.staged _ 0#usize out out1 rfl).mp hl) ((add_iff _ _ _).mp hi4)
  · intro h
    cases h with
    | @copied out out' back i view source room copy grown =>
      rw [bind_eq_ok]
      refine ⟨(out, back), view, ?_⟩
      try simp only [uncurry_apply_pair]
      obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := rp.staged) (y := from_) (by
        scalar_tac))
      obtain ⟨d3, hd3, hd3v⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len out) (y := rp.staged) (by
        simp only [Slice.len_val]; omega))
      rw [bind_eq_ok]
      refine ⟨d, hd, ?_⟩
      rw [bind_eq_ok]
      refine ⟨d3, hd3, ?_⟩
      have hg : ¬ ((from_ > rp.staged || len > d) || rp.staged > Slice.len out || len > d3) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]
        simp only [Slice.len_val] at hd3v
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> scalar_tac
      simp only [hg, Bool.false_eq_true, ↓reduceIte]
      rw [bind_eq_ok]
      refine ⟨out', (loop_iff from_ len rp.staged _ 0#usize out out' rfl).mpr copy, ?_⟩
      rw [bind_eq_ok]
      exact ⟨i, (add_iff _ _ _).mpr grown, rfl⟩
    | @refused out back view below staged tooLong =>
      rw [bind_eq_ok]
      refine ⟨(out, back), view, ?_⟩
      try simp only [uncurry_apply_pair]
      obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := rp.staged) (y := from_) (by
        scalar_tac))
      obtain ⟨d3, hd3, hd3v⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len out) (y := rp.staged) (by
        simp only [Slice.len_val]; omega))
      rw [bind_eq_ok]
      refine ⟨d, hd, ?_⟩
      rw [bind_eq_ok]
      refine ⟨d3, hd3, ?_⟩
      have hg : ((from_ > rp.staged || len > d) || rp.staged > Slice.len out || len > d3) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        simp only [Slice.len_val] at hd3v
        rcases tooLong with t | t
        · left; left; right; scalar_tac
        · right; scalar_tac
      simp only [hg, ↓reduceIte]

/-- The frame of `Server::stage_again` on the server: only the stage arena changes. -/
theorem stage_again_keeps {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} {from_ len : Std.Usize} {o : Option Std.Usize}
    (h : responder.write.Server.stage_again mem s rp from_ len = ok (o, s', rp')) :
    ∀ p, p ∉ [ServerPart.stage] → p.Same s s' := by
  cases (stage_again_effect mem s rp from_ len o s' rp').mp h <;> server_same

/-- The frame of `Server::stage_again` on the reply: only the staged length changes. -/
theorem stage_again_reply_keeps {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} {from_ len : Std.Usize} {o : Option Std.Usize}
    (h : responder.write.Server.stage_again mem s rp from_ len = ok (o, s', rp')) :
    ∀ p, p ∉ [ReplyPart.staged] → p.Same rp rp' := by
  cases (stage_again_effect mem s rp from_ len o s' rp').mp h <;> reply_same

end DnsEffect.Responder.Write
