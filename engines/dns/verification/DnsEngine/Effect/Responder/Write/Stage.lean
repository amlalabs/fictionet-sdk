import FictionetEngineDns
import DnsEngine.Record.Responder

/-! # `responder::write::Server::stage`, the one place proofs read it

`stage x from len` copies `x[from..from + len]` to the stage arena after the
octets the reply has staged (`names::copy`), and when it fits answers where
they start and grows the reply's staged length by `len`. `StageRun` names the
two outcomes; `stage_keeps` and `stage_reply_keeps` are its frames: only the
stage arena and the reply's staged length change. -/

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

open DnsResponderRecord

variable {M Z R B O S X : Type} (mem : responder.Memory M Z R B O S X)

/-- A run of `Server::stage`, stated with `names::copy`. -/
inductive StageRun (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (x : Slice Std.U8) (from_ len : Std.Usize) :
    Option Std.Usize → responder.Server M Z R B O S X → responder.write.Reply → Prop
  /-- The octets fit: copied, the staged length grown by `len`. -/
  | copied {out out' : Slice Std.U8} {back : Slice Std.U8 → S} {i : Std.Usize}
      (view : mem.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s.arenas.stage = ok (out, back))
      (copy : responder.names.copy x from_ len out rp.staged = ok (true, out'))
      (grown : i.val = rp.staged.val + len.val) :
      StageRun s rp x from_ len (some rp.staged)
        { s with arenas := { s.arenas with stage := back out' } } { rp with staged := i }
  /-- They do not: nothing staged. -/
  | refused {out out' : Slice Std.U8} {back : Slice Std.U8 → S}
      (view : mem.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s.arenas.stage = ok (out, back))
      (copy : responder.names.copy x from_ len out rp.staged = ok (false, out')) :
      StageRun s rp x from_ len none { s with arenas := { s.arenas with stage := back out' } } rp

/-- The effect lemma of `Server::stage`. -/
theorem stage_effect (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (x : Slice Std.U8) (from_ len : Std.Usize) (o : Option Std.Usize)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) :
    responder.write.Server.stage mem s rp x from_ len = ok (o, s', rp') ↔
      StageRun mem s rp x from_ len o s' rp' := by
  unfold responder.write.Server.stage
  constructor
  · intro h
    obtain ⟨⟨out, back⟩, hv, h⟩ := bind_eq_ok.mp h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨⟨b, out'⟩, hc, h⟩ := bind_eq_ok.mp h
    try simp only [uncurry_apply_pair] at h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .refused hv hc
    · simp only [↓reduceIte] at h
      obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .copied hv hc ((add_iff _ _ _).mp hi)
  · intro h
    cases h with
    | @copied out out' back i view copy grown =>
      rw [bind_eq_ok]
      refine ⟨(out, back), view, ?_⟩
      try simp only [uncurry_apply_pair]
      rw [bind_eq_ok]
      refine ⟨(true, out'), copy, ?_⟩
      try simp only [uncurry_apply_pair]
      simp only [↓reduceIte]
      rw [bind_eq_ok]
      exact ⟨i, (add_iff _ _ _).mpr grown, rfl⟩
    | @refused out out' back view copy =>
      rw [bind_eq_ok]
      refine ⟨(out, back), view, ?_⟩
      try simp only [uncurry_apply_pair]
      rw [bind_eq_ok]
      refine ⟨(false, out'), copy, ?_⟩
      try simp only [uncurry_apply_pair]
      simp only [Bool.false_eq_true, ↓reduceIte]

/-- The frame of `Server::stage` on the server: only the stage arena changes. -/
theorem stage_keeps {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    {x : Slice Std.U8} {from_ len : Std.Usize} {o : Option Std.Usize}
    (h : responder.write.Server.stage mem s rp x from_ len = ok (o, s', rp')) :
    ∀ p, p ∉ [ServerPart.stage] → p.Same s s' := by
  cases (stage_effect mem s rp x from_ len o s' rp').mp h <;> server_same

/-- The frame of `Server::stage` on the reply: only the staged length changes. -/
theorem stage_reply_keeps {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    {x : Slice Std.U8} {from_ len : Std.Usize} {o : Option Std.Usize}
    (h : responder.write.Server.stage mem s rp x from_ len = ok (o, s', rp')) :
    ∀ p, p ∉ [ReplyPart.staged] → p.Same rp rp' := by
  cases (stage_effect mem s rp x from_ len o s' rp').mp h <;> reply_same

end DnsEffect.Responder.Write
