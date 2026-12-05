import FictionetEngineDns

/-! # `Message::opt_ttl`, the one place proofs read it

`opt_ttl` looks through the additional section's rows (the `additionals`
rows after the answers and authorities) for the first OPT row (TYPE 41) and
answers its TTL, the extended RCODE, version and flags (RFC 6891 section
6.1.3). `optTtlOf` is that answer; `opt_ttl_eq` is the only proof that
reads the loop. It reads no octets, so it always answers. -/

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

/-- The rows from `at` before `end`, those past the array left out. -/
private def rowsBetween (a : Array message.Record R) (at_ end_ : Nat) : List message.Record :=
  (a.val.drop at_).take (end_ - at_)

/-- The additional rows of `self`: `additionals` rows after the answers and
authorities, those past the array left out. -/
def additionalRows (self : message.Message B R) : List message.Record :=
  (self.records.val.drop (self.answers.val + self.authorities.val)).take self.additionals.val

/-- The TTL of the first OPT row among the additional rows. -/
def optTtlOf (self : message.Message B R) : Option Std.U32 :=
  ((additionalRows self).find? (fun row => decide (row.kind = 41#u16))).map (·.ttl)

private theorem loop_eq (a : Array message.Record R) :
    ∀ (n : Nat) (at_ end_ : Std.Usize), end_.val - at_.val = n →
      message.Message.opt_ttl_loop a at_ end_ =
        ok (((rowsBetween a at_.val end_.val).find? (fun row => decide (row.kind = 41#u16))).map
          (·.ttl)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro at_ end_ hn
  unfold message.Message.opt_ttl_loop
  by_cases hlt : at_ < end_
  · obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize)
      (by scalar_tac))
    have hrest := ih (end_.val - at1.val) (by scalar_tac) at1 end_ rfl
    have hsplit : rowsBetween a at_.val end_.val =
        (a.val.drop at_.val).take 1 ++ rowsBetween a at1.val end_.val := by
      unfold rowsBetween
      have hk : end_.val - at_.val = 1 + (end_.val - at1.val) := by scalar_tac
      rw [hk, List.take_add, List.drop_drop]
      congr 3
      scalar_tac
    simp only [hlt, ↓reduceIte]
    by_cases hin : at_ < R
    · have hl : at_.val < a.val.length := by scalar_tac
      have hidx : Array.index_usize a at_ = ok (a.val[at_.val]'hl) := by
        simp [Array.index_usize, List.getElem?_eq_getElem hl]
      simp only [hin, ↓reduceIte, hidx, bind_ok]
      have hone : (a.val.drop at_.val).take 1 = [a.val[at_.val]'hl] := by
        rw [List.drop_eq_getElem_cons hl]; rfl
      rw [hsplit, hone, List.singleton_append, List.find?_cons]
      by_cases hk : (a.val[at_.val]'hl).kind = 41#u16
      · simp [hk]
      · simp only [hk, ↓reduceIte, decide_false, hat1, bind_ok, hrest]
    · have hl : a.val.length ≤ at_.val := by scalar_tac
      simp only [hin, ↓reduceIte, hat1, bind_ok, hrest]
      rw [hsplit, List.drop_eq_nil_of_le hl]
      simp
  · simp only [hlt, ↓reduceIte]
    have hz : end_.val - at_.val = 0 := by scalar_tac
    unfold rowsBetween
    rw [hz]
    simp

/-- The effect lemma of `Message::opt_ttl`: it answers `optTtlOf self`. -/
theorem opt_ttl_eq (inst : message.Octets B) (self : message.Message B R) :
    message.Message.opt_ttl inst self = ok (optTtlOf self) := by
  unfold message.Message.opt_ttl
  simp only [lift, bind_ok]
  obtain ⟨at_, hat, hatv⟩ := ok_of_spec (UScalar.add_spec
    (x := UScalar.cast .Usize self.answers) (y := UScalar.cast .Usize self.authorities)
    (by scalar_tac))
  rw [hat, bind_ok]
  obtain ⟨end_, hend, hendv⟩ := ok_of_spec (UScalar.add_spec
    (x := at_) (y := UScalar.cast .Usize self.additionals) (by scalar_tac))
  rw [hend, bind_ok, loop_eq self.records _ at_ end_ rfl]
  unfold optTtlOf additionalRows rowsBetween
  have h1 : at_.val = self.answers.val + self.authorities.val := by scalar_tac
  have h2 : end_.val - at_.val = self.additionals.val := by scalar_tac
  rw [h2, h1]

@[step] theorem opt_ttl_spec (inst : message.Octets B) (self : message.Message B R) :
    message.Message.opt_ttl inst self ⦃ o => o = optTtlOf self ⦄ := by
  rw [opt_ttl_eq]; simp

end DnsEffect.Message
