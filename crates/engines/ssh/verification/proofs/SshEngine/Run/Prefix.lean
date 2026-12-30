import SshEngine.Effect.Output

/-! # The adapter sees a prefix of the committed transcript -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshEngine.StrictRun

variable {B W A N M : Type} {xs ys : List (types.Msg B N)}

theorem first_prefix {offer : types.KexInit B} (pre : xs <+: ys)
    (first : firstOffer xs = some offer) : firstOffer ys = some offer := by
  obtain ⟨tail, rfl⟩ := pre
  unfold firstOffer at *
  rw [List.findSome?_append, first]
  rfl

private theorem terminal_prefix (pre : xs <+: ys) (h : terminal ys) : terminal xs := by
  obtain ⟨tail, rfl⟩ := pre
  cases xs with
  | nil => trivial
  | cons m rest =>
    cases tail with
    | nil => simpa using h
    | cons a restTail =>
      cases rest <;> cases m <;> simp [terminal] at h

private theorem reply_prefix (pre : xs <+: ys) (h : afterReply ys) : afterReply xs := by
  obtain ⟨tail, rfl⟩ := pre
  cases xs with
  | nil => trivial
  | cons m rest =>
    rw [List.cons_append] at h
    cases m <;> simp only [afterReply] at h ⊢
    all_goals first | exact h | exact terminal_prefix ⟨tail, List.cons_append ..⟩ h

private theorem offer_prefix (pre : xs <+: ys) (h : afterOffer ys) : afterOffer xs := by
  obtain ⟨tail, rfl⟩ := pre
  cases xs with
  | nil => trivial
  | cons m rest =>
    rw [List.cons_append] at h
    cases m <;> simp only [afterOffer] at h ⊢
    all_goals first | exact terminal_prefix ⟨tail, List.cons_append ..⟩ h
                    | exact ⟨h.1, reply_prefix ⟨tail, rfl⟩ h.2⟩

theorem initial_prefix (pre : xs <+: ys) (h : initial ys) : initial xs := by
  obtain ⟨tail, rfl⟩ := pre
  cases xs with
  | nil => trivial
  | cons m rest =>
    rw [List.cons_append] at h
    cases m <;> simp only [initial] at h ⊢
    all_goals first | exact terminal_prefix ⟨tail, List.cons_append ..⟩ h
                    | exact ⟨h.1, offer_prefix ⟨tail, rfl⟩ h.2⟩

def Safe (read : B → Slice U8) (chosen : Option (types.KexInit B))
    (ins sent : List (types.Msg B N)) : Prop :=
  ∀ peer own, firstOffer ins = some peer →
    (firstOffer sent = some own ∨ chosen = some own) →
    Ssh.strictOf (algorithms read peer) (algorithms read own) = .on →
    initial sent

theorem Safe.prefix {read : B → Slice U8} {chosen : Option (types.KexInit B)}
    {ins : List (types.Msg B N)} (h : Safe read chosen ins ys) (pre : xs <+: ys) :
    Safe read chosen ins xs := by
  intro peer own first mine strict
  exact initial_prefix pre (h peer own first (mine.imp_left (first_prefix pre)) strict)

end SshEngine.StrictRun
