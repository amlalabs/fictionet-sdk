import SshEngine.Effect.Packets
import SshEngine.Run.Prefix

/-! # Order in the initial exchange

Fix a prospective first client offer. A run that ends with this offer
has either no client offer yet or this same one at every earlier cut.
Once the server has sent its first offer, an ordinary negotiation is
unrestricted. A strict negotiation becomes unrestricted at NEWKEYS. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}

def Strict (read : B → Slice U8) (peer own : types.KexInit B) : Prop :=
  Ssh.strictOf (algorithms read peer) (algorithms read own) = .on

def Correct (read : B → Slice U8) (peer : types.KexInit B)
    (chosen : Option (types.KexInit B)) (sent : List (types.Msg B N)) : Prop :=
  ∀ own, firstOffer sent = some own ∨ chosen = some own → Strict read peer own → initial sent

def Free (read : B → Slice U8) (peer own : types.KexInit B)
    (sent : List (types.Msg B N)) : Prop :=
  ∀ more, Correct read peer (some own) (sent ++ more)

variable {read : B → Slice U8} {peer own msg : types.KexInit B}
  {chosen first : Option (types.KexInit B)} {sent outs xs : List (types.Msg B N)}
  {s next : engine.Server B W A N M} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B}

theorem Correct.prefix (h : Correct read peer chosen sent) (pre : xs <+: sent) :
    Correct read peer chosen xs := by
  intro offer seen strict
  exact initial_prefix pre (h offer (seen.imp_left (first_prefix pre)) strict)

theorem Free.append (h : Free read peer own sent) (tail : List (types.Msg B N)) :
    Free read peer own (sent ++ tail) := by
  intro more
  rw [List.append_assoc]
  exact h _

theorem Free.correct (h : Free read peer own sent) : Correct read peer (some own) sent := by
  simpa using h []

theorem first_append {tail : List (types.Msg B N)} (absent : firstOffer sent = none) :
    firstOffer (sent ++ tail) = firstOffer tail := by
  unfold firstOffer at *
  rw [List.findSome?_append, absent]
  rfl

theorem ordinary (same : algorithms read msg = algorithms read own)
    (absent : firstOffer sent = none) (plain : ¬ Strict read peer own) :
    Free read peer own (sent ++ [.Kexinit msg]) := by
  intro more offer seen strict
  obtain h | h := seen
  · rw [List.append_assoc, first_append absent] at h
    have eq : some msg = some offer := h
    cases Option.some.inj eq
    exact (plain (by unfold Strict at *; rwa [same] at strict)).elim
  · cases Option.some.inj h
    exact (plain strict).elim

theorem switched (key sig : B) (f : N) :
    Free read peer own [.Kexinit msg, .KexdhReply key f sig, .Newkeys] := by
  intro more _ _ _
  simp [initial, afterOffer, afterReply]

theorem before_offer (absent : firstOffer sent = none)
    (quiet : Strict read peer own → sent = []) :
    Correct read peer (some own) sent := by
  intro offer seen strict
  rw [absent] at seen
  cases Option.some.inj (seen.resolve_left (by simp))
  rw [quiet strict]
  trivial

theorem before_disconnect (absent : firstOffer sent = none)
    (quiet : Strict read peer own → sent = []) (n : U32) (text lang : B) :
    Correct read peer (some own) (sent ++ [.Disconnect n text lang]) := by
  intro offer seen strict
  rw [first_append absent] at seen
  cases Option.some.inj (seen.resolve_left (by simp [firstOffer]))
  rw [quiet strict]
  simp [initial, terminal]

end SshEngine.StrictRun
