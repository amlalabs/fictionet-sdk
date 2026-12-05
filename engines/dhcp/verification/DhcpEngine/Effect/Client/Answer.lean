import FictionetEngineDhcp.Groups.Client_answer
import DhcpEngine.Effect.Result

/-! # `Client::answer`, the one place proofs read it

Form: Run + iff (`AnswerRun`, `answer_effect`).

`answer` takes a server's answer to an outstanding request. A DHCPNAK goes
to `Client.nak`; a DHCPACK, unless a lease is already held for its check,
has its facts read (`Client.facts`) and, when it answers the request
(`Client.ack_for`) with lease times (`Client.times`), is accepted
(`Client.accept_ack`, see `AnswerTake`). Every other message changes
nothing. `answer_effect` states a run as `AnswerRun`; it is the only proof
that unfolds `Client.answer`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- What a DHCPACK whose facts were read does, by whether it answers the
request (`asked`). -/
inductive AnswerTake (c : Client B M V D W S OFFERS OUT) (entropy : E) (m : Received B)
    (f : Facts) : Bool → Client B M V D W S OFFERS OUT → Prop
  | unasked : AnswerTake c entropy m f false c
  | untimed (times : Client.times asRef cl inst c m.reading.header.yiaddr f = ok none) :
      AnswerTake c entropy m f true c
  | accepted {c' : Client B M V D W S OFFERS OUT} (t : Times)
      (times : Client.times asRef cl inst c m.reading.header.yiaddr f = ok (some t))
      (accept : Client.accept_ack asRef cl inst EInst c entropy m f t = ok c') :
      AnswerTake c entropy m f true c'

/-- A run of `Client::answer`: one constructor per outcome. -/
inductive AnswerRun (c : Client B M V D W S OFFERS OUT) (entropy : E) (m : Received B) :
    Client B M V D W S OFFERS OUT → Prop
  | other (ack : m.reading.kind ≠ .Ack) (nak : m.reading.kind ≠ .Nak) : AnswerRun c entropy m c
  | nak {c' : Client B M V D W S OFFERS OUT} (kind : m.reading.kind = .Nak)
      (nak : Client.nak asRef cl inst EInst c entropy = ok c') : AnswerRun c entropy m c'
  | waiting (kind : m.reading.kind = .Ack) (l : Lease B) (held : c.candidate = some l) :
      AnswerRun c entropy m c
  | read {c' : Client B M V D W S OFFERS OUT} (kind : m.reading.kind = .Ack)
      (held : c.candidate = none) (f : Facts) (c1 : Client B M V D W S OFFERS OUT)
      (facts : Client.facts asRef cl inst c m = ok (f, c1)) (asked : Bool)
      (ackFor : Client.ack_for asRef cl inst c1 m.reading.header.yiaddr = ok asked)
      (take : AnswerTake asRef cl inst EInst c1 entropy m f asked c') :
      AnswerRun c entropy m c'

/-- The effect lemma of `Client::answer`. -/
theorem answer_effect (c : Client B M V D W S OFFERS OUT) (entropy : E) (m : Received B)
    (r : Client B M V D W S OFFERS OUT) :
    Client.answer asRef cl inst EInst c entropy m = ok r ↔
      AnswerRun asRef cl inst EInst c entropy m r := by
  unfold Client.answer
  constructor
  · intro h
    cases hk : m.reading.kind with
    | Discover | Offer | Request | Decline | Release | Inform =>
      simp only [hk] at h
      rw [← ok_inj h]
      exact .other (by simp [hk]) (by simp [hk])
    | Nak =>
      simp only [hk] at h
      exact .nak hk h
    | Ack =>
      simp only [hk] at h
      obtain ⟨⟨o, waiting⟩, hp, h⟩ := bind_eq_ok.mp h
      rw [uncurry_apply_pair] at h
      cases hc : c.candidate with
      | some l =>
        rw [hc] at hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hp)
        simp only [↓reduceIte] at h
        have hself : { c with candidate := some l } = c := by rw [← hc]
        rw [hself] at h
        rw [← ok_inj h]
        exact .waiting hk l hc
      | none =>
        rw [hc] at hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hp)
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hself : { c with candidate := none } = c := by rw [← hc]
        rw [hself] at h
        obtain ⟨⟨f, c1⟩, hf, h⟩ := bind_eq_ok.mp h
        rw [uncurry_apply_pair] at h
        obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          rw [← ok_inj h]
          exact .read hk hc f c1 hf false hb .unasked
        · simp only [↓reduceIte] at h
          obtain ⟨o1, ho1, h⟩ := bind_eq_ok.mp h
          cases o1 with
          | none =>
            rw [← ok_inj h]
            exact .read hk hc f c1 hf true hb (.untimed ho1)
          | some t => exact .read hk hc f c1 hf true hb (.accepted t ho1 h)
  · intro run
    cases run with
    | other hA hN =>
      cases hk : m.reading.kind <;> first | rfl | exact absurd hk hA | exact absurd hk hN
    | nak hk hn =>
      rw [hk]
      exact hn
    | waiting hk _ hc =>
      rw [hk]
      refine bind_eq_ok.mpr ⟨(c.candidate, true), by simp [hc], ?_⟩
      rfl
    | read hk hc f c1 hf b hb take =>
      rw [hk]
      refine bind_eq_ok.mpr ⟨(c.candidate, false), by simp [hc], ?_⟩
      rw [uncurry_apply_pair]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine bind_eq_ok.mpr ⟨(f, c1), hf, ?_⟩
      rw [uncurry_apply_pair]
      refine bind_eq_ok.mpr ⟨b, hb, ?_⟩
      cases take with
      | unasked => simp only [Bool.false_eq_true, ↓reduceIte]
      | untimed ht =>
        simp only [↓reduceIte]
        exact bind_eq_ok.mpr ⟨none, ht, rfl⟩
      | accepted t ht ha =>
        simp only [↓reduceIte]
        exact bind_eq_ok.mpr ⟨some t, ht, ha⟩

end DhcpEffect
