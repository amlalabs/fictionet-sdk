import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::append`, the one place proofs read it

`append` copies `x` into the octets arena at `octets_len` (`names::copy`).
When it fits, it answers where it starts and the server with the arena
written and `octets_len` past it; else `NoRoom` and the server with the
arena as the copy left it. Every other part is kept. `append_effect` states
it as `Append.Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- What `append` answers and the server it leaves. -/
inductive Append.Run (s : responder.Server M Z R B O S X) (x : Slice U8) :
    core.result.Result Usize responder.Refusal → responder.Server M Z R B O S X → Prop
  | copied {out out' : Slice U8} {back : Slice U8 → O} {len' : Usize}
      (open_ : MI.coreconvertAsMutSelf_OctetsSliceU8Inst.as_mut s.arenas.octets = ok (out, back))
      (copy : responder.names.copy x 0#usize (Slice.len x) out s.octets_len = ok (true, out'))
      (count : s.octets_len + Slice.len x = ok len') :
      Append.Run s x (core.result.Result.Ok s.octets_len)
        { s with octets_len := len', arenas := { s.arenas with octets := back out' } }
  | noRoom {out out' : Slice U8} {back : Slice U8 → O}
      (open_ : MI.coreconvertAsMutSelf_OctetsSliceU8Inst.as_mut s.arenas.octets = ok (out, back))
      (copy : responder.names.copy x 0#usize (Slice.len x) out s.octets_len = ok (false, out')) :
      Append.Run s x (core.result.Result.Err responder.Refusal.NoRoom)
        { s with arenas := { s.arenas with octets := back out' } }

/-- The effect of `Server::append`. -/
theorem append_effect (s : responder.Server M Z R B O S X) (x : Slice U8)
    (r : core.result.Result Usize responder.Refusal) (s' : responder.Server M Z R B O S X) :
    responder.store.Server.append MI s x = ok (r, s') ↔ Append.Run MI s x r s' := by
  unfold responder.store.Server.append
  constructor
  · intro h
    obtain ⟨m, hm, h⟩ := bind_ok_iff.mp h
    obtain ⟨out, back⟩ := m
    obtain ⟨c, hc, h⟩ := bind_ok_iff.mp h
    obtain ⟨b, out'⟩ := c
    cases b
    · have e := DnsEffect.Lib.ok_inj h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      exact Append.Run.noRoom hm hc
    · obtain ⟨len', hl, h⟩ := bind_ok_iff.mp h
      have e := DnsEffect.Lib.ok_inj h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      exact Append.Run.copied hm hc hl
  · intro hr
    cases hr with
    | copied hm hc hl => simp only [hm, bind_ok, uncurry_apply_pair, hc, ↓reduceIte, hl]
    | noRoom hm hc => simp only [hm, bind_ok, uncurry_apply_pair, hc, Bool.false_eq_true, ↓reduceIte]

end DnsEffect.Responder.Store
