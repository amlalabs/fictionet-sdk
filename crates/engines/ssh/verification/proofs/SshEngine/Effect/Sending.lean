import SshEngine.Effect.Offers
import FictionetEngineSsh.Groups.step_Server_on_identify
import FictionetEngineSsh.Groups.engine_Server_fresh_offer
import FictionetEngineSsh.Groups.engine_Server_strict_sending
import FictionetEngineSsh.Groups.engine_Server_first_kexinit

/-! Until the first client proposal arrives, any proposal that could
negotiate strict exchange must already be safe to accept. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshEngine

variable {B W A N M : Type} (buf : world.Bytes B) (w : world.World W B N M)
  (a : world.Accounts A B) (s : engine.Server B W A N M)

def algorithms (read : B → Slice U8) (offer : types.KexInit B) : List Ssh.Bytes :=
  (alloc.vec.Vec.deref offer.kex).val.map (bytes ∘ read)

open ReceiveBufferProofs (bind_ok_inv)

structure Identification (next : engine.Server B W A N M) (offer : types.KexInit B) : Prop where
  chosen : w.offer s.world s.send_epoch = ok offer
  pushed : ∃ v added, ring.Ring.push s.output (.Identification v) = ok (added, next.output)
  state : next = {s with identification_sent := true, first_offer := some offer, output := next.output}

/-- Once our identification is accepted the offer is fixed, even if
the world would choose differently when we begin the exchange. -/
theorem identified (next : engine.Server B W A N M)
    (h : step.Server.on_identify buf w a s = ok (.Accepted, next)) :
    ∃ offer, Identification w s next offer := by
  rw [step.Server.on_identify] at h
  split at h
  · simp at h
  split at h
  · simp at h
  obtain ⟨offer, ho, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, push, h⟩ := bind_ok_inv h
  simp at h
  subst next
  exact ⟨offer, {chosen := ho, pushed := ⟨_, _, push⟩, state := rfl}⟩

theorem first_lists (offer sent : types.KexInit B) (next : engine.Server B W A N M)
    (ho : s.first_offer = some offer)
    (h : engine.Server.fresh_offer buf w a s = ok (sent, next)) :
    sent.kex = offer.kex ∧ next = {s with first_offer := none} := by
  rw [engine.Server.fresh_offer, ho] at h
  obtain ⟨o, hfirst, h⟩ := bind_ok_inv h
  have same : ok offer = ok o := hfirst
  rw [Result.ok.injEq] at same
  subst o
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

private theorem marker {client server : List Ssh.Bytes} (h : Ssh.strictOf client server = .on) :
    server.contains Ssh.strictServer = true ∨ server.contains Ssh.strictServerV00 = true := by
  unfold Ssh.strictOf at h
  split at h
  · exact .inl (Bool.and_eq_true _ _ |>.mp ‹_›).2
  split at h
  · exact .inr (Bool.and_eq_true _ _ |>.mp ‹_›).2
  contradiction

variable (read : B → Slice U8)
  (hr : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))

include hr in
theorem negotiated (x : engine.Exchange B N M) (hx : s.exchange = some x) (peer : types.KexInit B) :
    ∃ next, engine.Server.first_kexinit buf w a s peer = ok next ∧
      next.strict = mode (Ssh.strictOf (algorithms read peer) (algorithms read x.own)) ∧
      next = { s with strict := next.strict, ext_info := next.ext_info } := by
  simp only [engine.Server.first_kexinit, hx, strict_of _ read hr, full, bind_ok, contains _ read hr]
  split <;> exact ⟨_, rfl, rfl, rfl⟩

/-- Our first offer, before we know the peer's lists. -/
def pending (own : types.KexInit B) : Prop :=
  match s.exchange with
  | none => s.first_offer = some own
  | some x => x.peer = none ∧ x.own = own

include hr in
theorem before_peer (hm : s.send_material = none) (own : types.KexInit B)
    (ho : pending s own) (client : List Ssh.Bytes)
    (h : Ssh.strictOf client (algorithms read own) = .on) :
    engine.Server.strict_sending buf w a s = ok true := by
  have hh := marker h
  unfold algorithms at hh
  unfold pending at ho
  rw [engine.Server.strict_sending, hm]
  cases hx : s.exchange <;> simp only [hx] at ho ⊢ <;>
    first | rw [ho] | simp only [ho.1, ho.2]
  all_goals
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false, full,
      bind_ok, contains _ read hr, server_marker, server_v00]
    rcases hh with h | h
    · rw [h]
      rfl
    · rw [h]
      split <;> rfl


theorem after_peer (hm : s.send_material = none) (x : engine.Exchange B N M)
    (hx : s.exchange = some x) (hp : x.peer ≠ none) :
    engine.Server.strict_sending buf w a s = ok (match s.strict with | .On => true | .Off => false) := by
  cases he : x.peer with
  | none => contradiction
  | some peer =>
    cases hs : s.strict <;> simp only [engine.Server.strict_sending, hm, hx, he, hs] <;> rfl

theorem after_newkeys (hm : s.send_material ≠ none) :
    engine.Server.strict_sending buf w a s = ok false := by
  cases he : s.send_material with
  | none => contradiction
  | some k => rw [engine.Server.strict_sending, he]; rfl

end SshEngine
