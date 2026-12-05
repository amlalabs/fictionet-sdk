import DnsEngine.Step.Resolver.Tick
import DnsEngine.Step.Resolver.Inputs
import DnsEngine.Step.Resolver.Reply
import DnsEngine.Effect.Lib.DnsStep
import DnsEngine.Effect.Lib.DnsEntropy
import DnsEngine.Effect.Lib.QueuedEmit

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverInv

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Usize}

/-! ## One call of `Dns::step` -/

theorem entropy_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (id port : U16) (h : Inv cfg d s) :
    Ok (Dns.entropy s id port) (Inv cfg (d ++ [(id, port)])) := by
  have hm : ∀ x ∈ d, x ∈ d ++ [(id, port)] := fun x hx => List.mem_append_left _ hx
  intro s' h'
  cases (DnsEffect.Lib.dns_entropy_effect s s' id port).mp h' with
  | drawn =>
    refine Inv.frame h [.dns .draw] (by inv_same) (by
      intro f hf; cases f <;> simp [InvFld.Touched, InvFld.reads] at hf
      intro i p hd
      simp only [Option.some.injEq] at hd
      rw [hd]; exact List.mem_append_right _ (List.mem_singleton_self _))
  | held => exact inv_mono hm h

theorem outOk_of_queued {cfg : Config P X} {d : List (U16 × U16)} (x : Queued)
    (hx : QueuedOk cfg d x) : Ok (Queued.emit x) (OutOk cfg d) := by
  intro o h
  cases x <;>
    (simp only [DnsEffect.Lib.queued_emit_query, DnsEffect.Lib.queued_emit_connect,
      DnsEffect.Lib.queued_emit_close, DnsEffect.Lib.queued_emit_failed, ok_eq_ok] at h
     subst h; exact hx)

/-- Every call of `Dns::step` keeps the invariant, with the draw it hands over,
and returns only an output `RunOk` allows. -/
theorem step_contract {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (input : Input S) (h : Inv cfg d s) :
    Ok (Dns.step s input) (fun r => Inv cfg (d ++ drawsOf input) r.2 ∧
      ∀ x, r.1 = some x → OutOk cfg d x) := by
  have hnil : ∀ {s' : Dns L S A C Q P X}, Inv cfg d s' → Inv cfg (d ++ []) s' := fun h => by
    rw [List.append_nil]; exact h
  rintro ⟨o, s'⟩ h'
  cases (DnsEffect.Lib.dns_step_effect s input o s').mp h' with
  | lookup look =>
    obtain ⟨h1, h2⟩ := lookup_inv s _ h _ look
    exact ⟨hnil h1, h2⟩
  | partialRead => exact ⟨hnil h, fun x hx => by cases hx⟩
  | established opened =>
    exact ⟨hnil (established_inv s _ h _ opened), fun x hx => by cases hx⟩
  | closed lose =>
    exact ⟨hnil (lose_connection_inv s _ h _ lose), fun x hx => by cases hx⟩
  | connectFailed settle =>
    exact ⟨hnil (remove_opening_inv s _ _ h _ settle), fun x hx => by cases hx⟩
  | abortConnection abort =>
    exact ⟨hnil (abort_connection_inv s _ h _ abort), fun x hx => by cases hx⟩
  | serverIdlePolicy => exact ⟨hnil (h.same rfl rfl rfl rfl), fun x hx => by cases hx⟩
  | entropy draw => exact ⟨entropy_inv s _ _ h _ draw, fun x hx => by cases hx⟩
  | drainEmpty pop =>
    obtain ⟨hq, -⟩ := qgood_pop h.queue _ pop
    exact ⟨hnil (h.output rfl hq rfl rfl), fun x hx => by cases hx⟩
  | @drained q item out pop emit =>
    obtain ⟨hq, ho⟩ := qgood_pop h.queue _ pop
    refine ⟨hnil (h.output rfl hq rfl rfl), fun x hx => ?_⟩
    simp only [Option.some.injEq] at hx
    subst hx
    exact outOk_of_queued item (ho item rfl) out emit
  | tick _ _ advance => exact ⟨hnil (tick_inv s _ h _ advance), fun x hx => by cases hx⟩
  | tickLate => exact ⟨hnil h, fun x hx => by cases hx⟩
  | reduceUdp reduce => exact ⟨hnil (reduce_udp_inv s _ _ h _ reduce), fun x hx => by cases hx⟩
  | cancel drop => exact ⟨hnil (cancel_inv s _ h _ drop), fun x hx => by cases hx⟩

end DnsResolverInv
