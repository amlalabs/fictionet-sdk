import DnsEngine.Step.Resolver.Tick
import DnsEngine.Step.Resolver.Inputs
import DnsEngine.Step.Resolver.Reply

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
  unfold Dns.entropy at h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'
    have h2 := inv_mono hm h
    refine {
      config := h2.config,
      cfgOk := h2.cfgOk,
      queue := h2.queue,
      rows := h2.rows,
      draw := (fun i p hd => ?_),
      dims := h2.dims }
    simp only [Option.some.injEq] at hd
    rw [hd]; exact List.mem_append_right _ (List.mem_singleton_self _)
  · rw [ok_eq_ok] at h'; subst h'; exact inv_mono hm h

theorem outOk_of_queued {cfg : Config P X} {d : List (U16 × U16)} (x : Queued)
    (hx : QueuedOk cfg d x) : Ok (Queued.emit x) (OutOk cfg d) := by
  intro o h
  unfold Queued.emit at h
  cases x <;> (rw [ok_eq_ok] at h; subst h; exact hx)

/-- Every call of `Dns::step` keeps the invariant, with the draw it hands over,
and returns only an output `RunOk` allows. -/
theorem step_contract {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (input : Input S) (h : Inv cfg d s) :
    Ok (Dns.step s input) (fun r => Inv cfg (d ++ drawsOf input) r.2 ∧
      ∀ x, r.1 = some x → OutOk cfg d x) := by
  have hnil : ∀ {s' : Dns L S A C Q P X}, Inv cfg d s' → Inv cfg (d ++ []) s' := fun h => by
    rw [List.append_nil]; exact h
  intro r h'
  unfold Dns.step at h'
  cases input with
  | Lookup req =>
    obtain ⟨h1, h2⟩ := lookup_inv s req h r h'
    exact ⟨hnil h1, h2⟩
  | PartialRead _ =>
    rw [ok_eq_ok] at h'; subst h'; exact ⟨hnil h, fun x hx => by cases hx⟩
  | Established c =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (established_inv s c h s1 hs1), fun x hx => by cases hx⟩
  | Closed key =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (lose_connection_inv s key h s1 hs1), fun x hx => by cases hx⟩
  | ConnectFailed loc remote =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (remove_opening_inv s loc remote h s1 hs1), fun x hx => by cases hx⟩
  | AbortConnection key =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (abort_connection_inv s key h s1 hs1), fun x hx => by cases hx⟩
  | ServerIdlePolicy ms =>
    rw [ok_eq_ok] at h'; subst h'
    exact ⟨hnil (h.same rfl rfl rfl rfl), fun x hx => by cases hx⟩
  | Entropy id port =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨entropy_inv s id port h s1 hs1, fun x hx => by cases hx⟩
  | Drain =>
    ok_simp h'
    obtain ⟨o, q, hpop, h'⟩ := h'
    obtain ⟨hq, ho⟩ := qgood_pop h.queue _ hpop
    have hs' : Inv cfg d { s with output := q } := h.output rfl hq rfl rfl
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact ⟨hnil hs', fun x hx => by cases hx⟩
    · rename_i queued
      ok_simp h'
      obtain ⟨o1, ho1, rfl⟩ := h'
      refine ⟨hnil hs', fun x hx => ?_⟩
      simp only [Option.some.injEq] at hx
      subst hx
      exact outOk_of_queued queued (ho queued rfl) o1 ho1
  | Tick elapsed =>
    ok_simp h'
    obtain ⟨i, -, h'⟩ := h'
    split at h'
    · ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
      exact ⟨hnil (tick_inv s elapsed h s1 hs1), fun x hx => by cases hx⟩
    · rw [ok_eq_ok] at h'; subst h'; exact ⟨hnil h, fun x hx => by cases hx⟩
  | ReduceUdp handle size =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (reduce_udp_inv s handle size h s1 hs1), fun x hx => by cases hx⟩
  | Cancel handle =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (cancel_inv s handle h s1 hs1), fun x hx => by cases hx⟩

end DnsResolverInv
