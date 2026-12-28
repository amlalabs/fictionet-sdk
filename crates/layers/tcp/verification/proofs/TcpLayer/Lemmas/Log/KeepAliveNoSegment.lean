import TcpProtoSpec.Endpoint.TimeoutClose

/-! # The keep-alive observers across entries with no segment (`TcpLayerTopLogKeepAlive`)

`keepAlivesUnanswered` and `lastKeepAliveTime` (RFC 9293 section 3.8.4) read only
the sent and received segments of the endpoint log: an entry that is neither
(`NoSegment`) leaves both as they were (`of_noSegment`). Entries with no
protocol event carry no segment (`noSegment_of_proj_nil`). -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopLogKeepAlive

variable {M : Type}

/-- An entry that is neither a sent nor a received segment. -/
def NoSegment (e : Entry M) : Prop :=
  (∀ y (m : SendMore), e ≠ .sent y m) ∧ (∀ r (m : RecvMore), e ≠ .received r m)

/-- Entries with no protocol event carry no segment. -/
theorem noSegment_of_proj_nil {es : List (Entry M)} (h : proj es = []) :
    ∀ e ∈ es, NoSegment e := by
  intro e he
  refine ⟨fun y m eq => ?_, fun r m eq => ?_⟩ <;> subst eq
  · have mem : Event.sent y ∈ proj es := List.mem_filterMap.mpr ⟨_, he, rfl⟩
    rw [h] at mem
    cases mem
  · have mem : Event.received r ∈ proj es := List.mem_filterMap.mpr ⟨_, he, rfl⟩
    rw [h] at mem
    cases mem

theorem keepAlivesUnanswered_snoc_noSegment (a : Agreed) (p : List (Entry M)) (e : Entry M)
    (he : NoSegment e) :
    keepAlivesUnanswered a (p ++ [e]) = keepAlivesUnanswered a p := by
  unfold keepAlivesUnanswered
  rw [prefixes_append_singleton, List.foldl_append]
  cases e with
  | sent y m => exact absurd rfl (he.1 y m)
  | received r m => exact absurd rfl (he.2 r m)
  | _ => rfl

theorem lastKeepAliveTime_snoc_noSegment (a : Agreed) (p : List (Entry M)) (e : Entry M)
    (he : NoSegment e) :
    lastKeepAliveTime a (p ++ [e]) = lastKeepAliveTime a p := by
  unfold lastKeepAliveTime
  rw [prefixes_append_singleton, List.foldl_append]
  cases e with
  | sent y m => exact absurd rfl (he.1 y m)
  | received r m => exact absurd rfl (he.2 r m)
  | _ => rfl

/-- An observer of the entries that ignores one entry with no segment ignores them all. -/
theorem of_noSegment {β : Type} (f : List (Entry M) → β)
    (hf : ∀ p e, NoSegment e → f (p ++ [e]) = f p) (p ws : List (Entry M))
    (hws : ∀ e ∈ ws, NoSegment e) :
    f (p ++ ws) = f p := by
  induction ws using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton w e ih =>
    rw [← List.append_assoc, hf _ _ (hws e (List.mem_append_right _ List.mem_cons_self)),
      ih (fun u hu => hws u (List.mem_append_left _ hu))]

end TcpLayerTopLogKeepAlive
