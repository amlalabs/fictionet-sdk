import DnsEngine.Lemmas.Resolver.Story.Kept
import DnsEngine.Lemmas.Resolver.Story.Later

/-! # `LookupsOk` after one more event -/

set_option autoImplicit false

namespace DnsResolver

variable {set : Settings} {run : List Event} {e : Event} {h a a' : Nat} {request request' : Request}

theorem Live.shorter {i i' : Nat} (live : Live run h a i') (after : a < i) (low : i ≤ i') :
    Live run h a i :=
  ⟨after, fun k e' late before => live.2 k e' late (by omega)⟩

theorem LookupOk.kept (ok : LookupOk set run h a request) :
    ∃ path, Kept set run h a request path :=
  let ⟨path, steps, follows, avoids, places⟩ := ok
  ⟨path, steps, follows, avoids, fun i live =>
    let ⟨asks, ends, fails, tells⟩ := places i live
    ⟨asks, ends, fails, tells⟩⟩

/-- Only one lookup holds a handle. -/
theorem LookupsOk.one (ok : LookupsOk set run) (asked : run[a]? = some (.asked h request))
    (asked' : run[a']? = some (.asked h request')) (live : Live run h a run.length)
    (live' : Live run h a' run.length) : a = a' := by
  rcases Nat.lt_trichotomy a a' with before | same | before
  · exact absurd asked' ((ok.1 a h request asked).2 a' _ (live.shorter before live'.1.le))
  · exact same
  · exact absurd asked ((ok.1 a' h request' asked').2 a _ (live'.shorter before live.1.le))

/-- Only lookups that are live ask something of the new event. -/
theorem LookupsOk.snoc (ok : LookupsOk set run)
    (live : ∀ a h request, run[a]? = some (.asked h request) → Live run h a run.length →
      LookupOk set (run ++ [e]) h a request)
    (new : ∀ h request, e = .asked h request → LookupOk set (run ++ [e]) h run.length request ∧
      ∀ a request', run[a]? = some (.asked h request') → ¬ Live run h a run.length)
    (mine : ∀ h, ((∃ route s, e = .sent h route s) ∨ ∃ used result, e = .ended h used result) →
      ∃ a request, run[a]? = some (.asked h request) ∧ Live run h a run.length) :
    LookupsOk set (run ++ [e]) := by
  have same := Same.append run [e]
  constructor
  · intro a h request asked
    rcases snoc_at asked with ⟨inside, asked⟩ | ⟨rfl, rfl⟩
    · constructor
      · by_cases live' : Live run h a run.length
        · exact live a h request asked live'
        · obtain ⟨path, kept⟩ := (ok.1 a h request asked).1.kept
          exact (kept.snoc (next := []) (fun live => absurd live live') fun _ => rfl).ok
      · intro i again live' asked'
        rcases snoc_at asked' with ⟨low, asked'⟩ | ⟨rfl, rfl⟩
        · exact (ok.1 a h request asked).2 i again (same.symm.live low.le live') asked'
        · exact (new h again rfl).2 a request ((same a live'.1).symm.trans asked)
            (same.symm.live le_rfl live')
    · refine ⟨(new h request rfl).1, fun i again live' asked' => ?_⟩
      have := (List.getElem?_eq_some_iff.1 asked').1
      have := live'.1
      simp at *
      omega
  · intro i h event
    have found : ∀ a request, run[a]? = some (.asked h request) ∧ Live run h a i →
        i ≤ run.length → ∃ a request, (run ++ [e])[a]? = some (.asked h request) ∧
          Live (run ++ [e]) h a i := fun a request ⟨asked, live⟩ low =>
      ⟨a, request, (same a (live.1.trans_le low)).trans asked, same.live low live⟩
    have at_ : ∀ {e'}, (run ++ [e])[i]? = some e' → i < run.length ∧ run[i]? = some e' ∨
      i = run.length ∧ e = e' := snoc_at
    rcases event with ⟨route, s, sent⟩ | ⟨used, result, ended⟩
    · rcases at_ sent with ⟨low, sent⟩ | ⟨rfl, is_⟩
      · obtain ⟨a, request, is_⟩ := ok.2 i h (.inl ⟨route, s, sent⟩)
        exact found a request is_ low.le
      · obtain ⟨a, request, is_⟩ := mine h (.inl ⟨route, s, is_⟩)
        exact found a request is_ le_rfl
    · rcases at_ ended with ⟨low, ended⟩ | ⟨rfl, is_⟩
      · obtain ⟨a, request, is_⟩ := ok.2 i h (.inr ⟨used, result, ended⟩)
        exact found a request is_ low.le
      · obtain ⟨a, request, is_⟩ := mine h (.inr ⟨used, result, is_⟩)
        exact found a request is_ le_rfl

end DnsResolver
