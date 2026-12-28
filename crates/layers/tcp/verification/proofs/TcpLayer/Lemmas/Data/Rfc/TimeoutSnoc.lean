import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser

/-! # Timeout closes and user timeouts across one more log entry (`TcpLayerTopDataRfc`)

* `timeoutCloseOk_snoc_nonClosed`: an entry that closes nothing keeps
  `TimeoutCloseOk`; every arm reads only the log before the close.
* `userTimeoutOk_snoc`: on a log with no pending obligations any entry keeps
  `UserTimeoutOk`; an expiry or a close of the old log already has its answer
  inside it (the last two conjuncts of `NoPendingEndpointObligations`), and
  the new entry has nothing after it.
-/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopDataRfc

variable {Message : Type}

theorem timeoutCloseOk_snoc_nonClosed {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {e : Entry Message}
    (ok : TimeoutCloseOk cfg a tr) (notClosed : ∀ t c, e ≠ .wire (.closed t c)) :
    TimeoutCloseOk cfg a (tr ++ [e]) := by
  intro i t c hc hi
  obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (notClosed t c)
  rw [take_snoc_of_le (Nat.le_of_lt hlti)]
  rcases ok i t c hc hi' with ⟨j, te, y, r2, hresp, hj, hrest⟩ |
      ⟨hct, j, te, r2, hresp, hj, hrest⟩ | h3 | h4 | h5
  · have hji := lt_of_inResponse hresp
    exact Or.inl ⟨j, te, y, r2,
      by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
      by rw [getElem?_snoc_lt (by omega)]; exact hj,
      by rw [take_snoc_of_le (by omega)]; exact hrest⟩
  · have hji := lt_of_inResponse hresp
    exact Or.inr (Or.inl ⟨hct, j, te, r2,
      by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
      (probeTimedOut_append (by omega)).mpr hj,
      by rw [take_snoc_of_le (by omega)]; exact hrest⟩)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

theorem userTimeoutOk_snoc {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)}
    {reopened cookie : Bool} {e : Entry Message}
    (ok : UserTimeoutOk a tr)
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie)) :
    UserTimeoutOk a (tr ++ [e]) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hexp, hclose⟩ := hnp
  refine ⟨fun i t hi hut => ?_, fun i t hi hut hlen => ?_⟩
  · by_cases hlti : i < tr.length
    · rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hut
      have h2 := hexp i t hi hut
      obtain ⟨ha, hb⟩ := ok.1 i t hi hut
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · obtain ⟨k, t', hresp, hk, hnos⟩ := ha (by omega)
        have hltk : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk, fun j hj1 hj2 x m hj => ?_⟩
        rw [getElem?_snoc_lt (by omega)] at hj
        exact hnos j hj1 hj2 x m hj
      · obtain ⟨k, t', hresp, hk⟩ := hb h2
        have hltk : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
    · have hlen : (tr ++ [e]).length = tr.length + 1 := by simp
      exact ⟨fun h => by omega, fun h => by omega⟩
  · have hlti : i < tr.length := by simp at hlen; omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hut
    obtain ⟨k, t', hk, hresp⟩ := hclose i t hi hut
    have hltk : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    refine ⟨k, t', by rw [getElem?_snoc_lt hltk]; exact hk, ?_⟩
    rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
    · exact Or.inl (by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hri)
    · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hr1,
        by rw [inResponse_snoc_of_le tr e j k (Nat.le_of_lt hltk)]; exact hr2⟩

#print axioms timeoutCloseOk_snoc_nonClosed
#print axioms userTimeoutOk_snoc

end TcpLayerTopDataRfc
