import DnsResolverLogStep

/-! # The events each call shows, and `Inv2` across calls

`eventsOf2`: a `Lookup` input that began a lookup shows `begin` with its
request; a `Drain` that took an output shows it with the clock; a reply handed
in the way the stack hands one in (`Call.reply`) that names a lookup shows
the reply for that lookup's handle, with the clock and the server the route
names (the UDP source, or a TCP connection's remote end). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Classical

/-- The server a reply on `route` came from. -/
noncomputable def srcOf {L S A C Q P X : Usize} (s : Dns L S A C Q P X) : Route → Option Dns.Endpoint
  | .Udp _ rem => some (epOf rem)
  | .Tcp key =>
    match Option.ofResult (reply.connection_remote s.connections s.connection_count key) with
    | some (some e) => some (epOf e)
    | _ => none

/-- What one call shows of the lookups. -/
noncomputable def eventsOf2 {B : Type} {L S A C Q P X R : Usize} (s : Dns L S A C Q P X)
    (c : Call S B R) (a : Returned) (s' : Dns L S A C Q P X) : List (LEv S) :=
  match c, a with
  | .step (.Lookup req), _ =>
    if (∃ p ∈ live s'.lookups, p.request = req) ∧
        ¬ (∃ p ∈ live s.lookups, p.request.handle = req.handle) then [.begin req] else []
  | .step .Drain, .stepped (some o) => [.out s.now o]
  | .reply route _, .replied at_ _ =>
    match (live s.lookups)[at_.val]? with
    | some p => [.reply p.request.handle s.now (srcOf s route)]
    | none => []
  | _, _ => []

/-- A reply event keeps `Inv2` when nothing is queued. -/
theorem Inv2.snoc_reply {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {s : Dns L S A C Q P X} (h : Inv2 m tr s) (hn : NoQ s) (hh : U64) (src : Option Dns.Endpoint) :
    Inv2 m (tr ++ [.reply hh s.now src]) s := by
  have hlife : ∀ h', lifeOf (tr ++ [.reply hh s.now src]) h' = lifeOf tr h' ++ [.reply hh s.now src] := by
    intro h'; rw [lifeOf_snoc]; rfl
  have hrec : ∀ xs, QueueProofs.Holds s.output xs → ∀ h' d,
      recordOfServer (tr ++ [.reply hh s.now src]) xs s.now.val h' d =
        recordOfServer tr xs s.now.val h' d ++ (bevOf h' d (.reply hh s.now src : LEv S)).toList := by
    intro xs hxs h' d
    unfold recordOfServer
    rw [qsends_noq _ _ _ xs (hn xs hxs), hlife, List.filterMap_append]
    simp only [List.append_nil]
    cases hb : bevOf h' d (.reply hh s.now src : LEv S) <;> simp [hb]
  refine ⟨h.slots, h.handles, fun p hp => ?_, h.servers, h.queries, fun e he t ht => ?_,
    fun xs hxs h' d => ?_, fun xs hxs p hp j hj hjc t0 ht0 => ?_⟩
  · rw [lastBegin_snoc]; exact h.begun p hp
  · rcases List.mem_append.mp he with he | he
    · exact h.clock e he t ht
    · simp at he; subst he; simp [LEv.time?] at ht; omega
  · rw [hrec xs hxs]
    cases hb : bevOf h' d (.reply hh s.now src : LEv S) with
    | none => simpa using h.backoff xs hxs h' d
    | some b =>
      have : b = .reply := by
        simp only [bevOf] at hb
        split at hb
        · exact (Option.some.inj hb).symm
        · cases hb
      subst this
      exact (h.backoff xs hxs h' d).snoc_reply
  · rw [hrec xs hxs] at ht0
    cases hb : bevOf p.request.handle (serverOf p.request j hj) (.reply hh s.now src : LEv S) with
    | none => rw [hb] at ht0; simp at ht0; exact h.armed xs hxs p hp j hj hjc t0 ht0
    | some b =>
      have : b = .reply := by
        simp only [bevOf] at hb
        split at hb
        · exact (Option.some.inj hb).symm
        · cases hb
      subst this
      rw [hb] at ht0
      simp only [Option.toList_some, lastSend_snoc_reply] at ht0
      cases ht0

/-- A `Drain` moves the queue's first output to the run's events, at the clock. -/
theorem drain_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (out : Option Output) (s' : Dns L S A C Q P X) (h : K m tr s)
    (hd : Dns.step s .Drain = ok (out, s')) :
    K m (tr ++ (match out with | some o => [LEv.out s.now o] | none => [])) s' := by
  sorry

end DnsResolverLog
