import TcpLayer.Lemmas.Calls.AbortedOver

/-! # A record whose user aborted its connection has none

"Delete the TCB, enter CLOSED state, and return" (RFC 9293 3.10.5, ABORT). So it is in every reading of the log that
rfc/tcp allows. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpTop

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-- A record with an ABORT and no OPEN after it has no connection: in every reading, its last log has the ABORT or is
not live. -/
theorem over_of_abort {whole : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag}
    (reads : HostReads cfgOf secret tolPpm cfg whole cs cookies) {nm : Nat} (named : nm ∈ names whole)
    {before after : List (Tagged Message)} {x : Tagged Message} (split : subLog nm whole = before ++ x :: after) {t : Nat}
    (abort : x.ev = .entry (.user t .abort)) (none_ : (entries (after.map Tagged.ev)).any Entry.openCall = false)
    {c : Inc Message} {l : List (Ev Message)} (now : current (cs nm) (subLog nm whole).length = some (c, l)) :
    (entries l).any Entry.abortCall = true ∨ connectionLive c.agreed (entries l) c.start.isReopened = false := by
  have record := reads.1 nm named
  obtain ⟨last, isLast⟩ : ∃ last, (cs nm).getLast? = some last := by
    obtain ⟨⟨_, _, is, -⟩, -⟩ := record
    exact ⟨_, List.getLast?_eq_some_getLast (by rw [is]; exact List.cons_ne_nil _ _)⟩
  have length : (subLog nm whole).length = ((cs nm).map fun z => z.own).flatten.length := by
    have := congrArg List.length record.2.2.2.2.2.1
    simpa using this
  rw [length, Uniq.current_last _ _ isLast] at now
  cases now
  refine TcpLayerCalls.last_after_abort (t := t) none_ (cs nm) none (before.map Tagged.ev) record.2.1 record.2.2.2.2.2.2.2.2 ?_ _ isLast
  rw [← record.2.2.2.2.2.1, split, List.map_append, List.map_cons, abort]

#print axioms over_of_abort

end TcpTop
