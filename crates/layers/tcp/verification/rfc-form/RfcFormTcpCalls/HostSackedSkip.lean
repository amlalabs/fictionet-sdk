import RfcFormTcpCalls.RefusalsDue
import RfcFormTcpUniqSackedSkip

/-! # A host's log sends no reported text again (`HostSackedSkipOk`)

It holds in every reading when it holds in the host's own (`hostSackedSkipOk_of_reading`), and a log that
grows by events that send no text keeps it. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

variable {Message : Type}

/-- The event sends a segment that carries text on a connection. -/
def HostEv.sendsText : HostEv Message → Bool
  | .conn _ x => (entries [x.ev]).any Entry.sendsText
  | _ => false

/-- The host's events send no text on a connection. -/
def SendsNoText (es : List (CallsEv Message)) : Prop := (toHostLog es).any HostEv.sendsText = false

theorem record_sends_no_text {nm : Nat} {L : List (HostEv Message)} (quiet : L.any HostEv.sendsText = false) :
    (entries ((subLog nm L).map Tagged.ev)).any Entry.sendsText = false := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [List.any_cons, Bool.or_eq_false_iff] at quiet
    cases e with
    | conn n x =>
      by_cases same : n = nm
      · simp only [subLog, same, ↓reduceIte, List.map_cons]
        rw [← List.singleton_append, entries_append, List.any_append, Bool.or_eq_false_iff]
        exact ⟨quiet.1, ih quiet.2⟩
      · simp only [subLog, same, ↓reduceIte]
        exact ih quiet.2
    | _ => exact ih quiet.2

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {log es : List (CallsEv Message)}
  {cs : Nat → List (Inc Message)} {sackRuns : Nat → Nat}

/-- What one reading shows of a log holds in every reading of the log, also when it has grown by events
that send no text. -/
theorem hostSackedSkipOk_of_reading (reads : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies)
    (clean : CleanStarts log cs)
    (skips : ∀ nm ∈ names (toHostLog log), ∀ c ∈ cs nm, SackedSkipOk (sackRuns (nameRow nm)) c.agreed (entries c.log))
    (quiet : SendsNoText es := by rfl) : HostSackedSkipOk cfgOf secret tolPpm cfg sackRuns (log ++ es) cookies := by
  intro cs' reads' nm named
  have two := reads'.1 nm named
  have none_ := record_sends_no_text (nm := nm) quiet
  rw [toHostLog_append, subLog_append] at two
  by_cases old : nm ∈ names (toHostLog log)
  · exact sackedSkipOk_of_reads (reads.1 nm old) two (clean nm old).1 (clean nm old).2 none_ (skips nm old)
  · rw [not_named old, List.nil_append] at two
    exact sackedSkipOk_of_no_text two none_

/-- A log that grows by events that send no text sends no reported text again if it did not before. -/
theorem HostSackedSkipOk.append (skips : HostSackedSkipOk cfgOf secret tolPpm cfg sackRuns log cookies)
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies) (clean : CleanStarts log cs)
    (quiet : SendsNoText es := by rfl) : HostSackedSkipOk cfgOf secret tolPpm cfg sackRuns (log ++ es) cookies :=
  hostSackedSkipOk_of_reading reads clean (skips cs reads) quiet

end TcpProtoSpec.HostCalls
