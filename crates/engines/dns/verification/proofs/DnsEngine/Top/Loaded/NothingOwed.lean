import DnsEngine.Lemmas.Responder.Lookup.Full.Kept
import DnsEngine.Top.Loaded.ByZones
import DnsEngine.Top.Loaded.Tables

/-! # No reply is owed on a loop

A reply with one of the RCODEs of an answer has every alias that the query leads to (`ByZones.alias`). On a loop these are the aliases that lead back
to themselves, so NOERROR breaks the rule that a loop is an error (RFC 1034, section 3.6.2). NXDOMAIN and YXDOMAIN speak of the last name of
the chain (RFC 6604, section 3). There is none: each name that the reply leads to has its alias in it. -/

open Aeneas Aeneas.Std
open DnsResponderRun DnsResponderStore DnsResponderLookupChain DnsResponderFull

set_option autoImplicit false

namespace DnsLoaded

/-! ## A loop in the answer -/

section Answer

variable {answer : List Dns.RR} {cls : Fin (2 ^ 16)} {n m again : Dns.Name}

/-- The CNAMEs along a way through the answer, to which others can be added at its end. -/
theorem chain_of (way : Relation.ReflTransGen (Shows answer cls) n m) :
    ∃ chain, (∀ r ∈ chain, r ∈ answer) ∧ ∀ rest, Dns.CnameChainFrom cls m rest → Dns.CnameChainFrom cls n (chain ++ rest) := by
  induction way using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], nofun, fun _ => id⟩
  | head first _ ih =>
    obtain ⟨c, mem, type, rclass, owner, t, rdata, there⟩ := first
    obtain ⟨chain, inAnswer, extend⟩ := ih
    refine ⟨c :: chain, by simpa [mem] using inAnswer, fun rest led => ⟨type, rclass, owner, t, rdata, ?_⟩⟩
    have led := extend rest led
    show Dns.CnameChainFrom cls t (chain ++ rest)
    cases joined : chain ++ rest with
    | nil => trivial
    | cons r tail =>
      rw [joined] at led
      exact ⟨led.1, led.2.1, led.2.2.1.trans there.symm, led.2.2.2⟩

theorem loop_in {qn : Dns.Question} (toLoop : Relation.ReflTransGen (Shows answer qn.qclass) qn.qname n)
    (around : Relation.TransGen (Shows answer qn.qclass) n again) (same : Dns.Name.Equiv again n) : Dns.CnameLoopIn qn answer := by
  obtain ⟨m, way, last, mem, type, rclass, owner, t, rdata, there⟩ := Relation.TransGen.tail'_iff.mp around
  obtain ⟨before, inAnswer, extend⟩ := chain_of toLoop
  obtain ⟨loop, inAnswer', extend'⟩ := chain_of way
  have round := extend' [last] ⟨type, rclass, owner, t, rdata, trivial⟩
  refine ⟨before ++ loop, last, t, fun r isHere => ?_, by simpa using extend _ round, rdata, ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at isHere
    rcases isHere with (isHere | isHere) | rfl
    · exact inAnswer r isHere
    · exact inAnswer' r isHere
    · exact mem
  · cases joined : loop ++ [last] with
    | nil => simp at joined
    | cons r tail =>
      rw [joined] at round
      exact ⟨r, by rw [List.append_assoc, joined]; simp, round.2.2.1.trans (same.symm.trans there.symm)⟩

end Answer

/-! ## No reply is owed -/

variable {p : Dns.Run.Responder} {on : Dns.Transport} {q full : Dns.Message} {qn : Dns.Question}

/-- No reply is owed to a query that leads into a loop. The query has one question and EDNS version 0, or none: other queries get FORMERR or
BADVERS, and no zone is asked. -/
theorem nothing_owed (kept : WellKept p.zones) (standard : q.header.opcode.val = Dns.Opcode.query) (one : q.question = [qn])
    (version : ∀ opt, q.opt? = some opt → opt.version.val = 0) (loop : LeadsIntoLoop p q) : ¬ Owed p on q full := fun is => by
  have rules := DnsResponderSpec.responderFullOk_iff.mp is.rules
  have by_ := is.byZones kept standard one version
  obtain ⟨qn', isQuestion, n, again, toLoop, around, same⟩ := loop
  obtain rfl : qn = qn' := (List.mem_singleton.mp (one ▸ isQuestion)).symm
  obtain ⟨_, first, -⟩ := Relation.TransGen.head'_iff.mp around
  have start := by_.along (.question _ (eqv_refl _)) toLoop
  rcases is.answers with noError | denied
  · obtain ⟨m, before, last⟩ := Relation.TransGen.tail'_iff.mp around
    have round := by_.along start.2 before
    exact rules.cname_loop qn isQuestion first.notCname first.notAny (loop_in start.1 (.tail' round.1 (by_.next round.2 last).1) same) noError
  -- each name that the reply leads to has an alias
  · let Comes (v : Dns.Name) := ∃ e, Relation.ReflTransGen (LeadsOn p q qn) v e ∧ Dns.Name.Equiv e n
    have next {v} : Comes v → ∃ v' w, Dns.Name.Equiv v v' ∧ LeadsOn p q qn v' w ∧ Comes w := by
      rintro ⟨e, leads, atLoop⟩
      rcases Relation.ReflTransGen.cases_head leads with rfl | ⟨w, first, rest⟩
      · obtain ⟨w, first, rest⟩ := Relation.TransGen.head'_iff.mp around
        exact ⟨n, w, atLoop, first, again, rest, same⟩
      · exact ⟨v, w, eqv_refl _, first, e, rest, atLoop⟩
    have aliased {m} (led : Dns.AnswerName qn full.answer qn.qclass m) : ∃ v w, Dns.Name.Equiv m v ∧ LeadsOn p q qn v w ∧ Comes w := by
      induction led with
      | question m named =>
        obtain ⟨v, w, at_, leads⟩ := next ⟨n, toLoop, eqv_refl _⟩
        exact ⟨v, w, named.trans at_, leads⟩
      | cname c t mem _ type rdata _ _ _ ih =>
        obtain ⟨_, w, at_, leads, comes⟩ := ih
        obtain ⟨z, speaks, ⟨x, said, isCname, there⟩, -⟩ := leads.held
        obtain ⟨v, w', at', leads'⟩ := next comes
        exact ⟨v, w', (by_.one_target speaks ⟨said, isCname, there⟩ mem type rdata at_).trans at', leads'⟩
      | equiv m m' _ named ih =>
        obtain ⟨v, w, at_, leads⟩ := ih
        exact ⟨v, w, named.symm.trans at_, leads⟩
    have last : ∃ m, Dns.Run.LastName qn full.answer m := by
      rcases denied with denied | denied
      · obtain ⟨_, mem, m, last, -⟩ := rules.last_name.1 denied
        exact ⟨m, List.mem_singleton.mp (one ▸ mem) ▸ last⟩
      · obtain ⟨_, mem, m, last, -⟩ := rules.last_name.2 denied
        exact ⟨m, List.mem_singleton.mp (one ▸ mem) ▸ last⟩
    obtain ⟨m, led, last⟩ := last
    obtain ⟨v, w, at_, leads, -⟩ := aliased led
    obtain ⟨c, mem, type, rclass, owner, -⟩ := (by_.next (.equiv _ _ led at_) leads).1
    exact last ⟨c, mem, type, rclass, owner.trans at_.symm⟩

/-! ## The server that runs -/

/-- The zones that a program loaded are well kept. -/
theorem well_kept {M Z R B O S X : Type} {MI : fictionet_engine_dns.responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI)
    {limits : fictionet_engine_dns.responder.Limits} {udp : Nat} {loads : Loads} {s : fictionet_engine_dns.responder.Server M Z R B O S X}
    (given : Given (engine MI) limits udp loads s) : WellKept (dataOf MI s).zones :=
  let ⟨_, good, _⟩ := (tables hlaw given).good
  wellKept_of good

end DnsLoaded
