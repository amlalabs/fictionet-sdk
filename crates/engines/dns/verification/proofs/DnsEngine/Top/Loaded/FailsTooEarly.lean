import Dns.Witnesses.ProtoSpec
import DnsEngine.Top.Loaded.OutOfRoom

/-! # A server that fails too early

SERVFAIL has to wait until no reply fits. Each server here has room for one record, and one record is all that the query needs. A server that
counts more than that, and fails, has no reason that `CannotSay` or `OutOfRoom` allows (`OneWillDo.no_reason`, `OneWillDo.has_room`):

* it counts an address that it may not send, because the zone below a cut has it (`address_of_the_child`);
* it counts every RRset of the name, where one will do for ANY over UDP (`every_rrset`);
* it counts the CNAME of a name that has the TYPE asked for next to it (`alias_beside`).

The last server fails where it owes no reply at all: it is asked for a copy of its zone. That is a reason to refuse, and not to fail
(`nothing_owed`, `no_copy_given`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun Dns.Run Dns.Roles Dns.Satisfiable Dns.ResponderWitnesses

set_option autoImplicit false

namespace DnsLoaded.FailsTooEarly

/-- The server owes a reply of one record, and the query does not lead into a loop. -/
def OneWillDo (p : Responder) (on : Dns.Transport) (q : Dns.Message) : Prop :=
  ¬ LeadsIntoLoop p q ∧ ∃ owed, Owed p on q owed ∧ (recordsOf owed).length = 1

/-- With room for one record the server has no reason to fail. -/
theorem OneWillDo.no_reason {p : Responder} {on : Dns.Transport} {q : Dns.Message} (will : OneWillDo p on q) : ¬ CannotSay p 1 on q
  | .loop loop => will.1 loop
  | .tooLong _ more => have ⟨_, owed, isOwed, one⟩ := will; absurd (more owed isOwed) (by omega)

theorem OneWillDo.has_room {loads : Loads} {p : Responder} {on : Dns.Transport} {q : Dns.Message} (will : OneWillDo p on q) :
    ¬ OutOfRoom loads p 1 on q := fun room =>
  have ⟨_, owed, isOwed, one⟩ := will; absurd (room.more owed isOwed) (by omega)

/-- The mail exchange `sub.ex.` of `ex.` has an address in the zone `ex.`, but it is below the cut there. -/
theorem address_of_the_child : OneWillDo respMx (.tcp 0) qMx :=
  ⟨no_loop (by decide), rMx [], {
    rules := mx_alone_full_ok
    tells := {
      answer := fun x mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨_, List.mem_singleton_self _, rfl, exN, .question _ rfl, _,
          ⟨List.mem_singleton_self _, rfl, .inl ⟨by decide, fun h => absurd h.1.1 (by decide)⟩⟩, .own (by simp) rfl (.inl (.inl rfl))⟩
      authority := nofun
      additional := nofun
      options := nofun
      one := by decide }
    answers := .inl rfl }, rfl⟩

/-! ## ANY over UDP -/

/-- The same server, asked for every TYPE of `ex.` over UDP. The name has three RRsets, and this is the reply with one of them. -/
@[simp] def qAny : Dns.Message := ⟨hdr 64 false 0 false false 0, [⟨exN, 255, 1⟩], [], [], []⟩
@[simp] def rAny : Dns.Message := ⟨hdr 64 true 0 true false 0, [⟨exN, 255, 1⟩], [mxSub], [], []⟩
abbrev respAny : Responder := { respMx with minimalAnyOnUdp := true }

/-- The answer has no CNAME, so it is about `ex.` alone. -/
theorem any_name {qn : Dns.Question} (isQuestion : qn ∈ qAny.question) {n : Dns.Name} (led : Dns.AnswerName qn rAny.answer 1 n) :
    qn = ⟨exN, 255, 1⟩ ∧ Dns.Name.Equiv n exN := by
  obtain rfl := List.mem_singleton.mp isQuestion
  exact ⟨rfl, answerName_no_cname (by decide) led⟩

theorem any_answer : Dns.ZoneAnswerComplete zoneP 1 (configuredP ++ [mxSub, subA]) qAny rAny
    (ParentDsAt respAny.zones qAny (zoneP, 1, configuredP ++ [mxSub, subA])) true := by
  refine ⟨zoneStructure_append zoneStructureP (by decide), fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => by decide, ?_, ?_,
    fun _ _ _ _ _ _ _ _ x mem _ _ => by obtain rfl := List.mem_singleton.mp mem; decide⟩
  · intro _ qn isQuestion _ _ notAny n led
    exact absurd (congrArg (·.qtype.val) (any_name isQuestion led).1) notAny
  · intro _ qn isQuestion _ n led _ _
    obtain ⟨rfl, same⟩ := any_name isQuestion led
    refine fun _ => ⟨15, ⟨mxSub, by simp, rfl, same.symm, rfl⟩, fun a mem _ _ type => ?_⟩
    simp [configuredP] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd type (by decide) | exact ⟨mxSub, by simp, sameRR_refl _⟩

theorem any_wildcard : Dns.ZoneWildcardRules zoneP 1 (configuredP ++ [mxSub, subA]) qAny rAny
    (ParentDsAt respAny.zones qAny (zoneP, 1, configuredP ++ [mxSub, subA])) true := by
  intro qn isQuestion _ n led _
  have name_exists : zoneP.NameExists 1 (configuredP ++ [mxSub, subA]) n := (nameExists_congr (any_name isQuestion led).2).mpr (by decide)
  refine ⟨fun none_ => absurd name_exists none_, fun none_ => absurd name_exists none_, fun _ => ⟨fun _ => by decide, fun x mem _ _ => ?_⟩⟩
  obtain rfl := List.mem_singleton.mp mem
  exact .inl ⟨mxSub, by simp, sameRR_refl _⟩

theorem any_one_full_ok : ResponderFullOk respAny qAny rAny .udp := by
  refine ⟨rfl, ⟨false, by unfold Dns.RecursionResponseRules; decide⟩, aa_of (by decide) (by decide),
    ⟨by unfold Dns.AnswerRRSetsComplete; decide, axfrAnswerOk_of_not (by decide)⟩, mx_alone_ok, fun h => absurd h (by decide), ?_,
    cnameLoopSignalled_of_no_cname (by decide), rcodeOfLastName_of_not (by decide) (by decide)⟩
  intro _ _ _ _ _ z held
  obtain rfl := List.mem_singleton.mp held
  refine ⟨any_answer, any_wildcard, ?_, dsAtCutRules_of_type (by decide), ?_⟩
  · rintro _ _ _ _ (nx | ⟨-, open_⟩)
    · exact absurd nx (by decide)
    · refine absurd (fun qn isQuestion rclass => ?_) open_
      obtain rfl := List.mem_singleton.mp isQuestion
      exact ⟨mxSub, by simp, rclass.resolve_right (by decide), .question _ rfl, by decide, .inr fun ⟨_, isAlias, _, type, _⟩ => by
        obtain rfl := List.mem_singleton.mp isAlias
        exact absurd type (by decide)⟩
  · intro _ qn isQuestion _ n led c isCut below
    obtain rfl := List.mem_singleton.mp isCut
    exact absurd (below_trans' (below_of_eqv' (any_name isQuestion led).2.symm) below) (by decide)

/-- A name with three RRsets, where one will do. -/
theorem every_rrset : OneWillDo respAny .udp qAny :=
  ⟨no_loop (by decide), rAny, {
    rules := any_one_full_ok
    tells := {
      answer := fun x mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨_, List.mem_singleton_self _, rfl, exN, .question _ rfl, _,
          ⟨List.mem_singleton_self _, rfl, .inl ⟨by decide, fun h => absurd h.1.1 (by decide)⟩⟩, .own (by simp) rfl (.inl (by decide))⟩
      authority := nofun
      additional := nofun
      options := nofun
      one := by decide }
    answers := .inl rfl }, rfl⟩

/-! ## A TYPE next to an alias -/

/-- `an.ex.` is an alias, and has its signature next to that. The query asks for the signature. -/
abbrev respSig : Responder := { respMx with zones := [(zone, 1, zdataSig)], held := zdataSig }

theorem signature_full_ok : ResponderFullOk respSig qSigAn rSigAn := by
  refine full_of _ rfl rfl rfl rfl (by unfold Dns.RecursionResponseRules; decide) (aa_of (by decide) (by decide))
    (by unfold Dns.AnswerRRSetsComplete; decide) (axfrAnswerOk_of_not (by decide)) (additional_none (by decide) rfl) ?_
    (cnameLoopSignalled_of_no_cname (by decide)) (rcodeOfLastName_of_not (by decide) (by decide))
  intro z held
  obtain rfl := List.mem_singleton.mp held
  refine servedZoneRules_of ⟨beside_node_ok.1, beside_node_ok.2, ?_⟩ (dsAtCutRules_of_no_cuts rfl) (referralRules_of_no_cuts rfl)
  rintro _ _ _ _ (nx | ⟨-, open_⟩)
  · exact absurd nx (by decide)
  · exact absurd (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide) (by decide) _) open_

/-- The server answers with the signature, and does not follow the alias. -/
theorem not_followed : ¬ LeadsIntoLoop respSig qSigAn := fun loop => by
  obtain ⟨_, isQuestion, _, ⟨z, speaks, -, beside⟩, -, -⟩ := loop.first
  obtain rfl := List.mem_singleton.mp isQuestion
  obtain rfl := List.mem_singleton.mp speaks.isZone
  exact beside anSig (.own (by simp) rfl (.inl (.inl rfl))) rfl rfl

theorem alias_beside : OneWillDo respSig (.tcp 0) qSigAn :=
  ⟨not_followed, rSigAn, {
    rules := signature_full_ok
    tells := {
      answer := fun x mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨_, List.mem_singleton_self _, rfl, _, .question _ rfl, _,
          ⟨List.mem_singleton_self _, rfl, .inl ⟨by decide, fun h => absurd h.1.1 (by decide)⟩⟩, .own (by simp) rfl (.inl (.inl rfl))⟩
      authority := nofun
      additional := nofun
      options := nofun
      one := by decide }
    answers := .inl rfl }, rfl⟩

/-! ## Nothing owed -/

/-- The same server as in the first example, asked for a copy of its zone. -/
@[simp] def qAxfr : Dns.Message := ⟨hdr 65 false 0 false false 0, [⟨exN, 252, 1⟩], [], [], []⟩

/-- No RR that answers a query for a copy is an SOA. -/
theorem no_soa {z : HeldZone} {n : Dns.Name} {x : Dns.RR} (said : InAnswer ⟨exN, 252, 1⟩ z n x) : x.type.val ≠ Dns.RRType.soa := by
  intro type
  cases said with
  | own _ _ wanted | wildcard _ _ _ _ _ wanted => exact absurd wanted (by rw [Wanted, type]; decide)
  | dname _ isDname => exact absurd (type.symm.trans isDname) (by decide)
  | synthesized _ made => exact absurd (type.symm.trans made.2.1) (by decide)

theorem owes_no_copy {on : Dns.Transport} {full : Dns.Message} : ¬ Owed respMx on qAxfr full := by
  rintro ⟨⟨_, _, _, ⟨_, starts⟩, _, _, zones, _⟩, tells, answers⟩
  have ⟨given, works⟩ : full.rcode ≠ Dns.Rcode.refused ∧ full.rcode ≠ Dns.Rcode.servFail := by rcases answers with is | is | is <;> rw [is] <;> decide
  have rules := (zones rfl (by decide) nofun (given ·.2.1) (works ·.1) _ (List.mem_singleton_self _)).1
  obtain ⟨noName, tooLong⟩ := rules.2.2.1 ⟨exN, 252, 1⟩ (by simp) rfl exN (.question _ rfl) ⟨by decide, fun h => absurd h.1.1 (by decide)⟩ (by decide)
    (Or.inr (Or.inr (by decide)))
  have noError := answers.resolve_right (·.elim noName tooLong)
  obtain ⟨x, first, type⟩ := (starts ⟨_, List.mem_singleton_self _, rfl⟩).resolve_left (· noError)
  obtain ⟨qn, isQuestion, -, _, -, _, -, said⟩ := tells.answer x (List.mem_of_mem_head? first)
  obtain rfl := List.mem_singleton.mp isQuestion
  exact no_soa said type

theorem nothing_owed {on : Dns.Transport} : ¬ CannotSay respMx 1 on qAxfr
  | .loop loop => no_loop (by decide) loop
  | .tooLong ⟨_, isOwed⟩ _ => owes_no_copy isOwed

theorem no_copy_given {loads : Loads} {p : Responder} {most : Nat} {on : Dns.Transport} : ¬ OutOfRoom loads p most on qAxfr := fun room =>
  room.given _ (List.mem_singleton_self _) (.transfer (.inl rfl))

end DnsLoaded.FailsTooEarly
