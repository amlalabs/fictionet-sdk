import Dns.Witnesses.Fixtures

section

/-!
# Replies whose RCODE is not that of the last name

`loop.ex.` is an alias of itself. A reply with that alias and NXDOMAIN, or YXDOMAIN, breaks `RcodeOfLastName`: the loop has no last name. So does
NXDOMAIN for an alias of a name that exists. NXDOMAIN for an alias of a name that is not there meets it.
-/

namespace Dns.LastNameWitnesses
open Dns.Run Dns.Satisfiable Dns.AuditWitnesses Dns.ResponderWitnesses

@[simp] def loopN : Name := nm ["loop", "ex"]
@[simp] def toSelf : RR := ⟨loopN, 5, 1, 300, .cname loopN⟩
@[simp] def qLoop : Message := ⟨hdr 66 false 0 false false 0, [⟨loopN, 1, 1⟩], [], [], []⟩
/-- The alias alone, with the RCODE `code`. -/
@[simp] def rLoop (code : Fin 16) : Message := ⟨hdr 66 true 0 true false code, [⟨loopN, 1, 1⟩], [toSelf], [], []⟩

/-- The alias leads back to itself, and it is never the last name. -/
theorem no_last {code : Fin 16} {n : Name} : ¬ LastName ⟨loopN, 1, 1⟩ (rLoop code).answer n := by
  rintro ⟨led, last⟩
  refine last ⟨toSelf, List.mem_singleton_self _, rfl, rfl, ?_⟩
  induction led with
  | question _ same => exact same.symm
  | cname r _ mem _ _ target =>
    obtain rfl := List.mem_singleton.mp mem
    cases target
    rfl
  | equiv _ _ _ same ih => exact (ih fun ⟨c, mem, type, rclass, owner⟩ => last ⟨c, mem, type, rclass, owner.trans same⟩).trans same

/-- NXDOMAIN on a loop is refuted, whatever the server holds. -/
theorem nxDomain_on_loop_rejected (p : Responder) : ¬ ResponderFullOk p qLoop (rLoop 3) := by
  rintro ⟨-, -, -, -, -, -, -, -, missing, -⟩
  obtain ⟨_, isQuestion, _, last, -⟩ := missing rfl
  obtain rfl := List.mem_singleton.mp isQuestion
  exact no_last last

/-- So is YXDOMAIN. -/
theorem yxDomain_on_loop_rejected (p : Responder) : ¬ ResponderFullOk p qLoop (rLoop 6) := by
  rintro ⟨-, -, -, -, -, -, -, -, -, tooLong⟩
  obtain ⟨_, isQuestion, _, last, -⟩ := tooLong rfl
  obtain rfl := List.mem_singleton.mp isQuestion
  exact no_last last

/-! ## An alias of another name -/

@[simp] def goneN : Name := nm ["gone", "ex"]
@[simp] def toGone : RR := ⟨anN, 5, 1, 300, .cname goneN⟩
/-- A query for the addresses of `an.ex.`, an alias. -/
@[simp] def qAlias : Message := ⟨hdr 67 false 0 false false 0, [⟨anN, 1, 1⟩], [], [], []⟩
/-- NXDOMAIN, with an alias from `an.ex.` -/
@[simp] def rAlias (alias_ : RR) : Message := ⟨hdr 67 true 0 true false 3, [⟨anN, 1, 1⟩], [alias_], [], []⟩

/-- `gone.ex.` is not in the zone, so NXDOMAIN is its RCODE. -/
theorem nxDomain_for_missing_target_ok : RcodeOfLastName [(zone, 1, [soaRR, ns1RR, nsA, toGone])] [] qAlias (rAlias toGone) := by
  refine ⟨fun _ => ⟨_, List.mem_singleton_self _, goneN, ⟨?_, ?_⟩, .inl ⟨_, List.mem_singleton_self _, rfl, by decide, by decide⟩⟩,
    (absurd · (by decide))⟩
  · exact .cname toGone goneN (List.mem_singleton_self _) rfl rfl rfl (.question _ rfl) (by decide) (by decide)
  · rintro ⟨_, mem, -, -, owner⟩
    obtain rfl := List.mem_singleton.mp mem
    exact absurd owner (by decide)

/-- `www.ex.` is in the zone, so NXDOMAIN is refuted. -/
theorem nxDomain_for_present_target_rejected : ¬ RcodeOfLastName [(zone, 1, zdataSig)] [] qAlias (rAlias anCnameWww) := by
  rintro ⟨missing, -⟩
  obtain ⟨_, isQuestion, n, ⟨led, last⟩, gone⟩ := missing rfl
  obtain rfl := List.mem_singleton.mp isQuestion
  have ends : Name.Equiv n anN ∨ Name.Equiv n wwwN := by
    clear last gone
    induction led with
    | question _ same => exact .inl same
    | cname r _ mem _ _ target =>
      obtain rfl := List.mem_singleton.mp mem
      cases target
      exact .inr rfl
    | equiv _ _ _ same ih => exact ih.imp same.symm.trans same.symm.trans
  rcases ends with same | same
  · exact last ⟨anCnameWww, List.mem_singleton_self _, rfl, rfl, same.symm⟩
  · rcases gone with ⟨_, isZone, _, _, absent⟩ | ⟨⟨_, blocked, -⟩, -⟩
    · obtain rfl := List.mem_singleton.mp isZone
      exact absent ((nameExists_congr same).mpr (by decide))
    · cases blocked

end Dns.LastNameWitnesses

end
