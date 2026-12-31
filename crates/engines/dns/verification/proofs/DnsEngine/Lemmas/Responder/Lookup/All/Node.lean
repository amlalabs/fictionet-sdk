import DnsEngine.Lemmas.Responder.Lookup.All.Names

/-! # The records of one name are in the reply

A zone has the records of a name at the name itself, or at the wildcard that covers it (`Source`). The rules for the two are alike: the reply has a
copy of each record that is asked for (`SaysAll.copied`), and says NOERROR when the way ends there (`SaysAll.answered`). -/

open DnsResponderRun DnsResponderStore DnsResponderLookupChain

set_option autoImplicit false

namespace DnsResponderFull

variable {p : Dns.Run.Responder} {q full : Dns.Message} {qn : Dns.Question} {n source : Dns.Name} {put : Dns.RR → Dns.RR} {z : HeldZone}
  {x a : Dns.RR}

theorem SaysAll.answered (all : SaysAll p q full qn) (kept : WellKept p.zones) (isQuestion : qn ∈ q.question) (reaches : Reaches p.zones q qn n)
    (speaks : SpeaksFor p.zones q qn z n) (has : Has z n) (src : Source qn z n source put) (terminal : Terminal qn z source) :
    full.rcode = Dns.Rcode.noError := by
  refine all.noError kept isQuestion reaches (final_of kept isQuestion speaks (src.not_followed (kept.rules z speaks.isZone) terminal))
    (fun long => src.noDname (long.match kept isQuestion speaks)) fun ⟨_, speaks', absent, noStar, _⟩ => ?_
  obtain rfl := one_speaker kept isQuestion speaks speaks'
  exact has.elim absent noStar

/-- The CNAME of a node does not count when there are records of the QTYPE beside it. -/
theorem SaysAll.copied (all : SaysAll p q full qn) (kept : WellKept p.zones) (reaches : Reaches p.zones q qn n)
    (speaks : SpeaksFor p.zones q qn z n) (src : Source qn z n source put) (held : a ∈ z.2.2) (owner : Dns.Name.Equiv a.name source)
    (wanted : Wanted qn a) (notBeside : a.type.val = Dns.RRType.cname → ¬ Dns.BesideCnameAnswers z.2.1 z.2.2 qn.qtype.val source) :
    put a ∈ full.answer := by
  have rules := kept.rules z speaks.isZone
  have ⟨rclass, _⟩ := rules.in_zone a held
  refine all.asked reaches speaks ?_
  by_cases terminal : Terminal qn z source
  · refine .row (src.told a held owner wanted) (src.owner a owner) (src.not_followed rules terminal) ?_ nofun
    rw [src.type]
    refine wanted.elim id fun isCname => ?_
    rcases terminal with asks | asks | none_ | beside
    · exact .inl (asks.trans isCname.symm)
    · exact .inr (.inl asks)
    · exact (none_ ⟨a, held, rclass, owner, isCname⟩).elim
    · exact (notBeside isCname beside).elim
  · simp only [Terminal, not_or, not_not] at terminal
    obtain ⟨notCname, notAny, ⟨c, held', rclass', owner', isCname⟩, notBeside⟩ := terminal
    suffices type : a.type.val = Dns.RRType.cname from .alias (src.followed rules held owner type notCname notAny notBeside)
    refine wanted.elim (fun selects => ?_) id
    -- only the types that may be beside a CNAME are left, and the query asks for none of them
    have beside := rules.cname_exclusive c held' isCname a held (owner.trans owner'.symm) (rclass.trans rclass'.symm)
    by_contra other
    refine notBeside ⟨?_, a, held, rclass, owner, ?_⟩ <;>
      simp only [Dns.BesideCnameType, Dns.QuestionSelectsType, Dns.RRType.cname, Dns.RRType.any, Dns.RRType.mailb, Dns.RRType.maila, Dns.RRType.mb,
        Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.md, Dns.RRType.mf] at * <;> omega

/-- When there are records of the QTYPE beside the CNAME of a node, the reply has no CNAME for the name. -/
theorem SaysAll.no_cname (all : SaysAll p q full qn) (kept : WellKept p.zones) (isQuestion : qn ∈ q.question) (speaks : SpeaksFor p.zones q qn z n)
    (src : Source qn z n source put) (beside : Dns.BesideCnameAnswers z.2.1 z.2.2 qn.qtype.val source) (mem : x ∈ full.answer)
    (owner : Dns.Name.Equiv x.name n) : x.type.val ≠ Dns.RRType.cname := fun type => by
  have other : qn.qtype.val ≠ Dns.RRType.cname ∧ qn.qtype.val ≠ Dns.RRType.any := by
    have := beside.1
    simp only [Dns.BesideCnameType, Dns.RRType.cname, Dns.RRType.any] at *
    omega
  obtain ⟨-, _, speaks', is⟩ := all.followed kept mem type other.1 other.2
  obtain rfl := one_speaker kept isQuestion speaks (SpeaksFor.congr speaks' owner)
  exact src.not_followed (kept.rules z speaks.isZone) (.inr (.inr (.inr beside))) x (is.congr owner)

end DnsResponderFull
