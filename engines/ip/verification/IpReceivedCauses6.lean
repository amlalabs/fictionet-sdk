import IpParsedSemantics6
import IpErrorFragments6
import IpRebuiltPrefix6
import IpErrorActions6

namespace IpSpec.Interface
open FictionetSpec.Ip

theorem ParsedPrefix6.root_flag {cfg : Config} {p : Bytes} {limit position field : Nat} {first : Bool}
    (parsed : ParsedPrefix6 cfg p limit position field first)
    (atRoot : position = 40) (hop : byteAt p 6 = 0) : first = true := by
  cases parsed with
  | root => rfl
  | resumedRoot bound long no => exact False.elim (no hop)
  | routing earlier => have long := earlier.bounds.1; omega
  | options earlier => have long := earlier.bounds.1; omega
  | atomic earlier => have long := earlier.bounds.1; omega

theorem ParsedPrefix6.root_eq {cfg : Config} {p : Bytes} {limit position field : Nat} {first : Bool}
    (_parsed : ParsedPrefix6 cfg p limit position field first)
    (declared : limit = 40 + payloadLength6 p)
    (normal : ¬ (v6PayloadLength p = 0 ∧ byteAt p 6 = 0 ∧ validJumbo6 p = none)) :
    ipv6Walk (protocolConfig6 cfg) p = chainAt6 cfg p limit 40 6 true := by
  have no : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none) := by
    intro bad
    exact normal ⟨bad.1, bad.2.1, by simp [validJumbo6, bad.2.2]⟩
  unfold ipv6Walk
  rw [ite_eq_right no]
  simp only [chainAt6, v6NextHeader, v6Payload, declared,
    Nat.add_sub_cancel_left]
  rfl

theorem ParsedPrefix6.problem_header_fits {cfg : Config} {p : Bytes}
    {limit position field : Nat} {first : Bool}
    (parsed : ParsedPrefix6 cfg p limit position field first)
    (declared : limit = 40 + payloadLength6 p)
    (normal : ¬ (v6PayloadLength p = 0 ∧ byteAt p 6 = 0 ∧ validJumbo6 p = none))
    {code pointer : Nat} {exempt : Bool}
    (walked : walkFrom cfg p limit (byteAt p field) position field first = .problem code pointer exempt) :
    byteAt p 6 ≠ 0 ∨ 48 + 8 * byteAt p 41 ≤ limit := by
  by_cases hop : byteAt p 6 = 0
  · rcases parsed.hop_validation hop with ⟨pos, fld⟩ | ready
    · have flag := parsed.root_flag pos hop
      subst pos fld
      rw [flag, declared] at walked
      exact Or.inr (by rw [declared]; exact root_problem_header_fits cfg p code pointer exempt hop normal walked)
    · exact Or.inr ready.1
  · exact Or.inl hop

theorem ParsedPrefix6.problem_cause {cfg : Config} {p : Bytes}
    {limit position field : Nat} {first : Bool}
    (parsed : ParsedPrefix6 cfg p limit position field first)
    (wellFormed : WellFormed6 p) (declared : limit = 40 + payloadLength6 p)
    (normal : ¬ (v6PayloadLength p = 0 ∧ byteAt p 6 = 0 ∧ validJumbo6 p = none))
    (ordinary : payloadLength6 p ≤ 65535)
    {code pointer : Nat} {exempt : Bool}
    (walked : walkFrom cfg p limit (byteAt p field) position field first = .problem code pointer exempt) :
    ReportCause6 cfg (problem6 p limit code pointer) := by
  have normalHere : ¬ (first = true ∧ byteAt p field = 0 ∧ v6PayloadLength p = 0 ∧ validJumbo6 p = none) := by
    rintro ⟨flag, next, base, absent⟩
    obtain ⟨pos, fld⟩ := parsed.bounds.2.2.2.2 flag
    subst pos fld
    exact normal ⟨base, next, absent⟩
  obtain ⟨e, has, report⟩ := walk_problem_sound cfg p limit (multicast6 (destination6 p))
    (limit+1) (byteAt p field) position field first parsed.bounds.2.2.2.1 parsed.bounds.2.2.1
    normalHere code pointer exempt walked
  have global : ChainHasError (ipv6Walk (protocolConfig6 cfg) p) e := by
    rw [parsed.root_eq declared normal]
    exact (parsed.includes ordinary).errors e has
  have rawHas := reported_chain_has_error (protocolConfig6 cfg) p e wellFormed.2.2 wellFormed.2.1
    code pointer report global
  have header := parsed.problem_header_fits declared normal walked
  have taken := (ipv6HasError_take_prefix (protocolConfig6 cfg) p limit (by rw [declared]; omega)
    header (by omega) e).mpr rawHas
  apply reportCause6_header cfg p limit code pointer e _ report
  simpa only [problem6, errorLimit6, normal, ite_false] using taken

theorem ParsedPrefix6.fragment_header_fits {cfg : Config} {p : Bytes}
    {limit position field : Nat} {first : Bool}
    (parsed : ParsedPrefix6 cfg p limit position field first) (named : byteAt p field = 44) :
    byteAt p 6 ≠ 0 ∨ 48 + 8 * byteAt p 41 ≤ limit := by
  by_cases hop : byteAt p 6 = 0
  · rcases parsed.hop_validation hop with ⟨_, fld⟩ | ready
    · rw [fld] at named
      omega
    · exact Or.inr ready.1
  · exact Or.inl hop

theorem ParsedPrefix6.fragment_cause {cfg : Config} {p : Bytes}
    {limit position field : Nat} {first : Bool}
    (parsed : ParsedPrefix6 cfg p limit position field first)
    (ok : WellFormed6 p) (declared : limit = 40 + payloadLength6 p)
    (named : byteAt p field = 44) (inside : position + 8 ≤ limit)
    (ordinary : payloadLength6 p ≤ 65535) (e : Ipv6Error) (code pointer : Nat)
    (has : ChainHasError (walkChain (protocolConfig6 cfg) (payloadLength6 p) 44 field false position
      (slice p position (limit-position)) (v6PayloadLength p)) e)
    (report : e.report = .parameterProblem code pointer) :
    ReportCause6 cfg (problem6 p limit code pointer) := by
  have base := parsed.fragment_base_nonzero named inside declared ordinary
  have normal : ¬ (v6PayloadLength p = 0 ∧ byteAt p 6 = 0 ∧ validJumbo6 p = none) := fun h => base h.1
  have resumed := parsed.resume (by rw [named]; decide)
  have includes := resumed.includes ordinary
  have rootError : ChainHasError (ipv6Walk (protocolConfig6 cfg) p) e := by
    rw [parsed.root_eq declared normal]
    apply includes.errors
    simpa only [chainAt6, named] using has
  have rawHas := reported_chain_has_error (protocolConfig6 cfg) p e ok.2.2 ok.2.1 code pointer report rootError
  have quoted := (ipv6HasError_take_prefix (protocolConfig6 cfg) p limit (by omega)
    (parsed.fragment_header_fits named) (by omega) e).mpr rawHas
  apply reportCause6_header cfg p limit code pointer e _ report
  simpa only [problem6, errorLimit6, normal, ite_false] using quoted

set_option linter.unusedSimpArgs false in
theorem fragment_zero_entry (cfg : Config) (p : Bytes) (limit position field : Nat)
    (bounded : limit ≤ p.length) (inside : position+8≤limit)
    (ordinary : payloadLength6 p≤65535) (zero : fragOffset p position=0)
    (more : fragMore p position=true) (next : fragNext p position≠0)
    (queueable : Queueable cfg p limit position) :
    ∃ e ∈ (walkChain (protocolConfig6 cfg) (payloadLength6 p) 44 field false position
      (slice p position (limit-position)) (v6PayloadLength p)).exts,
      ∃ i, e.ext = .fragment 0 true i := by
  obtain ⟨tailLength, word, dataLength⟩ := fragment_tail_facts p limit position bounded inside
  have head : byteAt (slice p position (limit-position)) 0 = fragNext p position := by
    simpa only [Nat.add_zero, fragNext] using byteAt_slice p position (limit-position) 0 (by omega)
  have flag : be16 p (position+2)%2=1 := by simpa only [fragMore, beq_iff_eq] using more
  have offset : be16 p (position+2)/8=0 := zero
  have aligned : (limit-position-8)%8=0 := by
    have a := queueable.1 more
    rw [dataLength] at a
    exact a
  have short : position-40+(limit-position-8)≤65535 := by
    have a := queueable.2.1
    simp only [zero, ite_true, Fragment.finish, piece6, offset, Nat.mul_zero, Nat.zero_add] at a
    change position-40+(piece6 p limit position).bytes.length≤65535 at a
    rwa [dataLength] at a
  rw [walkChain.eq_def]
  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, ordinary,
    show ¬payloadLength6 p>65535 by omega, tailLength, show ¬limit-position<8 by omega,
    word, head, offset, flag, next, aligned, show ¬position-40+(limit-position-8)>65535 by omega]

theorem ParsedPrefix6.timeout_cause {cfg : Config} {p : Bytes}
    {limit position field : Nat} {first : Bool}
    (parsed : ParsedPrefix6 cfg p limit position field first)
    (declared : limit = 40 + payloadLength6 p) (named : byteAt p field = 44)
    (inside : position+8≤limit) (ordinary : payloadLength6 p≤65535)
    (zero : fragOffset p position=0) (more : fragMore p position=true)
    (next : fragNext p position≠0) (queueable : Queueable cfg p limit position)
    (lm : Bool) (src dst : Bytes) (ident : Nat) :
    ReportCause6 cfg (timeExceeded (.v6 src dst ident) (zero6of cfg p limit position field lm)) := by
  have base := parsed.fragment_base_nonzero named inside declared ordinary
  have normal : ¬(v6PayloadLength p=0 ∧ byteAt p 6=0 ∧ validJumbo6 p = none) := fun h => base h.1
  have resumed := parsed.resume (by rw [named]; decide)
  obtain ⟨entry, member, id, shape⟩ := fragment_zero_entry cfg p limit position field
    parsed.bounds.2.2.2.1 inside ordinary zero more next queueable
  have rootMember : entry ∈ (ipv6Walk (protocolConfig6 cfg) p).exts := by
    rw [parsed.root_eq declared normal]
    apply (resumed.includes ordinary).fragments
    simpa only [chainAt6, named] using member
  have quotedMember : entry ∈ (ipv6Walk (protocolConfig6 cfg) (p.take limit)).exts := by
    rw [ipv6Walk_take_prefix (protocolConfig6 cfg) p limit (by omega)
      (parsed.fragment_header_fits named) (by omega)]
    exact rootMember
  refine ⟨.reassemblyTimeout, fun quote => ⟨.timeExceeded 1 quote, rfl, ?_, quote, rfl⟩⟩
  exact ⟨entry, quotedMember, id, shape⟩

#print axioms ParsedPrefix6.problem_cause
#print axioms ParsedPrefix6.fragment_cause
#print axioms fragment_zero_entry
#print axioms ParsedPrefix6.timeout_cause
end IpSpec.Interface
