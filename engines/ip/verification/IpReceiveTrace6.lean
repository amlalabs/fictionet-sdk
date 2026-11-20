import IpReceivedCauses6
import IpSavedPrefix6
import IpRebuiltContext6

namespace IpSpec.Interface
open FictionetSpec.Ip

structure ReceiveContext6 (cfg : Config) (p : Bytes) (limit nh position field : Nat) (first : Bool) : Prop where
  parsed : ParsedPrefix6 cfg p limit position field first
  ok : WellFormed6 p
  declared : limit = 40 + payloadLength6 p
  named : nh = byteAt p field
  mode : (position = 40 ∧ field = 6 ∧ first = true) ∨
    (payloadLength6 p ≤ 65535 ∧ ¬(v6PayloadLength p=0 ∧ byteAt p 6=0 ∧ validJumbo6 p = none))

theorem ReceiveContext6.initial (cfg : Config) (p : Bytes) (ok : WellFormed6 p) :
    ReceiveContext6 cfg p (40+payloadLength6 p) (byteAt p 6) 40 6 true :=
  ⟨.root ok.2.2 (by omega), ok, rfl, rfl, Or.inl ⟨rfl,rfl,rfl⟩⟩

theorem ReceiveContext6.problem {cfg : Config} {p : Bytes} {limit nh position field : Nat} {first : Bool}
    (context : ReceiveContext6 cfg p limit nh position field first)
    {code pointer : Nat} {exempt : Bool}
    (walked : walkFrom cfg p limit nh position field first = .problem code pointer exempt) :
    ReportCause6 cfg (problem6 p limit code pointer) := by
  rcases context.mode with ⟨pos,fld,flag⟩ | ⟨ordinary,normal⟩
  · rw [context.named,pos,fld,flag,context.declared] at walked
    obtain ⟨e,has,report⟩ := initial_problem_has_error cfg p context.ok code pointer exempt walked
    rw [context.declared]
    exact reportCause6_header cfg p _ code pointer e has report
  · apply context.parsed.problem_cause context.ok context.declared normal ordinary
    simpa only [context.named] using walked

structure FragmentContext6 (cfg : Config) (p : Bytes) (limit fp field : Nat) : Prop where
  parsed : ∃ first, ParsedPrefix6 cfg p limit fp field first
  ok : WellFormed6 p
  declared : limit = 40+payloadLength6 p
  named : byteAt p field=44
  inside : fp+8≤limit
  ordinary : payloadLength6 p≤65535
  guard : ¬(fragOffset p fp=0 ∧ fragNext p fp=0)

theorem ReceiveContext6.fragment {cfg : Config} {p : Bytes} {limit nh position field fp ff : Nat} {first : Bool}
    (context : ReceiveContext6 cfg p limit nh position field first)
    (walked : walkFrom cfg p limit nh position field first = .fragment fp ff) :
    FragmentContext6 cfg p limit fp ff := by
  obtain ⟨flag,parsed,named⟩ := context.parsed.fragment (multicast6 (destination6 p))
    (limit+1) nh fp ff context.named walked
  obtain ⟨_,_,inside⟩ := Reassembly6.walk_fragment cfg p limit _ _ _ _ _ _ context.parsed.bounds.2.1 walked
  obtain ⟨ordinary,guard⟩ := walk_fragment_checks cfg p limit _ _ _ _ _ _ walked
  exact ⟨⟨flag,parsed⟩,context.ok,context.declared,named,inside,ordinary,guard⟩

theorem FragmentContext6.atomic {cfg : Config} {p : Bytes} {limit fp field : Nat}
    (context : FragmentContext6 cfg p limit fp field)
    (whole : fragOffset p fp=0 ∧ fragMore p fp=false) :
    ReceiveContext6 cfg p limit (fragNext p fp) (fp+8) fp false := by
  obtain ⟨first,earlier⟩ := context.parsed
  have next : fragNext p fp≠0 := fun zero => context.guard ⟨whole.1,zero⟩
  have parsed := ParsedPrefix6.atomic earlier context.named context.inside whole next
  have base := earlier.fragment_base_nonzero context.named context.inside context.declared context.ordinary
  exact ⟨parsed,context.ok,context.declared,rfl,Or.inr ⟨context.ordinary,fun h=>base h.1⟩⟩

theorem FragmentContext6.fresh_zero {cfg : Config} {p : Bytes} {limit fp field : Nat}
    (context : FragmentContext6 cfg p limit fp field) (lm : Bool)
    (queueable : Queueable cfg p limit fp) :
    ∀ z, zeroIf6 cfg p limit fp field lm (piece6 p limit fp)=some z → SavedPrefix6 cfg z := by
  obtain ⟨first,parsed⟩ := context.parsed
  intro z present
  unfold zeroIf6 at present
  split at present
  next zero =>
    have offset : fragOffset p fp=0 := by
      change 8*fragOffset p fp=0 at zero
      omega
    have more : fragMore p fp=true := by
      cases flag : fragMore p fp with
      | true => rfl
      | false => exact False.elim (queueable.2.2.2 ⟨offset,flag⟩)
    have next : fragNext p fp≠0 := fun h=>context.guard ⟨offset,h⟩
    cases present
    exact ⟨p,limit,fp,field,lm,first,rfl,parsed,context.ok,context.declared,
      context.named,context.inside,context.ordinary,offset,more,next,queueable⟩
  next => cases present

theorem FragmentContext6.accumulated {cfg : Config} {p : Bytes} {limit fp field : Nat}
    (context : FragmentContext6 cfg p limit fp field) {s : Machine} (saved : SlotPrefixes6 cfg s)
    (lm : Bool) (queueable : Queueable cfg p limit fp) :
    ∀ z, (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
      (zeroIf6 cfg p limit fp field lm (piece6 p limit fp))).zero=some z → SavedPrefix6 cfg z := by
  apply savedPrefix6_accumulate
  · exact slotPrefixes6_lookup (key6 p fp) saved ⟨_,_,_,rfl⟩
  · exact context.fresh_zero lm queueable

theorem savedPrefix6_timeout_cause {cfg : Config} {z : Zero} (saved : SavedPrefix6 cfg z)
    (src dst : Bytes) (ident : Nat) : ReportCause6 cfg (timeExceeded (.v6 src dst ident) z) := by
  obtain ⟨p,limit,fp,field,lm,first,eq,parsed,ok,declared,named,inside,ordinary,zero,more,next,queueable⟩ := saved
  subst eq
  exact parsed.timeout_cause declared named inside ordinary zero more next queueable lm src dst ident

theorem FragmentContext6.misaligned {cfg : Config} {p : Bytes} {limit fp field : Nat}
    (context : FragmentContext6 cfg p limit fp field) (bad : ¬Aligned (piece6 p limit fp)) :
    ReportCause6 cfg (problem6 p limit 0 4) := by
  obtain ⟨first,parsed⟩ := context.parsed
  apply parsed.fragment_cause context.ok context.declared context.named context.inside context.ordinary
    .fragmentMisaligned 0 4 _ rfl
  exact fragment_misaligned_error cfg p limit fp field parsed.bounds.2.2.2.1
    context.inside context.ordinary context.guard bad

theorem FragmentContext6.too_long {cfg : Config} {p : Bytes} {limit fp field : Nat}
    (context : FragmentContext6 cfg p limit fp field) (aligned : Aligned (piece6 p limit fp))
    (long : 65535 < (if fragOffset p fp=0 then fp-40 else 0)+(piece6 p limit fp).finish) :
    ReportCause6 cfg (problem6 p limit 0 (fp+2)) := by
  obtain ⟨first,parsed⟩ := context.parsed
  have notAtomic : ¬(fragOffset p fp=0 ∧ fragMore p fp=false) := by
    rintro ⟨zero,_⟩
    have dataLength := (fragment_tail_facts p limit fp parsed.bounds.2.2.2.1 context.inside).2.2
    have length : (piece6 p limit fp).finish = limit-fp-8 := by
      simpa only [Fragment.finish, piece6, zero, Nat.mul_zero, Nat.zero_add] using dataLength
    simp only [zero, ite_true, length] at long
    have start := parsed.bounds.1
    have declared := context.declared
    have ordinary := context.ordinary
    have inside := context.inside
    omega
  apply parsed.fragment_cause context.ok context.declared context.named context.inside context.ordinary
    (.fragmentTooLong (fp+2)) 0 (fp+2) _ rfl
  exact fragment_tooLong_error cfg p limit fp field parsed.bounds.2.2.2.1
    context.inside context.ordinary aligned context.guard notAtomic long

theorem FragmentContext6.headless {cfg : Config} {p : Bytes} {limit fp field : Nat}
    (context : FragmentContext6 cfg p limit fp field)
    (initial : fragOffset p fp=0) (more : fragMore p fp=true)
    (headless : headersIncluded cfg p limit fp=false) :
    ReportCause6 cfg (problem6 p limit 3 0) := by
  obtain ⟨first,parsed⟩ := context.parsed
  apply parsed.fragment_cause context.ok context.declared context.named context.inside context.ordinary
    .firstFragmentIncomplete 3 0 _ rfl
  exact fragment_headless_error cfg p limit fp field parsed.bounds.2.2.2.1
    context.inside context.ordinary context.guard initial more headless

theorem receive6_preserves {cfg : Config} {s after : Machine} {p : Bytes}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (received : Receive6 cfg s p limit nh position field first lm fragmented after) :
    ReceiveContext6 cfg p limit nh position field first → SlotPrefixes6 cfg s → Reports6 cfg s →
    SlotPrefixes6 cfg after ∧ Reports6 cfg after := by
  induction received with
  | upper s after p limit nh position field first lm fragmented protocol fp walked dispatch =>
    intro context saved reports
    refine ⟨slotPrefixes6_of_slots (Reassembly6.dispatch6_slots dispatch) saved, ?_⟩
    cases dispatch <;> exact reports
  | noNext | discard | oversizeDrop | full | abandoned | duplicate | inconsistentDrop =>
    intro context saved reports
    exact ⟨saved,reports⟩
  | problem s p limit nh position field first lm fragmented code pointer exempt walked =>
    intro context saved reports
    exact ⟨slotPrefixes6_of_slots (by simp) saved,reports6_report reports _ _ (fun _=>context.problem walked)⟩
  | unaligned s p limit nh position field first lm fragmented fp f walked bad =>
    intro context saved reports
    exact ⟨slotPrefixes6_of_slots (by simp) saved,reports6_report reports _ _ (fun _=>(context.fragment walked).misaligned bad)⟩
  | tooLong s p limit nh position field first lm fragmented fp f walked aligned long =>
    intro context saved reports
    exact ⟨slotPrefixes6_of_slots (by simp) saved,reports6_report reports _ _ (fun _=>(context.fragment walked).too_long aligned long)⟩
  | headless s p limit nh position field first lm fragmented fp f walked aligned short initial more missing =>
    intro context saved reports
    exact ⟨slotPrefixes6_of_slots (by simp) saved,reports6_report reports _ _ (fun _=>(context.fragment walked).headless initial more missing)⟩
  | atomic s after p limit nh position field first lm fragmented fp f walked whole rest ih =>
    intro context saved reports
    exact ih ((context.fragment walked).atomic whole) saved reports
  | oversizeRemove | inconsistentRemove | ecnConflict | finishTooLong =>
    intro context saved reports
    exact ⟨slotPrefixes6_put_none _ saved,reports⟩
  | overlap s p limit nh position field first lm fragmented fp f r walked queueable fits found live collision =>
    intro context saved reports
    exact ⟨slotPrefixes6_put_abandon _ _ saved,reports⟩
  | keep s p limit nh position field first lm fragmented fp f walked queueable fits room clean incomplete =>
    intro context saved reports
    have accumulated := (context.fragment walked).accumulated saved lm queueable
    exact ⟨slotPrefixes6_put_some _ _ saved (fun _=>accumulated),reports⟩
  | finish s after p limit nh position field first lm fragmented fp f n z out code walked queueable fits room clean
      done sized reassembled ecn chosen rest ih =>
    intro context saved reports
    have zeroSaved := (context.fragment walked).accumulated saved lm queueable z done.2.2
    have rebuilt := savedPrefix6_rebuilt_context zeroSaved out code (by rw [reassembled.1]; exact sized.1)
    rw [reassembled.1] at rebuilt
    obtain ⟨ok,declared,ordinary,normal,named,parsed⟩ := rebuilt
    have nextContext : ReceiveContext6 cfg (rebuildEcn6 z out code) (z.header.length+n)
        z.nextHeader z.header.length z.nextHeaderField false :=
      ⟨parsed,ok,declared,named.symm,Or.inr ⟨ordinary,normal⟩⟩
    exact ih nextContext (slotPrefixes6_put_none _ saved) reports

theorem receive6_initial_preserves {cfg : Config} {s after : Machine} {p : Bytes} {lm : Bool}
    (received : Receive6 cfg s p (40+payloadLength6 p) (byteAt p 6) 40 6 true lm false after)
    (ok : WellFormed6 p) (saved : SlotPrefixes6 cfg s) (reports : Reports6 cfg s) :
    SlotPrefixes6 cfg after ∧ Reports6 cfg after :=
  receive6_preserves received (ReceiveContext6.initial cfg p ok) saved reports

#print axioms receive6_preserves
#print axioms receive6_initial_preserves
#print axioms ReceiveContext6.fragment
#print axioms FragmentContext6.atomic
#print axioms FragmentContext6.accumulated
#print axioms savedPrefix6_timeout_cause
end IpSpec.Interface
