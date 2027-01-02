import IpLayer.Top.Routed.Expire

/-! # What IP does between two packets

`Readied`: from one state IP came to another by events of the rules that need no packet, all at one time. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerId4
open IpLayerExpire (activeSlots)
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- By the events `es`, at the time `call` and without a packet, `s` and `st` became `s'` and `st'`. -/
structure Readied (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted) (call : U64)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState) (es : List IpNativeRoutedEv)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st' : IpEvolvedState) : Prop where
  run : ReasonedRun c₀ st (hostIds s.host) es st' (hostIds s'.host)
  between : ∀ e ∈ es, Between call.val e
  at_ : RoutedAt mem c₀ h s' st'
  /-- IP has no more to do: a reassembly that ends makes place for the message it may owe. -/
  work : 2 * activeSlots mem s' + st'.q.owed.length ≤ 2 * activeSlots mem s + st.q.owed.length
  /-- Nothing else changes in the rules. -/
  rest : st' = { st with q := { st.q with
    pmtu4 := st'.q.pmtu4, paths := { st.q.paths with paths := st'.q.paths.paths }, aged := st'.q.aged
    reasm := st'.q.reasm, owed := st'.q.owed, errors6 := st'.q.errors6, refused := st'.q.refused } }
  redirect : redirOf s'.host = redirOf s.host
  clock : s'.host.now = s.host.now ∨ s'.host.now = call
  /-- An event brings the clock to the call. -/
  moved : es ≠ [] → s'.host.now = call

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c₀ : Config} {h : Hosted} {call : U64}
  {s s1 s2 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st st1 st2 : IpEvolvedState} {es es1 : List IpNativeRoutedEv}

/-- No event of the rules. -/
theorem Readied.still (at_ : RoutedAt mem c₀ h s1 st) (idle : (hostIds s.host).Idle (hostIds s1.host))
    (redirect : redirOf s1.host = redirOf s.host) (clock : s1.host.now = s.host.now ∨ s1.host.now = call)
    (table : s1.reasm = s.reasm := by rfl) :
    Readied mem c₀ h call s st [] s1 st where
  run := CountedRun.nil.idle idle
  between := List.forall_mem_nil _
  at_ := at_
  work := by unfold activeSlots; rw [table]
  rest := rfl
  redirect := redirect
  clock := clock
  moved := fun some_ => (some_ rfl).elim

theorem Readied.trans (first : Readied mem c₀ h call s st es s1 st1) (next : Readied mem c₀ h call s1 st1 es1 s2 st2) :
    Readied mem c₀ h call s st (es ++ es1) s2 st2 where
  run := first.run.append next.run
  between := List.forall_mem_append.mpr ⟨first.between, next.between⟩
  at_ := next.at_
  work := next.work.trans first.work
  rest := next.rest.trans (by rw [first.rest])
  redirect := next.redirect.trans first.redirect
  clock := next.clock.elim (fun same => same ▸ first.clock) .inr
  moved := fun some_ => by
    by_cases none_ : es1 = []
    · subst none_
      exact next.clock.elim (·.trans (first.moved (by simpa using some_))) id
    · exact next.moved none_

/-- The clock is no later than the call's. -/
theorem Readied.by_call (ready : Readied mem c₀ h call s st es s1 st1) (forward : s.host.now.val ≤ call.val) :
    s1.host.now.val ≤ call.val :=
  ready.clock.elim (fun same => same ▸ forward) fun same => same ▸ le_rfl

/-- The later of a time and the clock is still the call's. -/
theorem Readied.later (ready : Readied mem c₀ h call s st es s1 st1) {t : Nat} (is : call.val = max t s.host.now.val) :
    call.val = max t s1.host.now.val := by
  rcases ready.clock with same | same <;> rw [same] <;> omega

/-- The end of reassemblies. -/
theorem Ended.readied (ended : Ended mem c₀ h call s st es s1 st1) : Readied mem c₀ h call s st es s1 st1 where
  run := ended.run
  between := ended.between
  at_ := ended.at_
  work := ended.work
  rest := by rw [ended.rest]
  redirect := ended.redirect
  clock := ended.idle.imp (fun same => congrArg (·.host.now) same.2) And.right
  moved := fun some_ => ended.idle.elim (fun same => (some_ same.1).elim) And.right

end IpLayerTop
