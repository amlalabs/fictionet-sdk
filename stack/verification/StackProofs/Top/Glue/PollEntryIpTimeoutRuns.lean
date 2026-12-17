import StackProofs.Top.Glue.PollEntryIpTakenRuns
import StackProofs.Top.Glue.PollEntryIpTimedEvents

/-! Where an open reassembly comes from, whatever its timeout: after a step of the RFC host
it was there before with the same first clock, or this step opened it at its own time. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {wide cfg : HostConfig} {ch : Whole.Choices}

/-- An open reassembly of `q'` was open in `q`, or began at the time of `e`. One that was
open is unchanged, or the step came with no finished reassembly held. -/
def Opened (ch : Whole.Choices) (cfg : HostConfig) (q q' : Whole.State) (e : Whole.Ev) : Prop :=
  ∀ k r, (k, r) ∈ q'.reasm →
    (∃ old, (k, old) ∈ q.reasm ∧ old.first = r.first ∧ (old = r ∨ q.held = none)) ∨
    (Whole.whole (.fixed cfg) ch).time e = some r.first

private theorem opened_frag {q q' : Whole.State} {e : Whole.Ev} {k0 : Key} {r' : Reassembly}
    {now : Nat} (held : q.held = none)
    (time : (Whole.whole (.fixed cfg) ch).time e = some now)
    (entry : r'.first = now ∨ ∃ old, (k0, old) ∈ q.reasm ∧ r'.first = old.first)
    (next : q'.reasm = q.reasm.filter (fun e => decide (e.1 ≠ k0)) ++ [(k0, r')]) :
    Opened ch cfg q q' e := by
  intro k r inside
  rw [next] at inside
  rcases List.mem_append.mp inside with was | new
  · exact .inl ⟨r, (List.mem_filter.mp was).1, rfl, .inl rfl⟩
  · simp only [List.mem_singleton, Prod.mk.injEq] at new
    obtain ⟨rfl, rfl⟩ := new
    rcases entry with began | ⟨old, was, same⟩
    · exact .inr (by rw [time, began])
    · exact .inl ⟨old, was, same.symm, .inr held⟩

theorem step_opened {q q' : Whole.State} {e : Whole.Ev} (hs : Whole.Step cfg ch q e q') :
    Opened ch cfg q q' e := by
  have frag4 : ∀ {q q' : Whole.State} {e : Whole.Ev} {now p link},
      (Whole.whole (.fixed cfg) ch).time e = some now →
      Whole.Step cfg ch q (.frag4 now p link) q' → Opened ch cfg q q' e := by
    intro q q' e now p link time step
    obtain ⟨r', hf⟩ := Whole.step_frag4_facts step
    refine opened_frag (r' := r') hf.held_none time ?_ (by
      rcases hf.next_state with ⟨_, next⟩ | ⟨_, next⟩ <;> rw [next])
    rcases hf.entry with ⟨_, rfl⟩ | ⟨old, was, _, _, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨old, was, rfl⟩
  have frag6 : ∀ {q q' : Whole.State} {e : Whole.Ev} {now p group position field},
      (Whole.whole (.fixed cfg) ch).time e = some now →
      Whole.Step cfg ch q (.frag6 now p group position field) q' → Opened ch cfg q q' e := by
    intro q q' e now p group position field time step
    obtain ⟨r', hf⟩ := Whole.step_frag6_facts step
    refine opened_frag (r' := r') hf.held_none time ?_ (by
      rcases hf.next_state with ⟨_, next⟩ | ⟨_, next⟩ <;> rw [next])
    rcases hf.entry with ⟨_, rfl⟩ | ⟨old, was, _, choice⟩
    · exact .inl rfl
    · rcases choice with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact .inr ⟨old, was, rfl⟩
  have evicted : ∀ {old : Key}, Opened ch cfg (q.evict old) q' e → Opened ch cfg q q' e := by
    intro old after k r inside
    rcases after k r inside with ⟨before, was, first, same⟩ | began
    · exact .inl ⟨before, (List.mem_filter.mp was).1, first, same⟩
    · exact .inr began
  by_cases touch : IpLayerRuns.TouchesReasm e
  · rcases IpLayerRuns.touches_cases e touch with ⟨k0, gone⟩ | ⟨now, p, link, rfl⟩ |
      ⟨now, p, g, pos, fld, rfl⟩ | ⟨now, p, link, old, rfl⟩ | ⟨now, p, g, pos, fld, old, rfl⟩
    · obtain ⟨next, _, _⟩ := IpLayerRuns.step_remove hs gone
      intro k r inside
      rw [next] at inside
      exact .inl ⟨r, (List.mem_filter.mp inside).1, rfl, .inl rfl⟩
    · exact frag4 rfl hs
    · exact frag6 rfl hs
    · exact evicted (frag4 rfl (Whole.step_evict4_iff.mp hs).2)
    · exact evicted (frag6 rfl (Whole.step_evict6_iff.mp hs).2)
  · obtain ⟨next, _⟩ := IpLayerRuns.step_frame hs touch
    intro k r inside
    rw [next] at inside
    exact .inl ⟨r, inside, rfl, .inl rfl⟩

theorem takenStep_opened {q q' : Whole.State} {e : Whole.Ev} (hs : TakenStep wide cfg ch q e q') :
    Opened ch wide q q' e := by
  cases e with
  | reject6 _ _ _ _ owe =>
    obtain ⟨_, rfl⟩ := hs
    intro k r inside
    exact .inl ⟨r, by cases owe <;> exact inside, rfl, .inl rfl⟩
  | handBack6 _ _ _ _ owe =>
    obtain ⟨_, rfl⟩ := hs
    intro k r inside
    exact .inl ⟨r, by cases owe <;> exact inside, rfl, .inl rfl⟩
  | completeReasmReject6 _ k _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs
    intro k r inside
    exact .inl ⟨r, (List.mem_filter.mp inside).1, rfl, .inl rfl⟩
  | _ => exact step_opened (takenStep_plain rfl hs)

/-- A step with no time of its own, or one that comes before `r` is due, keeps `r` when `r`
is unfinished and sound. -/
theorem takenStep_untimed_keeps {q q' : Whole.State} {e : Whole.Ev} {k : Key} {r : Reassembly}
    (hinv : IpLayerRuns.SpecInv q) (hs : TakenStep wide cfg ch q e q') (hmem : (k, r) ∈ q.reasm)
    (hun : ¬ ∃ n z, Finished r n z) (hsound : IpLayerRuns.Sound r)
    (untimed : (Whole.whole (.fixed wide) ch).time e = none) : (k, r) ∈ q'.reasm :=
  takenStep_keeps_entry (t := r.first + FictionetSpec.Ip.Host.timeout wide k + 1) hinv hs hmem hun hsound
    (Nat.lt_succ_self _) (fun _ some' => by rw [untimed] at some'; cases some')
    (fun _ some' => by rw [untimed] at some'; cases some')

/-- An event about an IPv4 reassembly changes no path and no IPv6 state. -/
theorem takenStep_timed_paths {q q' : Whole.State} {e : Whole.Ev} {k : Key} (about : timedKey4 e = some k)
    (hs : TakenStep wide cfg ch q e q') : q'.paths = q.paths := by
  cases e with
  | frag4 _ _ _ => obtain ⟨_, _, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hs <;> rfl
  | discardOverlap4 _ _ _ => obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hs; rfl
  | expireReasm4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; rfl
  | _ => cases about

/-- After it each open reassembly was open before, unchanged, or is an IPv4 one. -/
theorem takenStep_timed_entry {q q' : Whole.State} {e : Whole.Ev} {k : Key} (about : timedKey4 e = some k)
    (hs : TakenStep wide cfg ch q e q') : ∀ entry ∈ q'.reasm,
      entry ∈ q.reasm ∨ ∃ a b pr i, entry.1 = .v4 a b pr i := by
  have added {k0 : Key} {r : Reassembly} (v4 : ∃ a b pr i, k0 = .v4 a b pr i) :
      ∀ entry ∈ q.reasm.filter (fun e => decide (e.1 ≠ k0)) ++ [(k0, r)],
        entry ∈ q.reasm ∨ ∃ a b pr i, entry.1 = .v4 a b pr i := fun entry held => by
    rcases List.mem_append.mp held with was | new
    · exact .inl (List.mem_filter.mp was).1
    · rw [List.mem_singleton.mp new]; exact .inr v4
  cases e with
  | frag4 _ p _ =>
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hs <;> exact added ⟨_, _, _, _, rfl⟩
  | discardOverlap4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hs; exact fun _ held => .inl (List.mem_filter.mp held).1
  | expireReasm4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact fun _ held => .inl (List.mem_filter.mp held).1
  | _ => cases about

#print axioms step_opened
#print axioms takenStep_opened
#print axioms takenStep_untimed_keeps

end StackGlue.Poll
