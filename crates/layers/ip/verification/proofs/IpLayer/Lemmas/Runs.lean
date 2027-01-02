import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.HostSettings
import RfcFormIpHost
import IpLayer.Lemmas.SpecFields.HostState
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.SpecFields.StepReasm6
import IpLayer.Lemmas.SpecFields.StepReasm
import IpLayer.Lemmas.SpecFields.HostStepAnyIds4

/-! # Facts about runs of `Whole.Step` that need no Rust

* `Runs` inversion, the reassembly table of a run stays key-distinct, a finished slot is the held one
  (`SpecInv`), and the reassembly table (with `held`) of a run is determined by its log (`runs_det`).
* `OnTimeLog` of a log one event longer (`onTimeLog_snoc`), of a longer log (`onTimeLog_append`), and of a
  shorter one (`onTimeLog_prefix`).
* `Overdue` reads only the reassembly table. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerReassemble

theorem pairwise_unique_val {α β : Type} {l : List (α × β)}
    (hpw : l.Pairwise (fun a b => a.1 ≠ b.1)) {k : α} {v1 v2 : β}
    (h1 : (k, v1) ∈ l) (h2 : (k, v2) ∈ l) : v1 = v2 := by
  induction l with
  | nil => cases h1
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with h2eq | h2'
      · exact (Prod.mk.inj h2eq).2.symm
      · exact absurd rfl (hpw.1 (k, v2) h2')
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact absurd rfl (hpw.1 (k, v1) h1')
      · exact ih hpw.2 h1' h2'

theorem pairwise_filter {α β : Type} [DecidableEq α] {l : List (α × β)}
    (hpw : l.Pairwise (fun a b => a.1 ≠ b.1)) (k : α) :
    (l.filter (fun e => decide (e.1 ≠ k))).Pairwise (fun a b => a.1 ≠ b.1) :=
  hpw.filter _

theorem pairwise_append_fresh {α β : Type} {l : List (α × β)}
    (hpw : l.Pairwise (fun a b => a.1 ≠ b.1)) (k : α) (v : β)
    (hfresh : ∀ v', (k, v') ∉ l) :
    (l ++ [(k, v)]).Pairwise (fun a b => a.1 ≠ b.1) := by
  rw [List.pairwise_append]
  refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst hb
  intro heq
  have haeq : a = (k, a.2) := Prod.ext heq rfl
  rw [haeq] at ha
  exact hfresh a.2 ha

end IpLayerReassemble

namespace IpLayerRuns
open IpLayerReassemble

/-- The start of a run of the whole-host spec: an initial state holding the
IPv6 addresses and router the host is configured with. -/
abbrev Start (H : Whole.Hosts) (q : Whole.State) : Prop :=
  Whole.State.Initial q ∧ H.Start q

/-- A run of the whole-host spec with the IPv4 Identification rule left out
(`Whole.HostStepAnyIds4`): every other rule of `HostStep` holds at each step.
The IP layer keeps the rule it gives in its place over the datagrams drawn
(`IpLayerId4.DrawsRun`). -/
abbrev Runs (H : Whole.Hosts) (ch : Whole.Choices) (l : List Whole.Ev) (q : Whole.State) : Prop :=
  Machines.Rfc.Runs (Start H) (Whole.HostStepAnyIds4 H ch) l q

/-- `Whole.OnTimeLog` over the runs `Runs`: each timed event of the log, run
from a state a run of the log before it reaches, finds no slot overdue. -/
def OnTimeLog (H : Whole.Hosts) (ch : Whole.Choices) (log : List Whole.Ev) : Prop :=
  ∀ pre e post q t, log = pre ++ e :: post → Runs H ch pre q →
    (Whole.wholeAnyIds4 H ch).time e = some t → ¬ q.Overdue t

variable {cfg : HostConfig} {ch : Whole.Choices} {H : Whole.Hosts}

theorem runs_nil_inv {q : Whole.State} (h : Runs H ch [] q) : Whole.State.Initial q := by
  have key : ∀ L q', Runs H ch L q' → L = [] → Whole.State.Initial q' := by
    intro L q' h
    cases h with
    | nil hi => intro _; exact hi.1
    | @snoc log q0 q1 e0 h0 hs => intro hL; exact absurd hL (by simp)
  exact key [] q h rfl

theorem runs_nil_start {q : Whole.State} (h : Runs H ch [] q) : H.Start q := by
  have key : ∀ L q', Runs H ch L q' → L = [] → H.Start q' := by
    intro L q' h
    cases h with
    | nil hi => intro _; exact hi.2
    | @snoc log q0 q1 e0 h0 hs => intro hL; exact absurd hL (by simp)
  exact key [] q h rfl

theorem runs_nil_six {q : Whole.State} (h : Runs H ch [] q) : q.six = H.six₀ :=
  (runs_nil_start h).1

theorem runs_snoc_inv {l : List Whole.Ev} {e : Whole.Ev} {q' : Whole.State}
    (h : Runs H ch (l ++ [e]) q') : ∃ q, Runs H ch l q ∧ Whole.HostStepAnyIds4 H ch q e q' := by
  have key : ∀ L q', Runs H ch L q' → ∀ l e, L = l ++ [e] →
      ∃ q, Runs H ch l q ∧ Whole.HostStepAnyIds4 H ch q e q' := by
    intro L q' h
    cases h with
    | nil hi => intro l e hL; exact absurd hL.symm (by simp)
    | @snoc log q0 q1 e0 h0 hs =>
      intro l e hL
      obtain ⟨hl, he⟩ := List.append_inj' hL.symm (by simp)
      have he' : e = e0 := by simpa using he
      subst hl; subst he'
      exact ⟨q0, h0, hs⟩
  exact key _ q' h l e rfl

/-- The events that change what the reassembly table holds or what is held. -/
def TouchesReasm : Whole.Ev → Prop
  | .frag4 .. | .discardOverlap4 .. | .completeReasm4 .. | .completeReasmIcmp4 .. | .dropReasm4 .. | .expireReasm4 ..
  | .frag6 .. | .completeReasm6 .. | .completeReasmIcmp6 .. | .completeReasmFrag6 .. | .completeReasmReject6 ..
  | .dropReasm6 .. | .releaseHeld .. | .expireReasm6 .. => True
  | _ => False

/-- Every other event keeps the reassembly table and what is held. -/
theorem step_frame {q q' : Whole.State} {e : Whole.Ev}
    (hs : Whole.Step cfg ch q e q') (hne : ¬ TouchesReasm e) :
    q'.reasm = q.reasm ∧ q'.held = q.held := by
  cases e <;> try exact absurd trivial hne
  case refused => exact hs.elim
  all_goals
    simp only [Whole.Step, Whole.State.owe, Whole.Aged] at hs
    aesop

/-- A step keeps the link MTU unless it receives a link MTU notice. -/
theorem step_linkMtu_frame {q q' : Whole.State} {e : Whole.Ev}
    (step : Whole.Step cfg ch q e q') (other : ∀ mtu, e ≠ .linkMtu mtu) :
    q'.linkMtu6 = q.linkMtu6 := by
  cases e
  case linkMtu mtu => exact (other mtu rfl).elim
  all_goals
    clear other
    simp only [Whole.Step, Whole.State.owe] at step
    repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | split at step |
      (rcases step with step | step))
    all_goals first | rfl | (rename_i branch; rw [branch.2])

/-- A step keeps when the estimates were last aged, unless it is the `age` event, which
ages them at its own time. -/
theorem step_aged {q q' : Whole.State} {e : Whole.Ev}
    (step : Whole.Step cfg ch q e q') :
    q'.aged = q.aged ∨ (Whole.wholeAnyIds4 (.fixed cfg) ch).time e = some q'.aged := by
  cases e
  case age t k4 k6 =>
    right
    simp only [Whole.Step, Whole.Aged] at step
    obtain ⟨-, -, rfl⟩ := step
    rfl
  all_goals
    left
    simp only [Whole.Step, Whole.State.owe] at step
    repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | split at step |
      (rcases step with step | step))
    all_goals first | rfl | (rename_i branch; rw [branch.2])

/-- A step whose event is untimed or at `t` leaves when the estimates were aged as it was, or
at `t`. -/
theorem step_aged_at {q q' : Whole.State} {e : Whole.Ev} {t : Nat}
    (step : Whole.Step cfg ch q e q')
    (ht : (Whole.wholeAnyIds4 (.fixed cfg) ch).time e = none ∨ (Whole.wholeAnyIds4 (.fixed cfg) ch).time e = some t) :
    q'.aged = q.aged ∨ q'.aged = t := by
  rcases step_aged step with h | h
  · exact Or.inl h
  · rcases ht with ht | ht <;> rw [ht] at h
    · cases h
    · exact Or.inr (Option.some.inj h).symm

/-- Events each untimed or at `t` leave when the estimates were aged as it was, or at `t`. -/
theorem runs_aged_at {grows : Prop} {q q' : Whole.State} {es : List Whole.Ev} {t : Nat}
    (runs : Machines.Rfc.Runs (· = q) (Whole.LossyStep grows cfg ch) es q')
    (ht : ∀ e ∈ es, (Whole.wholeAnyIds4 (.fixed cfg) ch).time e = none ∨ (Whole.wholeAnyIds4 (.fixed cfg) ch).time e = some t) :
    q'.aged = q.aged ∨ q'.aged = t := by
  revert ht
  induction runs with
  | nil h0 =>
    intro _
    exact Or.inl (by rw [h0])
  | snoc _ hs ih =>
    intro ht
    have h1 := ih (fun e he => ht e (List.mem_append_left _ he))
    obtain step | ⟨_, _, rfl, -, loses⟩ := hs
    · have h2 := step_aged_at step (ht _ (List.mem_append_right _ (List.mem_singleton_self _)))
      omega
    · rwa [Whole.Loses.frame loses]

theorem runs_linkMtu_frame {grows : Prop} {start last : Whole.State} {events : List Whole.Ev}
    (runs : Machines.Rfc.Runs (· = start) (Whole.LossyStep grows cfg ch) events last)
    (other : ∀ mtu, .linkMtu mtu ∉ events) : last.linkMtu6 = start.linkMtu6 := by
  induction runs with
  | nil initial => exact congrArg Whole.State.linkMtu6 initial
  | @snoc before current event next previous step ih =>
    refine .trans ?_ (ih fun mtu h => other mtu (List.mem_append_left _ h))
    obtain step | ⟨_, _, rfl, -, loses⟩ := step
    · exact step_linkMtu_frame step fun mtu e => other mtu (by simp [e])
    · rw [Whole.Loses.frame loses]

/-- A call never changes the configured length of the IPv6 cache. -/
theorem step_pmtu6Slots_frame {q q' : Whole.State} {e : Whole.Ev}
    (step : Whole.Step cfg ch q e q') : q'.pmtu6Slots = q.pmtu6Slots := by
  cases e
  all_goals
    simp only [Whole.Step, Whole.State.owe] at step
    repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | split at step |
      (rcases step with step | step))
    all_goals first | rfl | (rename_i branch; rw [branch.2])

theorem runs_pmtu6Slots_frame {grows : Prop} {start last : Whole.State} {events : List Whole.Ev}
    (runs : Machines.Rfc.Runs (· = start) (Whole.LossyStep grows cfg ch) events last) :
    last.pmtu6Slots = start.pmtu6Slots := by
  induction runs with
  | nil initial => exact congrArg Whole.State.pmtu6Slots initial
  | snoc _ step ih =>
    refine .trans ?_ ih
    obtain step | ⟨_, _, rfl, -, loses⟩ := step
    · exact step_pmtu6Slots_frame step
    · rw [Whole.Loses.frame loses]

/-- The key a removal event ends. -/
def removes : Whole.Ev → Option Key
  | .discardOverlap4 _ p _ => some (Host.key4 p)
  | .completeReasm4 k _ _ _ => some k
  | .completeReasmIcmp4 _ k _ _ _ _ _ => some k
  | .dropReasm4 k => some k
  | .expireReasm4 _ k _ => some k
  | .completeReasm6 k _ _ _ => some k
  | .completeReasmIcmp6 _ k _ _ _ _ _ => some k
  | .completeReasmReject6 _ k _ _ _ _ => some k
  | .dropReasm6 k => some k
  | .releaseHeld _ k _ => some k
  | .expireReasm6 _ k _ => some k
  | _ => none

theorem step_remove {q q' : Whole.State} {e : Whole.Ev} {k : Key}
    (hs : Whole.Step cfg ch q e q') (hk : removes e = some k) :
    q'.reasm = q.reasm.filter (fun e => decide (e.1 ≠ k)) ∧
      q'.held = (if q.held = some k then none else q.held) ∧ ∃ r, (k, r) ∈ q.reasm := by
  cases e <;> simp only [removes, reduceCtorEq, Option.some.injEq] at hk
  all_goals
    subst hk
    simp only [Whole.Step] at hs
    repeat' (obtain ⟨_, hs⟩ := hs)
    refine ⟨?_, ?_, _, by assumption⟩
    all_goals first | rfl | simp_all

/-- The key of the reassembly that ends with the loss of a message. -/
def lostKey : Whole.Lost → Option Key
  | .completed k | .ended _ k => some k
  | .answer _ | .handedBack .. => none

/-- The loss of a message leaves the reassembly table, or ends the reassembly that the message is about. -/
theorem loses_table {q q' : Whole.State} {no : Machines.Storage.Refusal} {lost : Whole.Lost}
    (loses : Whole.Loses cfg ch q no lost q') :
    match lostKey lost with
    | none => q'.reasm = q.reasm ∧ q'.held = q.held
    | some k => q'.reasm = q.reasm.filter (fun e => decide (e.1 ≠ k)) ∧ q'.held = (if q.held = some k then none else q.held) := by
  cases lost with
  | answer => obtain ⟨_, _, _, rfl⟩ := loses; exact ⟨rfl, rfl⟩
  | handedBack => obtain ⟨_, _, rfl⟩ := loses; exact ⟨rfl, rfl⟩
  | ended => obtain ⟨_, _, rfl⟩ := loses; exact ⟨rfl, rfl⟩
  | completed =>
    obtain ⟨dropped | dropped, _⟩ := loses <;>
    · obtain ⟨reasm, held, _⟩ := step_remove dropped rfl
      exact ⟨reasm, held⟩

/-- The loss of a message opens no reassembly. -/
theorem loses_reasm {q q' : Whole.State} {no : Machines.Storage.Refusal} {lost : Whole.Lost}
    (loses : Whole.Loses cfg ch q no lost q') : q'.reasm ⊆ q.reasm := by
  have table := loses_table loses
  cases key : lostKey lost <;> rw [key] at table <;> rw [table.1]
  exact List.filter_sublist.subset

theorem loses_held {q q' : Whole.State} {no : Machines.Storage.Refusal} {lost : Whole.Lost}
    (loses : Whole.Loses cfg ch q no lost q') : q'.held = q.held ∨ q'.held = none := by
  have table := loses_table loses
  cases key : lostKey lost <;> rw [key] at table <;> rw [table.2]
  · exact .inl rfl
  · split
    · exact .inr rfl
    · exact .inl rfl

/-- It does the same to the same table. -/
theorem loses_det {cfg' : HostConfig} {q1 q2 q1' q2' : Whole.State} {no : Machines.Storage.Refusal} {lost : Whole.Lost}
    (hreasm : q1.reasm = q2.reasm) (hheld : q1.held = q2.held)
    (h1 : Whole.Loses cfg ch q1 no lost q1') (h2 : Whole.Loses cfg' ch q2 no lost q2') :
    q1'.reasm = q2'.reasm ∧ q1'.held = q2'.held := by
  have t1 := loses_table h1
  have t2 := loses_table h2
  cases key : lostKey lost <;> rw [key] at t1 t2 <;> simp only [t1, t2, hreasm, hheld, and_self]

/-- The three IPv4 events that end a reassembly by taking the datagram out of it are the same from a state with
nothing held and from the one where that reassembly is the held one: `held` only ever ends up cleared. -/
theorem step_completeReasm4_held {q q' : Whole.State} {k : Key} {full link out}
    (hq : q.held = none) (hs : Whole.Step cfg ch q (.completeReasm4 k full link out) q') :
    Whole.Step cfg ch { q with held := some k } (.completeReasm4 k full link out) q' := by
  cases q; dsimp only at hq; subst hq
  simp only [Whole.Step] at hs ⊢
  simpa using hs

theorem step_completeReasmIcmp4_held {q q' : Whole.State} {k : Key} {now full link out act owe}
    (hq : q.held = none) (hs : Whole.Step cfg ch q (.completeReasmIcmp4 now k full link out act owe) q') :
    Whole.Step cfg ch { q with held := some k } (.completeReasmIcmp4 now k full link out act owe) q' := by
  cases q; dsimp only at hq; subst hq
  simp only [Whole.Step] at hs ⊢
  simpa using hs

theorem step_dropReasm4_held {q q' : Whole.State} {k : Key}
    (hq : q.held = none) (hs : Whole.Step cfg ch q (.dropReasm4 k) q') :
    Whole.Step cfg ch { q with held := some k } (.dropReasm4 k) q' := by
  cases q; dsimp only at hq; subst hq
  simp only [Whole.State.messages, Whole.Step] at hs ⊢
  simpa using hs

theorem step_completeReasm6_held {q q' : Whole.State} {k : Key} {full group out}
    (hq : q.held = none) (hs : Whole.Step cfg ch q (.completeReasm6 k full group out) q') :
    Whole.Step cfg ch { q with held := some k } (.completeReasm6 k full group out) q' := by
  cases q; dsimp only at hq; subst hq
  simp only [Whole.Step, Whole.FragDrop6, Whole.Unplaced, Whole.State.taken, Whole.State.waiting, Whole.State.messages] at hs ⊢
  simpa using hs

theorem step_completeReasmIcmp6_held {q q' : Whole.State} {k : Key} {now full group out act owe}
    (hq : q.held = none) (hs : Whole.Step cfg ch q (.completeReasmIcmp6 now k full group out act owe) q') :
    Whole.Step cfg ch { q with held := some k } (.completeReasmIcmp6 now k full group out act owe) q' := by
  cases q; dsimp only at hq; subst hq
  simp only [Whole.Step] at hs ⊢
  simpa [Whole.State.cfg6, Whole.room6, HostConfig.withLinkMtu6] using hs

theorem step_completeReasmReject6_held {q q' : Whole.State} {k : Key} {now full group e owe}
    (hq : q.held = none) (hs : Whole.Step cfg ch q (.completeReasmReject6 now k full group e owe) q') :
    Whole.Step cfg ch { q with held := some k } (.completeReasmReject6 now k full group e owe) q' := by
  cases q; dsimp only at hq; subst hq
  simp only [Whole.Step, Whole.State.owe] at hs ⊢
  simpa using hs

theorem step_dropReasm6_held {q q' : Whole.State} {k : Key}
    (hq : q.held = none) (hs : Whole.Step cfg ch q (.dropReasm6 k) q') :
    Whole.Step cfg ch { q with held := some k } (.dropReasm6 k) q' := by
  cases q; dsimp only at hq; subst hq
  simp only [Whole.State.messages, Whole.Step] at hs ⊢
  simpa using hs

theorem touches_cases (e : Whole.Ev) (ht : TouchesReasm e) :
    (∃ k, removes e = some k) ∨ (∃ now p link, e = .frag4 now p link) ∨
      (∃ now p g pos fld, e = .frag6 now p g pos fld) ∨
      (∃ now k p g pos fld, e = .completeReasmFrag6 now k p g pos fld) := by
  cases e <;> simp_all [TouchesReasm, removes]

/-- Along a run, the keys of the reassembly table are distinct, and a finished slot is the held one. -/
def SpecInv (q : Whole.State) : Prop :=
  q.reasm.Pairwise (fun a b => a.1 ≠ b.1) ∧
    ∀ k r n z, (k, r) ∈ q.reasm → Finished r n z → q.held = some k

theorem specInv_init {q : Whole.State} (h : Whole.State.Initial q) : SpecInv q := by
  have hr := h.fields.reasm_nil
  unfold SpecInv
  rw [hr]
  exact ⟨List.Pairwise.nil, fun k r n z hm => by simp at hm⟩

theorem specInv_frame {q q' : Whole.State} (hinv : SpecInv q)
    (hr : q'.reasm = q.reasm) (hh : q'.held = q.held) : SpecInv q' := by
  rw [SpecInv, hr, hh]; exact hinv

theorem mem_keep_old {q : Whole.State} {k k' : Key} {r' r'' : Reassembly}
    (hm : (k', r'') ∈ q.keep k r') :
    (k' = k ∧ r'' = r') ∨ (k' ≠ k ∧ (k', r'') ∈ q.reasm) := by
  unfold Whole.State.keep at hm
  split at hm
  · obtain ⟨⟨k0, r0⟩, hm0, heq⟩ := List.mem_map.mp hm
    by_cases hk0 : k0 = k
    · simp only [hk0, ↓reduceIte, Prod.mk.injEq] at heq
      exact Or.inl ⟨heq.1.symm, heq.2.symm⟩
    · simp only [hk0, ↓reduceIte, Prod.mk.injEq] at heq
      exact Or.inr ⟨heq.1 ▸ hk0, heq.1 ▸ heq.2 ▸ hm0⟩
  · rename_i hno
    have hnotmem : ∀ v, (k, v) ∉ q.reasm := fun v hv =>
      hno (List.any_eq_true.mpr ⟨(k, v), hv, decide_eq_true rfl⟩)
    rcases List.mem_append.mp hm with hm1 | hm1
    · have hm0 : (k', r'') ∈ q.reasm := by
        split at hm1
        · cases hr : q.reasm with
          | nil => rw [hr] at hm1; cases hm1
          | cons hd tl => rw [hr, List.tail_cons] at hm1; exact List.mem_cons_of_mem hd hm1
        · exact hm1
      exact Or.inr ⟨fun heq => hnotmem r'' (heq ▸ hm0), hm0⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm1
      exact Or.inl hm1

theorem pairwise_keep {q : Whole.State} (hpw : q.reasm.Pairwise (fun a b => a.1 ≠ b.1))
    (k : Key) (r' : Reassembly) :
    (q.keep k r').Pairwise (fun a b => a.1 ≠ b.1) := by
  unfold Whole.State.keep
  split
  · refine List.pairwise_map.mpr (hpw.imp fun {a b} hne => ?_)
    split_ifs <;> simp_all
  · rename_i hno
    have hnotmem : ∀ v, (k, v) ∉ q.reasm := fun v hv =>
      hno (List.any_eq_true.mpr ⟨(k, v), hv, decide_eq_true rfl⟩)
    split
    · cases hr : q.reasm with
      | nil => exact List.pairwise_singleton _ _
      | cons hd tl =>
        rw [hr] at hpw
        exact pairwise_append_fresh (List.pairwise_cons.mp hpw).2 k r' fun v hv =>
          hnotmem v (hr ▸ List.mem_cons_of_mem hd hv)
    · exact pairwise_append_fresh hpw k r' hnotmem

theorem specInv_frag {q q' : Whole.State} (hinv : SpecInv q) (hheld : q.held = none)
    (k : Key) (r' : Reassembly)
    (hq : ((¬ ∃ n z, Finished r' n z) ∧
            q' = { q with reasm := q.keep k r' }) ∨
          ((∃ n z, Finished r' n z) ∧
            q' = { q with reasm := q.keep k r', held := some k })) :
    SpecInv q' := by
  have hpw := pairwise_keep hinv.1 k r'
  rcases hq with ⟨hun, rfl⟩ | ⟨hfin, rfl⟩
  · refine ⟨hpw, ?_⟩
    intro k' r'' n z hm hf
    rcases mem_keep_old hm with ⟨rfl, rfl⟩ | ⟨_, hm0⟩
    · exact absurd ⟨n, z, hf⟩ hun
    · have := hinv.2 k' r'' n z hm0 hf
      rw [hheld] at this; simp at this
  · refine ⟨hpw, ?_⟩
    intro k' r'' n z hm hf
    rcases mem_keep_old hm with ⟨rfl, rfl⟩ | ⟨_, hm0⟩
    · rfl
    · have := hinv.2 k' r'' n z hm0 hf
      rw [hheld] at this; simp at this

theorem specInv_remove {q q' : Whole.State} (hinv : SpecInv q) (k : Key)
    (hr : q'.reasm = q.reasm.filter (fun e => decide (e.1 ≠ k)))
    (hh : q'.held = (if q.held = some k then none else q.held)) : SpecInv q' := by
  refine ⟨by rw [hr]; exact pairwise_filter hinv.1 k, ?_⟩
  intro k' r n z hm hf
  rw [hr] at hm
  have hm' := List.mem_filter.mp hm
  have hne : k' ≠ k := by simpa using hm'.2
  have := hinv.2 k' r n z hm'.1 hf
  rw [hh, this]
  simp [hne]

theorem specInv_step {q q' : Whole.State} {e : Whole.Ev}
    (hinv : SpecInv q) (hs : Whole.Step cfg ch q e q') : SpecInv q' := by
  by_cases ht : TouchesReasm e
  · rcases touches_cases e ht with ⟨k, hk⟩ | ⟨now, p, link, rfl⟩ | ⟨now, p, g, pos, fld, rfl⟩ |
      ⟨now, k1, p, g, pos, fld, rfl⟩
    · obtain ⟨h1, h2, _⟩ := step_remove hs hk
      exact specInv_remove hinv k h1 h2
    · obtain ⟨r', hf⟩ := Whole.step_frag4_facts hs
      exact specInv_frag hinv hf.held_none _ r' hf.next_state
    · obtain ⟨r', hf⟩ := Whole.step_frag6_facts hs
      exact specInv_frag hinv hf.held_none _ r' hf.next_state
    · obtain ⟨facts⟩ := Whole.step_complete_reasm_frag6_facts hs
      obtain ⟨r', hf⟩ := Whole.step_frag6_facts facts.kept
      exact specInv_frag (specInv_remove hinv k1 rfl rfl) hf.held_none _ r' hf.next_state
  · obtain ⟨h1, h2⟩ := step_frame hs ht
    exact specInv_frame hinv h1 h2

theorem specInv_loses {q q' : Whole.State} {no : Machines.Storage.Refusal} {lost : Whole.Lost}
    (hinv : SpecInv q) (loses : Whole.Loses cfg ch q no lost q') : SpecInv q' := by
  have table := loses_table loses
  cases key : lostKey lost with
  | none => rw [key] at table; exact specInv_frame hinv table.1 table.2
  | some k => rw [key] at table; exact specInv_remove hinv k table.1 table.2

theorem specInv_hostStep {q q' : Whole.State} {e : Whole.Ev}
    (hinv : SpecInv q) (hs : Whole.HostStep H ch q e q') : SpecInv q' := by
  by_cases he : e.Reconfig
  · obtain ⟨h1, h2, _⟩ := hs.reconfig_frame he
    exact specInv_frame hinv h1 h2
  · obtain s | ⟨_, _, _, loses⟩ := hs.step_or_loses he
    · exact specInv_step hinv s
    · exact specInv_loses hinv loses

theorem specInv_hostStepAnyIds4 {q q' : Whole.State} {e : Whole.Ev}
    (hinv : SpecInv q) (hs : Whole.HostStepAnyIds4 H ch q e q') : SpecInv q' := by
  obtain ⟨q₁, s, rfl⟩ := hs
  have kept := specInv_hostStep (q := { q with sent4 := [] }) hinv s
  exact kept

theorem specInv_of_runs {l : List Whole.Ev} {q : Whole.State} (h : Runs H ch l q) : SpecInv q := by
  induction h with
  | nil hi => exact specInv_init hi.1
  | snoc _ hs ih => exact specInv_hostStepAnyIds4 ih hs

/-! ## The table of a run is determined by its log -/

private theorem step_slots {q q' : Whole.State} {e : Whole.Ev}
    (step : Whole.Step cfg ch q e q') : q'.slots = q.slots := by
  cases e
  all_goals
    simp only [Whole.Step, Whole.State.owe, Whole.Aged] at step
    repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | split at step |
      (rcases step with step | step))
    all_goals first | rfl | (rename_i branch; rw [branch.2])

private theorem hostStep_slots {q q' : Whole.State} {e : Whole.Ev}
    (step : Whole.HostStep H ch q e q') : q'.slots = q.slots := by
  by_cases he : e.Reconfig
  · exact (step.reconfig_frame he).2.2.2.1
  · obtain s | ⟨_, _, _, loses⟩ := step.step_or_loses he
    · exact step_slots s
    · rw [loses.frame]

private theorem hostStepAnyIds4_slots {q q' : Whole.State} {e : Whole.Ev}
    (step : Whole.HostStepAnyIds4 H ch q e q') : q'.slots = q.slots := by
  obtain ⟨r, s, rfl⟩ := step
  exact hostStep_slots (q := { q with sent4 := [] }) (q' := r) s

theorem step_det_frag4 {q1 q2 q1' q2' : Whole.State} {now : Nat} {p : List UInt8}
    {link : StackBoundary.LinkCast}
    (hpw : q1.reasm.Pairwise (fun a b => a.1 ≠ b.1))
    (hreasm : q1.reasm = q2.reasm) (hheld : q1.held = q2.held) (hslots : q1.slots = q2.slots)
    (h1 : Whole.Step cfg ch q1 (.frag4 now p link) q1') (h2 : Whole.Step cfg ch q2 (.frag4 now p link) q2') :
    q1'.reasm = q2'.reasm ∧ q1'.held = q2'.held := by
  obtain ⟨r1, hv1⟩ := Whole.step_frag4_facts h1
  obtain ⟨r2, hv2⟩ := Whole.step_frag4_facts h2
  have hr1 := hv1.entry
  have hq1 := hv1.next_state
  have hr2 := hv2.entry
  have hq2 := hv2.next_state
  have hr : r1 = r2 := by
    rcases hr1 with ⟨hn1, _, e1⟩ | ⟨r, hm1, ht1, _, e1⟩ <;>
      rcases hr2 with ⟨hn2, _, e2⟩ | ⟨r', hm2, ht2, _, e2⟩
    · rw [e1, e2]
    · exact absurd (by rw [hreasm]; exact hm2) (hn1 r')
    · exact absurd (by rw [← hreasm]; exact hm1) (hn2 r)
    · have := pairwise_unique_val hpw hm1 (by rw [hreasm]; exact hm2)
      subst this
      rw [e1, e2]
  subst hr
  have hkeep : q1.keep (Host.key4 p) r1 = q2.keep (Host.key4 p) r1 := by
    unfold Whole.State.keep; rw [hreasm, hslots]
  rcases hq1 with ⟨hn1, rfl⟩ | ⟨hf1, rfl⟩ <;> rcases hq2 with ⟨hn2, rfl⟩ | ⟨hf2, rfl⟩
  · exact ⟨hkeep, hheld⟩
  · exact absurd hf2 hn1
  · exact absurd hf1 hn2
  · exact ⟨hkeep, rfl⟩

theorem step_det_frag6 {q1 q2 q1' q2' : Whole.State} {now : Nat} {p : List UInt8} {g : Bool}
    {pos fld : Nat}
    (hpw : q1.reasm.Pairwise (fun a b => a.1 ≠ b.1))
    (hreasm : q1.reasm = q2.reasm) (hheld : q1.held = q2.held) (hslots : q1.slots = q2.slots)
    (h1 : Whole.Step cfg ch q1 (.frag6 now p g pos fld) q1') (h2 : Whole.Step cfg ch q2 (.frag6 now p g pos fld) q2') :
    q1'.reasm = q2'.reasm ∧ q1'.held = q2'.held := by
  obtain ⟨r1, hv1⟩ := Whole.step_frag6_facts h1
  obtain ⟨r2, hv2⟩ := Whole.step_frag6_facts h2
  have hr1 := hv1.entry
  have hq1 := hv1.next_state
  have hr2 := hv2.entry
  have hq2 := hv2.next_state
  have hr : r1 = r2 := by
    rcases hr1 with ⟨hn1, _, e1⟩ | ⟨r, hm1, ht1, hb1⟩ <;>
      rcases hr2 with ⟨hn2, _, e2⟩ | ⟨r', hm2, ht2, hb2⟩
    · rw [e1, e2]
    · exact absurd (by rw [hreasm]; exact hm2) (hn1 r')
    · exact absurd (by rw [← hreasm]; exact hm1) (hn2 r)
    · have := pairwise_unique_val hpw hm1 (by rw [hreasm]; exact hm2)
      subst this
      rcases hb1 with ⟨hbad1, e1⟩ | ⟨hbad1, e1⟩ <;> rcases hb2 with ⟨hbad2, e2⟩ | ⟨hbad2, e2⟩
      · rw [e1, e2]
      · exact absurd hbad1 hbad2
      · exact absurd hbad2 hbad1
      · rw [e1, e2]
  subst hr
  have hkeep : q1.keep (Key.v6 (source6 p) (destination6 p) (fragId p pos)) r1 =
      q2.keep (Key.v6 (source6 p) (destination6 p) (fragId p pos)) r1 := by
    unfold Whole.State.keep; rw [hreasm, hslots]
  rcases hq1 with ⟨hn1, rfl⟩ | ⟨hf1, rfl⟩ <;> rcases hq2 with ⟨hn2, rfl⟩ | ⟨hf2, rfl⟩
  · exact ⟨hkeep, hheld⟩
  · exact absurd hf2 hn1
  · exact absurd hf1 hn2
  · exact ⟨hkeep, rfl⟩

/-- What a step does to the reassemblies follows from them and the event, and from the host when the event is about them. -/
theorem step_det {cfg' : HostConfig} {q1 q2 q1' q2' : Whole.State} {e : Whole.Ev} (same : TouchesReasm e → cfg = cfg')
    (hpw : q1.reasm.Pairwise (fun a b => a.1 ≠ b.1))
    (hreasm : q1.reasm = q2.reasm) (hheld : q1.held = q2.held) (hslots : q1.slots = q2.slots)
    (h1 : Whole.Step cfg ch q1 e q1') (h2 : Whole.Step cfg' ch q2 e q2') :
    q1'.reasm = q2'.reasm ∧ q1'.held = q2'.held := by
  by_cases ht : TouchesReasm e
  · cases same ht
    rcases touches_cases e ht with ⟨k, hk⟩ | ⟨now, p, link, rfl⟩ | ⟨now, p, g, pos, fld, rfl⟩ |
      ⟨now, k1, p, g, pos, fld, rfl⟩
    · obtain ⟨a1, a2, _⟩ := step_remove h1 hk
      obtain ⟨b1, b2, _⟩ := step_remove h2 hk
      refine ⟨by rw [a1, b1, hreasm], by rw [a2, b2, hheld]⟩
    · exact step_det_frag4 hpw hreasm hheld hslots h1 h2
    · exact step_det_frag6 hpw hreasm hheld hslots h1 h2
    · obtain ⟨facts1⟩ := Whole.step_complete_reasm_frag6_facts h1
      obtain ⟨facts2⟩ := Whole.step_complete_reasm_frag6_facts h2
      exact step_det_frag6 (pairwise_filter hpw k1) (by simp only [hreasm]) (by simp only [hheld])
        (by simp only [hslots]) facts1.kept facts2.kept
  · obtain ⟨a1, a2⟩ := step_frame h1 ht
    obtain ⟨b1, b2⟩ := step_frame h2 ht
    exact ⟨by rw [a1, b1, hreasm], by rw [a2, b2, hheld]⟩

theorem hostStep_det {q1 q2 q1' q2' : Whole.State} {e : Whole.Ev}
    (hpw : q1.reasm.Pairwise (fun a b => a.1 ≠ b.1))
    (hreasm : q1.reasm = q2.reasm) (hheld : q1.held = q2.held) (hsix : q1.six = q2.six)
    (hlb : q1.loopback = q2.loopback) (hto : q1.timeout4 = q2.timeout4)
    (hgw : q1.gateway4 = q2.gateway4) (hslots : q1.slots = q2.slots)
    (h1 : Whole.HostStep H ch q1 e q1') (h2 : Whole.HostStep H ch q2 e q2') :
    q1'.reasm = q2'.reasm ∧ q1'.held = q2'.held ∧ q1'.six = q2'.six ∧
      q1'.loopback = q2'.loopback ∧ q1'.timeout4 = q2'.timeout4 := by
  obtain ⟨l1, t1⟩ := h1.loopback_timeout4
  obtain ⟨l2, t2⟩ := h2.loopback_timeout4
  refine ⟨?_, ?_, Whole.hostStep_six_det h1 h2 hsix, by rw [l1, l2, hlb], by rw [t1, t2, hto]⟩
  all_goals
    by_cases he : e.Reconfig
    · obtain ⟨a1, a2, _⟩ := h1.reconfig_frame he
      obtain ⟨b1, b2, _⟩ := h2.reconfig_frame he
      first | rw [a1, b1, hreasm] | rw [a2, b2, hheld]
    · obtain s1 | ⟨lost, no, rfl, loses⟩ := h1.step_or_loses he
      · have s2 := (Whole.hostStep_iff he fun _ _ _ is => by subst is; exact s1).1 h2
        have hnow : H.now q1 = H.now q2 := by simp only [Whole.Hosts.now, hsix, hlb, hto, hgw]
        rw [hnow] at s1
        first | exact (step_det (fun _ => rfl) hpw hreasm hheld hslots s1 s2).1 |
            exact (step_det (fun _ => rfl) hpw hreasm hheld hslots s1 s2).2
      · first | exact (loses_det hreasm hheld loses h2.2).1 | exact (loses_det hreasm hheld loses h2.2).2

theorem hostStepAnyIds4_det {q1 q2 q1' q2' : Whole.State} {e : Whole.Ev}
    (hpw : q1.reasm.Pairwise (fun a b => a.1 ≠ b.1))
    (hreasm : q1.reasm = q2.reasm) (hheld : q1.held = q2.held) (hsix : q1.six = q2.six)
    (hlb : q1.loopback = q2.loopback) (hto : q1.timeout4 = q2.timeout4)
    (hgw : q1.gateway4 = q2.gateway4) (hslots : q1.slots = q2.slots)
    (h1 : Whole.HostStepAnyIds4 H ch q1 e q1') (h2 : Whole.HostStepAnyIds4 H ch q2 e q2') :
    q1'.reasm = q2'.reasm ∧ q1'.held = q2'.held ∧ q1'.six = q2'.six ∧
      q1'.loopback = q2'.loopback ∧ q1'.timeout4 = q2'.timeout4 := by
  obtain ⟨r1, s1, rfl⟩ := h1
  obtain ⟨r2, s2, rfl⟩ := h2
  have same := hostStep_det (q1 := { q1 with sent4 := [] }) (q2 := { q2 with sent4 := [] })
    hpw hreasm hheld hsix hlb hto hgw hslots s1 s2
  exact same

theorem runs_det_aux : ∀ {l : List Whole.Ev} {q : Whole.State}, Runs H ch l q →
    ∀ q', Runs H ch l q' → q.reasm = q'.reasm ∧ q.held = q'.held ∧ q.six = q'.six ∧
      q.loopback = q'.loopback ∧ q.timeout4 = q'.timeout4 ∧ q.gateway4 = q'.gateway4 ∧
      q.slots = q'.slots := by
  intro l q h
  induction h with
  | nil hi =>
    intro q' h'
    have hr := hi.1.fields.reasm_nil
    have hh := hi.1.fields.held_none
    have hr' := (runs_nil_inv h').fields.reasm_nil
    have hh' := (runs_nil_inv h').fields.held_none
    have hs' := runs_nil_start h'
    exact ⟨by rw [hr, hr'], by rw [hh, hh'], by rw [hi.2.1, hs'.1], by rw [hi.2.2.2.1, hs'.2.2.1],
      by rw [hi.2.2.2.2.1, hs'.2.2.2.1], by rw [hi.2.2.1, hs'.2.1],
      by rw [hi.2.2.2.2.2, hs'.2.2.2.2]⟩
  | snoc hprev hstep ih =>
    intro q' h'
    obtain ⟨q2, hr2, hs2⟩ := runs_snoc_inv h'
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih q2 hr2
    obtain ⟨d1, d2, d3, d4, d5⟩ :=
      hostStepAnyIds4_det (specInv_of_runs hprev).1 h1 h2 h3 h4 h5 h6 h7 hstep hs2
    exact ⟨d1, d2, d3, d4, d5, by rw [hstep.gateway4, hs2.gateway4, h6],
      by rw [hostStepAnyIds4_slots hstep, hostStepAnyIds4_slots hs2, h7]⟩

/-- The reassembly table, the held key, the IPv6 addresses and router, and the
loopback setting and IPv4 reassembly timeout of a run are determined by its log. -/
theorem runs_det {l : List Whole.Ev} {q q' : Whole.State}
    (h : Runs H ch l q) (h' : Runs H ch l q') :
    q.reasm = q'.reasm ∧ q.held = q'.held ∧ q.six = q'.six ∧
      q.loopback = q'.loopback ∧ q.timeout4 = q'.timeout4 :=
  (runs_det_aux h q' h').imp_right fun h => h.imp_right fun h => h.imp_right fun h =>
    h.imp_right fun h => h.1

/-! ## `OnTimeLog` and `Overdue` -/

theorem overdue_congr {q q' : Whole.State} {t : Nat} (h : q.reasm = q'.reasm) :
    q.Overdue t → q'.Overdue t := by
  unfold Whole.State.Overdue
  rw [h]
  exact id

/-- With no reassembly more no other is overdue. -/
theorem overdue_subset {q q' : Whole.State} {t : Nat} (fewer : q'.reasm ⊆ q.reasm) (over : q'.Overdue t) : q.Overdue t := by
  obtain ⟨k, r, inside, over⟩ := over
  exact ⟨k, r, fewer inside, over⟩

/-- Two states the same log runs to are overdue at the same times. -/
theorem overdue_runs {l : List Whole.Ev} {q q' : Whole.State} {t : Nat}
    (h : Runs H ch l q) (h' : Runs H ch l q') :
    q.Overdue t → q'.Overdue t := by
  exact overdue_congr (runs_det h h').1

/-- A log of a run is on time when each timed event, run from the state before it, finds no overdue slot. -/
theorem onTimeLog_snoc {l : List Whole.Ev} {e : Whole.Ev} {q : Whole.State}
    (hlog : OnTimeLog H ch l) (hrun : Runs H ch l q)
    (hod : ∀ t, (Whole.wholeAnyIds4 H ch).time e = some t → ¬ q.Overdue t) :
    OnTimeLog H ch (l ++ [e]) := by
  intro pre e' post q' t hl hrun' ht
  rcases List.eq_nil_or_concat post with rfl | ⟨post', e2, rfl⟩
  · obtain ⟨hpre, he⟩ := List.append_inj' (by simpa using hl : l ++ [e] = pre ++ [e']) (by simp)
    subst hpre
    have he' : e = e' := by simpa using he
    subst he'
    intro hov
    exact hod t ht (overdue_runs hrun' hrun hov)
  · have hl' : l = pre ++ e' :: post' := by
      have : l ++ [e] = (pre ++ e' :: post') ++ [e2] := by simpa using hl
      exact (List.append_inj' this (by simp)).1
    exact hlog pre e' post' q' t hl' hrun' ht

theorem onTimeLog_prefix {l ext : List Whole.Ev}
    (h : OnTimeLog H ch (l ++ ext)) :
    OnTimeLog H ch l := by
  intro pre e post q t hl hrun ht
  exact h pre e (post ++ ext) q t (by rw [hl]; simp) hrun ht

theorem onTimeLog_nil :
    OnTimeLog H ch [] := by
  intro pre e post q t hl
  exact absurd hl (by simp)

/-- Extending a log on time by events none of which meets an overdue slot keeps it on time. -/
theorem onTimeLog_extend {l ext : List Whole.Ev}
    (hlog : OnTimeLog H ch l)
    (hext : ∀ pre e post, ext = pre ++ e :: post → ∀ q', Runs H ch (l ++ pre) q' →
      ∀ t, (Whole.wholeAnyIds4 H ch).time e = some t → ¬ q'.Overdue t) :
    OnTimeLog H ch (l ++ ext) := by
  intro pre e post q' t hl hrun' ht
  rcases List.append_eq_append_iff.mp hl with ⟨a', hpre, hex⟩ | ⟨c', hl', hrest⟩
  · exact hext a' e post hex q' (by rw [← hpre]; exact hrun') t ht
  · cases c' with
    | nil =>
      simp only [List.append_nil] at hl'
      subst hl'
      simp only [List.nil_append] at hrest
      exact hext [] e post hrest.symm q' (by simpa using hrun') t ht
    | cons e'' c'' =>
      simp only [List.cons_append, List.cons.injEq] at hrest
      obtain ⟨rfl, hpost⟩ := hrest
      exact hlog pre e c'' q' t (by simpa using hl') hrun' ht

/-! ## Overdue slots stay -/

theorem frag_overdue {q q' : Whole.State} {k0 k : Key} {r r' : Reassembly} {now : Nat}
    (hr' : now ≤ r'.deadline ∨ ∃ r0, (k0, r0) ∈ q.reasm ∧ now < r0.deadline ∧
      r'.deadline = r0.deadline)
    (hq' : q'.reasm = q.keep k0 r')
    (hmem : (k, r) ∈ q'.reasm) (hun : ¬ ∃ n z, Finished r n z)
    (hlate : r.deadline < now) : q.Overdue now := by
  rw [hq'] at hmem
  rcases mem_keep_old hmem with ⟨rfl, rfl⟩ | ⟨_, hm0⟩
  · rcases hr' with h | ⟨r0, _, hlt, h⟩
    · omega
    · omega
  · exact Whole.State.OverdueFields.spec (k := k) (r := r)
      { mem := hm0, unfinished := hun, past_deadline := hlate }

theorem overdue_frag4 {q q' : Whole.State} {now : Nat} {p : List UInt8} {link : StackBoundary.LinkCast}
    {k : Key} {r : Reassembly}
    (hs : Whole.Step cfg ch q (.frag4 now p link) q') (hm : (k, r) ∈ q'.reasm)
    (hun : ¬ ∃ n z, Finished r n z) (hlate : r.deadline < now) : q.Overdue now := by
  obtain ⟨r', hf⟩ := Whole.step_frag4_facts hs
  have hr' := hf.entry
  have hq := hf.next_state
  rcases hq with ⟨_, hq⟩ | ⟨_, hq⟩ <;>
  · refine frag_overdue ?_ (by rw [hq]) hm hun hlate
    rcases hr' with ⟨_, _, rfl⟩ | ⟨r0, hm0, ht0, _, rfl⟩
    · exact Or.inl (Nat.le_add_right _ _)
    · exact Or.inr ⟨r0, hm0, ht0, rfl⟩

theorem overdue_frag6 {q q' : Whole.State} {now : Nat} {p : List UInt8} {g : Bool} {pos fld : Nat}
    {k : Key} {r : Reassembly}
    (hs : Whole.Step cfg ch q (.frag6 now p g pos fld) q') (hm : (k, r) ∈ q'.reasm)
    (hun : ¬ ∃ n z, Finished r n z) (hlate : r.deadline < now) : q.Overdue now := by
  obtain ⟨r', hf⟩ := Whole.step_frag6_facts hs
  have hr' := hf.entry
  have hq := hf.next_state
  rcases hq with ⟨_, hq⟩ | ⟨_, hq⟩ <;>
  · refine frag_overdue ?_ (by rw [hq]) hm hun hlate
    rcases hr' with ⟨_, _, rfl⟩ | ⟨r0, hm0, ht0, hb⟩
    · exact Or.inl (Nat.le_add_right _ _)
    · rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Or.inr ⟨r0, hm0, ht0, rfl⟩

/-- A step at time `t` or untimed: a slot overdue at `t` afterwards was overdue before. -/
theorem overdue_mono {q q' : Whole.State} {e : Whole.Ev} {t : Nat}
    (hs : Whole.Step cfg ch q e q')
    (ht : (Whole.wholeAnyIds4 (.fixed cfg) ch).time e = none ∨ (Whole.wholeAnyIds4 (.fixed cfg) ch).time e = some t) :
    q'.Overdue t → q.Overdue t := by
  intro hov
  obtain ⟨k, r, hov⟩ := hov.fields
  have hm := hov.mem
  have hun := hov.unfinished
  have hlate := hov.past_deadline
  by_cases htouch : TouchesReasm e
  · rcases touches_cases e htouch with ⟨k0, hk0⟩ | ⟨now, p, link, rfl⟩ | ⟨now, p, g, pos, fld, rfl⟩ |
      ⟨now, k1, p, g, pos, fld, rfl⟩
    · exact overdue_subset (by rw [(step_remove hs hk0).1]; exact List.filter_sublist.subset) hov.spec
    · have hnow : now = t := by
        rcases ht with h | h
        · simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at h
        · simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at h
          omega
      subst hnow
      exact overdue_frag4 hs hm hun hlate
    · have hnow : now = t := by
        rcases ht with h | h
        · simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at h
        · simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at h
          omega
      subst hnow
      exact overdue_frag6 hs hm hun hlate
    · have hnow : now = t := by
        rcases ht with h | h
        · simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at h
        · simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at h
          omega
      subst hnow
      obtain ⟨facts⟩ := Whole.step_complete_reasm_frag6_facts hs
      obtain ⟨k', r', before⟩ := (overdue_frag6 facts.kept hm hun hlate).fields
      exact Whole.State.OverdueFields.spec (k := k') (r := r')
        { mem := (List.mem_filter.mp before.mem).1, unfinished := before.unfinished, past_deadline := before.past_deadline }
  · obtain ⟨h1, _⟩ := step_frame hs htouch
    rw [h1] at hm
    exact Whole.State.OverdueFields.spec (k := k) (r := r)
      { mem := hm, unfinished := hun, past_deadline := hlate }

/-- No untimed drop applies to a slot: the reasons `dropReasm4` and `dropReasm6` give besides a finished slot. -/
structure Sound (r : Reassembly) : Prop where
  ecn : ∃ code, ReassemblyEcn r.fragments code
  within_known_end : ∀ g ∈ r.fragments, ∀ n, r.last = some n → g.finish ≤ n
  within_final_fragment : ∀ f ∈ r.fragments, f.more = false → ∀ g ∈ r.fragments, g.finish ≤ f.finish

/-- A slot that is unfinished and sound, and overdue at `t`, stays through every step that is untimed or
timed at `t` or later with no overdue slot before it. -/
theorem step_keeps_entry {q q' : Whole.State} {e : Whole.Ev} {k : Key} {r : Reassembly} {t : Nat}
    (hinv : SpecInv q) (hs : Whole.Step cfg ch q e q')
    (hmem : (k, r) ∈ q.reasm) (hun : ¬ ∃ n z, Finished r n z) (hsound : Sound r)
    (hlate : r.deadline < t)
    (hfrom : ∀ te, (Whole.wholeAnyIds4 (.fixed cfg) ch).time e = some te → t ≤ te)
    (hnot : ∀ te, (Whole.wholeAnyIds4 (.fixed cfg) ch).time e = some te → ¬ q.Overdue te) :
    (k, r) ∈ q'.reasm := by
  have htime : (Whole.wholeAnyIds4 (.fixed cfg) ch).time e = none := by
    cases hte : (Whole.wholeAnyIds4 (.fixed cfg) ch).time e with
    | none => rfl
    | some te =>
      exact absurd (Whole.State.OverdueFields.spec (k := k) (r := r)
        { mem := hmem, unfinished := hun, past_deadline := by have := hfrom te hte; omega })
        (hnot te hte)
  by_cases htouch : TouchesReasm e
  · rcases touches_cases e htouch with ⟨k0, hk0⟩ | ⟨now, p, link, rfl⟩ | ⟨now, p, g, pos, fld, rfl⟩ |
      ⟨now, k1, p, g, pos, fld, rfl⟩
    · by_cases hk : k0 = k
      · subst hk
        exfalso
        cases e with
        | completeReasm4 k0' full link out =>
          simp only [removes, Option.some.injEq] at hk0
          subst hk0
          obtain ⟨hf⟩ := Whole.step_complete_reasm4_facts hs
          have := pairwise_unique_val hinv.1 hmem hf.mem
          subst this
          exact hun ⟨hf.n, hf.z, hf.finished⟩
        | completeReasm6 k0' full group out =>
          simp only [removes, Option.some.injEq] at hk0
          subst hk0
          obtain ⟨hf⟩ := Whole.step_complete_reasm6_facts hs
          have := pairwise_unique_val hinv.1 hmem hf.mem
          subst this
          exact hun ⟨hf.n, hf.z, hf.finished⟩
        | dropReasm4 k0' =>
          simp only [removes, Option.some.injEq] at hk0
          subst hk0
          obtain ⟨hd⟩ := Whole.step_drop_reasm4_facts hs
          have := pairwise_unique_val hinv.1 hmem hd.mem
          subst this
          cases hd.reason with
          | finished facts => exact hun ⟨facts.length, facts.zero, facts.finished⟩
          | conflictingEcn hne => exact hne hsound.ecn
          | beyondLast fragment last facts =>
            exact (Nat.not_lt.mpr (hsound.within_known_end fragment facts.mem last facts.last_eq)) facts.past
          | pastLastFragment last extra facts =>
            exact (Nat.not_lt.mpr (hsound.within_final_fragment last facts.final_mem facts.final extra facts.mem)) facts.past
        | dropReasm6 k0' =>
          simp only [removes, Option.some.injEq] at hk0
          subst hk0
          obtain ⟨facts⟩ := Whole.step_drop_reasm6_facts hs
          have same := pairwise_unique_val hinv.1 hmem facts.mem
          rw [same] at hun hsound
          cases facts.reason with
          | finished outcome => exact hun ⟨outcome.length, outcome.zero, outcome.finished⟩
          | conflictingEcn noCode => exact noCode hsound.ecn
          | pastLastFragment last extra outcome =>
            exact (Nat.not_lt.mpr (hsound.within_final_fragment last outcome.final_mem outcome.final
              extra outcome.mem)) outcome.past
        | releaseHeld now0 k0' _ => simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at htime
        | _ => simp [removes, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at hk0 htime
      · rw [(step_remove hs hk0).1]
        exact List.mem_filter.mpr ⟨hmem, by simp [Ne.symm hk]⟩
    · simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at htime
    · simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at htime
    · simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at htime
  · rw [(step_frame hs htouch).1]
    exact hmem

/-- So does the loss of a message, but for that of the Time Exceeded of a reassembly past its deadline. -/
theorem loses_keeps_entry {q q' : Whole.State} {no : Machines.Storage.Refusal} {lost : Whole.Lost} {k : Key} {r : Reassembly}
    (hinv : SpecInv q) (loses : Whole.Loses cfg ch q no lost q') (hmem : (k, r) ∈ q.reasm) (hun : ¬ ∃ n z, Finished r n z)
    (early : ∀ now k', lost ≠ .ended now k') : (k, r) ∈ q'.reasm := by
  have table := loses_table loses
  cases lost with
  | answer | handedBack => exact table.1 ▸ hmem
  | completed =>
    obtain ⟨-, -, ⟨_, n, z, there, done, -⟩, -⟩ := loses
    refine table.1 ▸ List.mem_filter.mpr ⟨hmem, decide_eq_true fun is => hun ⟨n, z, ?_⟩⟩
    cases is
    exact pairwise_unique_val hinv.1 hmem there ▸ done
  | ended => exact absurd rfl (early _ _)

/-- `step_keeps_entry` for a step of the host, without the IPv4 Identification rule. -/
theorem hostStepAnyIds4_keeps_entry {q q' : Whole.State} {e : Whole.Ev} {k : Key} {r : Reassembly} {t : Nat}
    (hinv : SpecInv q) (hs : Whole.HostStepAnyIds4 H ch q e q') (plain : ¬ e.Reconfig)
    (hmem : (k, r) ∈ q.reasm) (hun : ¬ ∃ n z, Finished r n z) (hsound : Sound r)
    (hlate : r.deadline < t)
    (hfrom : ∀ te, (Whole.wholeAnyIds4 H ch).time e = some te → t ≤ te)
    (hnot : ∀ te, (Whole.wholeAnyIds4 H ch).time e = some te → ¬ q.Overdue te) :
    (k, r) ∈ q'.reasm := by
  obtain ⟨q₁, step, rfl⟩ := hs
  have emptied : SpecInv { q with sent4 := [] } := hinv
  obtain step | ⟨_, _, rfl, loses⟩ := step.step_or_loses plain
  · exact step_keeps_entry (q' := q₁) emptied step hmem hun hsound hlate hfrom fun te hte over => hnot te hte over
  · exact loses_keeps_entry (q' := q₁) emptied loses hmem hun fun now _ is => by
      subst is
      exact hnot now rfl ⟨k, r, hmem, hun, hlate.trans_le (hfrom now rfl)⟩

/-- Events untimed or timed at `c`, run from a state with no slot overdue at `c`, keep the log on time and
leave no slot overdue at `c`. -/
theorem onTime_extend {c : Nat} {l es : List Whole.Ev} {q0 q : Whole.State}
    (hrun0 : Runs H ch l q0) (hrun : Runs H ch (l ++ es) q)
    (hlog : OnTimeLog H ch l) (hno : ¬ q0.Overdue c)
    (hes : ∀ e ∈ es, (Whole.wholeAnyIds4 H ch).time e = none ∨ (Whole.wholeAnyIds4 H ch).time e = some c) :
    OnTimeLog H ch (l ++ es) ∧ ¬ q.Overdue c := by
  induction es using List.reverseRecOn generalizing q with
  | nil =>
    rw [List.append_nil] at hrun
    exact ⟨by rwa [List.append_nil], fun h => hno (overdue_runs hrun hrun0 h)⟩
  | append_singleton es0 e ih =>
    rw [← List.append_assoc] at hrun
    obtain ⟨q1, h1, hs1⟩ := runs_snoc_inv hrun
    obtain ⟨hlog1, hno1⟩ := ih h1 (fun e' he' => hes e' (List.mem_append_left _ he'))
    have he := hes e (List.mem_append_right _ (List.mem_singleton_self e))
    have hmono : q.Overdue c → q1.Overdue c := by
      intro h
      by_cases hr : e.Reconfig
      · obtain ⟨hre, -⟩ := hs1.reconfig_frame hr
        exact overdue_congr hre h
      · obtain ⟨q₂, s, rfl⟩ := hs1
        obtain s | ⟨_, _, _, loses⟩ := s.step_or_loses hr
        · have before := overdue_mono s he h
          exact before
        · have fewer := loses_reasm loses
          exact overdue_subset fewer h
    refine ⟨?_, fun h => hno1 (hmono h)⟩
    rw [← List.append_assoc]
    refine onTimeLog_snoc hlog1 h1 ?_
    intro t ht
    rcases he with he | he
    · rw [he] at ht
      cases ht
    · rw [he, Option.some.injEq] at ht
      subst ht
      exact hno1

end IpLayerRuns
