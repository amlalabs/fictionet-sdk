import IpLayer.Top.Rfc.IpRelCore
import IpLayer.Lemmas.Age

/-! # A call ct ends with the learned estimates aged to the clock (`IpRelPre.close`)

A call whose events leave `IpRelPre` ends related (`IpRelAt`): if the call moved the host clock to
its time `t` and the estimates were last aged earlier, one silent `age` event at `t` follows its
events (`IpLayerAge.ip_age`); otherwise nothing does. The events stay at `t` and on time, and the
state differs only in the learned estimates and when they were aged. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- **A call ends aged.** Events `es` at `t` after the log `l` (which runs to `q0`, whose open
reassemblies are sound) leave `IpRelPre`; if the estimates are not aged to the host clock, the clock is `t`. Then the events
`es'` (`es`, or `es` and one silent `age` at `t`) leave `IpRelAt`, at `t` and on time, in a state
`qa` that differs from `q` only in the learned estimates and when they were aged. -/
theorem IpRelPre.close_with_quiet
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q0 q : Whole.State}
    {l es : List Whole.Ev} {h : List IpEv} {t : Nat}
    (hrun0 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q0)
    (hsound0 : ∀ k r, (k, r) ∈ q0.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (pre : IpRelPre mem c e4 e6 g4 g6 ct zeroOk s (l ++ es) h q)
    (hat : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At t es)
    (hmove : q.aged = s.host.now.val ∨ s.host.now.val = t) :
    ∃ es' qa, IpRelAt mem c e4 e6 g4 g6 ct zeroOk s (l ++ es') h qa ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At t es' ∧
      Machines.Calls.OnTime (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) l es' t t ∧
      qa = { q with pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths },
                    aged := qa.aged } ∧
      (∀ ev ∈ es', ev ∈ es ∨
        ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some t)) := by
  by_cases hq : q.aged = s.host.now.val
  · exact ⟨es, q, { toIpRelPre := pre, aged := hq }, hat,
      onTime_of_runs_sound mem c e4 e6 g4 g6 s l es q0 q hrun0 hsound0 pre.runsInit pre.inv.toIpInv0 t hat,
      rfl, fun _ member => Or.inl member⟩
  · have ht : s.host.now.val = t := hmove.resolve_left hq
    obtain ⟨ev, qa, A⟩ := IpLayerAge.ip_age pre.inv s.host.now.val pre.inv.agedLe (Nat.le_refl _)
    have hrun1 : Machines.Rfc.Runs (fun q₀ => Whole.State.Initial q₀ ∧ ct q₀)
        (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) ((l ++ es) ++ [ev]) qa := .snoc pre.runs A.step
    have hrun' : Machines.Rfc.Runs (fun q₀ => Whole.State.Initial q₀ ∧ ct q₀)
        (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (l ++ (es ++ [ev])) qa := by
      rw [← List.append_assoc]; exact hrun1
    have hat' : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At t (es ++ [ev]) := by
      intro x hx t' ht'
      rcases List.mem_append.mp hx with hx | hx
      · exact hat x hx t' ht'
      · simp only [List.mem_singleton] at hx
        subst hx
        rw [A.time_eq, Option.some.injEq] at ht'
        omega
    have hkept1 := kept_step (xs := []) (runs_start_imp (fun _ h => h.1) hrun1) pre.kept
      (by simp [Machines.Calls.tookBelow, A.below_nil])
      (by simp [Machines.Calls.tookAbove, A.above_nil])
      (by simp [Machines.Calls.ups, A.up_nil])
      (by simp [Machines.Calls.downs, A.down_nil])
    refine ⟨es ++ [ev], qa,
      { runs := hrun', inv := A.inv, v6_entries := ?_, kept := ?_, now_eq := ?_, aged := A.aged_eq },
      hat', onTime_of_runs_sound mem c e4 e6 g4 g6 s l _ q0 qa hrun0 hsound0 (runs_start_imp (fun _ h => h.1) hrun') A.inv.toIpInv0 t hat',
      ?_, ?_⟩
    · rw [A.state_eq]
      exact pre.v6_entries
    · rw [← List.append_assoc]
      simpa using hkept1
    · rw [← List.append_assoc, latest_append, latest_singleton_some _ _ _ A.time_eq, ← pre.now_eq]
      simp
    · rw [A.aged_eq]
      exact A.state_eq
    · intro x member
      rcases List.mem_append.mp member with old | added
      · exact Or.inl old
      · obtain rfl := List.mem_singleton.mp added
        exact Or.inr ⟨A.below_nil, A.above_nil, A.up_nil, A.down_nil, A.time_eq.trans (congrArg some ht)⟩

/-- Closing the pre-relation preserves its original public result. -/
theorem IpRelPre.close
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q0 q : Whole.State}
    {l es : List Whole.Ev} {h : List IpEv} {t : Nat}
    (hrun0 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q0)
    (hsound0 : ∀ k r, (k, r) ∈ q0.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (pre : IpRelPre mem c e4 e6 g4 g6 ct zeroOk s (l ++ es) h q)
    (hat : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At t es)
    (hmove : q.aged = s.host.now.val ∨ s.host.now.val = t) :
    ∃ es' qa, IpRelAt mem c e4 e6 g4 g6 ct zeroOk s (l ++ es') h qa ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At t es' ∧
      Machines.Calls.OnTime (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) l es' t t ∧
      qa = { q with pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths },
                    aged := qa.aged } := by
  obtain ⟨es', qa, rel, atTime, onTime, shape, _⟩ :=
    IpRelPre.close_with_quiet hrun0 hsound0 pre hat hmove
  exact ⟨es', qa, rel, atTime, onTime, shape⟩

/-- The clock condition of `IpRelPre.close` from what a call did: the estimates of the state before
were aged to its clock, the call's time `t` is no earlier, and the call either left the clock or moved
it to `t`, and either left when the estimates were aged or aged them at `t`. -/
theorem close_move {agedBefore nowBefore aged now t : Nat} (before : agedBefore = nowBefore)
    (le : nowBefore ≤ t) (agedLe : aged ≤ now) (haged : aged = agedBefore ∨ aged = t)
    (hnow : now = nowBefore ∨ now = t) : aged = now ∨ now = t := by
  omega

/-- A run of no events ends where it starts. -/
theorem runs_nil_eq {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop} {q : Q}
    (h : Machines.Rfc.Runs init step [] q) : init q := by
  generalize hl : ([] : List E) = l at h
  induction h with
  | nil h0 => exact h0
  | snoc => simp at hl

/-- A log's latest time is no later than the clock of a call after it. -/
theorem latest_le_clock {E B U W D : Type} (r : Machines.Rfc E B U W D) (l : List E) (now : U64) :
    r.latest l ≤ r.clock l now := by
  unfold Machines.Rfc.clock
  exact Nat.le_max_right _ _

/-- Events all at `t` are no later than `t`. -/
theorem latest_le_of_at {E B U W D : Type} (r : Machines.Rfc E B U W D) (t : Nat) :
    ∀ (es : List E), r.At t es → r.latest es ≤ t
  | [], _ => Nat.zero_le _
  | e :: es, hat => by
    unfold Machines.Rfc.latest
    refine Nat.max_le.mpr ⟨?_, latest_le_of_at r t es (fun y hy => hat y (List.mem_cons_of_mem _ hy))⟩
    cases hte : r.time e with
    | none => exact Nat.zero_le _
    | some te => exact Nat.le_of_eq (hat e (List.mem_cons_self ..) te hte)

/-- A log with an event at `t` is no earlier than `t`. -/
theorem le_latest_of_mem {E B U W D : Type} (r : Machines.Rfc E B U W D) (t : Nat) :
    ∀ (es : List E), (∃ e ∈ es, r.time e = some t) → t ≤ r.latest es
  | [], ⟨_, he, _⟩ => by cases he
  | e :: es, ⟨x, hx, hxt⟩ => by
    unfold Machines.Rfc.latest
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hxt]
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_latest_of_mem r t es ⟨x, hx, hxt⟩) (Nat.le_max_right _ _)

/-- A call whose events at `t` include a timed one leaves the host clock at `t`. -/
theorem now_of_timed {E B U W D : Type} {r : Machines.Rfc E B U W D} {l es : List E} {n t : Nat}
    (hnow : n = r.latest (l ++ es)) (hat : r.At t es) (htimed : ∃ e ∈ es, r.time e = some t)
    (hge : r.latest l ≤ t) : n = t := by
  have h1 := latest_le_of_at r t es hat
  have h2 := le_latest_of_mem r t es htimed
  rw [hnow, latest_append]
  omega

end IpLayerTop
