import IpLayer.Top.Rfc.IpRelCore
import IpLayer.Lemmas.Age

/-! # A call ends with the learned estimates aged to the clock (`IpRelPre.close`)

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

/-- **A call ends aged.** Events `es` at `t` after the log `l` (whose state `q0` `s0` is related to)
leave `IpRelPre`; if the estimates are not aged to the host clock, the clock is `t`. Then the events
`es'` (`es`, or `es` and one silent `age` at `t`) leave `IpRelAt`, at `t` and on time, in a state
`qa` that differs from `q` only in the learned estimates and when they were aged. -/
theorem IpRelPre.close
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
    {s0 s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q0 q : Whole.State}
    {l es : List Whole.Ev} {h : List IpEv} {t : Nat}
    (hrun0 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q0)
    (hinv0 : IpInv mem c e4 e6 g4 g6 s0 q0)
    (pre : IpRelPre mem c e4 e6 g4 g6 zeroOk s (l ++ es) h q)
    (hat : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At t es)
    (hmove : q.aged = s.host.now.val ∨ s.host.now.val = t) :
    ∃ es' qa, IpRelAt mem c e4 e6 g4 g6 zeroOk s (l ++ es') h qa ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At t es' ∧
      Machines.Calls.OnTime (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) l es' t t ∧
      qa = { q with pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths },
                    aged := qa.aged } := by
  by_cases hq : q.aged = s.host.now.val
  · exact ⟨es, q, { toIpRelPre := pre, aged := hq }, hat,
      onTime_of_runs mem c e4 e6 g4 g6 s0 s l es q0 q hrun0 hinv0 pre.runs pre.inv t hat, rfl⟩
  · have ht : s.host.now.val = t := hmove.resolve_left hq
    obtain ⟨ev, qa, A⟩ := IpLayerAge.ip_age pre.inv s.host.now.val pre.inv.agedLe (Nat.le_refl _)
    have hrun1 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        ((l ++ es) ++ [ev]) qa := .snoc pre.runs A.step
    have hrun' : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (l ++ (es ++ [ev])) qa := by rw [← List.append_assoc]; exact hrun1
    have hat' : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At t (es ++ [ev]) := by
      intro x hx t' ht'
      rcases List.mem_append.mp hx with hx | hx
      · exact hat x hx t' ht'
      · simp only [List.mem_singleton] at hx
        subst hx
        rw [A.time_eq, Option.some.injEq] at ht'
        omega
    have hkept1 := kept_step (xs := []) hrun1 pre.kept
      (by simp [Machines.Calls.tookBelow, A.below_nil])
      (by simp [Machines.Calls.tookAbove, A.above_nil])
      (by simp [Machines.Calls.ups, A.up_nil])
      (by simp [Machines.Calls.downs, A.down_nil])
    refine ⟨es ++ [ev], qa,
      { runs := hrun', inv := A.inv, v6_entries := ?_, kept := ?_, now_eq := ?_, aged := A.aged_eq },
      hat', onTime_of_runs mem c e4 e6 g4 g6 s0 s l _ q0 qa hrun0 hinv0 hrun' A.inv t hat', ?_⟩
    · rw [A.state_eq]
      exact pre.v6_entries
    · rw [← List.append_assoc]
      simpa using hkept1
    · rw [← List.append_assoc, latest_append, latest_singleton_some _ _ _ A.time_eq, ← pre.now_eq]
      simp
    · rw [A.aged_eq]
      exact A.state_eq

/-- The clock condition of `IpRelPre.close` from what a call did: the estimates of the state before
were aged to its clock, the call's time `t` is no earlier, and the call either left the clock or moved
it to `t`, and either left when the estimates were aged or aged them at `t`. -/
theorem close_move {agedBefore nowBefore aged now t : Nat} (before : agedBefore = nowBefore)
    (le : nowBefore ≤ t) (agedLe : aged ≤ now) (haged : aged = agedBefore ∨ aged = t)
    (hnow : now = nowBefore ∨ now = t) : aged = now ∨ now = t := by
  omega

end IpLayerTop
