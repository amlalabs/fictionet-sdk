import TcpLayer.Effect.Tcp.FindInFlowsLoop
import TcpLayer.Effect.Tcp.FlowOf
import TcpLayer.Effect.Tcp.FindFor
import CoreProofs.Lemmas.Loop.For
import Library
import TcpLayer.Effect.Tcp.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerFindFor (Answers matches_peer_ok)
set_option autoImplicit false

namespace TcpEffect

variable {M B E R O : Type}
  (mem : memory.Memory M B E R O) (s : Tcp M B E R O)
  (count : Usize) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)

/-- An abstract entry read from one table position. -/
def FlowEntry (bucket way at_ : Usize) : Prop :=
  ∃ a i, Array.index_usize s.flows bucket = ok a ∧ Array.index_usize a way = ok i ∧
    at_ = UScalar.cast .Usize i

def FlowSkip (bucket way : Usize) : Prop :=
  ∃ at_, FlowEntry s bucket way at_ ∧
    (¬ at_ < count ∨ ∃ kind, Answers mem s.rows net sp dp at_ kind ∧ kind ≠ .Connection)

def FlowHit (bucket way : Usize) (out : Option Usize) : Prop :=
  ∃ at_, FlowEntry s bucket way at_ ∧ at_ < count ∧
    Answers mem s.rows net sp dp at_ .Connection ∧ out = some at_

abbrev FindInFlowsRun (out : Option Usize) : Prop :=
  Loop.LoopFirst FLOW_WAYS (FlowSkip mem s count net sp dp (flowOf dp sp))
    (FlowHit mem s count net sp dp (flowOf dp sp)) none 0#usize out

private theorem find_in_flows_loop_step (bucket way next : Usize) (out : Option Usize)
    (below : way.val < FLOW_WAYS.val) (inc : way + 1#usize = ok next) :
    Tcp.find_in_flows_loop mem s count net sp dp bucket way = ok out ↔
      FlowHit mem s count net sp dp bucket way out ∨
      (FlowSkip mem s count net sp dp bucket way ∧
        Tcp.find_in_flows_loop mem s count net sp dp bucket next = ok out) := by
  rw [Tcp.find_in_flows_loop_eq]
  simp only [show way < FLOW_WAYS from below, ↓reduceIte]
  constructor
  · intro run
    obtain ⟨a, ha, run⟩ := Library.bind_ok_inv run
    obtain ⟨i, hi, run⟩ := Library.bind_ok_inv run
    let at_ : Usize := UScalar.cast .Usize i
    have entry : FlowEntry s bucket way at_ := ⟨a, i, ha, hi, rfl⟩
    by_cases hcount : at_ < count
    · simp only [show UScalar.cast .Usize i < count from hcount, ↓reduceIte] at run
      obtain ⟨o, hrow, run⟩ := Library.bind_ok_inv run
      cases o with
      | none =>
        simp only [inc, bind_ok] at run
        exact Or.inr ⟨⟨at_, entry, Or.inr ⟨.No, Or.inl ⟨hrow, rfl⟩, by intro impossible; cases impossible⟩⟩, run⟩
      | some row =>
        obtain ⟨kind, hmatch, run⟩ := Library.bind_ok_inv run
        cases kind with
        | Connection =>
          exact Or.inl ⟨at_, entry, hcount, Or.inr ⟨row, hrow, hmatch⟩, (Library.ok_inj run).symm⟩
        | Listener | No =>
          simp only [inc, bind_ok] at run
          exact Or.inr ⟨⟨at_, entry, Or.inr ⟨_, Or.inr ⟨row, hrow, hmatch⟩, by intro impossible; cases impossible⟩⟩, run⟩
    · simp only [show ¬ UScalar.cast .Usize i < count from hcount, ↓reduceIte, inc, bind_ok] at run
      exact Or.inr ⟨⟨at_, entry, Or.inl hcount⟩, run⟩
  · intro run
    rcases run with ⟨at_, ⟨a, i, ha, hi, rfl⟩, hcount, answer, rfl⟩ | ⟨⟨at_, ⟨a, i, ha, hi, rfl⟩, skip⟩, rest⟩
    · simp only [ha, bind_ok, hi, hcount, ↓reduceIte]
      rcases answer with ⟨_, hno⟩ | ⟨row, hrow, hmatch⟩
      · cases hno
      · simp [hrow, hmatch]
    · rw [ha, bind_ok, hi, bind_ok]
      by_cases hcount : UScalar.cast .Usize i < count
      · simp only [hcount, ↓reduceIte]
        rcases skip with outside | ⟨kind, answer, ne⟩
        · exact (outside hcount).elim
        · rcases answer with ⟨hrow, rfl⟩ | ⟨row, hrow, hmatch⟩
          · simpa only [hrow, bind_ok, inc] using rest
          · simp only [hrow, bind_ok, hmatch]
            cases kind
            · exact (ne rfl).elim
            all_goals simpa only [inc, bind_ok] using rest
      · simpa only [hcount, ↓reduceIte, inc, bind_ok] using rest

theorem find_in_flows_loop_effect (bucket way : Usize) (out : Option Usize) :
    Tcp.find_in_flows_loop mem s count net sp dp bucket way = ok out ↔
      Loop.LoopFirst FLOW_WAYS (FlowSkip mem s count net sp dp bucket)
        (FlowHit mem s count net sp dp bucket) none way out := by
  refine Loop.loopSearch_iff (Tcp.find_in_flows_loop mem s count net sp dp bucket) FLOW_WAYS
    (FlowSkip mem s count net sp dp bucket) (FlowHit mem s count net sp dp bucket) none ?_ ?_ way out
  · intro i r past
    rw [Tcp.find_in_flows_loop_eq]
    simp only [show ¬ i < FLOW_WAYS from past, ↓reduceIte, Result.ok.injEq, eq_comm]
  · intro i next r below inc
    exact find_in_flows_loop_step mem s count net sp dp bucket i next r below inc

theorem find_in_flows_effect (out : Option Usize) :
    Tcp.find_in_flows mem s count net sp dp = ok out ↔ FindInFlowsRun mem s count net sp dp out := by
  unfold Tcp.find_in_flows
  rw [flow_of_eq, bind_ok]
  exact find_in_flows_loop_effect mem s count net sp dp (flowOf dp sp) 0#usize out

theorem find_in_flows_ok
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∃ out, Tcp.find_in_flows mem s count net sp dp = ok out := by
  let bucket := flowOf dp sp
  have bucketBound : bucket.val < s.flows.length := by simpa using flowOf_lt dp sp
  have walk : ∀ fuel : Nat, ∀ way : Usize, FLOW_WAYS.val - way.val ≤ fuel →
      ∃ out, Tcp.find_in_flows_loop mem s count net sp dp bucket way = ok out := by
    intro fuel
    induction fuel with
    | zero =>
      intro way fuelBound
      have past : ¬ way < FLOW_WAYS := by intro h; have hv : way.val < FLOW_WAYS.val := h; omega
      rw [Tcp.find_in_flows_loop_eq]
      exact ⟨none, by simp [past]⟩
    | succ fuel ih =>
      intro way fuelBound
      by_cases below : way < FLOW_WAYS
      · have belowVal : way.val < FLOW_WAYS.val := below
        obtain ⟨next, inc, nextVal⟩ := Loop.loopIndex_next way FLOW_WAYS belowVal
        obtain ⟨a, ha, _⟩ := Library.ok_of_spec (Array.index_usize_spec s.flows bucket bucketBound)
        have wayBound : way.val < a.length := by
          rw [FLOW_WAYS_eq] at belowVal
          simpa using belowVal
        obtain ⟨i, hi, _⟩ := Library.ok_of_spec (Array.index_usize_spec a way wayBound)
        let at_ : Usize := UScalar.cast .Usize i
        have entry : FlowEntry s bucket way at_ := ⟨a, i, ha, hi, rfl⟩
        have afterSkip : FlowSkip mem s count net sp dp bucket way →
            ∃ out, Tcp.find_in_flows_loop mem s count net sp dp bucket way = ok out := by
          intro skipped
          obtain ⟨out, rest⟩ := ih next (by omega)
          exact ⟨out, (find_in_flows_loop_step mem s count net sp dp bucket way next out belowVal inc).mpr
            (Or.inr ⟨skipped, rest⟩)⟩
        by_cases hcount : at_ < count
        · obtain ⟨o, _, hread, _⟩ := laws.1 s.rows at_
          cases o with
          | none =>
            exact afterSkip ⟨at_, entry, Or.inr ⟨.No, Or.inl ⟨hread, rfl⟩, by intro impossible; cases impossible⟩⟩
          | some row =>
            obtain ⟨kind, hmatch⟩ := matches_peer_ok row net sp dp
            cases kind with
            | Connection =>
              exact ⟨some at_, (find_in_flows_loop_step mem s count net sp dp bucket way next
                (some at_) belowVal inc).mpr (Or.inl ⟨at_, entry, hcount, Or.inr ⟨row, hread, hmatch⟩, rfl⟩)⟩
            | Listener | No =>
              exact afterSkip ⟨at_, entry, Or.inr ⟨_, Or.inr ⟨row, hread, hmatch⟩, by intro impossible; cases impossible⟩⟩
        · exact afterSkip ⟨at_, entry, Or.inl hcount⟩
      · rw [Tcp.find_in_flows_loop_eq]
        exact ⟨none, by simp [below]⟩
  obtain ⟨out, run⟩ := walk FLOW_WAYS.val 0#usize (by omega)
  unfold Tcp.find_in_flows
  rw [flow_of_eq, bind_ok]
  exact ⟨out, run⟩

end TcpEffect
