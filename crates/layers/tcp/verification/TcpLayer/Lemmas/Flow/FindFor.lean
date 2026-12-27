import TcpLayer.Lemmas.Flow.Sound
import TcpLayer.Lemmas.Flow.OneConnection
import TcpLayer.Effect.Tcp.Constants

/-! # The flow table names the row the scan names

With one connection per segment, a place `find_filed` answers is the place
`find_for` answers. When `find_for` answers no row or a listener, no place
answers `Connection`, so `find_filed` answers none; that needs no premise,
since the scan read every row below the count without failing. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerFindFor (Answers answers_unique Picks find_for_effect find_for_ok)

set_option autoImplicit false

namespace TcpLayerFlow

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- `find_filed` answers none when every place below the count answers, and
none answers `Connection`. -/
theorem find_filed_none_of_answers {s : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (every : ∀ j : Usize, j.val < count.val →
      ∃ m, Answers mem s.rows net sp dp j m ∧ m ≠ .Connection) :
    Tcp.find_filed mem s net sp dp = ok none := by
  have other : ¬ 0#usize < count ∨ (0#usize < count ∧
      ∃ m, Answers mem s.rows net sp dp 0#usize m ∧ m ≠ .Connection) := by
    by_cases nonempty : 0#usize < count
    · exact Or.inr ⟨nonempty, every 0#usize nonempty⟩
    · exact Or.inl nonempty
  have bucketBound : (TcpEffect.flowOf dp sp).val < s.flows.length := by
    simpa using TcpEffect.flowOf_lt dp sp
  obtain ⟨a, ha, _⟩ := Library.ok_of_spec
    (Array.index_usize_spec s.flows (TcpEffect.flowOf dp sp) bucketBound)
  have skips : ∀ way : Usize, way.val < FLOW_WAYS.val →
      TcpEffect.FlowSkip mem s count net sp dp (TcpEffect.flowOf dp sp) way := by
    intro way below
    have wayBound : way.val < a.length := by
      rw [FLOW_WAYS_eq] at below
      simpa using below
    obtain ⟨i, hi, _⟩ := Library.ok_of_spec (Array.index_usize_spec a way wayBound)
    refine ⟨UScalar.cast .Usize i, ⟨a, i, ha, hi, rfl⟩, ?_⟩
    by_cases inside : UScalar.cast .Usize i < count
    · exact Or.inr (every _ inside)
    · exact Or.inl inside
  have lookup : Tcp.find_in_flows mem s count net sp dp = ok none :=
    (TcpEffect.find_in_flows_effect mem s count net sp dp none).mpr
      (.none (fun way _ below => skips way below))
  exact (TcpEffect.find_filed_effect mem s net sp dp).mpr (.table count none counted other lookup)

/-- With one connection per segment, `find_for` answers the place of the connection. -/
theorem find_for_connection {s : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {at_ count : Usize}
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (one : OneConnection mem s.rows net sp dp)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (below : at_.val < count.val) (answer : Answers mem s.rows net sp dp at_ .Connection) :
    Tcp.find_for mem s net sp dp = ok (some at_) := by
  obtain ⟨res, run⟩ := find_for_ok laws s net sp dp counted
  obtain ⟨count', counted', picks⟩ := (find_for_effect s net sp dp res).mp run
  rw [counted] at counted'
  cases Result.ok_injective counted'
  cases picks with
  | connection _ connected _ =>
    rw [one _ _ connected answer] at run
    exact run
  | listener _ _ others _ =>
    rcases others at_ below with other | other <;> cases answers_unique answer other
  | none all => cases answers_unique answer (all at_ below)

/-- With one connection per segment, the place `find_filed` answers is the
place `find_for` answers. -/
theorem find_filed_find_for {s : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {at_ : Usize}
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (one : OneConnection mem s.rows net sp dp)
    (found : Tcp.find_filed mem s net sp dp = ok (some at_)) :
    Tcp.find_for mem s net sp dp = ok (some at_) := by
  obtain ⟨_, counted, below, answer⟩ := find_filed_connection found
  exact find_for_connection laws one counted below answer

/-- When `find_for` answers no row, or a listener, `find_filed` answers none. -/
theorem find_filed_none_of_find_for {s : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {at_ : Usize}
    (scan : Tcp.find_for mem s net sp dp = ok none ∨
      (Tcp.find_for mem s net sp dp = ok (some at_) ∧
        Answers mem s.rows net sp dp at_ .Listener)) :
    Tcp.find_filed mem s net sp dp = ok none := by
  rcases scan with run | ⟨run, listening⟩
  · obtain ⟨count, counted, picks⟩ := (find_for_effect s net sp dp none).mp run
    cases picks with
    | none all => exact find_filed_none_of_answers counted (fun j below => ⟨.No, all j below, nofun⟩)
  · obtain ⟨count, counted, picks⟩ := (find_for_effect s net sp dp (some at_)).mp run
    cases picks with
    | connection _ connected _ => cases answers_unique connected listening
    | listener _ _ others _ =>
      refine find_filed_none_of_answers counted (fun j below => ?_)
      rcases others j below with other | other
      · exact ⟨.Listener, other, nofun⟩
      · exact ⟨.No, other, nofun⟩

end TcpLayerFlow
