import TcpLayer.Effect.Tcp.FindFor

/-! The result of the initial row read and the delegated table lookup. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerFindFor (Answers)

set_option autoImplicit false

namespace TcpEffect

variable {M B E R O : Type} (mem : memory.Memory M B E R O)
    (s : Tcp M B E R O) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)

inductive FindFiledRun : Option Usize → Prop where
  | first (count : Usize)
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
      (nonempty : 0#usize < count)
      (answer : Answers mem s.rows net sp dp 0#usize .Connection) :
      FindFiledRun (some 0#usize)
  | table (count : Usize) (result : Option Usize)
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
      (other : ¬ 0#usize < count ∨ (0#usize < count ∧
        ∃ m, Answers mem s.rows net sp dp 0#usize m ∧ m ≠ .Connection))
      (lookup : fictionet_layer_tcp.Tcp.find_in_flows mem s count net sp dp = ok result) :
      FindFiledRun result

theorem find_filed_effect {result : Option Usize} :
    fictionet_layer_tcp.Tcp.find_filed mem s net sp dp = ok result ↔
      FindFiledRun mem s net sp dp result := by
  constructor
  · intro h
    unfold fictionet_layer_tcp.Tcp.find_filed at h
    obtain ⟨count, hc, h⟩ := Library.bind_ok_inv h
    by_cases hn : 0#usize < count
    · rw [ite_eq_left hn] at h
      obtain ⟨found, hr, h⟩ := Library.bind_ok_inv h
      cases found with
      | none => exact .table count result hc (Or.inr ⟨hn, .No, Or.inl ⟨hr, rfl⟩, by intro h; cases h⟩) h
      | some row =>
        obtain ⟨m, hm, h⟩ := Library.bind_ok_inv h
        cases m with
        | Connection =>
          have eq : some 0#usize = result := Result.ok_injective (by simpa only [bind_ok, Bool.true_eq, ite_true] using h)
          subst result
          exact .first count hc hn (Or.inr ⟨row, hr, hm⟩)
        | Listener => exact .table count result hc (Or.inr ⟨hn, .Listener, Or.inr ⟨row, hr, hm⟩, by intro h; cases h⟩) (by simpa only [bind_ok, Bool.false_eq_true, ite_false] using h)
        | No => exact .table count result hc (Or.inr ⟨hn, .No, Or.inr ⟨row, hr, hm⟩, by intro h; cases h⟩) (by simpa only [bind_ok, Bool.false_eq_true, ite_false] using h)
    · exact .table count result hc (Or.inl hn) (by simpa only [ite_eq_right hn] using h)
  · intro h
    cases h with
    | first count read nonempty answer =>
      rcases answer with ⟨_, h⟩ | ⟨row, hr, hm⟩
      · cases h
      · simp only [fictionet_layer_tcp.Tcp.find_filed, read, bind_ok, ite_eq_left nonempty, hr, hm, ite_true]
    | table count result read other lookup =>
      rcases other with hn | ⟨hn, m, answer, hm⟩
      · simp only [fictionet_layer_tcp.Tcp.find_filed, read, bind_ok, ite_eq_right hn, lookup]
      · rcases answer with ⟨hr, rfl⟩ | ⟨row, hr, hmatch⟩
        · simp only [fictionet_layer_tcp.Tcp.find_filed, read, bind_ok, ite_eq_left hn, hr, lookup]
        · cases m with
          | Connection => exact False.elim (hm rfl)
          | Listener => simp only [fictionet_layer_tcp.Tcp.find_filed, read, bind_ok, ite_eq_left hn, hr, hmatch, Bool.false_eq_true, ite_false, lookup]
          | No => simp only [fictionet_layer_tcp.Tcp.find_filed, read, bind_ok, ite_eq_left hn, hr, hmatch, Bool.false_eq_true, ite_false, lookup]

end TcpEffect
