import TcpProtoSpec.Endpoint

/-! # The entries of a log, each with those before it

TCP's rules read a log as `prefixes` or `withPrefix`. Here both are places in the log. -/

open TcpProtoSpec

set_option autoImplicit false

namespace StackAccept.Written

private theorem prefixesAux_split {α : Type} {pe : List α × α} : ∀ {before l : List α}, pe ∈ prefixesAux before l →
    ∃ rest, before ++ l = pe.1 ++ pe.2 :: rest
  | _, [], mem => by cases mem
  | before, e :: l, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨l, rfl⟩
    · simpa using prefixesAux_split mem

theorem prefix_split {α : Type} {l : List α} {pe : List α × α} (mem : pe ∈ prefixes l) : ∃ rest, l = pe.1 ++ pe.2 :: rest :=
  prefixesAux_split mem

theorem prefix_at {α : Type} {l : List α} {pe : List α × α} (mem : pe ∈ prefixes l) :
    ∃ i, l[i]? = some pe.2 ∧ pe.1 = l.take i := by
  obtain ⟨rest, rfl⟩ := prefix_split mem
  exact ⟨pe.1.length, by simp, by simp⟩

private theorem withPrefixAux_is : ∀ before l : List Event, withPrefixAux before l = prefixesAux before l
  | _, [] => rfl
  | before, e :: l => congrArg (_ :: ·) (withPrefixAux_is (before ++ [e]) l)

theorem withPrefix_is (p : List Event) : withPrefix p = prefixes p := withPrefixAux_is [] p

end StackAccept.Written
