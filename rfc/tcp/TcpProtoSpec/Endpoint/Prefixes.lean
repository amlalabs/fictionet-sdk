namespace TcpProtoSpec

/-! ## Rationals for the RTO -/

/-- The prefixes of a list with each element, oldest first. -/
def prefixesAux {α : Type} (acc : List α) : List α → List (List α × α)
  | [] => []
  | e :: r => (acc, e) :: prefixesAux (acc ++ [e]) r

def prefixes {α : Type} (l : List α) : List (List α × α) := prefixesAux [] l

private theorem prefixesAux_append_singleton {α : Type} (pre init : List α) (e : α) :
    prefixesAux pre (init ++ [e]) = prefixesAux pre init ++ [(pre ++ init, e)] := by
  induction init generalizing pre with
  | nil => simp [prefixesAux]
  | cons x xs ih =>
    simp only [List.cons_append, prefixesAux]
    rw [ih (pre ++ [x]), List.append_assoc, List.singleton_append]

theorem prefixes_append_singleton {α : Type} (init : List α) (e : α) :
    prefixes (init ++ [e]) = prefixes init ++ [(init, e)] := by
  simpa [prefixes] using prefixesAux_append_singleton [] init e

end TcpProtoSpec
