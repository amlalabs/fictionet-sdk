module

public import FictionetLayerTcp.Groups.conn_Conn_matches_name
import all FictionetLayerTcp.Groups.conn_Conn_matches_name

open Aeneas Aeneas.Std Result

set_option autoImplicit false

@[expose] public section

namespace TcpEffect

/-- A live application name has the row's generation and retains ownership. -/
abbrev ownsName {B E : Type} (row : fictionet_layer_tcp.conn.Conn B E)
    (generation : U64) : Prop :=
  row.generation = generation ∧ row.orphaned = false

/-- The translated guard agrees with the ownership predicate. -/
theorem matchesName_iff {B E : Type} (row : fictionet_layer_tcp.conn.Conn B E)
    (generation : U64) :
    (!row.orphaned && decide (row.generation = generation)) = true ↔ ownsName row generation := by
  cases owner : row.orphaned <;> simp [ownsName, owner]

end TcpEffect

namespace fictionet_layer_tcp

/-- Reads whether an application name still belongs to this row. -/
theorem conn.Conn.matches_name_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (generation : U64) :
    conn.Conn.matches_name bR bM eR eM row generation =
      ok (!row.orphaned && decide (row.generation = generation)) := by
  cases ownership : row.orphaned <;> simp [conn.Conn.matches_name, ownership]

end fictionet_layer_tcp

end
