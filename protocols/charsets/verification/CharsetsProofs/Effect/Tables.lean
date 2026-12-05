import Charsets.Repertoire
import CharsetsProofs.Effect.InRanges

/-! # Constant table identities for `ASSIGNED_2003` and `ASSIGNED_2000` -/

open Aeneas Aeneas.Std fictionet_proto_charsets

namespace CharsetsRepertoire

theorem table_2003 :
    rows (Array.to_slice repertoire.ASSIGNED_2003) = Charsets.Data.assigned40 := by
  unfold rows repertoire.ASSIGNED_2003
  decide +kernel

theorem table_2000 :
    rows (Array.to_slice repertoire.ASSIGNED_2000) = Charsets.Data.assigned30 := by
  unfold rows repertoire.ASSIGNED_2000
  decide +kernel

end CharsetsRepertoire
