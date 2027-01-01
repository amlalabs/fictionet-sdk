import DnsEngine.Lemmas.Responder.Store.Rows1

/-! # There are no more zones than records

Each zone has its own SOA record. -/

open Aeneas Aeneas.Std fictionet_engine_dns
open DnsResponderRun DnsResponderStore

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config}

theorem zones_le_records {s : responder.Server M Z R B O S X} (good : StoreGood MI config s) : s.zones_len.val ≤ s.records_len.val := by
  have goodW := good.toW MI none
  rw [← zoneRows_length MI goodW, ← recordRows_length MI goodW]
  have soa (z : Fin (zoneRows MI s).length) := (good.zoneRowsOk z.val z.isLt).soa
  choose row isSoa using soa
  let place (z : Fin (zoneRows MI s).length) : Fin (recordRows MI s).length := ⟨_, (List.getElem?_eq_some_iff.mp (isSoa z).row_eq).1⟩
  have apart : Function.Injective place := fun z z' same => by
    have same := Fin.val_eq_of_eq same
    have rows : row z = row z' := Option.some_inj.mp ((isSoa z).row_eq.symm.trans ((congrArg _ same).trans (isSoa z').row_eq))
    exact Fin.ext ((isSoa z).zone_eq.symm.trans (rows ▸ (isSoa z').zone_eq))
  simpa using Fintype.card_le_of_injective place apart

end DnsWork
