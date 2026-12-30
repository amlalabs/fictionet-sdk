import DnsEngine.Lemmas.Responder.Store.Accepted
import DnsEngine.Lemmas.Responder.Store.NewZoneCuts

/-! # The RRs held after a new zone is written

`NewZone.took`: all zones together hold the SOA RR more. The copies of the NS rows at the cuts are RRs that were held, and a row that moves to
the new zone (`Moved.held`) keeps its RR. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

theorem held_row {s : responder.Server M Z R B O S X} {x : Dns.RR} :
    x ∈ (dataOf MI s).held ↔ ∃ row ∈ recordRows MI s, rrOf (octetsOf MI s) row = some x := List.mem_filterMap

theorem NewZone.took {config : responder.Config} {s t : responder.Server M Z R B O S X} (good : StoreGood MI config s) {z : Usize} {cls : U16}
    {outer : Option Usize} {on : Dns.Name} {zrow : responder.ZoneRow} {srow : responder.RecordRow} {x : Dns.RR}
    (new : NewZone MI s z cls outer on zrow srow t) (isSoa : rrOf (octetsOf MI t) srow = some x) :
    Took x (dataOf MI s).held (dataOf MI t).held := by
  have same {row : responder.RecordRow} (mem : row ∈ recordRows MI s) : rrOf (octetsOf MI t) row = rrOf (octetsOf MI s) row :=
    have ⟨_, ok⟩ := good.rows row mem
    rrOf_frame ok new.octets
  refine ⟨fun y old => ?_, fun y mem => ?_, x, (held_row MI).mpr ⟨srow, by simp [new.rows], isSoa⟩, sameRR_refl x, rfl⟩
  · obtain ⟨row, mem, reads⟩ := (held_row MI).mp old
    exact (held_row MI).mpr ⟨row, new.rows ▸ List.mem_append_left _ mem, (same mem).trans reads⟩
  · obtain ⟨row, mem, reads⟩ := (held_row MI).mp mem
    rw [new.rows, List.mem_append, List.mem_cons, List.mem_map] at mem
    rcases mem with mem | rfl | ⟨j, cut, rfl⟩
    · exact .inl ((held_row MI).mpr ⟨row, mem, same mem ▸ reads⟩)
    · exact .inr (Option.some.inj (reads.symm.trans isSoa))
    · obtain ⟨-, _, match_⟩ := (mem_cutsTo MI).mp cut
      have mem := List.getElem_mem match_.lt
      refine .inl ((held_row MI).mpr ⟨_, mem, (same mem).symm.trans (Eq.trans ?_ reads)⟩)
      simp only [copyRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem match_.lt]
      rfl

theorem Moved.held {s t : responder.Server M Z R B O S X} {on : Dns.Name} {up : Option Nat} {dst : Usize} (moved : Moved MI s on up dst t) :
    (dataOf MI t).held = (dataOf MI s).held := by
  obtain ⟨_, rfl⟩ := moved.kept
  simp only [dataOf, moved.rows, List.filterMap_map]
  exact List.filterMap_congr fun row _ => rrOf_moveRow ..

end DnsResponderStore
