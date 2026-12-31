import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.UdpPlaceTaken
import StackProofs.Top.Glue.PollPublicUdpEffect
import StackProofs.Top.Glue.PollPublicUdpRowMade

/-! # When a place for a UDP socket is made

The records say that a place was made just when the table has a row more (`rows_made`). Only `add_udp` makes one, when
every row is taken, and its socket has it, if the socket gets its queues. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State}
  {call : PublicCall p before after} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program}
  {r : Records} {step : Step}

theorem CallRan.rows_made (c : CallRan o s n call m next seen entries calls items g r step) :
    next.udpRows.val = m.udpRows.val + (recordsSeen seen items).udpMade := by
  rw [← udpPlacesNow_eq c.there c.records c.holds, ← udpPlacesNow_eq c.stood.with_.reached c.stood.with_.records c.stood.with_.holds]
  simp [udpPlacesNow, Records.udpMade, Records.and, Nat.add_assoc]

/-- **`CallShows.places` for one call.** -/
theorem CallRan.makesPlace (c : CallRan o s n call m next seen entries calls items g r step) :
    MakesPlace s r (recordsSeen seen items) g step.call := by
  have made := c.rows_made
  have stands := c.stood.with_
  have now := c.there.udp.carrier.table.rowCount
  have table := stands.reached.udp.carrier.table
  by_cases adds : call.AddsUdp
  · cases call with
    | addUdp buffers answer _ ran =>
      obtain ⟨add, -⟩ := socketSet_add_udp_native_exact p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory table ran
      rcases add.made p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory table now with
        same_ | ⟨one, place, _, sweep, none_⟩
      · exact .inl (by omega)
      · exact .inr ⟨by omega, buffers, answer, c.ran.shown.said, fun h is =>
          (place h is).trans (udpPlacesNow_eq stands.reached stands.records stands.holds).symm, fun _ =>
          stands.udp_places_taken sweep none_⟩
    | _ => exact adds.elim
  · have same := ((stands.reached.udp_effect call).occupied p.storage.udpLayer.rows adds table).rowCount
    have count := congrArg UScalar.val (Library.ok_inj (now.symm.trans same))
    exact .inl (by omega)

#print axioms CallRan.makesPlace

end StackAccept
