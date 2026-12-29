import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.UdpPlaceTaken
import StackProofs.Top.Glue.PollPublicUdpEffect

/-! # When a place for a UDP socket is made

The records say that a place was made just when the table has a row more (`rows_made`). Only `add_udp` makes one, when
every row is taken, and its socket has it. -/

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
  rw [← udpPlacesNow_eq c.records c.holds, ← udpPlacesNow_eq c.stood.with_.records c.stood.with_.holds]
  simp [udpPlacesNow, Records.udpMade, Records.and, Nat.add_assoc]

/-- **`CallShows.places` for one call.** -/
theorem CallRan.makesPlace (c : CallRan o s n call m next seen entries calls items g r step) :
    MakesPlace s r (recordsSeen seen items) g step.call := by
  have made := c.rows_made
  have stands := c.stood.with_
  have now := c.there.udp.carrier.table.rowCount
  have ⟨rows, entriesLaw⟩ := And.intro p.storage.udpLayer.rows p.storage.udpEntries
  by_cases adds : call.AddsUdp
  · cases call with
    | addUdp _ _ ran =>
      obtain ⟨_, add, room, -⟩ :=
        socketSet_add_udp_native_exact rows entriesLaw p.storage.udpGrow stands.reached.udp.carrier.table ran
      have count := congrArg UScalar.val (Library.ok_inj (now.symm.trans room.rowCount))
      cases add with
      | free | full => exact .inl (by omega)
      | @made _ _ h _ _ scan _ _ one _ last =>
        obtain ⟨least, most⟩ := last.inside rfl
        have place : h.row.val = udpPlacesNow s r := by
          rw [udpPlacesNow_eq stands.records stands.holds]; omega
        exact .inr ⟨by omega, h, c.ran.shown.said, place, fun row before =>
          stands.no_udp_place scan row (place ▸ before)⟩
    | _ => exact adds.elim
  · have same := ((stands.reached.udp_effect call).occupied rows adds stands.reached.udp.carrier.table).rowCount
    have count := congrArg UScalar.val (Library.ok_inj (now.symm.trans same))
    exact .inl (by omega)

#print axioms CallRan.makesPlace

end StackAccept
