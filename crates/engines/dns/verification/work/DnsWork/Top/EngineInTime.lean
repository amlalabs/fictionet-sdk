import DnsEngine.Top.Loaded.EngineReturns
import DnsEngine.Top.Responder.LookupMeets
import DnsWork.Answer.ReplyTo
import DnsWork.Tables.Addresses

/-! # The server that runs answers in time -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore
open DnsWork (heldTypes namesOf addressOctets lookupWork)

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {limits : responder.Limits} {udp : Nat} {loads : Loads}
  {s : responder.Server M Z R B O S X}

theorem held_loaded (tables : Tables MI udp loads s) {kind : Nat} (held : kind ∈ heldTypes MI s) : ∃ k ∈ loads.types, k.val = kind := by
  obtain ⟨_, good, -⟩ := tables.good
  obtain ⟨row, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp held)
  obtain ⟨r, isRow⟩ := good.rows row mem
  refine ⟨row.kind, ?_, rfl⟩
  have type := (rrOf_fields isRow.rr).1
  simp only [Loads.types, List.mem_dedup, List.mem_cons, List.mem_map]
  cases tables.given r (List.mem_filterMap.mpr ⟨row, mem, isRow.rr⟩) with
  | soa _ is => exact .inr (.inl (fin16_inj (type.symm.trans is.type)))
  | nameServer _ is => exact .inl (fin16_inj (type.symm.trans is.type))
  | record given is => exact .inr (.inr ⟨_, given, (fin16_inj (type.symm.trans is.type)).symm⟩)

theorem types_le (tables : Tables MI udp loads s) : (heldTypes MI s).card ≤ min loads.types.length s.records_len.val := by
  obtain ⟨_, good, -⟩ := tables.good
  refine Nat.le_min.mpr ⟨?_, ?_⟩
  · refine (Finset.card_le_card (t := (loads.types.map (·.val)).toFinset) fun kind held => ?_).trans
      ((List.toFinset_card_le _).trans_eq (List.length_map ..))
    obtain ⟨k, mem, rfl⟩ := held_loaded tables held
    exact List.mem_toFinset.mpr (List.mem_map_of_mem mem)
  · exact (List.toFinset_card_le _).trans_eq ((List.length_map ..).trans (recordRows_length MI (good.toW MI none)))

theorem names_le (tables : Tables MI udp loads s) (rows : s.records_len.val ≤ limits.records.val) :
    namesOf MI s limits.reply_records.val ≤ lookups limits loads := by
  have types := types_le tables
  have aliases (held : Dns.RRType.cname ∈ heldTypes MI s ∨ 39 ∈ heldTypes MI s) : 5#u16 ∈ loads.types ∨ 39#u16 ∈ loads.types :=
    held.imp (fun held => have ⟨_, mem, is⟩ := held_loaded tables held; (UScalar.eq_of_val_eq is : _ = 5#u16) ▸ mem)
      fun held => have ⟨_, mem, is⟩ := held_loaded tables held; (UScalar.eq_of_val_eq is : _ = 39#u16) ▸ mem
  unfold namesOf lookups places
  split <;> split <;> first | omega | exact absurd (aliases ‹_›) ‹_›

/-- The bound on the tables that the server holds is no more than the one on what the program loaded. -/
theorem lookupWork_le (law : DnsResponderArena.MemoryLawful MI) (given : Given (engine MI) limits udp loads s) :
    lookupWork MI s limits.reply_records.val ≤ lookups limits loads *
        nameSteps (places limits) (zonesOf limits loads) (rowsOf limits loads) (blockedOf limits loads) +
      7 * hostSteps (places limits) (zonesOf limits loads) (rowsOf limits loads) + cutSteps (zonesOf limits loads) (rowsOf limits loads) +
      8 * octetsOf limits loads + 1_400 := by
  have tables := tables law given
  have room := room_left law given
  obtain ⟨_, good, -⟩ := tables.good
  have sizes := good.sizes
  have zones : s.zones_len.val ≤ zonesOf limits loads :=
    Nat.le_min.mpr ⟨by rw [← tables.count, zoneRows_length MI (good.toW MI none)], room.zones ▸ sizes.zones⟩
  have rows : s.records_len.val ≤ rowsOf limits loads :=
    Nat.le_min.mpr ⟨by simpa [Function.comp_def] using rows_fit tables, room.records ▸ sizes.records⟩
  have blocked : s.blocked_len.val ≤ blockedOf limits loads := by
    have same := congrArg List.length tables.blocked
    have most := sizes.blocked
    simp only [blockedNames, blockedRows, List.length_map, List.length_take] at same
    exact Nat.le_min.mpr ⟨by omega, room.blocked ▸ most⟩
  have names := names_le tables (rows.trans (Nat.min_le_right ..))
  have octets := DnsWork.addressOctets_le law given
  unfold lookupWork nameSteps hostSteps cutSteps
  change _ ≤ lookups limits loads * (250_000 * _ + _ + _ + 4_000 * (limits.reply_records.val + 1) + _) + _ + _ + _ + _
  unfold places
  gcongr

/-- No query makes the server that runs work for longer than `answerSteps` says. -/
theorem engine_answers_in_time (law : DnsResponderArena.MemoryLawful MI) :
    AnswersInTime (engine MI) (fictionet_engine_dns.Counted.responder.resolve.Server.answer MI) where
  counts s on query out ask := Counted.responder.resolve.Server.answer.erase MI s on query out ask
  inTime {limits _ loads s} before on {query out} ask isQuery isOut := by
    obtain ⟨_, good, -⟩ := (tables law before).good
    obtain ⟨outcome, s', out', run⟩ := answer_returns law good on ask isQuery.short isOut.short
    obtain ⟨steps, run⟩ := (Counted.responder.resolve.Server.answer.erase MI s on query out ask _).mp run
    refine ⟨outcome, s', out', steps, run, ?_⟩
    have lookup := lookupWork_le law before
    have few := DnsWork.answer_gives law (DnsResponderLookupMeets.doneContent MI law)
        good (room_left law before).seats isQuery.short isOut.short on ask
    unfold Counted.Gives at few
    have few := few _ _ run
    rw [Slice.len_val] at few
    unfold answerSteps octetSteps
    linarith

end DnsLoaded
