import DnsEngine.Lemmas.Responder.Lookup.Full.Walk
import DnsEngine.Lemmas.Responder.Lookup.Misc.Sections

/-! # A lookup from the query on

The server has read a query with one question (`QuestionTaken`), and starts its lookup with no record in the reply (`starts`). The lookup leaves a
reply, or it fails where one name has more records than there is room for. For ANY with one RRset it has then tried the TYPE of each record that the
server holds. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderLookupFrame DnsResponderLookupNegative DnsResponderLookupChain
open DnsResponderLookupDone DnsResponderLookupSets
open DnsEffect.Responder.Resolve (isOne)
open DnsResponderEchoed (anyOf echoReply)
open DnsResponderLookup (staged0)

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most : Nat}
  {s s0 s' : responder.Server M Z R B O S X} {query : Slice U8} {q : Dns.Message} {qn : Dns.Question} {Q : responder.read.Query}
  {asked : responder.read.Asked} {t : S} {len : Usize} {s1 : Slice U8} {opt : Bool} {any : responder.write.AnyAnswer} {ask : responder.Ask}
  {rp' : responder.write.Reply}

/-- The first run of a lookup tries no TYPE of its own. -/
theorem hasTried_first {zones : List HeldZone} {n : Dns.Name} (on : responder.Transport) : HasTried (anyOf on) zones q qn n := by
  cases on <;> exact fun _ one => nomatch one

/-- The sections of a server have a row for OPT. -/
theorem seats_of (good : StoreGood MI config s) : ∃ most, Seats MI s most := by
  obtain ⟨sections, _, ready⟩ := good.sizes.arenas
  exact ⟨sections.length - 1, sections, ready.sections_ref, by have := ready.sections_ge; omega⟩

/-- The arenas of a server have room for the records that its sections have seats for. -/
theorem room_of (good : StoreGood MI config s) (seats : Seats MI s most) : RoomFor MI s most := by
  obtain ⟨sections, stage, ready⟩ := good.sizes.arenas
  obtain ⟨_, view, length⟩ := id seats
  obtain rfl := DnsEffect.Lib.ok_inj (ready.sections_ref.symm.trans view)
  have := ready.stage_room
  exact ⟨seats, stage.length, fun _ same => by rw [ready.stage_ref, ok.injEq] at same; rw [same], by omega⟩

/-- A lookup starts at the name in the question. The steps that ran before it may have used the arenas (`keeps`). -/
theorem starts (taken : QuestionTaken MI config s query q qn Q asked t len s1) (seats : Seats MI s most)
    (keeps : Keeps MI len.val (staged0 s t) s0) (opt : Bool) (any : responder.write.AnyAnswer) :
    Walking MI config most (dataOf MI s0).held (dataOf MI s).zones q qn (UsableNow MI s) any [] Secs.empty qn.qname true s0
      (echoReply opt responder.write.NOERROR len asked any) 0#usize len := by
  have valid := taken.name_valid
  have staged := (lookup_start MI taken.good valid taken.stage_ref taken.qname_len taken.stage_len_eq taken.qname_at opt asked any).1
  obtain ⟨st0, view, length, front⟩ := keeps.stage taken.stage_ref
  obtain ⟨good, built, -⟩ := lookup_start MI (keeps.frame.good staged) (t := s0.arenas.stage) valid view taken.qname_len
    (fun _ same => by rw [view, ok.injEq] at same; rw [same]) (front ▸ taken.qname_at) opt asked any
  have named : NameIs MI s0 (echoReply opt responder.write.NOERROR len asked any) 0#usize len qn.qname :=
    ⟨valid, taken.qname_len, fun st same => by rw [view, ok.injEq] at same; exact same ▸ front ▸ taken.qname_at⟩
  have data : dataOf MI s0 = dataOf MI s := keeps.frame.data
  have ainv := AInv.start good built
  exact {
    inv := data ▸ WalkInv.start ainv rfl named taken.kind_eq taken.class_eq
    ttls := { ainv, zones := by rw [data], rcode := rfl, named := ⟨_, named⟩, fst := fun _ => rfl, one := nofun, kind := nofun }
    saying := {
      good, built, room := room_of good (Seats.keeps (s := staged0 s t) seats keeps)
      isOpen := ⟨rfl, rfl, rfl⟩
      due := { before := nofun, answer := nofun, authority := nofun, additional := nofun, once := .nil, onceAuthority := .nil }
      few := Nat.zero_le _
      staged := by have := valid.2; rw [← Dns.Wire.length_flat, ← taken.qname_len] at this; exact this }
    way := .start
    use := by unfold UsableNow; rw [data]
    any := rfl }

theorem done_of_lookup (law : DnsResponderArena.MemoryLawful MI) (taken : QuestionTaken MI config s query q qn Q asked t len s1)
    (seats : Seats MI s most) (run : responder.resolve.Server.lookup MI (staged0 s t) (echoReply opt responder.write.NOERROR len asked any) ask =
      ok (.Ok .Done, s', rp')) : Finished MI (dataOf MI s).zones q qn s' rp' := by
  obtain ⟨_, _, _, keeps, -, -, follow⟩ := taken.last_run law run
  exact (follow_full law taken.question_eq (starts taken seats keeps opt _) follow).1 rfl

theorem stops_of_lookup (law : DnsResponderArena.MemoryLawful MI) (taken : QuestionTaken MI config s query q qn Q asked t len s1)
    (seats : Seats MI s most) (run : responder.resolve.Server.lookup MI (staged0 s t) (echoReply opt responder.write.NOERROR len asked any) ask =
      ok (.Err (), s', rp')) :
    ∃ said n, Stops most (dataOf MI s).zones q qn (UsableNow MI s) any said n := by
  obtain ⟨_, _, follow⟩ := lookup_first run
  exact (follow_full law taken.question_eq (starts taken seats (.refl MI _ _) opt _) follow).2 rfl

/-- When one RRset may answer ANY, the lookup fails only after it has tried the TYPE of each record that the server holds. -/
theorem stops_for_each (law : DnsResponderArena.MemoryLawful MI) (taken : QuestionTaken MI config s query q qn Q asked t len s1)
    (seats : Seats MI s most) (asksAny : qn.qtype.val = Dns.RRType.any) (one : isOne any = true)
    (run : responder.resolve.Server.lookup MI (staged0 s t) (echoReply opt responder.write.NOERROR len asked any) ask = ok (.Err (), s', rp')) :
    ∀ row ∈ recordRows MI s, ∃ said n, Stops most (dataOf MI s).zones q qn (UsableNow MI s) (.One (some row.kind)) said n := by
  intro row mem
  obtain ⟨_, _, _, keeps, follow⟩ := taken.any_tries_every_type law asksAny one run row mem
  exact (follow_full law taken.question_eq (starts taken seats keeps opt _) follow).2 rfl

end DnsResponderFull
