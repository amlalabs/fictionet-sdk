import DnsEngine.Lemmas.Responder.Lookup.Full.AddressData
import DnsEngine.Lemmas.Responder.Lookup.Referral.Rows
import DnsEngine.Lemmas.Responder.Lookup.Sets.Passes
import DnsEngine.Lemmas.Responder.Lookup.Usable

/-! # The addresses fail to go in only when too many records are due

The addresses that a pass adds are those of the targets of the reply's records (RFC 3596 section 3). They are demanded when
these records are. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderLookupExact DnsResponderLookupSets
open DnsResponderLookupAdditional
open DnsResponderLookupReferral DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

variable {config : responder.Config} {most extra : Nat} {demand : Demand} {part before : responder.resolve.Part}
  {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}

/-- What a pass over addresses leaves: the answer and the authority section are as they were. -/
structure Beside (MI : responder.Memory M Z R B O S X) (config : responder.Config) (most : Nat) (demand : Demand)
    (part : responder.resolve.Part) (extra : Nat) (L : Secs) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) (L' : Secs) : Prop where
  moves : Moves MI rp.staged.val s rp s' rp'
  saying : Saying MI config most demand part L' s' rp' (extra + addressData MI s' L')
  answer : L'.an = L.an
  authority : L'.ns = L.ns

theorem Beside.trans {L L1 L2 : Secs} {s1 s2 : responder.Server M Z R B O S X} {rp1 rp2 : responder.write.Reply}
    (one : Beside MI config most demand before extra L s rp s1 rp1 L1) (two : Beside MI config most demand part extra L1 s1 rp1 s2 rp2 L2) :
    Beside MI config most demand part extra L s rp s2 rp2 L2 where
  moves := one.moves.trans (moves_mono two.moves one.moves.staged)
  saying := two.saying
  answer := two.answer.trans one.answer
  authority := two.authority.trans one.authority

/-- One more address that is demanded. -/
theorem Saying.addAddress (law : DnsResponderArena.MemoryLawful MI) {L : Secs}
    (saying : Saying MI config most demand before L s rp (extra + addressData MI s L)) (few : extra ≤ (octetsOf MI s).length)
    (order : rank before ≤ rank part) (additional : part = .Glue ∨ part = .Extra) {i : Usize} {row : responder.RecordRow} {y : Dns.RR}
    (read : responder.store.Server.record MI s i = ok row) (rowOk : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (held : row ∈ recordRows MI s) (lt : i.val < s.records_len.val) (asked : demand.additional (L.an ++ L.ns) y)
    (new : ∀ x ∈ L.an ++ (L.gl ++ L.ex), ¬ Dns.SameRR x y) {r : core.result.Result Usize responder.resolve.Full}
    (run : responder.resolve.Server.add MI s rp part i .Own = ok (r, s', rp')) :
    Comes most demand (fun _ => Beside MI config most demand part extra L s rp s' rp' (L.add part y)) r := by
  have fresh : Fresh demand L y part := by rcases additional with rfl | rfl; exacts [.glue asked new, .extra asked new]
  have grows := addressData_add saying.good additional held rowOk fun x mem => new x (List.mem_append_right _ mem)
  have most_ := addressData_le (MI := MI) (s := s) (L.add part y)
  have := owner_short rowOk
  rcases saying.add law order (owner := .Own) (m := y.name) (extra' := extra + addressData MI s (L.add part y)) read rowOk lt
    (fun _ _ is => nomatch is) fresh
    (by simp only [ownerLen]; omega) (by omega) run with ⟨moves, next⟩ | ⟨due, many⟩
  · refine .on ⟨moves, addressData_keeps moves.keeps (L.add part y) ▸ next, ?_, ?_⟩ <;> rcases additional with rfl | rfl <;> rfl
  · exact .full due many

/-- The addresses held for `host` are demanded beside `records`. -/
def Owes (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (demand : Demand) (records : List Dns.RR) (six : Bool) (cls : U16)
    (host : Dns.Name) : Prop :=
  ∀ y ∈ (dataOf MI s).held, AddrOf six cls host y → demand.additional records y

theorem addresses_of_walk_full (law : DnsResponderArena.MemoryLawful MI) {t first stop : Usize} {there : List Dns.RR}
    {six : Bool} {cls : U16} {host : Dns.Name} (valid : host.Valid) (additional : part = .Glue ∨ part = .Extra)
    {i : Usize} {r : core.result.Result Unit responder.resolve.Full} (walk : AddressesOf.Walk MI t six cls part first stop s rp i r s' rp') (L : Secs)
    (saying : Saying MI config most demand part L s rp (extra + addressData MI s L)) (few : extra ≤ (octetsOf MI s).length)
    (staged : StagedName MI s rp t host) (owes : Owes MI s demand (L.an ++ L.ns) six cls host) (adding : Adding MI s rp first stop there i.val L) :
    Comes most demand (fun _ => ∃ L', Beside MI config most demand part extra L s rp s' rp' L') r := by
  -- a row that the walk adds is a record that is due and not there
  have next {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {L : Secs} {i : Usize} {row : responder.RecordRow}
      {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply} {r : core.result.Result Usize responder.resolve.Full}
      (saying : Saying MI config most demand part L s rp (extra + addressData MI s L)) (few : extra ≤ (octetsOf MI s).length)
      (staged : StagedName MI s rp t host) (owes : Owes MI s demand (L.an ++ L.ns) six cls host) (at_ : AddressesOf.At MI s t six cls i row true)
      (adding : Adding MI s rp first stop there i.val L) (answered : responder.resolve.Server.rrset_among MI s 0#usize rp.answers row = ok false)
      (held : responder.resolve.Server.rrset_among MI s first stop row = ok false)
      (add : responder.resolve.Server.add MI s rp part i .Own = ok (r, s1, rp1)) :
      Comes most demand (fun _ => ∃ y, Beside MI config most demand part extra L s rp s1 rp1 (L.add part y) ∧
        ∀ i' : Usize, i'.val = i.val + 1 → Adding MI s1 rp1 first stop there i'.val (L.add part y)) r := by
    obtain ⟨inUse, y, read, rowOk⟩ := row_view MI law (saying.good.toW MI none) i at_.lt
    obtain rfl := DnsEffect.Lib.ok_inj (at_.read.symm.trans read)
    have new := adding.new law saying.good saying.built at_ rowOk.rr answered held
    rcases saying.addAddress law few le_rfl additional read rowOk (List.getElem_mem inUse) at_.lt
      (owes y (held_of_row MI s i.val inUse rowOk.rr) (addrOf_of_at MI law saying.good valid staged at_ inUse rowOk.rr)) new add with next | ⟨due, many⟩
    · exact .on ⟨y, next, fun _ step => adding.add step (by rcases additional with rfl | rfl <;> simp [rank]) saying.isOpen next.moves rowOk.rr⟩
    · exact .full due many
  induction walk generalizing L with
  | done => exact .on ⟨L, .refl MI _ _ le_rfl, saying, rfl, rfl⟩
  | pass _ step _ ih => exact ih L saying few staged owes (adding.pass step)
  | present _ _ _ _ step _ ih => exact ih L saying few staged owes (adding.pass step)
  | added at_ answered held add step _ ih =>
    cases next saying few staged owes at_ adding answered held add with
    | on one =>
      obtain ⟨y, one, adding⟩ := one
      have keeps := one.moves.keeps
      rcases ih (L.add part y) one.saying ((keeps_rows MI keeps).2.1 ▸ few) (staged.moves MI law one.moves)
        (by unfold Owes; rw [keeps.frame.data, one.answer, one.authority]; exact owes) (adding _ step) with
        ⟨L', two⟩ | ⟨due, many⟩
      exacts [.on ⟨L', one.trans two⟩, .full due many]
  | full at_ answered held add =>
    cases next saying few staged owes at_ adding answered held add with
    | full due many => exact .full due many

/-- The addresses of the targets of the rows from `start` to `stop`, which are in the answer and the authority section. -/
theorem addresses_full (law : DnsResponderArena.MemoryLawful MI) {start stop : Usize} {pick : responder.resolve.Pick}
    {r : core.result.Result Unit responder.resolve.Full} {L : Secs}
    (saying : Saying MI config most demand (pickPart pick) L s rp (extra + addressData MI s L)) (few : extra ≤ (octetsOf MI s).length)
    (inside : stop.val ≤ L.an.length + L.ns.length) (addresses : demand.Addresses (UsableNow MI s))
    (run : responder.resolve.Server.addresses MI s rp start stop pick = ok (r, s', rp')) :
    Comes most demand (fun _ => ∃ L', Beside MI config most demand (pickPart pick) extra L s rp s' rp' L') r := by
  obtain ⟨n, walk⟩ : ∃ n, Addresses.Walk MI start stop pick s rp n r s' rp' := ⟨_, (addresses_effect ..).mp run⟩
  clear run
  -- the addresses that a row asks for are demanded, since the row is
  have next {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {L : Secs} {n t : Usize}
      {row : fictionet_proto_dns.dns_message.Record} {six within : Bool} {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
      {r : core.result.Result Unit responder.resolve.Full}
      (saying : Saying MI config most demand (pickPart pick) L s rp (extra + addressData MI s L)) (few : extra ≤ (octetsOf MI s).length)
      (inside : stop.val ≤ L.an.length + L.ns.length) (addresses : demand.Addresses (UsableNow MI s))
      (at_ : Addresses.At MI s stop n row (some (t, six, within)))
      (run : responder.resolve.Server.addresses_of MI s rp t six row.class (glueOf pick) = ok (r, s1, rp1)) :
      Comes most demand (fun _ => ∃ L', Beside MI config most demand (pickPart pick) extra L s rp s1 rp1 L') r := by
    obtain ⟨stage, rows, built⟩ := id saying.built
    obtain ⟨inRows, inSecs, flat⟩ := row_of_secs built.stage_ref built.sections_ref saying.built n.val (by have := at_.lt; omega)
    obtain rfl := DnsEffect.Lib.ok_inj (at_.read.symm.trans (DnsResponderFinish.row_spec MI s rows built.sections_ref n inRows))
    cases at_ with
    | some _ _ view target =>
      obtain rfl := DnsEffect.Lib.ok_inj (built.stage_ref.symm.trans view)
      obtain ⟨host, asks, valid, staged⟩ := target_name flat target
      have staged := stagedName_of MI built.stage_ref staged
      cases (addresses_of_effect ..).mp run with
      | unusable => exact .on ⟨L, .refl MI _ _ le_rfl, saying, rfl, rfl⟩
      | walk isUsable bounds walk =>
      rw [show partOf (glueOf pick) = pickPart pick by cases pick <;> rfl] at walk
      refine addresses_of_walk_full law valid (pickPart_cases pick) walk L saying few staged ?_ (.begin saying.built bounds)
      intro y held addr
      have usable := (usable_rfc MI law saying.good valid staged isUsable held addr).mp rfl
      obtain ⟨type, cls, owner⟩ := addr
      exact addresses _ (fun x mem => (List.mem_append.mp mem).imp (saying.due.answer x) (saying.due.authority x)) _
        (List.getElem_mem inSecs) host six
        asks y usable owner (Fin.ext (cls.trans flat.class_eq.symm)) type
  induction walk generalizing L with
  | done => exact .on ⟨L, .refl MI _ _ le_rfl, saying, rfl, rfl⟩
  | noTarget _ _ _ ih => exact ih saying few inside addresses
  | notTaken _ _ _ _ ih => exact ih saying few inside addresses
  | taken at_ _ _ run _ _ ih =>
    cases next saying few inside addresses at_ run with
    | on one =>
      obtain ⟨L1, one⟩ := one
      have keeps := one.moves.keeps
      rcases ih one.saying ((keeps_rows MI keeps).2.1 ▸ few) (by rw [one.answer, one.authority]; exact inside)
        (by rw [usableNow_keeps keeps]; exact addresses) with ⟨L', two⟩ | ⟨due, many⟩
      exacts [.on ⟨L', one.trans two⟩, .full due many]
  | full at_ _ _ run =>
    cases next saying few inside addresses at_ run with
    | full due many => exact .full due many

end DnsResponderFull
