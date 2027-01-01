import DnsEngine.Top.Loaded.Example
import DnsWork.Top.InTime

/-! # What `AnswersInTime` refuses

Two ways that the server used to look for the servers of a delegation, and for each a zone on which it takes too many steps:

* once for each pair of a record that names a host and an address of the host, and each time through all NS records (`pairs_refuted`),
* once for each host, but for each NS record with a look for the cut above its owner, through all NS records again (`cuts_refuted`).

The replies do not show it, so the statements about replies let such a server through. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded.WrongInTime

open Example

/-! ## The server -/

/-- The records of one TYPE. -/
def ofType (kind : U16) (loads : Loads) : Nat := (loads.records.filter fun r => typeOf r.2.data = kind).length

/-- For each MX record (15) and each address (1), each NS record (2) has its host compared with the one looked for. To compare two equal names of 255
octets takes three steps an octet. -/
def pairSteps (loads : Loads) : Nat := ofType 15#u16 loads * ofType 1#u16 loads * (ofType 2#u16 loads * (3 * 255))

/-- For each NS record, its owner is compared with the owner of each NS record. -/
def cutSteps (loads : Loads) : Nat := ofType 2#u16 loads * (ofType 2#u16 loads * (3 * 255))

/-- A server that keeps one zone and what is loaded into it, and drops each query. -/
def server : Calls Loads where
  New _ _ loads := loads = ⟨[], [], []⟩
  addZone loads zone := ok (.Ok 0#usize, { loads with zones := loads.zones ++ [(0#usize, zone)] })
  addRecord loads _ record := ok (.Ok (), { loads with records := loads.records ++ [(zone, record)] })
  block loads blocked := ok (.Ok (), { loads with blocked := loads.blocked ++ [blocked] })
  answer loads _ _ out _ := ok (.Dropped, loads, out)
  answerTruncated loads _ out _ := ok (.Dropped, loads, out)
  serve loads _ out buffer _ := ok ({ consumed := 0#usize, written := 0#usize, stop := .Incomplete }, loads, out, buffer)

/-- It takes `steps` steps for a query. -/
def counted (steps : Loads → Nat) (loads : Loads) (_ : responder.Transport) (_ out : Slice U8) (_ : responder.Ask) :
    Counted.C (responder.Outcome × Loads × Slice U8) :=
  Counted.costed (ok (.Dropped, loads, out)) (steps loads)

theorem counted_run (steps : Loads → Nat) (loads : Loads) (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask) :
    (counted steps loads on query out ask).run = ok ((.Dropped, loads, out), steps loads) := by
  simp [counted, Counted.costed, Counted.C.run]

theorem counted_counts (steps : Loads → Nat) (loads : Loads) (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask) :
    Counted.Erases (server.answer loads on query out ask) (counted steps loads on query out ask) :=
  Counted.Erases.of (Counted.Up.costed _ _) (Counted.Down.costed _ _)

/-- Nothing but the steps is wrong with it: with one step for each query it passes. -/
theorem one_step_in_time : AnswersInTime server (counted fun _ => 1) where
  counts := counted_counts _
  inTime _ _ _ _ _ _ _ := ⟨_, _, _, _, counted_run .., by rw [answerSteps, octetSteps]; omega⟩

/-! ## The zone -/

/-- The labels of a name after its first, and the root: 252 octets. -/
def labels : List Dns.Label := [List.replicate 63 104, List.replicate 63 104, List.replicate 63 104, List.replicate 54 104, [99], [97]]

def rest : List U8 := (Dns.Name.flat labels).map fun x => ⟨x.toBitVec⟩

theorem rest_length : rest.length = 252 := by decide +kernel

/-- The octet that is worth `n`. -/
def octet (n : Nat) : U8 := ⟨BitVec.ofNat 8 n⟩

/-- The name number `n` below `c.a.`, of 255 octets. -/
def below (n : Nat) : names.Name where
  len := 255#u8
  wire := Array.make 255#usize ([2#u8, octet (n / 256), octet n] ++ rest) (by rw [List.length_append, rest_length]; rfl)

theorem below_ok (n : Nat) : NameOk (below n) :=
  ⟨[UInt8.ofNat (n / 256), UInt8.ofNat n] :: labels, by simp [labels, Dns.Name.Valid, Dns.Label.Valid, Dns.Name.wireLength], by
    have same : wireOf rest = Dns.Name.flat labels := by decide +kernel
    simp [below, octet, DnsEffect.Names.nameBytes_val, wireOf, Dns.Name.flat, Array.make] at same ⊢
    exact ⟨rfl, rfl, (List.take_of_length_le (by simp [rest_length])).trans same⟩⟩

/-- A host whose name has 255 octets. -/
def host : names.Name := below 0

/-- `a.` has the mail server `host`, with the preference `n`. -/
def mail (n : Nat) : records.Record where
  owner := origin
  ttl_s := 60#u32
  data := .Mx ⟨BitVec.ofNat 16 n⟩ host

/-- The address number `n` of `host`. -/
def address (n : Nat) : records.Record where
  owner := host
  ttl_s := 60#u32
  data := .A ⟨Array.make 4#usize [10#u8, 0#u8, octet (n / 256), octet n]⟩

/-- `host` serves the cut number `n`. -/
def delegation (n : Nat) : records.Record where
  owner := below (n + 1)
  ttl_s := 60#u32
  data := .Ns host

/-- A reply has room for `places` records. -/
def limits (places : Usize) : responder.Limits where
  zones := 1#usize
  records := 16000#usize
  blocked := 1#usize
  octets := 5000000#usize
  reply_records := places

def loads (all : List records.Record) : Loads := ⟨[(0#usize, zone)], all.map (zone, ·), []⟩

theorem loaded {places : Usize} (all : List records.Record) (named : ∀ record ∈ all, NameOk record.owner) :
    Given server (limits places) 1232 (loads all) (loads all) := by
  unfold loads
  induction all using List.reverseRecOn with
  | nil => exact .zone (.made rfl) origin_ok rfl
  | append_singleton all record ih =>
    rw [List.map_append]
    exact .record (ih fun r mem => named r (List.mem_append_left _ mem)) (List.mem_singleton_self _) (named record (by simp)) rfl

/-- A record with a name of at most 255 octets, and one in its data, that is no alias. -/
structure Plain (record : records.Record) : Prop where
  owner : NameOk record.owner
  octets : recordOctets record ≤ 510
  type : typeOf record.data ∈ [1#u16, 2#u16, 15#u16]

theorem mail_plain (n : Nat) : Plain (mail n) where
  owner := origin_ok
  octets := by simp [recordOctets, mail, DnsEffect.Responder.Store.dataOctets, DnsEffect.Names.nameBytes_val]; decide +kernel
  type := by simp [mail, typeOf]

theorem address_plain (n : Nat) : Plain (address n) where
  owner := below_ok 0
  octets := by simp [recordOctets, address, DnsEffect.Responder.Store.dataOctets]; decide +kernel
  type := by simp [address, typeOf]

theorem delegation_plain (n : Nat) : Plain (delegation n) where
  owner := below_ok (n + 1)
  octets := by simp [recordOctets, delegation, DnsEffect.Responder.Store.dataOctets, DnsEffect.Names.nameBytes_val]; exact Nat.le_refl 510
  type := by simp [delegation, typeOf]

/-- The most steps that `AnswersInTime` allows for a query of 512 octets that gets no reply, with `n` such records loaded. -/
def allowed (places n : Nat) : Nat :=
  5 * nameSteps places 1 (3 + 2 * n) 1 + 7 * hostSteps places 1 (3 + 2 * n) + DnsLoaded.cutSteps 1 (3 + 2 * n) + octetSteps (100 + 510 * n) 512 0

/-- A server that takes more steps than are allowed is refused. -/
theorem refuted {steps : Loads → Nat} {places : Usize} {all : List records.Record} (plain : ∀ record ∈ all, Plain record)
    (late : allowed (places.val + 1) all.length < steps (loads all)) : ¬ AnswersInTime server (counted steps) := by
  intro inTime
  obtain ⟨_, isOut, _⟩ := a_buffer
  obtain ⟨_, _, _, _, run, le⟩ := inTime.inTime (loaded (places := places) all fun r mem => (plain r mem).owner) .Tcp .Never
    (rustSlice_octets (Dns.Encode.message question)) isOut
  rw [counted_run] at run
  obtain ⟨⟨rfl, -, -⟩, rfl⟩ : (_ ∧ _ ∧ _) ∧ _ := by simpa using run
  have short : (octets (Dns.Encode.message question)).length ≤ 512 := by rw [octets_length]; omega
  have types : (loads all).types ⊆ [2#u16, 6#u16, 1#u16, 15#u16] := fun kind mem => by
    simp only [Loads.types, loads, List.mem_dedup, List.mem_cons, List.map_map, List.mem_map] at mem
    obtain rfl | rfl | ⟨record, isIn, rfl⟩ := mem
    · simp
    · simp
    · have := (plain record isIn).type
      simp at this ⊢
      tauto
  have names : lookups (limits places) (loads all) ≤ 5 := by
    have few := ((List.nodup_dedup _).subperm types).length_le
    have no {kind : U16} (other : kind ∉ [2#u16, 6#u16, 1#u16, 15#u16]) : kind ∉ (loads all).types := fun mem => other (types mem)
    rw [lookups, ite_eq_right (not_or.mpr ⟨no (by decide), no (by decide)⟩)]
    have : (loads all).types.length ≤ 4 := few
    omega
  have rows : rowsOf (limits places) (loads all) ≤ 3 + 2 * all.length := by
    refine (Nat.min_le_left ..).trans ?_
    have most := List.sum_le_length_nsmul (all.map recordRows) 2 (by simp [recordRows]; intros; split <;> omega)
    have same : ((loads all).records.map fun r => recordRows r.2) = all.map recordRows := by simp [loads, Function.comp_def]
    rw [same]
    simp [loads] at most ⊢
    omega
  have held : octetsOf (limits places) (loads all) ≤ 100 + 510 * all.length := by
    refine (Nat.min_le_left ..).trans ?_
    have small : zoneOctets zone ≤ 100 := by decide +kernel
    have most := List.sum_le_length_nsmul (all.map recordOctets) 510 (by simpa using fun r mem => (plain r mem).octets)
    have same : ((loads all).records.map fun r => recordOctets r.2) = all.map recordOctets := by simp [loads, Function.comp_def]
    rw [same]
    simp [loads] at most ⊢
    omega
  have zones : zonesOf (limits places) (loads all) ≤ 1 := Nat.min_le_right ..
  have blocked : blockedOf (limits places) (loads all) ≤ 1 := Nat.min_le_right ..
  refine absurd (le.trans ?_) (Nat.not_le.mpr late)
  unfold answerSteps allowed nameSteps hostSteps DnsLoaded.cutSteps octetSteps
  gcongr <;> exact le_rfl

/-! ## The servers are refused -/

/-- `n` MX records for one host with `n` addresses, and `n` cuts that it serves. -/
def pairs (n : Nat) : List records.Record := (List.range n).map mail ++ (List.range n).map address ++ (List.range n).map delegation

theorem pairs_refuted : ¬ AnswersInTime server (counted pairSteps) := by
  refine refuted (places := 4000#usize) (all := pairs 2000) (fun _ mem => ?_) ?_
  · simp only [pairs, List.mem_append, List.mem_map] at mem
    obtain (⟨n, -, rfl⟩ | ⟨n, -, rfl⟩) | ⟨n, -, rfl⟩ := mem
    exacts [mail_plain n, address_plain n, delegation_plain n]
  · simp [pairSteps, ofType, loads, pairs, List.filter_append, List.filter_map, Function.comp_def, mail, address, delegation, typeOf]
    decide

/-- One MX record for a host that serves `n` cuts. -/
def cuts (n : Nat) : List records.Record := mail 0 :: (List.range n).map delegation

/-- The reply has few places. -/
theorem cuts_refuted : ¬ AnswersInTime server (counted cutSteps) := by
  refine refuted (places := 16#usize) (all := cuts 8000) (fun _ mem => ?_) ?_
  · simp only [cuts, List.mem_cons, List.mem_map] at mem
    obtain rfl | ⟨n, -, rfl⟩ := mem
    exacts [mail_plain 0, delegation_plain n]
  · simp [cutSteps, ofType, loads, cuts, List.filter_map, Function.comp_def, mail, delegation, typeOf]
    decide

end DnsLoaded.WrongInTime
