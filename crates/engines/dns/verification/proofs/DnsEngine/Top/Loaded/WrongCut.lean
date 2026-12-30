import Dns.Facts.Satisfiable
import DnsEngine.Lemmas.Names.Wire
import DnsEngine.Lemmas.Responder.Store.SameFlat
import DnsEngine.Top.Loaded.WrongGiven

/-! # A server that cuts too soon

The zone `a.` has a wildcard, and at `a.` it has more data than a reply takes. The query asks for `b.a.`, which the wildcard answers with a
record of 512 octets of data. The program allowed replies of 1,700 octets over UDP, and the OPT record of the query allows 4,096. The server
leaves the record out and sets TC, because it cuts every reply at 512 octets, or because it cuts what a wildcard answers.

`AnswersFromWhatWasLoaded` refuses it (`cut_refuted`): all that the zone has to say for `b.a.` fits in the reply (`fits`). The server cannot
claim that its whole reply had the data of `a.` too, or more copies of the wildcard. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsEffect.Responder.Store

set_option autoImplicit false

namespace DnsLoaded.WrongCut

open Example WrongGiven

/-- A TYPE that has no meaning, so its data is any octets (RFC 3597). -/
def kind : U16 := 65280#u16

/-- `*.a.` -/
def star : names.Name where
  len := 5#u8
  wire := Array.make 255#usize ([1#u8, 42#u8, 1#u8, 97#u8] ++ List.replicate 251 0#u8) (by decide +kernel)

theorem star_ok : NameOk star :=
  ⟨[[42], [97]], by simp [Dns.Name.Valid, Dns.Label.Valid, Dns.Name.wireLength], by decide +kernel⟩

/-- 512 octets that are all `octet`. -/
def filled (octet : UInt8) : Dns.Bytes := List.replicate 512 octet

/-- A record of `owner` with this data. -/
def long (owner : names.Name) (octet : UInt8) : records.Record where
  owner := owner
  ttl_s := 60#u32
  data := .Other kind (octets (filled octet))

theorem long_data (owner : names.Name) (octet : UInt8) : wireOf (dataOctets (long owner octet).data) = filled octet :=
  (wireOf_octets _).trans (List.take_of_length_le (List.length_replicate ..).le)

def loaded : Loads :=
  ⟨[(0#usize, zone)], [(zone, long origin 1), (zone, long origin 2), (zone, long origin 3), (zone, long star 0)], []⟩

/-- The query for the records of `b.a.` The client takes replies of 4,096 octets. -/
def query : Dns.Message := { question with
  question := [{ qname := [[98], [97]], qtype := 65280, qclass := 1 }]
  additional := [.opt { udpPayloadSize := 4096, extendedRcode := 0, version := 0, dnssecOk := false, z := 0, options := [] }] }

/-- The reply without the record. -/
def cut : Dns.Message :=
  let whole := replyTo query []
  { whole with header := { whole.header with tc := true }, additional := query.additional }

/-! ## What the zone has to say -/

/-- `x` is an RR of `owner`, with any TTL. -/
structure Is (owner : Dns.Name) (kind : U16) (data : Dns.Bytes) (x : Dns.RR) : Prop where
  owner : Dns.Name.Equiv x.name owner
  type : x.type = fin16 kind
  rclass : x.rclass = 1
  fits : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val 1) x.rdata
  flat : data = Dns.flatRData x.rdata

/-- The owner, the TYPE and the data of each RR that was loaded. -/
def given : List (Dns.Name × U16 × Dns.Bytes) :=
  [([[97]], 6#u16, wireOf (soaOctets zone.soa)), ([[97]], 2#u16, wireOf (dataOctets (.Ns zone.name_server))),
    ([[97]], kind, filled 1), ([[97]], kind, filled 2), ([[97]], kind, filled 3),
    ([[42], [97]], kind, filled 0)]

theorem gives_given {r : Dns.RR} (gives : loaded.Gives r) : ∃ owner kind data, (owner, kind, data) ∈ given ∧ Is owner kind data r := by
  have atOrigin : nameOf origin = [[97]] := by decide +kernel
  have atStar : nameOf star = [[42], [97]] := by decide +kernel
  have is {owner : names.Name} {kind : U16} {ttl : U32} {data : Dns.Bytes} (read : RecordRR 1 (nameOf owner) kind ttl data r) :
      Is (nameOf owner) kind data r := ⟨read.owner ▸ eqv_refl _, read.type, read.rclass, read.fits, read.flat⟩
  cases gives with
  | soa mem read | nameServer mem read =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact ⟨_, _, _, by simp [given, zone, atOrigin], is read⟩
  | record mem read =>
    simp only [loaded, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [long_data] at read <;>
      exact ⟨_, _, _, by simp [given, long, atOrigin, atStar, typeOf], is read⟩

/-- What the zone has to say for `b.a.` The record of the wildcard has the name that was asked for. -/
def said : List (Dns.Name × U16 × Dns.Bytes) :=
  [([[97]], 6#u16, wireOf (soaOctets zone.soa)), ([[97]], 2#u16, wireOf (dataOctets (.Ns zone.name_server))),
    ([[98], [97]], kind, filled 0)]

def IsSaid (x : Dns.RR) : Prop := ∃ owner kind data, (owner, kind, data) ∈ said ∧ Is owner kind data x

theorem said_length {x : Dns.RR} (isSaid : IsSaid x) : (Dns.Encode.rr x).length ≤ 527 := by
  obtain ⟨_, _, _, isOne, is⟩ := isSaid
  have short := (by decide +kernel : ∀ one ∈ said, Dns.Name.wireLength one.1 + one.2.2.length ≤ 517) _ isOne
  have sameLength := congrArg Dns.Name.wireLength is.owner
  rw [DnsNameWire.wireLength_canon, DnsNameWire.wireLength_canon] at sameLength
  simp only [Dns.Encode.rr, List.length_append, Dns.Wire.length_beBytes, ← is.flat, Dns.Wire.length_flat, sameLength]
  dsimp only at short
  omega

/-- Two of them with one TYPE are the same RR. -/
theorem said_same {x y : Dns.RR} (isX : IsSaid x) (isY : IsSaid y) (type : x.type = y.type) : Dns.SameRR x y := by
  obtain ⟨_, _, _, oneX, isX⟩ := isX
  obtain ⟨_, _, _, oneY, isY⟩ := isY
  have types := type
  rw [isX.type, isY.type] at types
  have same := (by decide +kernel : ∀ a ∈ said, ∀ b ∈ said, fin16 a.2.1 = fin16 b.2.1 → a = b) _ oneX _ oneY types
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  have rdata := flat_inj isX.fits isY.fits (isX.flat.symm.trans isY.flat)
  exact ⟨⟨eqv_trans isX.owner (eqv_symm isY.owner), isX.rclass.trans isY.rclass.symm, type, by rw [Dns.RR.covered, Dns.RR.covered, type, rdata],
    fun _ => rdata⟩, congrArg _ rdata⟩

/-- A reply has each of them once, so it has at most three. -/
theorem few {records : List Dns.RR} (are : ∀ r ∈ records, IsSaid r) (once : records.Pairwise fun a b => ¬ Dns.SameRR a b) :
    records.length ≤ 3 := by
  have types : (records.map (·.type)).Nodup :=
    List.pairwise_map.mpr (once.imp_of_mem fun a b differ same => differ (said_same (are _ a) (are _ b) same))
  have among : records.map (·.type) ⊆ said.map fun one => fin16 one.2.1 := fun _ isType => by
    obtain ⟨r, mem, rfl⟩ := List.mem_map.mp isType
    obtain ⟨_, _, _, isOne, is⟩ := are r mem
    exact List.mem_map.mpr ⟨_, isOne, is.type.symm⟩
  simpa [said] using (List.subperm_of_subset types among).length_le

/-- Each RR of the whole reply is one of them. -/
theorem tells_said {served : Dns.Run.ServedData} (serves : Serves loaded served) {full : Dns.Message}
    (tells : OnlyTells (authority served 1700) query full) : ∀ x ∈ full.records, IsSaid x := by
  have held {z : HeldZone} {x : Dns.RR} (isZone : z ∈ served.zones) (mem : x ∈ z.2.2) :
      ∃ owner kind data, (owner, kind, data) ∈ given ∧ Is owner kind data x := gives_given (serves.given z isZone x mem).1
  have typed {z : HeldZone} {x : Dns.RR} (isZone : z ∈ served.zones) (mem : x ∈ z.2.2) : x.type.val ∈ [6, 2, 65280] := by
    obtain ⟨_, _, _, isOne, is⟩ := held isZone mem
    exact is.type ▸ (by decide +kernel : ∀ one ∈ given, (fin16 one.2.1).val ∈ [6, 2, 65280]) _ isOne
  have noCname : ∀ x ∈ full.answer, x.type.val ≠ Dns.RRType.cname := fun x mem isCname => by
    obtain ⟨_, _, _, _, _, z, speaks, inAnswer⟩ := tells.answer x mem
    cases inAnswer with
    | own mem | dname mem => have := typed speaks.isZone mem; rw [isCname] at this; simp [Dns.RRType.cname] at this
    | wildcard mem _ _ _ copy => have := typed speaks.isZone mem; rw [copy] at isCname; rw [isCname] at this; simp [Dns.RRType.cname] at this
    | synthesized mem made => have := typed speaks.isZone mem; rw [made.1] at this; simp at this
  have asked {n : Dns.Name} {qn : Dns.Question} (isQuestion : qn ∈ query.question) (reached : Dns.AnswerName qn full.answer qn.qclass n) :
      Dns.Name.Equiv n [[98], [97]] := by
    obtain rfl := List.mem_singleton.mp isQuestion
    exact Dns.Satisfiable.answerName_no_cname noCname reached
  -- The SOA and the NS record.
  have apex {z : HeldZone} {x : Dns.RR} (isZone : z ∈ served.zones) (mem : x ∈ z.2.2) (type : x.type.val = 6 ∨ x.type.val = 2) : IsSaid x := by
    obtain ⟨_, _, _, isOne, is⟩ := held isZone mem
    rw [is.type] at type
    exact ⟨_, _, _, (by decide +kernel : ∀ one ∈ given, (fin16 one.2.1).val = 6 ∨ (fin16 one.2.1).val = 2 → one ∈ said) _ isOne type, is⟩
  simp only [Dns.Message.records, List.mem_append]
  rintro x ((mem | mem) | mem)
  · obtain ⟨_, isQuestion, _, n, reached, z, speaks, inAnswer⟩ := tells.answer x mem
    have here := asked isQuestion reached
    cases inAnswer with
    | own mem owner _ =>
      obtain ⟨_, _, _, isOne, is⟩ := held speaks.isZone mem
      exact absurd (eqv_trans (eqv_symm is.owner) (eqv_trans owner here))
        ((by decide +kernel : ∀ one ∈ given, ¬ Dns.Name.canon one.1 = Dns.Name.canon [[98], [97]]) _ isOne)
    | dname mem type => have := typed speaks.isZone mem; rw [type] at this; simp at this
    | synthesized mem made => have := typed speaks.isZone mem; rw [made.1] at this; simp at this
    | wildcard mem covers atStar owner copy =>
      obtain ⟨_, _, _, isOne, is⟩ := held speaks.isZone mem
      obtain ⟨-, -, _, -, -, -, -, rfl, -⟩ := covers
      have first := congrArg List.head? (eqv_trans (eqv_symm is.owner) atStar)
      have one := (by decide +kernel : ∀ one ∈ given, (Dns.Name.canon one.1).head? = some [42] →
        one.2 = (kind, filled 0)) _ isOne first
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj one
      rw [copy]
      exact ⟨_, _, _, by simp [said], eqv_trans owner here, is.type, is.rclass, is.fits, is.flat⟩
  · obtain ⟨_, _, _, _, _, inAuthority⟩ := tells.authority x mem
    cases inAuthority with
    | negative speaks mem type _ _ copy =>
      obtain ⟨_, _, _, isOne, is⟩ := apex speaks.isZone mem (.inl type)
      rw [copy]
      exact ⟨_, _, _, isOne, is.owner, is.type, is.rclass, is.fits, is.flat⟩
    | referral isZone _ mem type => exact apex isZone mem (.inr type)
  · obtain ⟨mem, _, _, _, _, _, _, _, type⟩ := tells.additional x mem
    obtain ⟨z, isZone, mem⟩ := (serves.held x).mp mem
    have := typed isZone mem
    rcases type with type | ⟨-, type⟩ <;> rw [type] at this <;> simp [Dns.RRType.a, Dns.RRType.aaaa] at this

theorem additional_length {m : Dns.Message} (short : ∀ opt, .opt opt ∈ m.additional → (Dns.Encode.opt opt).length ≤ 17) :
    (m.additional.flatMap Dns.Encode.additional).length ≤ (m.additionalRRs.flatMap Dns.Encode.rr).length + 17 * Dns.optCount m.additional := by
  unfold Dns.Message.additionalRRs
  generalize m.additional = entries at *
  induction entries with
  | nil => simp
  | cons entry entries ih =>
    have ih := ih fun opt mem => short opt (.tail _ mem)
    cases entry with
    | rr r => simp [Dns.optCount, List.length_flatMap, Dns.Encode.additional] at ih ⊢; omega
    | opt o =>
      have := short o (.head _)
      simp [Dns.optCount, List.length_flatMap, Dns.Encode.additional] at ih ⊢; omega

theorem opt_length {opt : Dns.Opt} (said : opt.options.Sublist [blockedOption]) : (Dns.Encode.opt opt).length ≤ 17 := by
  have : (opt.options.flatMap Dns.Encode.option).length ≤ ([blockedOption].flatMap Dns.Encode.option).length := (said.flatMap _).length_le
  simp only [Dns.Encode.opt, List.length_append, Dns.Wire.length_beBytes, List.length_singleton]
  exact Nat.add_le_add_left this 11

/-- All that the server has to say fits in the reply. -/
theorem fits {served : Dns.Run.ServedData} (serves : Serves loaded served) {full : Dns.Message} (response : Dns.ResponseTo query full)
    (tells : OnlyTells (authority served 1700) query full) : (Dns.Encode.message full).length ≤ 1700 := by
  have fields := DnsResponderSpec.responseTo_iff.mp response
  have said := tells_said serves tells
  have few := few said (DnsResponderSpec.responseRRSetRules_iff.mp fields.rrsets).no_dup
  have questions : (full.question.flatMap Dns.Encode.question).length ≤ 9 := by
    rcases fields.questions with same | ⟨_, many, _⟩ | ⟨_, none⟩
    · rw [same]; decide +kernel
    · cases many with | step many => cases many
    · simp [none]
  have records : (full.records.flatMap Dns.Encode.rr).length ≤ full.records.length * 527 := by
    rw [List.length_flatMap]
    exact List.sum_le_length_nsmul _ _ (by simpa using fun r mem => said_length (said r mem)) |>.trans_eq (by simp)
  have additional := additional_length fun opt mem => opt_length (tells.options opt mem)
  have one := tells.one
  simp only [Dns.Message.records, List.flatMap_append, List.length_append] at records few
  simp only [Dns.Encode.message, List.length_append, Dns.Encode.header, Dns.Wire.length_beBytes, List.length_cons, List.length_nil]
  omega

/-- `told` is any way to answer that leaves the record of the wildcard out. -/
theorem cut_refuted {told : Option records.Record → Dns.Message} (cuts : told (some (long star 0)) = cut) :
    ¬ AnswersFromWhatWasLoaded (server id true told) := by
  intro answers
  have begun : Given (server id true told) room 1700 ⟨[(0#usize, zone)], [], []⟩ none :=
    .zone (loads := ⟨[], [], []⟩) (.made rfl) origin_ok rfl
  have given : Given (server id true told) room 1700 loaded (some (long star 0)) :=
    .record (.record (.record (.record begun (List.mem_singleton_self _) origin_ok rfl) (List.mem_singleton_self _) origin_ok rfl)
      (List.mem_singleton_self _) origin_ok rfl) (List.mem_singleton_self _) star_ok rfl
  obtain ⟨_, full, reply, serves, _, tells, ⟨_, truncation⟩, uncut⟩ :=
    answers given (query := octets (Dns.Encode.message query)) (on := .Udp) (ask := .Never) (rustSlice_octets _) (rustSlice_octets []) rfl
      (q := query) (by decide +kernel)
  have fields := DnsResponderSpec.truncation_iff.mp truncation
  have isCut : reply.header.tc = true := by
    obtain ⟨⟨actual, read, canon⟩, -⟩ := fields.encodes
    have told : Dns.decode ((Dns.Encode.message cut).take 512) = .ok cut := by decide +kernel
    rw [Slice.len_val, List.take_of_length_le (by simp), wireOf_octets, cuts, told, Except.ok.injEq] at read
    rw [← read] at canon
    exact congrArg (·.header.tc) canon.symm
  rw [uncut (fits serves fields.full_response tells), fields.full_tc] at isCut
  cases isCut

end DnsLoaded.WrongCut
