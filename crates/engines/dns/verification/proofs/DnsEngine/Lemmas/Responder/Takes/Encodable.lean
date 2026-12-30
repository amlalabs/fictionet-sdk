import DnsEngine.Lemmas.Responder.Store.AddRecord1
import DnsEngine.Record.Clause.Encoder.Emitted

/-! # `Server::encodable` takes a record that is well formed

The owner and the RDATA are in the octets as the encoder writes them. Then the encoder writes the record into the stage, and what it wrote is
the same. `kind` is one of the three TYPEs that a zone and an address need. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsEffect.Responder.Store

set_option autoImplicit false

namespace DnsResponderTakes

/-- The TYPEs of an address, of a server's name and of the start of a zone. -/
def Basic (kind : U16) : Prop := kind.val = Dns.RRType.a ∨ kind.val = Dns.RRType.ns ∨ kind.val = Dns.RRType.soa

/-- Two stretches that read the same are the same. -/
theorem same_octets_eq {x y : Slice U8} {a b n : Usize} (inX : a.val + n.val ≤ x.length) (inY : b.val + n.val ≤ y.length)
    (same : Dns.slice (wireOf x.val) a.val n.val = Dns.slice (wireOf y.val) b.val n.val) :
    responder.store.same_octets x a n y b n = ok true := by
  refine (same_octets_effect x a n y b n true).mpr (.walk (by simp) (Scan.of_all (by scalar_tac) (fun j lt => ?_) _ _ le_rfl))
  obtain ⟨p, posA, p_eq⟩ := Library.usize_add_ok a j (by scalar_tac)
  obtain ⟨q, posB, q_eq⟩ := Library.usize_add_ok b j (by scalar_tac)
  have inP : p.val < x.length := by omega
  have inQ : q.val < y.length := by omega
  refine .mk posA (DnsEffect.Responder.Names.octet_of_lt inP) posB (DnsEffect.Responder.Names.octet_of_lt inQ) ?_
  have here := congrArg (·[j.val]?) same
  simp only [Dns.slice, wireOf, List.getElem?_take, lt, ↓reduceIte, List.getElem?_drop, List.getElem?_map, ← p_eq, ← q_eq,
    List.getElem?_eq_getElem inP, List.getElem?_eq_getElem inQ, Option.map_some, Option.some.injEq] at here
  have octet : (x.val[p.val]'inP).bv = (y.val[q.val]'inQ).bv := by simpa using congrArg UInt8.toBitVec here
  simpa using congrArg BitVec.toNat octet

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The message that `encodable` has the encoder write: a response with the record `r` alone. -/
def alone (r : Dns.RR) : Dns.Message where
  header := Dns.decodeHeader (Dns.beBytes 2 0 ++ Dns.beBytes 2 32768)
  question := []
  answer := [r]
  authority := []
  additional := []

theorem alone_sent (r : Dns.RR) (valid : r.name.Valid) (basic : r.type.val = Dns.RRType.a ∨ r.type.val = Dns.RRType.ns ∨ r.type.val = Dns.RRType.soa)
    (class_ne : r.rclass.val ≠ Dns.RRClass.any) (ttl : r.ttlRaw = 0)
    (fits : Dns.Wire.RData.Fits (Dns.rdataFormat r.type.val r.rclass.val) r.rdata) (short : (Dns.flatRData r.rdata).length < 2 ^ 16) :
    Dns.Wire.MessageFits (alone r) ∧ Dns.SenderRules (alone r) := by
  simp only [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.soa] at basic
  refine ⟨⟨nofun, ?_, nofun, nofun, by simp [Dns.optCount, alone], by simp [Dns.CountsFit, alone]⟩, ?_⟩
  · rintro _ (_ | ⟨_, ⟨⟩⟩)
    exact ⟨valid, by simp only [Dns.RRType.opt]; omega, fits, short⟩
  · simp [Dns.SenderRules, alone, Dns.Message.records, Dns.Message.opt?, Dns.RRType.isQueryOnly, Dns.Message.additionalRRs, Dns.Message.rcode, class_ne, ttl]
    refine ⟨by decide, .inl (by decide), ?_⟩
    omega

theorem encodable_takes (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {w : Option Nat}
    {s : responder.Server M Z R B O S X} (good : StoreGoodW MI w config s) {owner owner_len data data_len : Usize} {kind cls : U16}
    {n : Dns.Name} {rd : Dns.RData} (basic : Basic kind) (class_ne : cls.val ≠ Dns.RRClass.any)
    (named : NameAt (octetsOf MI s) (octetsOf MI s).length owner.val owner_len.val n)
    (room : data.val + data_len.val ≤ (octetsOf MI s).length) (short : data_len.val < 2 ^ 16)
    (flat : Dns.slice (octetsOf MI s) data.val data_len.val = Dns.flatRData rd)
    (fits : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val cls.val) rd) :
    ∃ s', responder.store.Server.encodable MI s owner owner_len kind cls data data_len = ok (true, s') := by
  obtain ⟨_, st, ready⟩ := good.sizes.arenas
  have stage_room := ready.stage_room
  have stage_max := ready.stage_max
  have two := ready.sections_ge
  obtain ⟨st0, back, stage⟩ := hlaw.stage s.arenas.stage
  obtain rfl : st0 = st := ok.injEq .. |>.mp (stage.as_ref.symm.trans ready.stage_ref)
  obtain ⟨bytes, view⟩ := ref_ok hlaw.octets s.arenas.octets
  have octets : octetsOf MI s = wireOf bytes.val := by rw [octetsOf, listOf_ok _ _ _ view]
  rw [octets] at named room flat stage_room
  have size : (wireOf bytes.val).length = bytes.length := by simp [wireOf]
  obtain ⟨valid, owner_eq, owner_room, owner_flat⟩ := named
  rw [size] at room owner_room stage_room
  have owner_short : n.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact valid.2
  obtain ⟨oend, ownerEnd, oend_eq⟩ := Library.usize_add_ok owner owner_len (by omega)
  obtain ⟨dend, dataEnd, dend_eq⟩ := Library.usize_add_ok data data_len (by omega)
  obtain ⟨i, first, i_eq⟩ := Library.usize_add_ok 12#usize owner_len (by scalar_tac)
  have i_eq : i.val = 12 + owner_len.val := i_eq
  obtain ⟨at_, second, at_eq⟩ := Library.usize_add_ok i 10#usize (by scalar_tac)
  have at_eq : at_.val = i.val + 10 := at_eq
  obtain ⟨fin, past, fin_eq⟩ := Library.usize_add_ok at_ data_len (by scalar_tac)
  let row : fictionet_proto_dns.dns_message.Record :=
    { «name» := { wire := { start := owner, «end» := oend } }, kind, «class» := cls, ttl := 0#u32, data := { start := data, «end» := dend } }
  let msg : fictionet_proto_dns.dns_message.Message :=
    { id := 0#u16, flags := 32768#u16, questions := Slice.from [] (by scalar_tac), answers := Slice.from [row] (by scalar_tac),
      authorities := Slice.from [] (by scalar_tac), additionals := Slice.from [] (by scalar_tac) }
  let r : Dns.RR := { «name» := n, type := fin16 kind, rclass := fin16 cls, ttlRaw := 0, rdata := rd }
  have setup : Encodable.Setup MI s owner owner_len kind cls data data_len oend dend bytes st0 back msg :=
    { ownerEnd, dataEnd, octets := view, stage := stage.as_mut,
      message := ⟨rfl, rfl, rfl, ⟨row, rfl, by constructor <;> rfl⟩, rfl, rfl⟩ }
  have rd_length : (Dns.flatRData rd).length = data_len.val := by
    rw [← flat, Dns.slice, List.length_take, List.length_drop, size]; omega
  obtain ⟨_, reads⟩ := Dns.Wire.decodeName_flat (wireOf bytes.val) [] valid (p := owner.val) (limit := oend.val)
    (by rw [← owner_flat]; exact DnsEncFlatRData.at_slice_self _ _ _) (by omega)
  obtain ⟨_, decodes⟩ := Dns.Wire.decodeRData_enc (wireOf bytes.val) false [] _ rd fits (s := data.val)
    (by rw [← flat]; exact DnsEncFlatRData.at_slice_self _ _ _)
  have encoded : (Dns.Encode.message (alone r)).length = fin.val := by
    simp [alone, r, Dns.Encode.message, Dns.Encode.header, Dns.Encode.rr, rd_length]; omega
  obtain ⟨res, sc, emitter, answer⟩ := DnsEncoder.emitter_rfc msg bytes s.scratch (alone r) (by omega) rfl .nil
    (.cons ⟨by show oend.val ≤ _; omega, ⟨_, by rw [← owner_eq, ← oend_eq] at reads; exact reads⟩, rfl, rfl, rfl, by show data.val ≤ dend.val; omega,
      by show dend.val ≤ _; omega, ⟨_, by rw [rd_length, ← dend_eq] at decodes; exact decodes⟩,
      by show Dns.slice _ data.val (dend.val - data.val) = _; rw [dend_eq, Nat.add_sub_cancel_left]; exact flat⟩ .nil) .nil .nil
  cases DnsEncoderFields.emitted_of answer with
  | refused no =>
    exact absurd (alone_sent r valid basic class_ne rfl fits (rd_length ▸ short)) no
  | wrote _ _ writes =>
    obtain ⟨len, wm', out1, emitted⟩ := writes st0 (by rw [encoded]; omega) (by omega)
    obtain rfl : fin = len := UScalar.eq_of_val_eq (encoded.symm.trans emitted.len.symm)
    refine ⟨_, (encodable_effect MI s owner owner_len kind cls data data_len _).mpr
      (.compared setup emitter { emit := ⟨wm', emitted.run⟩, rdata := ⟨i, first, second⟩, past } (by simp)
        (same_octets_eq (by rw [emitted.same_len]; omega) room (.trans ?_ flat.symm)))⟩
    have written := congrArg (List.drop at_.val) emitted.take
    rw [List.drop_take, show fin.val - at_.val = data_len.val by omega] at written
    refine written.trans ?_
    simp only [alone, r, Dns.Encode.message, Dns.Encode.rr, List.flatMap_nil, List.flatMap_cons, List.append_nil, ← List.append_assoc]
    exact List.drop_left' (by simp [Dns.Encode.header]; omega)

end DnsResponderTakes
