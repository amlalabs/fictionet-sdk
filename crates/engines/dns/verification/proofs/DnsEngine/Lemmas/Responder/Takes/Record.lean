import DnsEngine.Effect.Responder.Store.AddRecord
import DnsEngine.Lemmas.Responder.Takes.Checks

/-! # `add_record` takes a record of the origin

The server is `Bare` and has room for the record, and the record's data is well formed. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsEffect.Responder.Store DnsEffect.Names

set_option autoImplicit false

namespace DnsResponderTakes

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- `s` has room for `rows` more records with `octets` octets. -/
structure Room (rows octets : Nat) (s : responder.Server M Z R B O S X) : Prop where
  rows : s.records_len.val + rows ≤ (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length
  octets : s.octets_len.val + octets ≤ (octetsOf MI s).length

variable {MI} {n : Dns.Name} {cls : U16} {s s1 s2 : responder.Server M Z R B O S X} {config : responder.Config} {w : Option Nat}

theorem append_takes (hlaw : DnsResponderArena.MemoryLawful MI) {x : Slice U8} (room : s.octets_len.val + x.length ≤ (octetsOf MI s).length) :
    ∃ at_ s', responder.store.Server.append MI s x = ok (.Ok at_, s') := by
  obtain ⟨out, back, arena⟩ := hlaw.octets s.arenas.octets
  obtain ⟨b, out', copy, answer⟩ := copy_spec x out s.octets_len
  have cap : (octetsOf MI s).length = out.length := by simp [octetsOf, wireOf, listOf_ok _ _ _ arena.as_ref]
  obtain rfl : b = true := answer.fits.mpr (by omega)
  obtain ⟨_, count, -⟩ := Library.usize_add_ok s.octets_len (Slice.len x) (by scalar_tac)
  exact ⟨_, _, (append_effect ..).mpr (.copied arena.as_mut copy count)⟩

/-- The appended owner is where `encodable` looks for it. -/
theorem owner_named {x y : Slice U8} {at1 at2 : Usize} (both : TwoAppends MI w config s s2 x y at1 at2) (valid : n.Valid)
    (wire : wireOf x.val = n.flat) : NameAt (octetsOf MI s2) (octetsOf MI s2).length at1.val (Slice.len x).val n :=
  .intro valid (by rw [← wire]; simp [wireOf])
    (by have := both.octets_len_le; have := both.octets_len_val; rw [both.at1_eq, Slice.len_val]; omega)
    (by rw [both.at1_eq, Slice.len_val, both.slice_x, wire])

/-- `write` put `octets` in front of the stage of `s`, and left the rest of the server as it was. -/
inductive Staged (MI : responder.Memory M Z R B O S X) (write : Slice U8 → Result (core.result.Result Usize responder.Refusal × Slice U8))
    (octets : List U8) (s : responder.Server M Z R B O S X) : Prop
  | mk {len : Usize} {s1 : responder.Server M Z R B O S X} {data : Slice U8} (wrote : Wrote MI write s (.Ok len) s1)
      (isOctets : data.val = octets) (front : Front MI s1 len data) (kept : Kept MI s s1) : Staged MI write octets s

theorem stage_takes (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGoodW MI w config s)
    {write : Slice U8 → Result (core.result.Result Usize responder.Refusal × Slice U8)} {octets : List U8} {wrong : Prop} (fills : Fills write octets wrong)
    (takes : Takes write octets) (room : octets.length ≤ (octetsOf MI s).length) : Staged MI write octets s := by
  obtain ⟨_, st, ready⟩ := good.sizes.arenas
  obtain ⟨st0, back, arena⟩ := hlaw.stage s.arenas.stage
  obtain rfl : st0 = st := ok.injEq .. |>.mp (arena.as_ref.symm.trans ready.stage_ref)
  obtain ⟨len, st', run⟩ := takes st0 (by have := ready.stage_room; omega)
  have wrote : Wrote MI write s (.Ok len) _ := .mk arena.as_mut run
  obtain ⟨_, isOctets, front⟩ := wrote_front MI hlaw fills wrote
  exact .mk wrote isOctets front (wrote_kept MI hlaw good fills wrote)

/-- The owner `x` and then `data` were appended to `s`, which gave `s2`, and `encodable` finds that they are a record. -/
inductive Encoded (MI : responder.Memory M Z R B O S X) (w : Option Nat) (config : responder.Config) (s : responder.Server M Z R B O S X)
    (x data : Slice U8) (kind cls : U16) : Prop
  | mk {at1 at2 : Usize} {s1 s2 : responder.Server M Z R B O S X} {stage : S} {scratch : fictionet_proto_dns.dns_message.Scratch}
      (first : responder.store.Server.append MI s x = ok (.Ok at1, s1)) (second : responder.store.Server.append MI s1 data = ok (.Ok at2, s2))
      (encode : responder.store.Server.encodable MI s2 at1 (Slice.len x) kind cls at2 (Slice.len data) =
        ok (true, { s2 with arenas := { s2.arenas with stage }, scratch }))
      (both : TwoAppends MI w config s s2 x data at1 at2) : Encoded MI w config s x data kind cls

theorem encoded_takes (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGoodW MI w config s) {x data : Slice U8} {kind : U16}
    {rd : Dns.RData} (valid : n.Valid) (wire : wireOf x.val = n.flat) (type : ZoneType kind.val) (class_ne : cls.val ≠ Dns.RRClass.any)
    (flat : wireOf data.val = Dns.flatRData rd) (short : data.length < 2 ^ 16) (fits : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val cls.val) rd)
    (room : s.octets_len.val + (x.length + data.length) ≤ (octetsOf MI s).length) : Encoded MI w config s x data kind cls := by
  obtain ⟨at1, s1, first⟩ := append_takes hlaw (s := s) (x := x) (by omega)
  obtain ⟨t, len, rfl, out⟩ := append_spec MI hlaw.octets s _ x _ first
  obtain ⟨-, len_eq, -⟩ := out.result
  obtain ⟨at2, s2, second⟩ := append_takes hlaw (s := { s with octets_len := len, arenas := { s.arenas with octets := t } }) (x := data)
    (by rw [out.length_eq]; show len.val + _ ≤ _; omega)
  have both := two_appends MI hlaw good x data at1 at2 first second
  have cap := both.octets_cap
  have at_eq := both.at2_val
  obtain ⟨s3, encode⟩ := encodable_takes MI hlaw both.good (owner := at1) (owner_len := Slice.len x) (data := at2) (data_len := Slice.len data)
    type class_ne (owner_named both valid wire) (by rw [cap, at_eq, Slice.len_val]; omega) (by rw [Slice.len_val]; omega)
    (by rw [Slice.len_val, both.slice_y, flat]) fits
  obtain ⟨stage, scratch, rfl, -⟩ := (encodableSound MI hlaw _ _ _ _ _ _ _ _ _ encode).writes
  exact .mk first second encode both

theorem push_takes (hlaw : DnsResponderArena.MemoryLawful MI) (row : responder.RecordRow)
    (room : s.records_len.val < (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length) :
    ∃ s', responder.store.Server.push_row MI s row = ok s' := by
  obtain ⟨rows, back, arena⟩ := hlaw.records s.arenas.records
  rw [listOf_ok _ _ _ arena.as_ref] at room
  obtain ⟨rows', write, -⟩ := Library.ok_of_spec (Slice.update_spec rows s.records_len row room)
  obtain ⟨len, count, -⟩ := usize_succ s.records_len (by scalar_tac)
  exact ⟨_, (push_row_effect ..).mpr (.pushed arena.as_mut (by simpa [UScalar.lt_equiv] using room) write count)⟩

theorem Bare.of_view (bare : Bare MI n cls s) (good : ∃ w config, StoreGoodW MI w config s1) (view : SameView MI s s1)
    (blocked_len : s1.blocked_len = s.blocked_len) : Bare MI n cls s1 := by
  obtain ⟨origin, class_, -, rrs⟩ := view.funs
  exact { good, unblocked := blocked_len ▸ bare.unblocked,
          one := { one := view.rows ▸ bare.one.one, origin := origin ▸ bare.one.origin, cls := class_ ▸ bare.one.cls,
                   rrs := rrs ▸ bare.one.rrs } }

theorem Room.of_kept {rows octets : Nat} (room : Room MI rows octets s) (kept : Kept MI s s1) : Room MI rows octets s1 :=
  ⟨by rw [kept.records_len, kept.records]; exact room.rows, by rw [kept.octets_len, kept.octets_length]; exact room.octets⟩

theorem Room.remarked {rows octets : Nat} (room : Room MI rows octets s) (same : Remarked MI s s1) : Room MI rows octets s1 := by
  have cap := same.cap
  obtain ⟨_, rfl⟩ := same.kept
  exact ⟨cap ▸ room.rows, room.octets⟩

/-- `add_record` takes the record, and there is still room for `rows` records with `octets` octets. The zone has no cut. -/
theorem Bare.add_record (bare : Bare MI n cls s) (hlaw : DnsResponderArena.MemoryLawful MI) {rec : records.Record} {kind : U16}
    {rd : Dns.RData} {rows octets : Nat} (named : IsName rec.owner n) (isKind : rec.data.kind = ok kind)
    (type : kind = responder.store.A ∨ kind = responder.store.NS) (new : ∀ r ∈ zoneRRs MI s 0, r.type.val ≠ kind.val)
    (ttl : rec.ttl_s.val < 2 ^ 31) (class_ne : cls.val ≠ Dns.RRClass.any) (takes : Takes (responder.data.write_data rec.data) (dataOctets rec.data))
    (flat : wireOf (dataOctets rec.data) = Dns.flatRData rd) (short : (dataOctets rec.data).length < 2 ^ 16)
    (fits : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val cls.val) rd)
    (room : Room MI (rows + 1) ((nameBytes rec.owner).length + (dataOctets rec.data).length + octets) s) :
    ∃ s', responder.store.Server.add_record MI s 0#usize rec = ok (.Ok (), s') ∧ Room MI rows octets s' ∧ Uncut MI s' n := by
  obtain ⟨w, config, good⟩ := bare.good
  match stage_takes hlaw good (write_data_fills rec.data) takes (by have := room.octets; omega) with
  | .mk (s1 := s1) (data := data) wrote isData front kept =>
  have good1 := good_of_kept MI good kept
  have view := SameView.of_kept MI good kept
  have bare1 := bare.of_view ⟨w, config, good1⟩ view kept.blocked_len
  have room1 := room.of_kept kept
  have data_length : data.length = (dataOctets rec.data).length := congrArg List.length isData
  have more_rows := room1.rows
  have more_octets := room1.octets
  obtain ⟨zr, _, apex⟩ := bare1.apex hlaw
  have passes := bare1.passes hlaw named.1 named.2 type (by rw [view.funs.2.2.2]; exact new) ttl data
  match encoded_takes hlaw good1 (x := nameBytes rec.owner) (data := data)
    named.1 named.2 (by rcases type with rfl | rfl <;> [rw [A_eq]; rw [NS_eq]] <;> constructor <;> decide) (apex.cls ▸ class_ne)
    (isData ▸ flat) (by omega) (apex.cls ▸ fits) (by omega) with
  | .mk (at1 := owner) (at2 := at_) (s2 := s2) (stage := stage) (scratch := scratch) first second encode both =>
  have cap := both.octets_cap
  have mark := both.octets_len_val
  obtain ⟨_, isRows⟩ := ref_ok hlaw.records s1.arenas.records
  rw [listOf_ok _ _ _ isRows] at more_rows
  obtain ⟨need, sum, sum_eq⟩ := Library.usize_add_ok s1.records_len 1#usize (by scalar_tac)
  have row_room : s2.records_len.val < (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s2.arenas.records).length := by
    rw [both.records_len, both.arena_records, listOf_ok _ _ _ isRows]; omega
  obtain ⟨s4, push⟩ := push_takes hlaw
    { zone := 0#usize, owner, owner_len := Slice.len (nameBytes rec.owner), kind, «class» := zr.class,
      ttl := rec.ttl_s, data := at_, data_len := Slice.len data, cut := false }
    (s := { s2 with arenas := { s2.arenas with stage }, scratch }) row_room
  obtain ⟨t, count, rfl, pushed⟩ := push_row_spec MI hlaw { s2 with arenas := { s2.arenas with stage }, scratch } s4 _ row_room push
  have isOwner := owner_named both named.1 named.2
  have same : SameView MI s1 s2 := .of_frame MI good1 both.zone_rows both.record_rows both.frame
  have before := (bare1.of_view ⟨w, config, both.good⟩ same both.blocked_len).uncut hlaw
  have uncut : Uncut MI _ n := Uncut.other (s := { s2 with arenas := { s2.arenas with stage }, scratch })
    ⟨before.fits, before.zone, before.rows⟩ (rs := t) (records_len := count)
    (by rw [pushed.count, pushed.length_eq]; exact row_room) fun row mem isNs => by
      rw [pushed.rows_eq] at mem
      rcases List.mem_append.mp mem with old | new
      · exact before.rows row old isNs
      · rw [List.mem_singleton.mp new]; exact ⟨_, _, isOwner⟩
  refine ⟨_, (add_record_effect ..).mpr (.staged wrote isKind ((add_staged_effect MI front ..).mpr (.added
    (.mk (by simp [← zoneRows_length MI good1, bare1.one.one]) apex.read passes.partner passes.record passes.cuts)
    (.mk passes.held sum isRows (by simp at more_rows ⊢; scalar_tac)) (.mk first second) encode (by constructor <;> rfl) push
    (uncut.mark_cut hlaw ⟨_, _, isOwner⟩)))), ?_, uncut⟩
  have records := both.records_len
  have := pushed.count
  exact { rows := by
            show count.val + rows ≤ (listOf _ t).length
            rw [pushed.length_eq]; show _ ≤ (listOf _ s2.arenas.records).length
            rw [both.arena_records, listOf_ok _ _ _ isRows]
            simp only [records] at this; omega
          octets := by show s2.octets_len.val + octets ≤ (octetsOf MI s2).length; omega }

end DnsResponderTakes
