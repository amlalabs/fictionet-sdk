import Http2EngineStarts

/-! # Draining the wire and notice queues refines the spec

The translated `Http2::step` on `DrainWire` and `DrainEvent`
(engines/http2/src) against the spec's `drainWire` and `drainEvent`
(`Interface.attempted`): from every state the relation `Represents` holds in,
the step returns, is the spec's `advance` with the default options (`Taken`), and keeps
the relation. The engine's queued octet count drops by the octets of what
was taken: a transmission's (`transmissionBytes`), or a notice's with the
fields, content, SETTINGS entries or streams it carries (`noticeBytes`).
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineTable Http2EngineSweep Http2EngineSteps Http2EngineWire
  Http2EngineStarts
open Http2Spec Http2Spec.Interface

namespace Http2EngineDrains

/-! ## Octet counts -/

theorem cast_u8_u64 (p : U8) : (UScalar.cast .U64 p).val = p.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq; simp [UScalarTy.numBits]

/-- The engine's count of a transmission's octets (`bytesOf`, the spec's
`transmissionBytes` of what it stands for: `transmissionBytes_eq`). -/
theorem bytes_spec (bytes : B → List UInt8) (r : fictionet_engine_http2.Role)
    (t : fictionet_engine_http2.Transmission B) (fs : List fictionet_engine_http2.FieldLengths)
    (hl : lengthsAgree bytes fs t) (hb : bytesOf bytes r t ≤ U64.max) :
    ∃ n : U64, fictionet_engine_http2.Transmission.bytes t r = ok n ∧
      n.val = bytesOf bytes r t := by
  cases t with
  | Settings v =>
    obtain ⟨k, hk, hkv⟩ := entry_count_spec r v
    have hk6 : (Entries (role r) (settings v)).length ≤ 6 := by
      cases r <;> cases hm : v.max_concurrent_streams <;>
        cases hl : v.max_header_list_size <;> simp [Entries, role, settings, hm, hl]
    obtain ⟨n, hn, hnv⟩ := ok_of_spec (UScalar.mul_spec (x := 6#u64) (y := k)
      (by rw [hkv]; scalar_tac))
    refine ⟨n, by simp [fictionet_engine_http2.Transmission.bytes, hk, hn], ?_⟩
    have hp := settings_payload_length false
      ((Entries (role r) (settings v)).map protocolSetting)
    simp only [List.length_map] at hp
    rw [hnv, hkv]
    simp only [bytesOf, Http2EngineView.transmission, transmissionBytes, hp]
    rfl
  | SettingsAck =>
    exact ⟨0#u64, rfl, by simp [bytesOf, Http2EngineView.transmission, transmissionBytes, Http2.Frame.payload]⟩
  | Ping ack data =>
    refine ⟨8#u64, rfl, ?_⟩
    simp [bytesOf, Http2EngineView.transmission, transmissionBytes, Http2.Frame.payload]
  | Goaway last e =>
    refine ⟨8#u64, rfl, ?_⟩
    simp [bytesOf, Http2EngineView.transmission, transmissionBytes, Http2.Frame.payload, Http2.beBytes]
  | Data id last padding data length =>
    simp only [lengthsAgree] at hl
    simp only [bytesOf, Http2EngineView.transmission, transmissionBytes, Http2.Frame.payload] at hb ⊢
    cases padding with
    | none =>
      refine ⟨length, rfl, ?_⟩
      simp [Http2.padPrefix, Http2.padSuffix, hl]
    | some pad =>
      simp only [Http2.padPrefix, Http2.padSuffix, Option.map_some, List.length_append,
        List.length_singleton, List.length_replicate] at hb ⊢
      obtain ⟨s, hs, hsv⟩ := ok_of_spec (UScalar.add_spec (x := length)
        (y := UScalar.cast .U64 pad) (by rw [cast_u8_u64, hl]; scalar_tac))
      obtain ⟨n, hn, hnv⟩ := ok_of_spec (UScalar.add_spec (x := s) (y := 1#u64)
        (by rw [hsv, cast_u8_u64, hl]; scalar_tac))
      refine ⟨n, by simp [fictionet_engine_http2.Transmission.bytes, lift, hs, hn], ?_⟩
      rw [hnv, hsv, cast_u8_u64, hl]; simp; omega
  | Headers _ _ _ b => exact ⟨b, rfl, rfl⟩
  | CloseTransport =>
    exact ⟨0#u64, rfl, rfl⟩

/-- What a transmission carries in the wire's field storage
(`Transmission::carried`): a HEADERS's field count and its fields' name and
value octets, every other transmission nothing. -/
theorem carried_spec (bytes : B → List UInt8) (t : fictionet_engine_http2.Transmission B)
    (fs : List fictionet_engine_http2.FieldLengths) (hl : lengthsAgree bytes fs t) :
    ∃ (n : U32) (o : U64), fictionet_engine_http2.Transmission.carried t = ok (n, o) ∧
      n.val = (carriedW t).2 ∧ o.val = (carriedW t).1 := by
  cases t with
  | Headers id last n b =>
    simp only [lengthsAgree] at hl
    have hc : (UScalar.cast .U64 n).val = n.val := by
      apply UScalar.cast_val_mod_pow_greater_numBits_eq; simp [UScalarTy.numBits]
    obtain ⟨ov, hov, hovv⟩ := ok_of_spec (UScalar.mul_spec (x := 32#u64) (y := UScalar.cast .U64 n)
      (by rw [hc]; scalar_tac))
    have hle : ov ≤ b := (UScalar.le_equiv _ _).mpr (by rw [hovv, hc]; simp; omega)
    obtain ⟨o, ho, hov'⟩ := ok_of_spec (UScalar.sub_spec (x := b) (y := ov)
      ((UScalar.le_equiv _ _).mp hle))
    refine ⟨n, o, ?_, rfl, ?_⟩
    · simp [fictionet_engine_http2.Transmission.carried, fictionet_engine_http2.field_octets, lift,
        hov, hov'.2, ho]
    · rw [hov'.1, hovv, hc]; simp [carriedW]
  | _ => exact ⟨0#u32, 0#u64, rfl, rfl, rfl⟩

/-- Taking the head of the wire queue drops its octets from the queued
octets. -/
theorem queued_drop_wire (a : Interface.State) :
    queuedBytes a = queuedBytes { a with wire := a.wire.drop 1 } +
      ((a.wire.head?).map transmissionBytes).getD 0 := by
  simp only [queuedBytes]
  cases hw : a.wire <;> simp
  omega

theorem queued_le (a : Interface.State) (t : Interface.Transmission) (rest : List Interface.Transmission)
    (hw : a.wire = t :: rest) : transmissionBytes t ≤ queuedBytes a := by
  simp only [queuedBytes, hw, List.map_cons, List.sum_cons]; omega

/-! ## The wire -/

/-- The stamps after the transport took `t` (`writtenStamps`): a SETTINGS
frame of ours starts the oldest timer not yet started. -/
def stampedAfter (now : U64) (us : List fictionet_engine_http2.Settings) (ts : List U64) :
    fictionet_engine_http2.Transmission B → List U64
  | .Settings _ => if ts.length < us.length then ts ++ [now] else ts
  | _ => ts

/-- RFC 9113 section 6.5.3 (`stampWritten`): `Http2::stamp_written`. The
stamp ring has the unacknowledged ring's room, so the push succeeds. -/
theorem stamp_written_spec (x : Conn B) (t : fictionet_engine_http2.Transmission B)
    (us : List fictionet_engine_http2.Settings) (ts : List U64)
    (hus : RingHolds x.unacked us) (hts : RingHolds x.stamps ts)
    (room : x.stamps.slots.val.length = x.unacked.slots.val.length) :
    ∃ st, fictionet_engine_http2.Http2.stamp_written x t = ok { x with stamps := st } ∧
      RingHolds st (stampedAfter x.now us ts t) ∧
      st.slots.val.length = x.stamps.slots.val.length := by
  cases t with
  | Settings v =>
    simp only [fictionet_engine_http2.Http2.stamp_written, fictionet_engine_http2.ring.Ring.impl.len,
      bind_ok, stampedAfter]
    by_cases hlt : x.stamps.len < x.unacked.len
    · have hv := (UScalar.lt_equiv _ _).mp hlt
      rw [hts.len, hus.len] at hv
      obtain ⟨r, hr, hrh, hrl, -⟩ := push_spec x.stamps ts x.now hts
        (by rw [room]; have := hus.fits; omega)
      refine ⟨r, by simp [hlt, hr], ?_, hrl⟩
      simpa [hv] using hrh
    · have hv := (UScalar.lt_equiv x.stamps.len x.unacked.len).not.mp hlt
      rw [hts.len, hus.len] at hv
      exact ⟨x.stamps, by simp [hlt], by simpa [hv] using hts, rfl⟩
  | SettingsAck => exact ⟨x.stamps, rfl, hts, rfl⟩
  | Ping _ _ => exact ⟨x.stamps, rfl, hts, rfl⟩
  | Goaway _ _ => exact ⟨x.stamps, rfl, hts, rfl⟩
  | Data _ _ _ _ _ => exact ⟨x.stamps, rfl, hts, rfl⟩
  | Headers _ _ _ _ => exact ⟨x.stamps, rfl, hts, rfl⟩
  | CloseTransport => exact ⟨x.stamps, rfl, hts, rfl⟩

/-- The engine's stamps are the spec's `writtenStamps` for the transmission
at the head of the wire queue. -/
theorem stampedAfter_spec (bytes : B → List UInt8) (h : Represents bytes x a)
    (us : List fictionet_engine_http2.Settings) (ts : List U64)
    (hau : a.engine.unacked = us.map settings)
    (hat : a.engine.settingsSentAt = ts.map (·.val))
    (t : fictionet_engine_http2.Transmission B) (rest : List Interface.Transmission)
    (os : List U8) (fs : List fictionet_engine_http2.FieldLengths)
    (hw : a.wire = Http2EngineView.transmission bytes x.role os fs t :: rest) :
    (stampedAfter x.now us ts t).map (·.val) = writtenStamps a a.engine := by
  have hlen : (a.engine.settingsSentAt.length < a.engine.unacked.length) =
      (ts.length < us.length) := by rw [hat, hau]; simp
  cases t <;> simp [stampedAfter, writtenStamps, hw, Http2EngineView.transmission, hat, hau,
    h.now]
  split <;> simp_all


/-! ## The notice rings -/

/-- `ByteRing::pop`: the first `count` octets leave, at most all of them. -/
theorem octets_pop_spec (r : Octets) (bs : List U8) (h : OctetsHold r bs) (c : Usize) :
    ∃ r', fictionet_engine_http2.octets.ByteRing.pop r c = ok r' ∧ OctetsHold r' (bs.drop c.val) ∧
      r'.bytes = r.bytes := by
  unfold fictionet_engine_http2.octets.ByteRing.pop
  have hlen := h.len
  have hfits := h.fits
  obtain ⟨g, hg, hgv⟩ : ∃ g : Usize, (if c < r.len then ok c else ok r.len : Result Usize) = ok g ∧
      g.val = min c.val bs.length := by
    by_cases hc : c < r.len
    · have := (UScalar.lt_equiv _ _).mp hc; exact ⟨c, by simp [hc], by omega⟩
    · have := (UScalar.lt_equiv c r.len).not.mp hc; exact ⟨r.len, by simp [hc], by omega⟩
  simp only [hg, bind_ok]
  by_cases hz : g = 0#usize
  · have hgz : g.val = 0 := by rw [hz]; rfl
    simp only [hz, ↓reduceIte]
    refine ⟨r, rfl, ?_, rfl⟩
    rcases Nat.eq_zero_or_pos c.val with hc0 | hc0
    · rw [hc0, List.drop_zero]; exact h
    · have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp only [List.drop_nil]
      exact ⟨by rw [hlen], by simp, h.head, fun i hi => by simp at hi⟩
  have hgpos : 0 < g.val := by
    rcases Nat.eq_zero_or_pos g.val with e | e
    · exact absurd (UScalar.eq_of_val_eq (by simpa using e)) hz
    · exact e
  have hn : 0 < r.bytes.val.length := by omega
  have hh : r.head.val < r.bytes.val.length := by
    rcases h.head with e | e
    · exact e
    · omega
  obtain ⟨room, hroom, hroomv⟩ := usize_sub (alloc.vec.Vec.len r.bytes) r.head (by rw [vec_len_val]; omega)
  rw [vec_len_val] at hroomv
  have hplace : ∃ p : Usize, fictionet_engine_http2.octets.ByteRing.place r g = ok p ∧
      p.val = (r.head.val + g.val) % r.bytes.val.length ∧ p.val < r.bytes.val.length := by
    unfold fictionet_engine_http2.octets.ByteRing.place
    simp only [hroom, bind_ok]
    by_cases hlt : g < room
    · have hv := (UScalar.lt_equiv _ _).mp hlt
      obtain ⟨p, hp, hpv⟩ := usize_add r.head g (by have := r.bytes.property; omega)
      refine ⟨p, by simp [hlt, hp], ?_, ?_⟩
      · rw [hpv, Nat.mod_eq_of_lt (by omega)]
      · omega
    · have hv := (UScalar.lt_equiv g room).not.mp hlt
      obtain ⟨p, hp, hpv⟩ := usize_sub g room (by omega)
      refine ⟨p, by simp [hlt, hp], ?_, ?_⟩
      · rw [hpv, hroomv, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · omega
  obtain ⟨p, hp, hpv, hplt⟩ := hplace
  obtain ⟨l, hl, hlv⟩ := usize_sub r.len g (by omega)
  have hne : ¬ p = alloc.vec.Vec.len r.bytes := by
    intro e; have := congrArg UScalar.val e; simp at this; omega
  simp only [hz, ↓reduceIte, hp, hne, hl, bind_ok]
  refine ⟨_, rfl, ⟨by simp [hlv, hlen]; omega, by simp; omega, Or.inl hplt, fun i hi => ?_⟩, rfl⟩
  have hi' := hi
  simp only [List.length_drop] at hi'
  have := h.items (g.val + i) (by omega)
  have hgc : g.val = c.val := by omega
  have hidx : (p.val + i) % r.bytes.val.length = (r.head.val + (g.val + i)) % r.bytes.val.length := by
    rw [hpv, Nat.mod_add_mod, Nat.add_assoc]
  show r.bytes.val[(p.val + i) % r.bytes.val.length]? = some (bs.drop c.val)[i]
  rw [hidx, this]
  congr 1
  simp only [List.getElem_drop]
  congr 1
  omega

theorem ids_loop_spec (count : U32) :
    ∀ (k : Nat) (ns : fictionet_engine_http2.Notices) (pos : U32) (is : List U32),
      count.val - pos.val = k → pos.val ≤ count.val → RingHolds ns.ids is →
      ∃ r', fictionet_engine_http2.Notices.release_ids_loop ns count pos = ok { ns with ids := r' } ∧
        RingHolds r' (is.drop (count.val - pos.val)) ∧ r'.slots.val.length = ns.ids.slots.val.length := by
  intro k
  induction k with
  | zero =>
    intro ns pos is hk hle hr
    rw [fictionet_engine_http2.Notices.release_ids_loop]
    have hlt : ¬ pos < count := by intro e; have := (UScalar.lt_equiv _ _).mp e; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨ns.ids, rfl, by simp [show count.val - pos.val = 0 by omega]; exact hr, rfl⟩
  | succ k ih =>
    intro ns pos is hk hle hr
    rw [fictionet_engine_http2.Notices.release_ids_loop]
    have hlt : pos < count := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨r1, hpop, hr1, hl1⟩ := pop_spec ns.ids is hr
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (U32.add_spec (x := pos) (y := 1#u32) (by scalar_tac))
    have hp1v' : p1.val = pos.val + 1 := by simpa using hp1v
    simp only [hlt, ↓reduceIte, hpop, hp1, bind_ok]
    obtain ⟨r', hrun, hr', hl'⟩ := ih { ns with ids := r1 } p1 is.tail (by omega) (by omega) hr1
    refine ⟨r', by simpa using hrun, ?_, by rw [hl', ← hl1]⟩
    have e : is.drop (count.val - pos.val) = is.tail.drop (count.val - p1.val) := by
      rw [← List.drop_one, List.drop_drop]; congr 1; omega
    rw [e]; exact hr'

theorem cast_u32_u64 (p : U32) : (UScalar.cast .U64 p).val = p.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq; simp [UScalarTy.numBits]

theorem fields_loop_spec (count : U32) :
    ∀ (k : Nat) (ns : fictionet_engine_http2.Notices) (total : U64) (pos : U32)
      (fs : List fictionet_engine_http2.FieldLengths),
      count.val - pos.val = k → pos.val ≤ count.val → RingHolds ns.fields fs →
      total.val + fieldOctets (fs.take (count.val - pos.val)) ≤ U64.max →
      ∃ r' t', fictionet_engine_http2.Notices.release_fields_loop ns count total pos =
          ok ({ ns with fields := r' }, t') ∧
        RingHolds r' (fs.drop (count.val - pos.val)) ∧
        r'.slots.val.length = ns.fields.slots.val.length ∧
        t'.val = total.val + fieldOctets (fs.take (count.val - pos.val)) := by
  intro k
  induction k with
  | zero =>
    intro ns total pos fs hk hle hr hb
    rw [fictionet_engine_http2.Notices.release_fields_loop]
    have hlt : ¬ pos < count := by intro e; have := (UScalar.lt_equiv _ _).mp e; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨ns.fields, total, rfl, by simp [show count.val - pos.val = 0 by omega]; exact hr, rfl,
      by simp [show count.val - pos.val = 0 by omega, fieldOctets]⟩
  | succ k ih =>
    intro ns total pos fs hk hle hr hb
    rw [fictionet_engine_http2.Notices.release_fields_loop]
    have hlt : pos < count := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨r1, hpop, hr1, hl1⟩ := pop_spec ns.fields fs hr
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (U32.add_spec (x := pos) (y := 1#u32) (by scalar_tac))
    have hp1v' : p1.val = pos.val + 1 := by simpa using hp1v
    have hsplit : count.val - pos.val = (count.val - p1.val) + 1 := by omega
    cases fs with
    | nil =>
      simp only [hlt, ↓reduceIte, hpop, List.head?_nil, hp1, bind_ok]
      obtain ⟨r', t', hrun, hr', hl', ht'⟩ := ih { ns with fields := r1 } total p1 [] (by omega)
        (by omega) hr1 (by simpa [fieldOctets] using hb)
      exact ⟨r', t', by simpa using hrun, by simpa using hr', by rw [hl', ← hl1],
        by simpa [fieldOctets] using ht'⟩
    | cons f rest =>
      rw [hsplit, List.take_succ_cons] at hb
      simp only [fieldOctets, List.map_cons, List.sum_cons] at hb
      obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (U64.add_spec (x := UScalar.cast .U64 f.name)
        (y := UScalar.cast .U64 f.value) (by rw [cast_u32_u64, cast_u32_u64]; scalar_tac))
      obtain ⟨t1, ht1, ht1v⟩ := ok_of_spec (U64.add_spec (x := total) (y := a1)
        (by rw [ha1v, cast_u32_u64, cast_u32_u64]; omega))
      simp only [hlt, ↓reduceIte, hpop, List.head?_cons, lift, hp1, bind_ok]
      obtain ⟨r', t', hrun, hr', hl', ht'⟩ := ih { ns with fields := r1 } t1 p1 rest (by omega)
        (by omega) hr1 (by rw [ht1v, ha1v, cast_u32_u64, cast_u32_u64]; simp only [fieldOctets] at hb ⊢; omega)
      refine ⟨r', t', ?_, ?_, by rw [hl', ← hl1], ?_⟩
      · show (do let total1 ← (do let i2 ← UScalar.cast .U64 f.name + UScalar.cast .U64 f.value; total + i2); fictionet_engine_http2.Notices.release_fields_loop { ns with fields := r1 } count total1 p1) = _
        simpa [ha1, ht1] using hrun
      · rw [hsplit, List.drop_succ_cons]; exact hr'
      · rw [ht', ht1v, ha1v, cast_u32_u64, cast_u32_u64, hsplit, List.take_succ_cons]
        simp only [fieldOctets, List.map_cons, List.sum_cons]; omega


/-! ## Releasing one notice -/

theorem settingsOf_length (n : Nat) : ∀ os : List U8, (settingsOf n os).length = n := by
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro os; simp [settingsOf, ih]

theorem cast_usize_u64 (v : U64) (h : v.val ≤ 2 ^ 28) : (UScalar.cast .Usize v).val = v.val :=
  cast_usize v h

/-- `Notices::release` of the oldest notice: it drops exactly what the notice
carries, and returns its octets as `noticeBytes` counts them. -/
theorem release_spec (ns : fictionet_engine_http2.Notices) (e : fictionet_engine_http2.Event)
    (os : List U8) (fs : List fictionet_engine_http2.FieldLengths) (is : List U32)
    (ho : OctetsHold ns.octets os) (hf : RingHolds ns.fields fs) (hi : RingHolds ns.ids is)
    (hcar : (carried fs e).1 ≤ os.length ∧ (carried fs e).2.1 ≤ fs.length ∧
      (carried fs e).2.2 ≤ is.length) (hsmall : os.length ≤ 2 ^ 28) :
    ∃ amt ns', fictionet_engine_http2.Notices.release ns e = ok (amt, ns') ∧
      amt.val = noticeBytes (noticeOf os fs is e) ∧
      OctetsHold ns'.octets (os.drop (carried fs e).1) ∧
      RingHolds ns'.fields (fs.drop (carried fs e).2.1) ∧
      RingHolds ns'.ids (is.drop (carried fs e).2.2) ∧
      ns'.octets.bytes = ns.octets.bytes ∧
      ns'.fields.slots.val.length = ns.fields.slots.val.length ∧
      ns'.ids.slots.val.length = ns.ids.slots.val.length := by
  -- Releasing octets only.
  have octets_case (c : U64) (hc : c.val ≤ os.length) :
      ∃ ns', fictionet_engine_http2.Notices.release_octets ns c = ok (c, ns') ∧
        OctetsHold ns'.octets (os.drop c.val) ∧ ns'.fields = ns.fields ∧ ns'.ids = ns.ids ∧
        ns'.octets.bytes = ns.octets.bytes := by
    obtain ⟨r', hpop, hr', hb⟩ := octets_pop_spec ns.octets os ho (UScalar.cast .Usize c)
    rw [cast_usize c (by omega)] at hr'
    exact ⟨{ ns with octets := r' }, by simp [fictionet_engine_http2.Notices.release_octets, lift, hpop],
      hr', rfl, rfl, hb⟩
  -- Releasing a field list of `count` fields.
  have fields_body (count : U32) (hc1 : count.val ≤ fs.length)
      (hc2 : fieldOctets (fs.take count.val) ≤ os.length) :
      ∃ amt ns', (do
          let (self1, total) ← fictionet_engine_http2.Notices.release_fields_loop ns count 0#u64 0#u32
          let i ← lift (UScalar.cast .Usize total)
          let br ← fictionet_engine_http2.octets.ByteRing.pop self1.octets i
          let i1 ← lift (UScalar.cast .U64 count)
          let i2 ← 32#u64 * i1
          let i3 ← total + i2
          ok (i3, { self1 with octets := br })) = ok (amt, ns') ∧
        amt.val = fieldOctets (fs.take count.val) + 32 * count.val ∧
        OctetsHold ns'.octets (os.drop (fieldOctets (fs.take count.val))) ∧
        RingHolds ns'.fields (fs.drop count.val) ∧ ns'.ids = ns.ids ∧
        ns'.octets.bytes = ns.octets.bytes ∧
        ns'.fields.slots.val.length = ns.fields.slots.val.length := by
    obtain ⟨r', t', hloop, hr', hl', ht'⟩ := fields_loop_spec count count.val ns 0#u64 0#u32 fs
      (by simp) (by simp) hf (by simp; scalar_tac)
    simp only [show (0#u32).val = 0 by simp, Nat.sub_zero, show (0#u64).val = 0 by simp,
      Nat.zero_add] at hr' ht'
    obtain ⟨r2, hpop, hr2, hb2⟩ := octets_pop_spec ns.octets os ho (UScalar.cast .Usize t')
    rw [cast_usize t' (by rw [ht']; omega), ht'] at hr2
    obtain ⟨m, hm, hmv⟩ := ok_of_spec (UScalar.mul_spec (x := 32#u64) (y := UScalar.cast .U64 count)
      (by rw [cast_u32_u64]; scalar_tac))
    obtain ⟨s, hs, hsv⟩ := ok_of_spec (U64.add_spec (x := t') (y := m)
      (by rw [hmv, cast_u32_u64, ht']; scalar_tac))
    refine ⟨s, { octets := r2, fields := r', ids := ns.ids }, ?_, ?_, hr2, hr', rfl, hb2, hl'⟩
    · simp [hloop, lift, hpop, hm, hs]
    · rw [hsv, hmv, cast_u32_u64, ht']; simp
  have fields_case (fl : Option U32)
      (hc1 : (fl.map (·.val)).getD 0 ≤ fs.length)
      (hc2 : fieldOctets (fs.take ((fl.map (·.val)).getD 0)) ≤ os.length) :
      ∃ amt ns', fictionet_engine_http2.Notices.release_fields ns fl = ok (amt, ns') ∧
        amt.val = (listOf fl fs os).elim 0 fieldBytes ∧
        OctetsHold ns'.octets (os.drop (fieldOctets (fs.take ((fl.map (·.val)).getD 0)))) ∧
        RingHolds ns'.fields (fs.drop ((fl.map (·.val)).getD 0)) ∧ ns'.ids = ns.ids ∧
        ns'.octets.bytes = ns.octets.bytes ∧
        ns'.fields.slots.val.length = ns.fields.slots.val.length := by
    cases fl with
    | none =>
      obtain ⟨amt, ns', hrun, hamt, h1, h2, h3, h4, h5⟩ := fields_body 0#u32 (by simp)
        (by simp [Http2EngineView.fieldOctets])
      refine ⟨amt, ns', by simpa [fictionet_engine_http2.Notices.release_fields] using hrun, ?_,
        by simpa [Http2EngineView.fieldOctets] using h1, by simpa using h2, h3, h4, h5⟩
      rw [hamt]; simp [listOf, fieldOctets]
    | some n =>
      obtain ⟨amt, ns', hrun, hamt, h1, h2, h3, h4, h5⟩ := fields_body n (by simpa using hc1)
        (by simpa using hc2)
      refine ⟨amt, ns', by simpa [fictionet_engine_http2.Notices.release_fields] using hrun, ?_,
        by simpa [Http2EngineView.fieldOctets] using h1, by simpa using h2, h3, h4, h5⟩
      rw [hamt]
      simp only [listOf, Option.map_some, Option.elim]
      rw [fieldBytes_fieldsOf _ _ (by simpa using hc2)]
      simp only [List.length_take]
      rw [Nat.min_eq_left (by simpa using hc1)]
  cases e with
  | Request id fl | Promised id parent fl | Response id fl | Informational id st fl
  | Trailers id fl =>
    obtain ⟨amt, ns', hrun, hamt, ho', hf', hi', hb', hl'⟩ := fields_case fl
      (by cases fl <;> simp_all [carried, Http2EngineView.fieldOctets]) (by
      cases fl <;> simp_all [carried, Http2EngineView.fieldOctets])
    refine ⟨amt, ns', hrun, ?_, ?_, ?_, ?_, hb', hl', by rw [hi']⟩
    · rw [hamt]; cases fl <;> simp [noticeOf, noticeBytes, eventBytes, listOf]
    · cases fl <;> simp_all [carried, Http2EngineView.fieldOctets]
    · cases fl <;> simp_all [carried, Http2EngineView.fieldOctets]
    · rw [hi']; cases fl <;> simp_all [carried, Http2EngineView.fieldOctets]
  | Data id n content | TunnelData id n content =>
    obtain ⟨ns', hrun, ho', hf', hi', hb'⟩ := octets_case content (by simpa [carried] using hcar.1)
    refine ⟨content, ns', by simpa [fictionet_engine_http2.Notices.release] using hrun, ?_, by simpa [carried] using ho',
      by rw [hf']; simpa [carried] using hf, by rw [hi']; simpa [carried] using hi, hb',
      by rw [hf'], by rw [hi']⟩
    have : content.val ≤ os.length := by simpa [carried] using hcar.1
    simp [noticeOf, noticeBytes, eventBytes]; omega
  | EncoderSettings n | DecoderSettings n =>
    obtain ⟨six, hsix, hsixv⟩ := ok_of_spec (UScalar.mul_spec (x := 6#u64) (y := UScalar.cast .U64 n)
      (by rw [cast_u32_u64]; scalar_tac))
    rw [cast_u32_u64] at hsixv
    obtain ⟨ns', hrun, ho', hf', hi', hb'⟩ := octets_case six (by
      rw [hsixv]; simpa [carried] using hcar.1)
    refine ⟨six, ns', by simp [fictionet_engine_http2.Notices.release, lift, hsix, hrun], ?_,
      by simpa [carried, hsixv] using ho', by rw [hf']; simpa [carried] using hf,
      by rw [hi']; simpa [carried] using hi, hb', by rw [hf'], by rw [hi']⟩
    simp [noticeOf, noticeBytes, eventBytes, settingsOf_length, hsixv]
  | TransportLost n =>
    obtain ⟨r', hloop, hr', hl'⟩ := ids_loop_spec n n.val ns 0#u32 is (by simp) (by simp) hi
    simp only [show (0#u32).val = 0 by simp, Nat.sub_zero] at hr'
    obtain ⟨m, hm, hmv⟩ := ok_of_spec (UScalar.mul_spec (x := 8#u64) (y := UScalar.cast .U64 n)
      (by rw [cast_u32_u64]; scalar_tac))
    refine ⟨m, { ns with ids := r' }, ?_, ?_, by simpa [carried] using ho,
      by simpa [carried] using hf, by simpa [carried] using hr', rfl, rfl, hl'⟩
    · simp [fictionet_engine_http2.Notices.release, fictionet_engine_http2.Notices.release_ids,
        hloop, lift, hm]
    · have : n.val ≤ is.length := by simpa [carried] using hcar.2.2
      rw [hmv, cast_u32_u64]
      simp [noticeOf, noticeBytes, eventBytes]; omega
  | Opened _ | EndStream _ | Reset _ _ | Closed _ | Goaway _ _ | PingAck _ | Settings _ _
  | Error _ | Malformed _ _ _ | TunnelFin _ | TunnelReset _ =>
    exact ⟨0#u64, ns, rfl, by simp [noticeOf, noticeBytes, eventBytes], by simpa [carried] using ho,
      by simpa [carried] using hf, by simpa [carried] using hi, rfl, rfl, rfl⟩


/-! ## The notice queue -/

theorem carriedAll_cons (e : fictionet_engine_http2.Event) (es : List fictionet_engine_http2.Event)
    (fs : List fictionet_engine_http2.FieldLengths) :
    carriedAll (e :: es) fs = ((carried fs e).1 + (carriedAll es (fs.drop (carried fs e).2.1)).1,
      (carried fs e).2.1 + (carriedAll es (fs.drop (carried fs e).2.1)).2.1,
      (carried fs e).2.2 + (carriedAll es (fs.drop (carried fs e).2.1)).2.2) := rfl

/-- Taking the oldest notice drops its octets from the queued octets. -/
theorem queued_drop_event (a : Interface.State) :
    queuedBytes a = queuedBytes { a with events := a.events.drop 1 } +
      ((a.events.head?).map noticeBytes).getD 0 := by
  simp only [queuedBytes]
  cases hw : a.events <;> simp
  omega

/-- RFC 9113 section 8: the application took the oldest notice, with the
fields, content, entries or streams it carries. -/
theorem drain_event_refines (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) :
    ∃ x' a', fictionet_engine_http2.Http2.step x .DrainEvent = ok (true, x') ∧
      Taken a (input .DrainEvent) a' ∧ Represents bytes x' a' := by
  obtain ⟨es, os, fs, is, hes, ho, hf, hi, hae, hca⟩ := h.events
  obtain ⟨r', hpop, hr', hlen⟩ := pop_spec x.events es hes
  have hl : ∀ k, Lookup a.engine k = Lookup a.engine k := fun _ => rfl
  obtain ⟨hcont, hget⟩ := content_same bytes h a rfl .drainEvent a.engine
    (by intro f d e; cases e) (by intro _ _ e; cases e) hl
  let a1 : Interface.State := { a with events := a.events.drop 1, content := contentAfter a .drainEvent a.engine }
  have hatt : attempted {} a .drainEvent = a1 := by
    apply state_ext <;> simp [attempted, baseAdvance, enqueue, a1]
    · intro h1 h2; rw [h2] at h1; simp at h1
    · intro hc; refine Eq.symm (h.fragmentsClear ?_); rcases hc with (e | e) | e <;> simp [e]
  have hq := queued_drop_event a
  have hqa1 : queuedBytes a1 = queuedBytes { a with events := a.events.drop 1 } := rfl
  obtain ⟨xn, hdrain, hrep⟩ : ∃ xn : Conn B, fictionet_engine_http2.Http2.drain_event x = ok xn ∧
      Represents bytes xn a1 := by
    unfold fictionet_engine_http2.Http2.drain_event
    cases es with
    | nil =>
      refine ⟨{ x with events := r' }, by simp [hpop], ?_⟩
      exact { h with
        content := hcont
        failedEmpty := quiet_failedEmpty bytes h a.engine _ hl hget
        events := ⟨[], os, fs, is, hr', ho, hf, hi, by simp [a1, hae, noticesOf], hca⟩
        queuedBytes := by rw [h.queuedBytes, hqa1, hq, hae]; simp [noticesOf]
        eventRoom := by rw [hlen]; exact h.eventRoom }
    | cons e rest =>
      rw [carriedAll_cons] at hca
      simp only [Prod.mk.injEq] at hca
      obtain ⟨hco, hcf, hci⟩ := hca
      have hsmall : os.length ≤ 2 ^ 28 := le_trans ho.fits h.noticeRoom
      obtain ⟨amt, ns', hrel, hamt, ho', hf', hi', hb', hfl', hil'⟩ :=
        release_spec x.notices e os fs is ho hf hi ⟨by omega, by omega, by omega⟩ hsmall
      have hhead : ((a.events.head?).map noticeBytes).getD 0 = amt.val := by
        rw [hae, hamt]; simp [noticesOf]
      have hle : amt.val ≤ x.queued_bytes.val := by rw [h.queuedBytes, hq]; omega
      obtain ⟨q, hqr, hqv⟩ := ok_of_spec (UScalar.sub_spec (x := x.queued_bytes) (y := amt) hle)
      refine ⟨{ x with queued_bytes := q, events := r', notices := ns' },
        by simp [hpop, hrel, hqr], ?_⟩
      exact { h with
        content := hcont
        failedEmpty := quiet_failedEmpty bytes h a.engine _ hl hget
        events := ⟨rest, os.drop (carried fs e).1, fs.drop (carried fs e).2.1,
          is.drop (carried fs e).2.2, hr', ho', hf', hi', by simp [a1, hae, noticesOf],
          by simp only [List.length_drop]; ext <;> simp <;> omega⟩
        queuedBytes := by rw [hqv.1, h.queuedBytes, hqa1]; omega
        queuedRoom := by
          show q.val + (if x.failure.isNone then 8 else 0) ≤ 2 ^ 63
          have := h.queuedRoom; rw [hqv.1]; omega
        eventRoom := by rw [hlen]; exact h.eventRoom
        noticeRoom := by rw [hb']; exact h.noticeRoom }
  obtain ⟨x2, hsw, hrep2⟩ := represents_sweep bytes _ a1 hrep
  refine ⟨x2, _, ?_, ⟨?_, ?_⟩, hrep2⟩
  · simp [fictionet_engine_http2.Http2.step, hdrain, hsw]
  · simp [engineOptions, admitted, Input.localSubmission, input]
  · simp [engineOptions, advance, admitted, Input.localSubmission, proposed, Input.peerDriven, input, hatt]

/-! ## The wire -/

theorem wire_release_loop_spec (count : U32) :
    ∀ (k : Nat) (w : fictionet_engine_http2.WireFields) (pos : U32)
      (fs : List fictionet_engine_http2.FieldLengths),
      count.val - pos.val = k → pos.val ≤ count.val → RingHolds w.fields fs →
      ∃ r', fictionet_engine_http2.WireFields.release_loop w count pos = ok { w with fields := r' } ∧
        RingHolds r' (fs.drop (count.val - pos.val)) ∧ r'.slots.val.length = w.fields.slots.val.length := by
  intro k
  induction k with
  | zero =>
    intro w pos fs hk hle hr
    rw [fictionet_engine_http2.WireFields.release_loop]
    have hlt : ¬ pos < count := by intro e; have := (UScalar.lt_equiv _ _).mp e; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨w.fields, rfl, by simp [show count.val - pos.val = 0 by omega]; exact hr, rfl⟩
  | succ k ih =>
    intro w pos fs hk hle hr
    rw [fictionet_engine_http2.WireFields.release_loop]
    have hlt : pos < count := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨r1, hpop, hr1, hl1⟩ := pop_spec w.fields fs hr
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (U32.add_spec (x := pos) (y := 1#u32) (by scalar_tac))
    have hp1v' : p1.val = pos.val + 1 := by simpa using hp1v
    simp only [hlt, ↓reduceIte, hpop, hp1, bind_ok]
    obtain ⟨r', hrun, hr', hl'⟩ := ih { w with fields := r1 } p1 fs.tail (by omega) (by omega) hr1
    refine ⟨r', by simpa using hrun, ?_, by rw [hl', ← hl1]⟩
    have e : fs.drop (count.val - pos.val) = fs.tail.drop (count.val - p1.val) := by
      rw [← List.drop_one, List.drop_drop]; congr 1; omega
    rw [e]; exact hr'

/-- `WireFields::release`: the oldest queued HEADERS's field lengths and
octets leave the wire's field storage. -/
theorem wire_release_spec (w : fictionet_engine_http2.WireFields) (os : List U8)
    (fs : List fictionet_engine_http2.FieldLengths) (hos : OctetsHold w.octets os)
    (hfs : RingHolds w.fields fs) (n : U32) (o : U64) (ho : o.val ≤ 2 ^ 28) :
    ∃ w', fictionet_engine_http2.WireFields.release w n o = ok w' ∧
      RingHolds w'.fields (fs.drop n.val) ∧ OctetsHold w'.octets (os.drop o.val) ∧
      w'.fields.slots.val.length = w.fields.slots.val.length ∧ w'.octets.bytes = w.octets.bytes := by
  obtain ⟨r', hrun, hr', hl'⟩ := wire_release_loop_spec n _ w 0#u32 fs rfl (by simp) hfs
  obtain ⟨br, hbr, hbrh, hbrb⟩ := octets_pop_spec w.octets os hos (UScalar.cast .Usize o)
  rw [cast_usize_u64 o ho] at hbrh
  refine ⟨{ w with fields := r', octets := br }, ?_, by simpa using hr', hbrh, hl', hbrb⟩
  simp [fictionet_engine_http2.WireFields.release, hrun, lift, hbr]

/-- RFC 9113 sections 3.4, 4 and 6.5.3: the driver wrote the transmission at
the head of the wire queue, a HEADERS's field list leaving the wire's field
storage with it; the connection preface has been written, and a SETTINGS
frame of ours starts its acknowledgment timer. -/
theorem drain_wire_refines (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) :
    ∃ x' a', fictionet_engine_http2.Http2.step x .DrainWire = ok (true, x') ∧
      Taken a (input .DrainWire) a' ∧ Represents bytes x' a' := by
  obtain ⟨ws, os, fs, hws, hos, hfs, haw, hwc, hagree⟩ := h.wire
  obtain ⟨us, hus, hau, haue⟩ := h.unacked
  obtain ⟨ts, hts, hat⟩ := h.stamps
  obtain ⟨r', hpop, hr', hlen⟩ := pop_spec x.wire ws hws
  let c' : Connection := stampWritten a a.engine
  have hl : ∀ k, Lookup c' k = Lookup a.engine k := lookup_same a c' rfl rfl rfl rfl
  obtain ⟨hcont, hget⟩ := content_same bytes h a rfl .drainWire c'
    (by intro f d e; cases e) (by intro _ _ e; cases e) hl
  let a1 : Interface.State := { a with
    engine := c', wire := a.wire.drop 1, prefaceDrained := true,
    content := contentAfter a .drainWire c' }
  have hatt : attempted {} a .drainWire = a1 := by
    apply state_ext <;> simp [attempted, baseAdvance, enqueue, a1, c']
    · intro h1 h2; rw [h2] at h1; simp at h1
    · intro hc; refine Eq.symm (h.fragmentsClear ?_); rcases hc with (e | e) | e <;> simp [e]
  have hq := queued_drop_wire a
  have hqa1 : queuedBytes a1 = queuedBytes { a with wire := a.wire.drop 1 } := rfl
  have hosl : os.length ≤ 2 ^ 28 := by
    have := hos.fits; rw [h.wireFieldsRoom.1] at this; have := h.outputBytesRoom; omega
  obtain ⟨q, st, tsn, wf, os', fs', hdrain, hqv, hst, hstl, htsn, hwfo, hwff, hwfl, hwfb, hrest,
      hwc', hagree'⟩ :
      ∃ (q : U64) (st : Fifo U64) (tsn : List U64) (wf : fictionet_engine_http2.WireFields)
        (os' : List U8) (fs' : List fictionet_engine_http2.FieldLengths),
      fictionet_engine_http2.Http2.drain_wire x =
        ok { x with
          queued_bytes := q, preface_drained := true, wire := r', wire_fields := wf, stamps := st } ∧
      q.val = queuedBytes a1 ∧ RingHolds st tsn ∧
      st.slots.val.length = x.stamps.slots.val.length ∧
      tsn.map (·.val) = writtenStamps a a.engine ∧
      OctetsHold wf.octets os' ∧ RingHolds wf.fields fs' ∧
      wf.fields.slots.val.length = x.wire_fields.fields.slots.val.length ∧
      wf.octets.bytes = x.wire_fields.octets.bytes ∧
      a.wire.drop 1 = transmissionsOf bytes x.role ws.tail os' fs' ∧
      wireCarried ws.tail = (os'.length, fs'.length) ∧ WireAgrees bytes ws.tail fs' := by
    unfold fictionet_engine_http2.Http2.drain_wire
    cases ws with
    | nil =>
      refine ⟨x.queued_bytes, x.stamps, ts, x.wire_fields, os, fs, by simp [hpop], ?_, hts, rfl, ?_,
        hos, hfs, rfl, rfl, by rw [haw]; rfl, hwc, hagree⟩
      · rw [h.queuedBytes, hqa1, hq, haw]; simp [transmissionsOf]
      · simp [writtenStamps, haw, hat, transmissionsOf]
    | cons t rest =>
      obtain ⟨hlt, hag⟩ := hagree
      rw [wireCarried_cons] at hwc
      simp only [Prod.mk.injEq] at hwc
      have htb := transmissionBytes_eq bytes x.role t os fs hlt (by omega)
      have htle := queued_le a _ _ haw
      rw [htb] at htle
      obtain ⟨n, hn, hnv⟩ := bytes_spec bytes x.role t fs hlt
        (by have := x.queued_bytes.hBounds; rw [h.queuedBytes] at this; scalar_tac)
      have hle : n.val ≤ x.queued_bytes.val := by rw [h.queuedBytes, hnv]; exact htle
      obtain ⟨q, hqr, hqv⟩ := ok_of_spec (UScalar.sub_spec (x := x.queued_bytes) (y := n) hle)
      obtain ⟨cn, co, hcar, hcnv, hcov⟩ := carried_spec bytes t fs hlt
      obtain ⟨wf, hrel, hwff, hwfo, hwfl, hwfb⟩ := wire_release_spec x.wire_fields os fs hos hfs cn co
        (by rw [hcov]; omega)
      obtain ⟨st, hsw, hsth, hstl⟩ := stamp_written_spec
        { x with queued_bytes := q, wire := r', wire_fields := wf } t us ts hus hts h.stampRoom
      refine ⟨q, st, _, wf, os.drop (carriedW t).1, fs.drop (carriedW t).2,
        by simp [hpop, hn, hqr, hcar, hrel, hsw], ?_, hsth, hstl,
        stampedAfter_spec bytes h us ts hau hat t _ os fs (by rw [haw]; rfl),
        by rw [← hcov]; exact hwfo, by rw [← hcnv]; exact hwff, hwfl, hwfb,
        by rw [haw]; rfl, Prod.ext (by simp; omega) (by simp; omega), hag⟩
      rw [hqv.1, h.queuedBytes, hqa1, hnv, hq, haw]; simp [transmissionsOf, htb]
  have hrep : Represents bytes
      { x with
        queued_bytes := q, preface_drained := true, wire := r', wire_fields := wf, stamps := st } a1 :=
    { h with
      unacked := ⟨us, hus, hau, haue⟩
      stamps := ⟨tsn, hst, htsn.symm⟩
      stampRoom := by rw [hstl]; exact h.stampRoom
      content := hcont
      failedEmpty := quiet_failedEmpty bytes h c' _ hl hget
      fragmentsClear := h.fragmentsClear
      wire := ⟨ws.tail, os', fs', hr', hwfo, hwff, hrest, hwc', hagree'⟩
      wireFieldsRoom := by
        show wf.octets.bytes.val.length = _ ∧ wf.fields.slots.val.length = _
        rw [hwfb, hwfl]; exact h.wireFieldsRoom
      prefaceDrained := rfl
      queuedBytes := hqv
      queuedRoom := by
        show q.val + (if x.failure.isNone then 8 else 0) ≤ 2 ^ 63
        have h1 := h.queuedRoom
        have h2 : q.val ≤ x.queued_bytes.val := by rw [hqv, hqa1, h.queuedBytes, hq]; omega
        omega
      wireRoom := by rw [hlen]; exact h.wireRoom }
  obtain ⟨x2, hsw, hrep2⟩ := represents_sweep bytes _ a1 hrep
  refine ⟨x2, _, ?_, ⟨?_, ?_⟩, hrep2⟩
  · simp [fictionet_engine_http2.Http2.step, hdrain, hsw]
  · simp [engineOptions, admitted, Input.localSubmission, input]
  · simp [engineOptions, advance, admitted, Input.localSubmission, proposed, Input.peerDriven, input, hatt]

end Http2EngineDrains
