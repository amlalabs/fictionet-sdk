import Http3Proofs.Effect.ReadSettings

set_option autoImplicit false

/-! # The SETTINGS payload reader (RFC 9114 sections 7.2.4 and 7.2.4.1)

`ReadSettings`, octet by octet, against `Http3Spec.settingsParams`.

`SetAt s ps e r`: the reader has read the complete parameters `ps`, which
the octets `e` encode (`SettingsEncoding`), none of them a reserved HTTP/2
identifier, `SETTINGS_ENABLE_CONNECT_PROTOCOL` above 1 or a repeat; its
identifier table holds their identifiers; `r` is the octets of the parameter
it is reading. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Pair

namespace Http3Rfc.Settings

/-- Second-varint phase of a setting parameter reader. -/
structure EntrySecond (s : http3.ReadPair http3.Setting) (r : List U8) where
  x : quic.varint.VarInt
  a : List U8
  q : List U8
  split : r = a ++ q
  first_ok : SPI.first x = ok (.Ok ())
  second : PairSecond s x a q

/-- Where the reader of the current parameter is. -/
def EntryAt (s : http3.ReadPair http3.Setting) (r : List U8) : Prop :=
  PairFirst s r ∨ Nonempty (EntrySecond s r)

/-- The reader has read the parameters `ps`, from the octets `e`, and is
reading the octets `r` of the next one. -/
structure SetAt (s : http3.ReadSettings) (ps : List Http3Spec.Setting) (e r : List U8) :
    Prop where
  enc : Http3Spec.SettingsEncoding ps (octs e)
  valid : ∀ st ∈ ps, Http3Spec.isReservedH2Setting st.id = false ∧ ¬ (st.id = 8 ∧ 1 < st.value)
  nodup : (ps.map Http3Spec.Setting.id).Nodup
  count : s.count.val = ps.length
  cnt_le : ps.length ≤ 128
  ids : (s.ids.val.take ps.length).map UScalar.val = ps.map Http3Spec.Setting.id
  used : s.used.val = e.length + r.length
  boundary : s.boundary.val = e.length
  entry : EntryAt s.entry r
  done : s.done = false
  out : s.out = none

/-- After one more octet `c`. -/
inductive SetNext (s : http3.ReadSettings) (ps : List Http3Spec.Setting) (e r : List U8) (c : U8) :
    Prop where
  | cont (at_ : SetAt s ps e (r ++ [c]))
  | entry (st : Http3Spec.Setting) (at_ : SetAt s (ps ++ [st]) (e ++ r ++ [c]) [])
  | err (done : s.done = true) (out_err : ∃ err, s.out = some (.Err err))
      (bad : ∀ more, SettingsSpec.Bad (octs (e ++ r ++ [c] ++ more)))

open Http3Spec in
/-- The parameters of a payload that starts with the parameters `ps` and then
one more, `x` and `y`. -/
theorem params_with (ps : List Http3Spec.Setting) (e a b more : List U8)
    (henc : SettingsEncoding ps (octs e)) (x y : Nat)
    (ha : Wire.Varint.decode (octs a) = some (x, [])) (hb : Wire.Varint.decode (octs b) = some (y, [])) :
    settingsParams (octs (e ++ a ++ b ++ more)) =
      (ps ++ ⟨x, y⟩ :: (settingsParams (octs more)).1, (settingsParams (octs more)).2) := by
  have h1 := SettingsSpec.params_prefix henc (octs a ++ octs b ++ octs more)
  have h2 := SettingsSpec.params_entry (octs a) (octs b) (octs more) x y ha hb
  simp only [octs_append, List.append_assoc] at h1 h2 ⊢
  rw [h1, h2]

theorem mem_ids (s : http3.ReadSettings) (ps : List Http3Spec.Setting)
    (hids : (s.ids.val.take ps.length).map UScalar.val = ps.map Http3Spec.Setting.id)
    (hc : s.count.val = ps.length) (v : U64) :
    v ∈ s.ids.val.take s.count.val ↔ v.val ∈ ps.map Http3Spec.Setting.id := by
  rw [hc, ← hids]
  constructor
  · intro h; exact List.mem_map_of_mem h
  · intro h
    obtain ⟨w, hw, hwv⟩ := List.mem_map.mp h
    have : w = v := UScalar.eq_of_val_eq hwv
    rw [← this]; exact hw

/-- One octet to the SETTINGS reader. -/
theorem set_step (s : http3.ReadSettings) (ps : List Http3Spec.Setting) (e r : List U8)
    (hs : SetAt s ps e r) (hroom : e.length + r.length < 2048) (c : U8) :
    ∃ s', setByte s c = ok s' ∧ SetNext s' ps e r c := by
  obtain ⟨u, hu, huv⟩ := usize_succ s.used (by have := usize_big; rw [hs.used]; omega)
  have hle : u.val ≤ 2048 := by rw [huv, hs.used]; omega
  have huv' : u.val = e.length + (r ++ [c]).length := by simp [huv, hs.used]; omega
  rcases hs.entry with hA | es
  · obtain ⟨rp, hrp, hn⟩ := first_step SPI s.entry r hA c first_total
    rcases hn with hA1 | fd
    · exact ⟨_, adv_none s c u hu hle rp hrp hA1.out hs.done hs.out, .cont {
        enc := hs.enc, valid := hs.valid, nodup := hs.nodup, count := hs.count,
        cnt_le := hs.cnt_le, ids := hs.ids, used := huv', boundary := hs.boundary,
        entry := Or.inl hA1, done := hs.done, out := hs.out
      }⟩
    · obtain ⟨fd⟩ := fd
      rcases fd.outcome with ⟨hfx, hB1⟩ | ⟨err, hfx, hd, hout⟩
      · exact ⟨_, adv_none s c u hu hle rp hrp hB1.out hs.done hs.out, .cont {
          enc := hs.enc, valid := hs.valid, nodup := hs.nodup, count := hs.count,
          cnt_le := hs.cnt_le, ids := hs.ids, used := huv', boundary := hs.boundary,
          entry := Or.inr ⟨{
            x := fd.x, a := r ++ [c], q := [], split := by simp,
            first_ok := hfx, second := hB1 }⟩,
          done := hs.done, out := hs.out
        }⟩
      · refine ⟨_, adv_err s c u hu hle rp hrp err hout hs.done hs.out, .err rfl ⟨err, rfl⟩
          (fun more => ?_)⟩
        have hres : Http3Spec.isReservedH2Setting fd.x.value.val = true := by
          rw [setting_first] at hfx
          by_contra hn
          simp [hn] at hfx
        have h1 := SettingsSpec.params_prefix hs.enc (octs (r ++ [c]) ++ octs more)
        simp only [← octs_append, ← List.append_assoc] at h1
        unfold SettingsSpec.Bad
        rw [h1]
        rcases SettingsSpec.params_after_id (octs (r ++ [c])) (octs more) fd.x.value.val fd.dec with
          hok | ⟨v, rest, hq⟩
        · left
          simp only [octs_append] at hok ⊢
          exact hok
        · right; left
          simp only [octs_append] at hq ⊢
          rw [hq]
          simp [hres]
  · obtain ⟨es⟩ := es
    obtain ⟨rp, hrp, hn⟩ := second_step SPI s.entry es.x es.a es.q es.second c second_total of_total
    rcases hn with hB1 | sd
    · exact ⟨_, adv_none s c u hu hle rp hrp hB1.out hs.done hs.out, .cont {
        enc := hs.enc, valid := hs.valid, nodup := hs.nodup, count := hs.count,
        cnt_le := hs.cnt_le, ids := hs.ids, used := huv', boundary := hs.boundary,
        entry := Or.inr ⟨{
          x := es.x, a := es.a, q := es.q ++ [c], split := by simp [es.split],
          first_ok := es.first_ok, second := hB1 }⟩,
        done := hs.done, out := hs.out
      }⟩
    · obtain ⟨sd⟩ := sd
      rcases sd.outcome with ⟨hsy, t, ht, hout⟩ | ⟨err, hsy, hout⟩
      · rw [setting_of, ok.injEq] at ht
        subst ht
        have hlist := fun more => params_with ps e es.a (es.q ++ [c]) more hs.enc es.x.value.val sd.y.value.val
          es.second.dec sd.dec
        have hrq : e ++ r ++ [c] = e ++ es.a ++ (es.q ++ [c]) := by simp [es.split]
        have hx8 : ¬ (es.x.value.val = 8 ∧ 1 < sd.y.value.val) := by
          rw [setting_second] at hsy
          by_contra hn
          simp [hn] at hsy
        have hfx := es.first_ok
        have hxr : Http3Spec.isReservedH2Setting es.x.value.val = false := by
          rw [setting_first] at hfx
          by_contra hn
          simp only [Bool.not_eq_false] at hn
          simp [hn] at hfx
        let stVal : http3.Setting := { http3.Setting.EMPTY with id := es.x, value := sd.y }
        by_cases hdup : es.x.value ∈ s.ids.val.take s.count.val
        · have hcle : s.count.val ≤ 128 := by have h1 := hs.cnt_le; have h2 := hs.count; omega
          refine ⟨_, adv_dup s c u hu hle rp hrp stVal hout hs.done hs.out hcle hdup,
            .err rfl ⟨_, rfl⟩ (fun more => ?_)⟩
          unfold SettingsSpec.Bad
          rw [hrq, hlist more]
          right; right; left
          rw [SettingsSpec.hasDup_iff]
          have hm := (mem_ids s ps hs.ids hs.count es.x.value).mp hdup
          simp only [List.map_append, List.map_cons]
          intro hnd
          have := (List.nodup_append.mp hnd).2.2
          exact this _ hm _ List.mem_cons_self rfl
        · by_cases h128 : s.count.val = 128
          · refine ⟨_, adv_full s c u hu hle rp hrp stVal hout hs.done hs.out h128 hdup,
              .err rfl ⟨_, rfl⟩ (fun more => ?_)⟩
            unfold SettingsSpec.Bad
            rw [hrq, hlist more]
            right; right; right; left
            simp only [List.length_append, List.length_cons]
            rw [← hs.count, h128]
            omega
          · have hlt : s.count.val < 128 := by have := hs.cnt_le; rw [← hs.count] at this; omega
            obtain ⟨ak⟩ := adv_keep s c u hu hle rp hrp stVal hout hs.done hs.out hlt hdup
            refine ⟨_, ak.byte_eq, .entry ⟨es.x.value.val, sd.y.value.val⟩ ?_⟩
            obtain ⟨ca, hca, enca⟩ := Wire.Varint.decode_encodes es.second.dec
            obtain ⟨cb, hcb, encb⟩ := Wire.Varint.decode_encodes sd.dec
            simp only [List.append_nil] at hca hcb
            have hm : es.x.value.val ∉ ps.map Http3Spec.Setting.id :=
              fun h => hdup ((mem_ids s ps hs.ids hs.count es.x.value).mpr h)
            exact {
              enc := by
                rw [hrq, octs_append, octs_append, hca, hcb, List.append_assoc]
                exact SettingsSpec.encoding_snoc hs.enc ca cb ⟨es.x.value.val, sd.y.value.val⟩ enca encb
              valid := by
                intro st hst
                rcases List.mem_append.mp hst with h | h
                · exact hs.valid st h
                · simp only [List.mem_singleton] at h
                  subst h
                  exact ⟨hxr, hx8⟩
              nodup := by
                simp only [List.map_append, List.map_cons, List.map_nil]
                exact List.nodup_append.mpr ⟨hs.nodup, List.nodup_singleton _,
                  fun a ha b hb => by simp at hb; subst hb; intro e; subst e; exact hm ha⟩
              count := by simp [ak.n_eq, hs.count]
              cnt_le := by simp; rw [← hs.count]; omega
              ids := by
                rw [ak.ids_eq, List.length_append, List.length_singleton, ← hs.count,
                  Library.take_set_succ _ _ _ (by simp; omega), List.map_append, hs.count, hs.ids]
                simp [stVal]
              used := by simp [huv, hs.used]; omega
              boundary := by simp [huv, hs.used]; omega
              entry := Or.inl ak.rp0_first
              done := hs.done
              out := hs.out
            }
      · refine ⟨_, adv_err s c u hu hle rp hrp err hout hs.done hs.out, .err rfl ⟨err, rfl⟩
          (fun more => ?_)⟩
        have hx8 : es.x.value.val = 8 ∧ 1 < sd.y.value.val := by
          rw [setting_second] at hsy
          by_contra hn
          simp [hn] at hsy
        have hrq : e ++ r ++ [c] = e ++ es.a ++ (es.q ++ [c]) := by simp [es.split]
        unfold SettingsSpec.Bad
        rw [hrq, params_with ps e es.a (es.q ++ [c]) more hs.enc es.x.value.val sd.y.value.val
          es.second.dec sd.dec]
        right; right; right; right
        exact ⟨⟨es.x.value.val, sd.y.value.val⟩, by simp, hx8⟩

/-- The end of a payload that ends after a whole parameter: the settings,
spanning all the payload's octets, with the count of its parameters. -/
theorem set_end_whole (s : http3.ReadSettings) (ps : List Http3Spec.Setting) (e : List U8)
    (hs : SetAt s ps e []) :
    http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.end s =
      ok (.Ok (), { s with done := true, out := some (.Ok (.Last
        { http3.Settings.EMPTY with entries := { http3.SettingList.EMPTY with
          span := { fictionet_codec.parse.Span.EMPTY with «end» := s.used },
          count := s.count } })) }) ∧
    Http3Spec.settingsParams (octs e) = (ps, true) := by
  refine ⟨set_end_whole_eff s hs.done (by rw [hs.used, hs.boundary]; simp),
    Http3Spec.Properties.Wire.settingsParams_encoding hs.enc⟩

/-- The end of a payload that ends inside a parameter: refused, and the
spec reads no sequence of complete parameters. -/
theorem set_end_cut (s : http3.ReadSettings) (ps : List Http3Spec.Setting) (e r : List U8)
    (hs : SetAt s ps e r) (hr : r ≠ []) :
    http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.end s =
      ok (.Err (.Shape .Cut), s) ∧
    (Http3Spec.settingsParams (octs (e ++ r))).2 = false := by
  constructor
  · apply set_end_cut_eff s hs.done
    rw [hs.used, hs.boundary]
    have : r.length ≠ 0 := fun h => hr (List.eq_nil_of_length_eq_zero h)
    omega
  · rw [octs_append, SettingsSpec.params_prefix hs.enc]
    simp only
    rcases hs.entry with hA | es
    · have hne : octs r ≠ [] := by simp [hr]
      rw [SettingsSpec.params_cut_first (octs r) hne (intOn_short hA.int).1]
    · obtain ⟨es⟩ := es
      rw [es.split, octs_append, SettingsSpec.params_cut_second (octs es.a) (octs es.q)
        es.x.value.val es.second.dec (intOn_short es.second.int).1]

theorem setAt_of_fresh {s : http3.ReadSettings} (hf : SettingsFresh s) : SetAt s [] [] [] :=
  {
    enc := .nil
    valid := by simp
    nodup := by simp
    count := hf.count_zero
    cnt_le := by simp
    ids := by simp
    used := hf.used_zero
    boundary := hf.boundary_zero
    entry := Or.inl hf.entry_first
    done := hf.done_false
    out := hf.out_none
  }

theorem parser_at : ∃ s, http3.Settings.parser = ok s ∧ SetAt s [] [] [] := by
  obtain ⟨s, hs, hf⟩ := settings_parser_eff
  exact ⟨s, hs, setAt_of_fresh hf⟩

theorem reset_at (s : http3.ReadSettings) :
    ∃ s', http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.reset s = ok s' ∧
      SetAt s' [] [] [] := by
  obtain ⟨s', hs', hf⟩ := settings_reset_eff s
  exact ⟨s', hs', setAt_of_fresh hf⟩

end Http3Rfc.Settings

#print axioms Http3Rfc.Settings.set_step
#print axioms Http3Rfc.Settings.set_end_cut
