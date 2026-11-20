import DhcpClientRead
import DhcpClientValid
import DhcpClientFallback

/-! # A received message's configuration parameters

`parameter_in_spec`: the translated `parameter_in` tells whether a code
is one of the message's configuration parameters,
`(parametersOfWire w).any (·.code == code)`, the list the spec's message
carries (`msgOf_parameters`). The spec builds that list by decoding every
configuration code's value and keeping the valid ones; the Rust looks up
the one code through the index and checks its value with `valid`
(`valid_spec`). They agree because no configuration code has a kind whose
values are protocol fields (`configuration_kind`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

/-- The kinds whose values are protocol fields, never a configuration
parameter's (`valueOfWire` drops them). -/
def protocolKind : Dhcp.Kind → Bool
  | .duration | .messageType | .overload | .clientId | .codes => true
  | _ => false

theorem configuration_kind_nat : ∀ n, n < 256 →
    DhcpEngineSpec.configurationCode (UInt8.ofNat n) = true →
    (Dhcp.kindOf (UInt8.ofNat n)).all (fun k => !protocolKind k) = true := by
  decide +kernel

/-- No configuration code has a protocol kind. -/
theorem configuration_kind (c : UInt8) (hc : DhcpEngineSpec.configurationCode c = true) :
    (Dhcp.kindOf c).all (fun k => !protocolKind k) = true := by
  have := configuration_kind_nat c.toNat c.toNat_lt
  rw [UInt8.ofNat_toNat] at this
  exact this hc

/-- A value of a kind that is no protocol kind is a parameter value. -/
theorem decode_parameter {k : Dhcp.Kind} (hk : protocolKind k = false) {v : Dhcp.Bytes}
    {x : Dhcp.Value} (h : k.decode v = some x) :
    (DhcpEngineSpec.Interface.valueOfWire x).isSome = true := by
  unfold Dhcp.Kind.decode at h
  split at h
  · cases h
  · cases k <;> simp only [protocolKind] at hk <;> simp only at h <;> (try split at h) <;>
      first
        | contradiction
        | (cases h; rfl)

/-- Whether `code` has a valid value in the message's options. -/
def optsValid (w : Dhcp.Message) (code : UInt8) : Bool :=
  match w.opts code with
  | some v => Valid.validSpec code v
  | none => false

theorem range_any_ofNat (g : UInt8 → Bool) (c : UInt8) :
    (List.range 256).any (fun n => g (UInt8.ofNat n) && UInt8.ofNat n == c) = g c := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨n, -, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.2]
    exact h.1
  · intro h
    refine ⟨c.toNat, List.mem_range.mpr c.toNat_lt, ?_⟩
    simp [h]

/-- A code is among a message's configuration parameters exactly when it
is a configuration code with a valid value. -/
theorem parametersOfWire_any (w : Dhcp.Message) (c : UInt8) :
    (DhcpEngineSpec.Interface.parametersOfWire w).any (fun p => p.code == c) =
      (DhcpEngineSpec.configurationCode c && optsValid w c) := by
  have key : ∀ d : UInt8,
      (if DhcpEngineSpec.configurationCode d = true then
          ((w.value d).bind DhcpEngineSpec.Interface.valueOfWire).map
            (DhcpEngineSpec.Parameter.mk d) else none).any (fun p => p.code == c) =
        ((DhcpEngineSpec.configurationCode d && optsValid w d) && d == c) := by
    intro d
    by_cases hd : DhcpEngineSpec.configurationCode d = true
    · simp only [hd, ↓reduceIte, Bool.true_and]
      have hk := configuration_kind d hd
      unfold optsValid Dhcp.Message.value
      cases ho : w.opts d with
      | none => simp
      | some v =>
        simp only [Valid.validSpec]
        cases hkd : Dhcp.kindOf d with
        | none => simp
        | some k =>
          rw [hkd] at hk
          simp only [Option.all_some, Bool.not_eq_eq_eq_not, Bool.not_true] at hk
          cases hdv : k.decode v with
          | none => simp [hdv]
          | some x =>
            have hx := decode_parameter hk hdv
            obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx
            simp [hdv, hy]
    · simp [hd]
  unfold DhcpEngineSpec.Interface.parametersOfWire
  rw [← range_any_ofNat (fun d => DhcpEngineSpec.configurationCode d && optsValid w d) c]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hc⟩
    obtain ⟨n, hn, hf⟩ := List.mem_filterMap.mp hp
    refine ⟨n, hn, ?_⟩
    rw [← key]
    simp only at hf
    rw [hf]
    simpa using hc
  · rintro ⟨n, hn, h⟩
    rw [← key] at h
    revert h
    cases hp : (if DhcpEngineSpec.configurationCode (UInt8.ofNat n) = true then
        ((w.value (UInt8.ofNat n)).bind DhcpEngineSpec.Interface.valueOfWire).map
          (DhcpEngineSpec.Parameter.mk (UInt8.ofNat n)) else none) with
    | none => simp
    | some p =>
      intro h
      exact ⟨p, List.mem_filterMap.mpr ⟨n, hn, hp⟩, by simpa using h⟩

section Client

variable {B : Type} {inst : core.convert.AsRef B (Slice U8)} {bytes : B → Slice U8}

/-- `parameter_in`: whether `code` is one of the message's configuration
parameters (`parametersOfWire`), with the scratch buffer's length kept. -/
theorem parameter_in_spec (hb : AsBytes inst bytes) (idx : fictionet_proto_dhcp.dhcp.Index)
    (sc : Slice U8) (m : Received B) (code : U8)
    (hl : 240 ≤ (bytes m.payload).val.length)
    (hroom : (bytes m.payload).val.length ≤ sc.val.length) (hmax : sc.val.length ≤ 65507)
    (hi : DhcpIndex.Indexes idx (bytes m.payload).val (instsOf bytes m)) :
    ∃ sc', parameter_in inst idx sc m code =
        ok ((DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)).any
          (fun p => p.code == w8 code), sc') ∧ sc'.val.length = sc.val.length := by
  rw [parametersOfWire_any]
  unfold parameter_in
  rw [configuration_code_spec, bind_ok]
  by_cases hcc : DhcpEngineSpec.configurationCode (w8 code) = true
  · simp only [hcc, ↓reduceIte, Bool.true_and]
    have hopts : (wireOf bytes m).opts (w8 code) = Dhcp.collect (instsOf bytes m) (w8 code) :=
      rfl
    rw [DhcpIndex.has_spec, bind_ok]
    by_cases hz : idx.count.val[code.val]! = 0#u8
    · have hf : fictionet_proto_dhcp.dhcp.Index.has idx code = ok false := by
        rw [DhcpIndex.has_spec]; simp [hz]
      have hc : Dhcp.collect (instsOf bytes m) (w8 code) = none :=
        DhcpIndex.has_false (bytes m.payload) m.reading.overload idx code hi hf
      have hfz : (idx.count.val[code.val]! != 0#u8) = false := by simp [hz]
      refine ⟨sc, ?_, rfl⟩
      simp only [hfz, Bool.false_eq_true, ↓reduceIte, optsValid, hopts, hc]
    have ht : (idx.count.val[code.val]! != 0#u8) = true := by simpa using hz
    simp only [ht, ↓reduceIte]
    rw [hb m.payload, bind_ok]
    obtain ⟨r, out', hloc, hlen, hv⟩ := DhcpIndex.locate_spec (bytes m.payload)
      m.reading.overload idx code sc hl hroom hi
    rw [hloc, bind_ok]
    cases r with
    | Absent =>
      have hc : Dhcp.collect (instsOf bytes m) (w8 code) = none := hv
      refine ⟨out', ?_, hlen⟩
      simp only [optsValid, hopts, hc]
      rfl
    | At pos n =>
      obtain ⟨hfit, hc⟩ := hv
      replace hc : Dhcp.collect (instsOf bytes m) (w8 code) =
          some (DhcpValues.area (bytes m.payload).val pos.val (pos.val + n.val)) := hc
      obtain ⟨i, hi', hiv⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := n) (by scalar_tac))
      have hiv' : i.val = pos.val + n.val := hiv
      obtain ⟨sl, hsl, hslv⟩ := DhcpValues.range_index (bytes m.payload) pos i (by omega)
        (by omega)
      have hsll : sl.val.length ≤ 65507 := by
        rw [hslv, DhcpValues.slice_length _ _ _ (by omega)]; omega
      refine ⟨out', ?_, hlen⟩
      have hval := Valid.valid_spec code sl hcc hsll
      simp only [optsValid, hopts, hc]
      show (do
        let i ← pos + n
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
          (bytes m.payload) { start := pos, «end» := i }
        let b1 ← values.valid code s
        ok (b1, out')) = _
      simp only [hi', hsl, hval, bind_tc_ok]
      simp only [DhcpValues.area, hslv, hiv']
      rfl
    | Held n =>
      obtain ⟨hn, hc⟩ := hv
      replace hc : Dhcp.collect (instsOf bytes m) (w8 code) =
          some ((out'.val.take n.val).map DhcpRead.ofW) := hc
      obtain ⟨sl, hsl, hslv⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } out'
          (by simpa [Slice.length] using hn))
      have hsl' : sl.val = out'.val.take n.val := by
        rw [hslv.1, List.slice, Nat.sub_zero, List.drop_zero]
      have hsll : sl.val.length ≤ 65507 := by
        rw [hsl', List.length_take]; omega
      refine ⟨out', ?_, hlen⟩
      have hval := Valid.valid_spec code sl hcc hsll
      simp only [optsValid, hopts, hc]
      show (do
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          out' { «end» := n }
        let b1 ← values.valid code s
        ok (b1, out')) = _
      simp only [Slice.index_SliceIndexRangeToUsizeSliceInst, hsl, hval, bind_tc_ok, hsl']
      rfl
    | NoRoom => exact hv.elim
  · simp only [hcc, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    exact ⟨sc, rfl, rfl⟩

end Client

end DhcpClient

#print axioms DhcpClient.parametersOfWire_any
#print axioms DhcpClient.parameter_in_spec
