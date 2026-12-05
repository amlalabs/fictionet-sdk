import DhcpEngine.Effect.Values.Valid
import DhcpEngine.Lemmas.Client.Stage
import DhcpEngine.Effect.Client.Word
import DhcpEngine.Effect.Client.DurationOption
import DhcpEngine.Effect.Client.Parameter
import DhcpEngine.Effect.Client.ParameterIn
import DhcpEngine.Effect.Client.ReceivedMask
import DhcpEngine.Effect.Client.Facts

/-! # What the client reads from a received message

The receive stage (`Client.input`) reads options of the message whose index
it built: the server identifier (54), the lease time (51), T1 (58), T2 (59)
and the subnet mask (1). Each read goes through `Client.locate` and changes
only the scratch arena. This module gives the `*_spec` of `Client.word`,
`Client.duration_option`, `Client.parameter`, `Client.received_mask` and
`Client.facts`: each value is the one the spec reads from the decoded
message (`DhcpClientView.msgOf`), so `Client.facts` gives
`DhcpEngineValues.FactsMatch`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes ScratchLawful)

namespace DhcpClientRecv

open DhcpClientView

/-! ## Words of a list of octets -/

theorem w32_slice (l : List U8) (p : Nat) :
    DhcpDecode.w32 (l.slice p (p + 4)) 0 = DhcpDecode.w32 l p := by
  have h : l.slice p (p + 4) = (l.drop p).take 4 := by simp [List.slice]
  rw [h]
  simp only [DhcpDecode.w32, DhcpDecode.w16, List.getD_eq_getElem?_getD, List.getElem?_take,
    List.getElem?_drop]
  simp [Nat.add_assoc]

theorem w32_take (l : List U8) : DhcpDecode.w32 (l.take 4) 0 = DhcpDecode.w32 l 0 := by
  simp only [DhcpDecode.w32, DhcpDecode.w16, List.getD_eq_getElem?_getD, List.getElem?_take]
  simp

theorem word32_ofBytes (l : List U8) (hmax : l.length ≤ Usize.max) (h : 4 ≤ l.length) :
    Dhcp.word32 (ofBytes l) 0 = UInt32.ofNat (DhcpDecode.w32 l 0) := by
  have hv : (Slice.from l hmax).val = l := by simp
  have h1 := DhcpDecode.word32_wire (Slice.from l hmax) 0 (by rw [hv]; omega)
  rw [hv] at h1
  have hw : DhcpDecode.wire (Slice.from l hmax) = ofBytes l := by
    simp only [DhcpDecode.wire, hv]; rfl
  rw [hw] at h1
  exact h1

/-- A four-octet option value read as a 32-bit word: what `Client.word`
reads. -/
def wordOf (o : Option Dhcp.Bytes) : Option UInt32 :=
  o.bind fun v => if v.length = 4 then some (Dhcp.word32 v 0) else none

theorem serverId_wordOf (m : Dhcp.Message) : m.serverId = wordOf (m.opts 54) := by
  unfold Dhcp.Message.serverId Dhcp.Message.addrOpt Dhcp.Message.value wordOf
  have hk : Dhcp.kindOf 54 = some .addr := rfl
  rw [hk]
  cases m.opts 54 with
  | none => rfl
  | some v =>
    simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, Option.bind_some]
    by_cases h4 : v.length = 4 <;> simp [h4]

theorem durationOpt_wordOf (m : Dhcp.Message) (c : UInt8)
    (hk : Dhcp.kindOf c = some .duration) :
    m.durationOpt c = (wordOf (m.opts c)).map Dhcp.Duration.ofWord := by
  unfold Dhcp.Message.durationOpt Dhcp.Message.value wordOf
  rw [hk]
  cases m.opts c with
  | none => rfl
  | some v =>
    simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, Option.bind_some]
    by_cases h4 : v.length = 4 <;> simp [h4]

section Read

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- The client with only its scratch arena replaced. -/
abbrev withScratch (c : Client B M V D W S OFFERS OUT) (scr : S) : Client B M V D W S OFFERS OUT :=
  { c with arenas := { c.arenas with scratch := scr } }

theorem withScratch_twice (c : Client B M V D W S OFFERS OUT) (a b : S) :
    withScratch (withScratch c a) b = withScratch c b := rfl

/-- The client's index was built from the message `m`, whose payload reads
as `sl`, and the scratch arena holds a whole message (`dhcp::MAX_MESSAGE`
octets, `Inv.scratch_room`), so it can hold any option of it
(`Indexed.room`). -/
structure Indexed (c : Client B M V D W S OFFERS OUT) (m : Received B) (sl : Slice U8) : Prop where
  as_ref : asRef.as_ref m.payload = ok sl
  decode : dhcp.decode sl = ok (.Ok m.reading)
  build : ∃ idx0, dhcp.Index.build idx0 sl m.reading.overload = ok c.index
  scratch : ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref c.arenas.scratch = ok sc →
    65507 ≤ sc.val.length

/-- The scratch arena of an indexed message can hold the whole payload. -/
theorem Indexed.room {c : Client B M V D W S OFFERS OUT} {m : Received B} {sl : Slice U8}
    (h : Indexed asRef inst c m sl) (sc : Slice U8)
    (hsc : inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref c.arenas.scratch = ok sc) :
    sl.val.length ≤ sc.val.length := by
  obtain ⟨-, -, -, ⟨-, hmax⟩⟩ := DhcpRfc.accepted sl m.reading h.decode
  have := h.scratch sc hsc
  omega

theorem Indexed.msgOf_eq {c : Client B M V D W S OFFERS OUT} {m : Received B} {sl : Slice U8}
    (h : Indexed asRef inst c m sl) :
    ∃ rd, Dhcp.decode (ofBytes sl.val) = .ok rd ∧ msgOf asRef m = rd.msg := by
  obtain ⟨rd, hrd, -, ⟨-, -⟩⟩ := DhcpRfc.accepted sl m.reading h.decode
  refine ⟨rd, hrd, ?_⟩
  have hrd' : Dhcp.decode (ofBytes sl.val) = .ok rd := hrd
  unfold msgOf
  rw [h.as_ref]
  simp only [Result.match.ok, hrd']

theorem Indexed.with_scratch {c : Client B M V D W S OFFERS OUT} {m : Received B} {sl : Slice U8}
    (h : Indexed asRef inst c m sl) (scr : S) (sc : Slice U8)
    (hsc : inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref scr = ok sc)
    (hlen : 65507 ≤ sc.val.length) :
    Indexed asRef inst (withScratch c scr) m sl where
  as_ref := h.as_ref
  decode := h.decode
  build := h.build
  scratch := fun sc' h' => by
    have h2 : (ok sc : Result (Slice U8)) = ok sc' := hsc.symm.trans h'
    rw [Result.ok.injEq] at h2
    subst h2
    exact hlen

theorem Indexed.congr {c c' : Client B M V D W S OFFERS OUT} {m : Received B} {sl : Slice U8}
    (h : Indexed asRef inst c m sl) (hi : c'.index = c.index)
    (hs : c'.arenas.scratch = c.arenas.scratch) : Indexed asRef inst c' m sl where
  as_ref := h.as_ref
  decode := h.decode
  build := by rw [hi]; exact h.build
  scratch := by rw [hs]; exact h.scratch

/-- `Client.locate` on an indexed message: the spec's option, the scratch
arena alone replaced. -/
theorem locate_spec' (hlaw : ScratchLawful inst) {c : Client B M V D W S OFFERS OUT}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) (code : U8) :
    ∃ l scr sc, Client.locate asRef cl inst c m code = ok (l, withScratch c scr) ∧
      inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref scr = ok sc ∧
      Indexed asRef inst (withScratch c scr) m sl ∧
      match l with
      | .Absent => (msgOf asRef m).opts (ofU8 code) = none
      | .At pos n => pos.val + n.val ≤ sl.val.length ∧
          (msgOf asRef m).opts (ofU8 code) = some (ofBytes (sl.val.slice pos.val (pos.val + n.val)))
      | .Held n => n.val ≤ sc.val.length ∧
          (msgOf asRef m).opts (ofU8 code) = some (ofBytes (sc.val.take n.val))
      | .NoRoom => False := by
  obtain ⟨idx0, hidx⟩ := h.build
  obtain ⟨rl⟩ :=
    DhcpEngineClient.locate_spec asRef cl inst c m sl code h.as_ref h.decode idx0 hidx hlaw
      (h.room asRef inst)
  obtain ⟨sc0, -, hr0, ⟨-, -⟩⟩ := hlaw c.arenas.scratch
  have hlen : 65507 ≤ rl.scratch_slice.val.length := by
    rw [rl.scratch_len sc0 hr0]; exact h.scratch sc0 hr0
  obtain ⟨rd', hrd', hmsg⟩ := h.msgOf_eq asRef inst
  rw [rl.decode_ok, Except.ok.injEq] at hrd'
  subst hrd'
  refine ⟨rl.located, rl.scratch', rl.scratch_slice, ⟨rl.result, rl.scratch_ref,
    h.with_scratch asRef inst rl.scratch' rl.scratch_slice rl.scratch_ref hlen, ?_⟩⟩
  rw [hmsg]
  exact rl.matches_opt

/-- `Client.word`: the option's four octets as a word (`wordOf`), the
scratch arena alone replaced. -/
theorem word_spec (hlaw : ScratchLawful inst) {c : Client B M V D W S OFFERS OUT}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) (code : U8) :
    ∃ r scr, Client.word asRef cl inst c m code = ok (r, withScratch c scr) ∧
      Indexed asRef inst (withScratch c scr) m sl ∧
      r.map ofU32 = wordOf ((msgOf asRef m).opts (ofU8 code)) := by
  obtain ⟨l, scr, sc, ⟨hloc, hsc, hix, hmatch⟩⟩ := locate_spec' asRef cl inst hlaw h code
  have hrun := DhcpEffect.word_effect asRef cl inst c m code
  cases l with
  | Absent =>
    exact ⟨none, scr, (hrun _).mpr (.absent hloc), ⟨hix, by rw [hmatch]; rfl⟩⟩
  | At pos n =>
    obtain ⟨hle, hopt⟩ := hmatch
    by_cases hn : n.val = 4
    · have hp : pos.val + 3 < sl.val.length := by omega
      obtain ⟨w, hw, hwv⟩ := DhcpEngineValues.values_be32_spec sl pos hp
      refine ⟨some w, scr, (hrun _).mpr (.at_word hloc hn h.as_ref hw), ⟨hix, ?_⟩⟩
      · rw [hopt, hn]
        have hlen : (sl.val.slice pos.val (pos.val + 4)).length = 4 :=
          by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega
        have hmax : (sl.val.slice pos.val (pos.val + 4)).length ≤ Usize.max := by
          rw [hlen]; scalar_tac
        simp only [wordOf, Option.bind_some, List.length_map, hlen, ↓reduceIte, Option.map_some]
        rw [word32_ofBytes _ hmax (by omega), w32_slice, ← hwv]
    · refine ⟨none, scr, (hrun _).mpr (.at_other hloc hn), ⟨hix, ?_⟩⟩
      · rw [hopt]
        have hlen := DhcpValues.slice_length sl.val pos.val (pos.val + n.val) hle
        simp only [wordOf, Option.bind_some, List.length_map, hlen, Nat.add_sub_cancel_left]
        simp [hn]
  | Held n =>
    obtain ⟨hle, hopt⟩ := hmatch
    by_cases hn : n.val = 4
    · have hp : (0#usize).val + 3 < sc.val.length := by simp; omega
      obtain ⟨w, hw, hwv⟩ := DhcpEngineValues.values_be32_spec sc 0#usize hp
      refine ⟨some w, scr, (hrun _).mpr (.held_word hloc hn hsc hw), ⟨hix, ?_⟩⟩
      · rw [hopt, hn]
        have hlen : (sc.val.take 4).length = 4 := by simp; omega
        have hmax : (sc.val.take 4).length ≤ Usize.max := by rw [hlen]; scalar_tac
        simp only [wordOf, Option.bind_some, List.length_map, hlen, ↓reduceIte, Option.map_some]
        rw [word32_ofBytes _ hmax (by omega), w32_take]
        show some (UInt32.ofNat w.val) = _
        rw [hwv]
        rfl
    · refine ⟨none, scr, (hrun _).mpr (.held_other hloc hn), ⟨hix, ?_⟩⟩
      · rw [hopt]
        have hmin : min n.val sc.val.length = n.val := Nat.min_eq_left hle
        simp [wordOf, hmin, hn]
  | NoRoom => exact absurd hmatch id

/-- `Client.duration_option`: the option as a duration. -/
theorem duration_option_spec (hlaw : ScratchLawful inst) {c : Client B M V D W S OFFERS OUT}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) (code : U8) :
    ∃ r scr, Client.duration_option asRef cl inst c m code = ok (r, withScratch c scr) ∧
      Indexed asRef inst (withScratch c scr) m sl ∧
      r.map DhcpEngineValues.specDuration =
        (wordOf ((msgOf asRef m).opts (ofU8 code))).map Dhcp.Duration.ofWord := by
  obtain ⟨r, scr, hw, ⟨hix, hr⟩⟩ := word_spec asRef cl inst hlaw h code
  have hrun := DhcpEffect.duration_option_effect asRef cl inst c m code
  cases r with
  | none =>
    refine ⟨none, scr, (hrun _).mpr (.absent hw), ⟨hix, ?_⟩⟩
    rw [← hr]; rfl
  | some w =>
    obtain ⟨d, hd, hdv⟩ := DhcpEngineValues.duration_of_spec w
    refine ⟨some d, scr, (hrun _).mpr (.read hw hd), ⟨hix, ?_⟩⟩
    rw [← hr]
    simp only [Option.map_some, hdv]

/-- A joined option value of a message is no longer than three times the
message (its options, 'file' and 'sname' areas). -/
theorem collect_instsR_le (sl : Slice U8) (ov : Option Dhcp.Overload) (k : UInt8) :
    ((Dhcp.collect (DhcpDecode.instsR (DhcpDecode.wire sl) ov) k).getD []).length ≤
      3 * sl.val.length := by
  have hw : (DhcpDecode.wire sl).length = sl.val.length := DhcpDecode.wire_length sl
  have hpart : ∀ (b : Bool) (a : Dhcp.Bytes), a.length ≤ sl.val.length →
      ((Dhcp.collect (if b then (Dhcp.scan a).insts else []) k).getD []).length ≤
        sl.val.length := by
    intro b a ha
    cases b
    · simp [Dhcp.collect]
    · have := DhcpValues.collect_length k _ a (le_refl _)
      simp only [↓reduceIte]
      omega
  have h1 := DhcpValues.collect_length k _
    ((DhcpDecode.wire sl).drop (Dhcp.optionsOffset + 4)) (le_refl _)
  have h1' : ((DhcpDecode.wire sl).drop (Dhcp.optionsOffset + 4)).length ≤ sl.val.length := by
    rw [List.length_drop]; omega
  have h2 := hpart (Dhcp.usesFile ov) (Dhcp.slice (DhcpDecode.wire sl) Dhcp.fileOffset 128) (by
    unfold Dhcp.slice; simp only [List.length_take, List.length_drop]; omega)
  have h3 := hpart (Dhcp.usesSname ov) (Dhcp.slice (DhcpDecode.wire sl) Dhcp.snameOffset 64) (by
    unfold Dhcp.slice; simp only [List.length_take, List.length_drop]; omega)
  unfold DhcpDecode.instsR
  rw [DhcpSpecFacts.collect_append, DhcpSpecFacts.collect_append, DhcpSpecFacts.joinO_getD,
    DhcpSpecFacts.joinO_getD]
  simp only [List.length_append]
  omega

/-- The spec's validity of an option value of `code` (`values.valid`). -/
def validOf (code : U8) (v : Dhcp.Bytes) : Bool :=
  (Dhcp.isConfigParam (ofU8 code) && (ofU8 code != 58) && (ofU8 code != 59)) &&
    ((Dhcp.kindOf (ofU8 code)).bind fun k => k.decode v).isSome

/-- `Client.parameter`: whether the message carries a valid configuration
parameter `code`. -/
theorem parameter_spec (hlaw : ScratchLawful inst) {c : Client B M V D W S OFFERS OUT}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) (code : U8) :
    ∃ b scr, Client.parameter asRef cl inst c m code = ok (b, withScratch c scr) ∧
      Indexed asRef inst (withScratch c scr) m sl ∧
      b = ((msgOf asRef m).opts (ofU8 code)).any (validOf code) := by
  obtain ⟨idx0, hidx⟩ := h.build
  obtain ⟨sc, back, hr, ⟨hm, hback⟩⟩ := hlaw c.arenas.scratch
  have hroom : sl.val.length ≤ sc.val.length := h.room asRef inst sc hr
  have hfloor : 65507 ≤ sc.val.length := h.scratch sc hr
  obtain ⟨rd, idx', r, ⟨out', hrd, hb, ⟨hhas, hlo, hmatch⟩⟩⟩ :=
    DhcpRfc.locate_rfc sl sc m.reading idx0 code h.decode hroom
  rw [hidx, Result.ok.injEq] at hb
  subst hb
  obtain ⟨rd', hrd', hmsg⟩ := h.msgOf_eq asRef inst
  have hrd2 : Dhcp.decode (ofBytes sl.val) = .ok rd := hrd
  rw [hrd2, Except.ok.injEq] at hrd'
  subst hrd'
  obtain ⟨rd2, -, -, ⟨h240, hmax⟩⟩ := DhcpRfc.accepted sl m.reading h.decode
  obtain ⟨idx2, hb2, hix2⟩ := DhcpIndex.build_spec idx0 sl m.reading.overload h240 hmax
  rw [hidx, Result.ok.injEq] at hb2
  subst hb2
  obtain ⟨r2, out2, hlo2, ⟨hlen2, hv2⟩⟩ :=
    DhcpIndex.locate_spec sl m.reading.overload c.index code sc h240 hroom hix2
  rw [hlo, Result.ok.injEq, Prod.mk.injEq] at hlo2
  obtain ⟨rfl, rfl⟩ := hlo2
  have hout : Slice.length out' = Slice.length sc := by simp [Slice.length, hlen2]
  have hsc' := hback out' hout
  have hix : Indexed asRef inst (withScratch c (back out')) m sl :=
    h.with_scratch asRef inst (back out') out' hsc' (by omega)
  have hcode : values.configuration_code code =
      ok (Dhcp.isConfigParam (ofU8 code) && (ofU8 code != 58) && (ofU8 code != 59)) :=
    DhcpEngineValues.configuration_code_spec code
  rw [hmsg]
  have hrun : ∀ {b : Bool} {sc₁ : Slice U8},
      parameter_in asRef c.index sc m code = ok (b, sc₁) →
      Client.parameter asRef cl inst c m code = ok (b, withScratch c (back sc₁)) :=
    fun hp => (DhcpEffect.parameter_effect asRef cl inst c m code _).mpr (.run hm hp)
  have hin := DhcpEffect.parameter_in_effect asRef c.index sc m code
  cases hcfg : (Dhcp.isConfigParam (ofU8 code) && (ofU8 code != 58) && (ofU8 code != 59)) with
  | false =>
    rw [hcfg] at hcode
    refine ⟨false, back sc, hrun ((hin _).mpr (.not_config hcode)),
      ⟨h.with_scratch asRef inst (back sc) sc (hback sc rfl) hfloor, ?_⟩⟩
    cases rd.msg.opts (ofU8 code) <;> simp [validOf, hcfg]
  | true =>
    rw [hcfg] at hcode
    cases hopt : rd.msg.opts ⟨code.bv⟩ with
    | none =>
      have hopt' : rd.msg.opts (ofU8 code) = none := hopt
      rw [hopt] at hhas
      refine ⟨false, back sc, hrun ((hin _).mpr (.not_held hcode hhas)),
        ⟨h.with_scratch asRef inst (back sc) sc (hback sc rfl) hfloor, ?_⟩⟩
      rfl
    | some v =>
      have hopt' : rd.msg.opts (ofU8 code) = some v := hopt
      rw [hopt] at hmatch hhas
      cases r with
      | Absent => exact absurd hmatch (by simp)
      | NoRoom => exact absurd hmatch id
      | At pos n =>
        obtain ⟨hle, hv⟩ := hmatch
        rw [Option.some.injEq] at hv
        obtain ⟨e, he, hev⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := n) (by scalar_tac))
        obtain ⟨s, hs, hsv, -⟩ := Library.ok_of_spec
          (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := pos, «end» := e } sl
            (by change pos.val ≤ e.val; omega) (by change e.val ≤ sl.val.length; omega))
        have hslen : s.val.length ≤ 65507 := by
          rw [hsv]
          simp only [List.slice, List.length_take, List.length_drop]
          omega
        refine ⟨_, back out', hrun ((hin _).mpr (.at_ hcode hhas h.as_ref hlo he
          (by simp only [Slice.index_SliceIndexRangeUsizeSliceInst]; exact hs)
          (DhcpEngineValues.values_valid_spec_dhcp code _ hslen))), ⟨hix, ?_⟩⟩
        have hee : e.val = pos.val + n.val := hev
        rw [hee] at hsv
        rw [hv, hsv]
        rfl
      | Held n =>
        obtain ⟨hle, hv⟩ := hmatch
        rw [Option.some.injEq] at hv
        obtain ⟨s, hs, hsv, hsl⟩ := Library.ok_of_spec
          (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } out'
            (by change n.val ≤ out'.val.length; omega))
        obtain ⟨-, hc2⟩ := hv2
        have hn3 : n.val ≤ 3 * sl.val.length := by
          have hb := collect_instsR_le sl (DhcpDecode.ovOf m.reading.overload) (DhcpRead.ofW code)
          rw [hc2] at hb
          simp only [Option.getD_some, List.length_map, List.length_take] at hb
          omega
        have hsn : s.val.length = n.val := hsl
        refine ⟨_, back out', hrun ((hin _).mpr (.held hcode hhas h.as_ref hlo
          (by simp only [Slice.index_SliceIndexRangeToUsizeSliceInst]; exact hs)
          (DhcpEngineValues.values_valid_spec code _ (by rw [hsn]; scalar_tac)))), ⟨hix, ?_⟩⟩
        have htake : out'.val.slice 0 n.val = out'.val.take n.val := by simp [List.slice]
        rw [hv, hsv, htake]
        rfl

theorem addrOpt1_wordOf (m : Dhcp.Message) :
    m.addrOpt 1 = (m.opts 1).bind fun v =>
      if validOf 1#u8 v then wordOf (some v) else none := by
  unfold Dhcp.Message.addrOpt Dhcp.Message.value wordOf validOf
  have hk : Dhcp.kindOf 1 = some .subnetMask := rfl
  have h1 : ofU8 1#u8 = 1 := rfl
  have hc : Dhcp.isConfigParam 1 = true := rfl
  rw [h1, hk, hc]
  cases m.opts 1 with
  | none => rfl
  | some v =>
    simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, Option.bind_some]
    by_cases h4 : v.length = 4
    · simp only [h4]
      split_ifs <;> simp_all
    · simp [h4]

/-- `Client.received_mask`: the message's subnet mask (`Dhcp.Message.addrOpt 1`). -/
theorem received_mask_spec (hlaw : ScratchLawful inst) {c : Client B M V D W S OFFERS OUT}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) :
    ∃ r scr, Client.received_mask asRef cl inst c m = ok (r, withScratch c scr) ∧
      Indexed asRef inst (withScratch c scr) m sl ∧
      r.map (fun x => UInt32.ofNat x.val) = (msgOf asRef m).addrOpt 1 := by
  obtain ⟨b, scr, hp, ⟨hix, hb⟩⟩ := parameter_spec asRef cl inst hlaw h 1#u8
  have h1 : ofU8 1#u8 = 1 := rfl
  rw [h1] at hb
  have hrun := DhcpEffect.received_mask_effect asRef cl inst c m
  rw [addrOpt1_wordOf]
  cases hopt : (msgOf asRef m).opts 1 with
  | none =>
    rw [hopt] at hb
    simp only [Option.any_none] at hb
    subst hb
    exact ⟨none, scr, (hrun _).mpr (.invalid hp), ⟨hix, rfl⟩⟩
  | some v =>
    rw [hopt] at hb
    simp only [Option.any_some] at hb
    cases hv : validOf 1#u8 v with
    | false =>
      rw [hv] at hb; subst hb
      exact ⟨none, scr, (hrun _).mpr (.invalid hp), ⟨hix, by simp [hv]⟩⟩
    | true =>
      rw [hv] at hb; subst hb
      obtain ⟨r, scr2, hw, ⟨hix2, hr⟩⟩ := word_spec asRef cl inst hlaw hix 1#u8
      refine ⟨r, scr2, ?_, ⟨hix2, ?_⟩⟩
      · exact (hrun _).mpr (.read hp hw)
      · rw [h1, hopt] at hr
        simp only [Option.bind_some, hv, ↓reduceIte]
        exact hr

/-- `Client.facts`: the option values of the decoded message
(`DhcpEngineValues.FactsMatch`), the scratch arena alone replaced. -/
theorem facts_spec (hlaw : ScratchLawful inst) {c : Client B M V D W S OFFERS OUT}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) :
    ∃ f scr, Client.facts asRef cl inst c m = ok (f, withScratch c scr) ∧
      Indexed asRef inst (withScratch c scr) m sl ∧
      DhcpEngineValues.FactsMatch f (msgOf asRef m) := by
  obtain ⟨o, s1, h1, ⟨hx1, ho⟩⟩ := word_spec asRef cl inst hlaw h 54#u8
  obtain ⟨o1, s2, h2, ⟨hx2, ho1⟩⟩ := duration_option_spec asRef cl inst hlaw hx1 51#u8
  obtain ⟨o2, s3, h3, ⟨hx3, ho2⟩⟩ := duration_option_spec asRef cl inst hlaw hx2 58#u8
  obtain ⟨o3, s4, h4, ⟨hx4, ho3⟩⟩ := duration_option_spec asRef cl inst hlaw hx3 59#u8
  obtain ⟨o4, s5, h5, ⟨hx5, ho4⟩⟩ := received_mask_spec asRef cl inst hlaw hx4
  rw [withScratch_twice] at h2 hx2 h3 hx3 h4 hx4 h5 hx5
  rw [withScratch_twice] at h3 hx3 h4 hx4 h5 hx5
  rw [withScratch_twice] at h4 hx4 h5 hx5
  rw [withScratch_twice] at h5 hx5
  refine ⟨{ server_id := o, lease_time := o1, renewal := o2, rebinding := o3, mask := o4 }, s5,
    (DhcpEffect.facts_effect asRef cl inst c m _).mpr (.run h1 h2 h3 h4 h5), ⟨hx5, ?facts⟩⟩
  case facts =>
    exact {
      server_id := by rw [serverId_wordOf]; exact ho
      lease_time := by rw [durationOpt_wordOf _ _ rfl]; exact ho1
      renewal := by rw [durationOpt_wordOf _ _ rfl]; exact ho2
      rebinding := by rw [durationOpt_wordOf _ _ rfl]; exact ho3
      mask := ho4 }

end Read

end DhcpClientRecv
