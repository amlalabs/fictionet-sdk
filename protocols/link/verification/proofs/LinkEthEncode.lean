import LinkEthDecode
import Records.EthernetEmit

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire CodecMeaning LinkEthDecode

namespace LinkEthEncode

local notation "HL" =>
  ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw
local notation "TL" =>
  ethernet.Tag.Insts.Fictionet_codecLayoutLayoutATagFlawRecordTagFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw

abbrev PutHeader := parse.Seq (emit.PutArray 6#usize)
  (parse.Seq (emit.PutArray 6#usize) (emit.PutUint parse.Be 2#usize))
abbrev PutTag := parse.Seq (emit.PutUint parse.Be 2#usize) (emit.PutUint parse.Be 2#usize)
abbrev PutData := parse.Seq emit.PutBytes emit.PutBytes
abbrev PutPlain := parse.Seq PutHeader PutData
abbrev PutTagged := parse.Seq PutHeader (parse.Seq PutTag PutData)

def dataEmitter := parse.Seq.Insts.Fictionet_codecEmitEmit
  emit.PutBytes.Insts.Fictionet_codecEmitEmit emit.PutBytes.Insts.Fictionet_codecEmitEmit
def plainEmitter := parse.Seq.Insts.Fictionet_codecEmitEmit (HL).emitEmitInst dataEmitter
def taggedEmitter := parse.Seq.Insts.Fictionet_codecEmitEmit (HL).emitEmitInst
  (parse.Seq.Insts.Fictionet_codecEmitEmit (TL).emitEmitInst dataEmitter)
def frameEmitter := ethernet.FrameEmitter.Insts.Fictionet_codecEmitEmit

def EmitterBytes : ethernet.FrameEmitter → Bytes → Prop
  | .Plain e, W => Writes plainEmitter e W
  | .Tagged e, W => Writes taggedEmitter e W

theorem emitter_spec (e : ethernet.FrameEmitter) (W : Bytes) (h : EmitterBytes e W) :
    Writes frameEmitter e W := by
  apply writes_of_step EmitterBytes _ h
  intro e W h out
  cases e with
  | Plain e =>
    obtain ⟨n, done, e', out', he, hn, ho, hd, hw⟩ := Writes.step h out
    dsimp only [plainEmitter, dataEmitter] at he
    exact ⟨n, done, .Plain e', out', by
      simp [frameEmitter, ethernet.FrameEmitter.Insts.Fictionet_codecEmitEmit.emit, he, bind_ok],
      hn, ho, hd, hw⟩
  | Tagged e =>
    obtain ⟨n, done, e', out', he, hn, ho, hd, hw⟩ := Writes.step h out
    dsimp only [taggedEmitter, dataEmitter] at he
    exact ⟨n, done, .Tagged e', out', by
      simp [frameEmitter, ethernet.FrameEmitter.Insts.Fictionet_codecEmitEmit.emit, he, bind_ok],
      hn, ho, hd, hw⟩

def requestOf (r : ethernet.Request) : Link.Eth.Request :=
  ⟨mac r.destination, mac r.source, r.tag.map tci,
    match r.body with
    | .Typed k => .typed k.val (r.data.val.map Link.ofWire)
    | .Llc => .llc (r.data.val.map Link.ofWire)⟩

def width (r : ethernet.Request) : Nat := if r.tag.isSome then 18 else 14

def lengthType (r : ethernet.Request) : U16 :=
  match r.body with
  | .Typed k => k
  | .Llc => UScalar.cast .U16 (Slice.len r.data)

def TagValid : Option U16 → Prop
  | none => True
  | some c => c &&& 4095#u16 ≠ 4095#u16

instance (t : Option U16) : Decidable (TagValid t) := by
  cases t <;> unfold TagValid <;> infer_instance

def ClientValid (c : ethernet.Client) (tagged : Bool) (n : Usize) : Prop :=
  match c with
  | .Typed k => 1536 ≤ k.val ∧ (tagged = false → k.val ≠ 33024)
  | .Llc => n.val ≤ 1500

instance (c : ethernet.Client) (t : Bool) (n : Usize) : Decidable (ClientValid c t n) := by
  cases c <;> unfold ClientValid <;> infer_instance

def Valid (r : ethernet.Request) : Prop :=
  (r.source.val.getD 0 0#u8).val % 2 = 0 ∧ TagValid r.tag ∧
  r.data.val.length + width r ≤ 1996 ∧ ClientValid r.body r.tag.isSome (Slice.len r.data)

instance (r : ethernet.Request) : Decidable (Valid r) := by
  unfold Valid
  infer_instance

def scalarWidth (t : Option U16) : Usize := if t.isSome then 18#usize else 14#usize

theorem scalar_width_val (r : ethernet.Request) : (scalarWidth r.tag).val = width r := by
  cases h : r.tag <;> simp [scalarWidth, width, h]

theorem frame_width_spec (t : Option U16) :
    ethernet.frame_width t = ok (if TagValid t then some (scalarWidth t) else none) := by
  cases t with
  | none => rfl
  | some c => by_cases h : c &&& 4095#u16 = 4095#u16 <;>
      simp [ethernet.frame_width, TagValid, scalarWidth, h, lift, bind_ok]

def bodyType (c : ethernet.Client) (n : Usize) : U16 :=
  match c with | .Typed k => k | .Llc => UScalar.cast .U16 n

theorem client_type_spec (c : ethernet.Client) (tagged : Bool) (n : Usize) :
    ethernet.client_type c tagged n = ok (if ClientValid c tagged n then some (bodyType c n) else none) := by
  cases c with
  | Typed k =>
    cases tagged <;> by_cases h : k.val < 1536
    all_goals simp only [ethernet.client_type, ClientValid, bodyType]
    all_goals first
      | (have h' : k < 1536#u16 := h; simp [h', h])
      | (have h' : ¬k < 1536#u16 := h
         by_cases ht : k = 33024#u16
         · simp [ht]
         · have htv : k.val ≠ 33024 := fun he => ht (UScalar.eq_of_val_eq he)
           simp [h', h, ht, htv])
  | Llc =>
    by_cases h : 1500 < n.val
    · simp [ethernet.client_type, ClientValid, h, show n > 1500#usize from h]
    · simp [ethernet.client_type, ClientValid, bodyType, h, show ¬ n > 1500#usize from h, lift, bind_ok]

def metadata (r : ethernet.Request) : ethernet.Encoding :=
  { header := ⟨r.destination, r.source, if r.tag.isSome then 33024#u16 else lengthType r⟩
    tag := r.tag.map (fun c => ⟨c, lengthType r⟩)
    padding := UScalar.ofNatCore (60 - (width r + r.data.val.length)) (by
      have hm : 60 < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
      omega) }

theorem minimum_padding_spec (frame_end : Usize) :
    ethernet.minimum_padding frame_end =
      (if frame_end < 60#usize then 60#usize - frame_end else ok 0#usize) := by
  unfold ethernet.minimum_padding
  split <;> rfl

theorem outer_type_spec (tagged : Bool) (length_type : U16) :
    ethernet.outer_type tagged length_type = ok (if tagged then 33024#u16 else length_type) := by
  cases tagged <;> rfl

theorem prepare_refines (r : ethernet.Request) :
    ethernet.prepare r = ok (if Valid r then some (metadata r) else none) := by
  have hslen : r.source.val.length = 6 := r.source.property
  have hidx : Array.index_usize r.source 0#usize = ok (r.source.val.getD 0 0#u8) := by
    simp [Array.index_usize, Array.getElem?_Usize_eq, List.getD_eq_getElem?_getD]
  have hsrc : (r.source.val.getD 0 0#u8) &&& 1#u8 = 0#u8 ↔
      (r.source.val.getD 0 0#u8).val % 2 = 0 := by
    rw [UScalar.eq_equiv, UScalar.val_and]
    simp [Nat.and_one_is_mod]
  simp only [ethernet.prepare, hidx, minimum_padding_spec, outer_type_spec, lift, bind_ok]
  by_cases hsource : (r.source.val.getD 0 0#u8).val % 2 = 0
  · have hs := hsrc.mpr hsource
    simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, frame_width_spec]
    by_cases ht : TagValid r.tag
    · simp only [ht, ↓reduceIte, bind_ok]
      have htagged : decide (scalarWidth r.tag = 18#usize) = r.tag.isSome := by
        cases r.tag <;> simp [scalarWidth]
      simp only [htagged, client_type_spec]
      by_cases hb : ClientValid r.body r.tag.isSome (Slice.len r.data)
      · simp only [hb, ↓reduceIte, bind_ok]
        have hw := scalar_width_val r
        have hwidth : 14 ≤ width r ∧ width r ≤ 18 := by cases h : r.tag <;> simp [width, h]
        obtain ⟨cap, hcap, hcapv⟩ := Library.ok_of_spec (Usize.sub_spec
          (x := 1996#usize) (y := scalarWidth r.tag) (by scalar_tac))
        simp only [hcap, bind_ok]
        by_cases hc : Slice.len r.data > cap
        · have hv : ¬Valid r := by
            intro hv
            have := hv.2.2.1
            scalar_tac
          simp [hc, hv]
        · have hv : Valid r := by
            refine ⟨hsource, ht, ?_, hb⟩
            scalar_tac
          simp only [hc, ↓reduceIte, hv]
          obtain ⟨fin, hfin, hfinv⟩ := Library.ok_of_spec (Usize.add_spec
            (x := scalarWidth r.tag) (y := Slice.len r.data) (by scalar_tac))
          simp only [hfin, bind_ok]
          by_cases hp : fin < 60#usize
          · obtain ⟨pad, hpad, hpadv⟩ := Library.ok_of_spec (Usize.sub_spec
              (x := 60#usize) (y := fin) (by scalar_tac))
            simp only [hp, ↓reduceIte, hpad, bind_ok]
            have he : pad = (metadata r).padding := by
              apply UScalar.eq_of_val_eq
              simp only [metadata, UScalar.ofNatCore_val_eq]
              scalar_tac
            rw [he]
            simp only [metadata, lengthType, bodyType]
            cases r.tag <;> rfl
          · simp only [hp, ↓reduceIte, bind_ok]
            have he : 0#usize = (metadata r).padding := by
              apply UScalar.eq_of_val_eq
              simp only [metadata, UScalar.ofNatCore_val_eq]
              scalar_tac
            rw [he]
            simp only [metadata, lengthType, bodyType]
            cases r.tag <;> rfl
      · have hv : ¬Valid r := fun h => hb h.2.2.2
        simp [hb, hv]
    · have hv : ¬Valid r := fun h => ht h.2.1
      simp [ht, hv]
  · have hsne : ((r.source.val.getD 0 0#u8) &&& 1#u8 != 0#u8) = true :=
      bne_iff_ne.mpr (fun h => hsource (hsrc.mp h))
    have hv : ¬Valid r := fun h => hsource h.1
    simp only [hsne, ↓reduceIte, hv]

#print axioms prepare_refines

def encodingBytes (r : ethernet.Request) (m : ethernet.Encoding) : Bytes :=
  Ethernet.headerBytes m.header ++ ((m.tag.map LinkEthTag.tagBytes).getD [] ++
    (r.data.val ++ List.replicate m.padding.val 0#u8))

theorem encode_prepared (r : ethernet.Request) (m : ethernet.Encoding)
    (hp : ethernet.prepare r = ok (some m)) (hbound : m.padding.val ≤ 46) :
    ∃ e, ethernet.encode r = ok (some e) ∧ Writes frameEmitter e (encodingBytes r m) := by
  let pad := Slice.from (List.replicate m.padding.val 0#u8) (by
    have hm : 46 ≤ Usize.max := by scalar_tac
    simp; omega)
  have hpad : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) ethernet.PAD ⟨m.padding⟩ = ok pad := by
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index, ethernet.PAD, Array.to_slice,
      Array.repeat_val, Slice.from_val, show (46#usize).val = 46 from by scalar_tac]
    simp only [show m.padding ≤ (Slice.from (List.replicate 46 0#u8) (by scalar_tac)).length from by simpa,
      ↓reduceIte, List.slice, List.drop_zero, Nat.sub_zero, List.take_replicate,
      Nat.min_eq_left hbound, pad]
  obtain ⟨first, hfirst, hwfirst⟩ := Ethernet.header_emitter m.header (Array.to_slice (Std.Array.empty U8))
  have hfirst' : ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw.emitter
      m.header (Array.to_slice (Std.Array.empty U8)) = ok (.Ok first) := hfirst
  let data : emit.PutBytes := ⟨r.data⟩
  let padding : emit.PutBytes := ⟨pad⟩
  let tail : PutData := ⟨data, padding, false, false, false⟩
  have htail : parse.Seq.new data padding = ok tail := rfl
  have hwdata := putBytes_writes r.data data rfl
  have hwpad := putBytes_writes pad padding rfl
  have hwtail := seq_writes _ _ hwdata hwpad tail htail
  simp only [ethernet.encode, hp, bind_ok,
    show emit.PutBytes.new r.data = ok data from rfl, hpad,
    show emit.PutBytes.new pad = ok padding from rfl, htail, lift, hfirst']
  cases ht : m.tag with
  | none =>
    let all : PutPlain := ⟨first, tail, false, false, false⟩
    have hall : parse.Seq.new first tail = ok all := rfl
    refine ⟨.Plain all, by simp [hall], emitter_spec _ _ ?_⟩
    have hw := seq_writes _ _ hwfirst hwtail all hall
    simpa [EmitterBytes, encodingBytes, ht, pad, plainEmitter, dataEmitter] using hw
  | some extra =>
    obtain ⟨second, hsecond, hwsecond⟩ := LinkEthTag.tag_emitter extra (Array.to_slice (Std.Array.empty U8))
    have hsecond' : ethernet.Tag.Insts.Fictionet_codecLayoutLayoutATagFlawRecordTagFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.emitter
        extra (Array.to_slice (Std.Array.empty U8)) = ok (.Ok second) := hsecond
    let tagged : parse.Seq PutTag PutData := ⟨second, tail, false, false, false⟩
    have htagged : parse.Seq.new second tail = ok tagged := rfl
    let all : PutTagged := ⟨first, tagged, false, false, false⟩
    have hall : parse.Seq.new first tagged = ok all := rfl
    refine ⟨.Tagged all, by simp [hsecond', htagged, hall], emitter_spec _ _ ?_⟩
    have hw := seq_writes _ _ hwfirst (seq_writes _ _ hwsecond hwtail tagged htagged) all hall
    simpa [EmitterBytes, encodingBytes, ht, pad, taggedEmitter, dataEmitter] using hw

#print axioms encode_prepared

theorem mac_list (a : Array U8 6#usize) : (mac a).toList = a.val.map Link.ofWire := by
  apply List.ext_getElem (by simp [mac, a.property])
  intro i hi hi'
  simp [mac, List.getD_eq_getElem?_getD]

theorem tci_number (v : U16) : (tci v).pcp.val * 8192 +
    (if (tci v).dei then 4096 else 0) + (tci v).vid.val = v.val := by
  have hv : v.val < 65536 := v.hmax
  have h16 : v.val / 256 / 16 = v.val / 4096 := by omega
  have h32 : v.val / 256 / 32 = v.val / 8192 := by omega
  by_cases h : v.val / 4096 % 2 = 1 <;>
    simp only [tci, Link.Eth.tciOf, h16, h32, beq_iff_eq, h, ↓reduceIte] <;> omega

theorem tci_bytes (v : U16) : (Link.Eth.tciBytes (tci v)).map Link.toWire = beBytes 2 v.val := by
  simp [Link.Eth.tciBytes, tci_number, Link.u16, List.map_map, Function.comp_def]

theorem header_length (r : ethernet.Request) : (Link.Eth.header (requestOf r)).length = width r := by
  cases ht : r.tag <;> cases hb : r.body <;>
    simp [Link.Eth.header, requestOf, ht, hb, mac_list, width, Link.u16, Link.Eth.tciBytes,
      beBytes, r.destination.property, r.source.property]

theorem data_eq (r : ethernet.Request) : (requestOf r).body.data = r.data.val.map Link.ofWire := by
  cases h : r.body <;> simp [requestOf, h, Link.Eth.Client.data]

theorem source_valid (r : ethernet.Request) : Link.Eth.isGroup (requestOf r).src = false ↔
    (r.source.val.getD 0 0#u8).val % 2 = 0 := by
  simp only [requestOf, Link.Eth.isGroup, mac, Vector.getElem_ofFn, LinkWire.ofWire_nat,
    beq_eq_false_iff_ne]
  omega

def canonical (r : ethernet.Request) : Link.Bytes :=
  Link.Eth.header (requestOf r) ++ (requestOf r).body.data ++
    List.replicate (60 - (width r + r.data.val.length)) 0

theorem canonical_encodes (r : ethernet.Request) (hv : Valid r) :
    Link.Eth.Encodes (requestOf r) (canonical r) := by
  refine ⟨(source_valid r).mpr hv.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [header_length, data_eq, List.length_map]
    simp only [Link.Eth.FrameLimit.withoutFcs]
    have hh := hv.2.2.1
    omega
  · intro d hd
    cases hb : r.body with
    | Typed k => simp [requestOf, hb] at hd
    | Llc =>
      have hl := hv.2.2.2
      simp only [ClientValid, hb, Slice.len_val] at hl
      have hd' : r.data.val.map Link.ofWire = d := by simpa [requestOf, hb] using hd
      rw [← hd']
      simpa [Link.Eth.maxClientData] using hl
  · intro et d hd
    cases hb : r.body with
    | Typed k =>
      have hk := hv.2.2.2
      simp only [ClientValid, hb] at hk
      have he : et = k.val := by simpa [requestOf, hb, Link.Eth.Client.lengthType] using (congrArg Link.Eth.Client.lengthType hd).symm
      rw [he]
      exact ⟨hk.1, k.hmax⟩
    | Llc => simp [requestOf, hb] at hd
  · intro ht d hd
    have ht' : r.tag = none := by cases h : r.tag <;> simp [requestOf, h] at ht ⊢
    cases hb : r.body with
    | Typed k =>
      have hk := hv.2.2.2
      simp only [ClientValid, hb, ht', Option.isSome_none, true_implies] at hk
      have he : k.val = 33024 := by simpa [requestOf, hb, Link.Eth.tpidCTag, Link.Eth.Client.lengthType] using congrArg Link.Eth.Client.lengthType hd
      exact hk.2 he
    | Llc => simp [requestOf, hb] at hd
  · intro t ht
    cases hc : r.tag with
    | none => simp [requestOf, hc] at ht
    | some c =>
      have htc : tci c = t := by simpa [requestOf, hc] using ht
      rw [← htc]
      exact (reserved_vid c).not.mp (by simpa only [TagValid, hc] using hv.2.1)
  · refine ⟨_, ?_, rfl⟩
    rw [data_eq, List.length_map, List.length_replicate]
    have hw : (if (requestOf r).tag.isSome then 18 else 14) = width r := by
      cases ht : r.tag <;> simp [requestOf, width, ht]
    rw [hw]
    unfold Link.Eth.padLengthOk Link.Eth.minFrameNoFcs
    omega

theorem valid_iff (r : ethernet.Request) : Valid r ↔ ∃ b, Link.Eth.Encodes (requestOf r) b := by
  constructor
  · intro hv
    exact ⟨canonical r, canonical_encodes r hv⟩
  · rintro ⟨b, hs, hlen, hllc, htype, hout, hvid, hpad⟩
    refine ⟨(source_valid r).mp hs, ?_, ?_, ?_⟩
    · cases hc : r.tag with
      | none => trivial
      | some c =>
        apply (reserved_vid c).not.mpr
        exact hvid (tci c) (by simp [requestOf, hc])
    · rw [header_length, data_eq, List.length_map] at hlen
      simp only [Link.Eth.FrameLimit.withoutFcs] at hlen
      omega
    · cases hb : r.body with
      | Typed k =>
        have hk := htype k.val (r.data.val.map Link.ofWire) (by simp [requestOf, hb])
        refine ⟨hk.1, ?_⟩
        intro ht he
        have ht' : (requestOf r).tag = none := by cases hc : r.tag <;> simp_all [requestOf]
        exact hout ht' (r.data.val.map Link.ofWire) (by simp [requestOf, hb, he, Link.Eth.tpidCTag])
      | Llc =>
        have hk := hllc (r.data.val.map Link.ofWire) (by simp [requestOf, hb])
        simpa [ClientValid, hb, Link.Eth.maxClientData] using hk

theorem length_type_value (r : ethernet.Request) (hv : Valid r) :
    (lengthType r).val = (requestOf r).body.lengthType := by
  cases hb : r.body with
  | Typed k => simp [lengthType, requestOf, hb, Link.Eth.Client.lengthType]
  | Llc =>
    have hn : r.data.val.length ≤ 1500 := by simpa [ClientValid, hb] using hv.2.2.2
    simp only [lengthType, requestOf, hb, List.length_map, Link.Eth.Client.lengthType]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq .U16 (Slice.len r.data) (by scalar_tac)

theorem encoding_canonical (r : ethernet.Request) (hv : Valid r) :
    encodingBytes r (metadata r) = (canonical r).map Link.toWire := by
  have hk := length_type_value r hv
  have hheader : (Link.Eth.header (requestOf r)).map Link.toWire =
      Ethernet.headerBytes (metadata r).header ++
        (((metadata r).tag.map LinkEthTag.tagBytes).getD []) := by
    cases ht : r.tag <;>
      simp [Link.Eth.header, requestOf, ht, mac_list, metadata, Ethernet.headerBytes,
        LinkEthTag.tagBytes, Link.u16, Link.Eth.tpidCTag, tci_bytes, hk,
        List.map_map, Function.comp_def, List.append_assoc]
  simp only [canonical, List.map_append, hheader, data_eq, List.map_map,
    Function.comp_def, LinkWire.toWire_ofWire, List.map_replicate]
  simp [encodingBytes, metadata, List.append_assoc, show Link.toWire (0 : UInt8) = 0#u8 from rfl]

theorem encode_refines (r : ethernet.Request) :
    ∃ out, ethernet.encode r = ok out ∧ match out with
      | none => ¬ ∃ b, Link.Eth.Encodes (requestOf r) b
      | some e => Valid r ∧ Writes frameEmitter e ((canonical r).map Link.toWire) := by
  by_cases hv : Valid r
  · have hp : ethernet.prepare r = ok (some (metadata r)) := by simp [prepare_refines, hv]
    have hbound : (metadata r).padding.val ≤ 46 := by
      have hw : 14 ≤ width r := by cases ht : r.tag <;> simp [width, ht]
      simp only [metadata, UScalar.ofNatCore_val_eq]
      omega
    obtain ⟨e, he, hw⟩ := encode_prepared r (metadata r) hp hbound
    rw [encoding_canonical r hv] at hw
    exact ⟨some e, he, hv, hw⟩
  · refine ⟨none, ?_, (valid_iff r).not.mp hv⟩
    simp [ethernet.encode, prepare_refines, hv]

theorem ethEncodeSound (r : ethernet.Request) (e : ethernet.FrameEmitter)
    (he : ethernet.encode r = ok (some e)) :
    ∃ b, Link.Eth.Encodes (requestOf r) b ∧ Writes frameEmitter e (b.map Link.toWire) := by
  obtain ⟨out, ho, hv⟩ := encode_refines r
  rw [he] at ho
  simp only [ok.injEq] at ho
  rw [← ho] at hv
  exact ⟨canonical r, canonical_encodes r hv.1, hv.2⟩

#print axioms encode_refines
#print axioms ethEncodeSound

def controlFrom (t : Link.Eth.Tci) : U16 :=
  uintOf .U16 (t.pcp.val * 8192 + (if t.dei then 4096 else 0) + t.vid.val)

theorem control_from_val (t : Link.Eth.Tci) : (controlFrom t).val =
    t.pcp.val * 8192 + (if t.dei then 4096 else 0) + t.vid.val := by
  rw [controlFrom, uintOf_val]
  apply Nat.mod_eq_of_lt
  have hp := t.pcp.isLt
  have hv := t.vid.isLt
  cases t.dei <;> simp [UScalarTy.numBits] <;> omega

theorem tci_from (t : Link.Eth.Tci) : tci (controlFrom t) = t := by
  rcases t with ⟨⟨pcp, hp⟩, dei, ⟨vid, hv⟩⟩
  cases dei <;>
    simp [tci, control_from_val, Link.Eth.tciOf, Link.Eth.Tci.mk.injEq,
      Nat.div_div_eq_div_mul, beq_eq_false_iff_ne] <;> omega

def arrayFrom (m : Link.Eth.Mac) : Array U8 6#usize :=
  Array.from (m.toList.map Link.toWire) (by simp)

theorem mac_from (m : Link.Eth.Mac) : mac (arrayFrom m) = m := by
  apply Vector.ext
  intro i hi
  simp [mac, arrayFrom, List.getD_eq_getElem?_getD]

def requestFrom (p : Link.Eth.Request) (hp : ∃ b, Link.Eth.Encodes p b) : ethernet.Request :=
  { destination := arrayFrom p.dst
    source := arrayFrom p.src
    tag := p.tag.map controlFrom
    body := match p.body with | .typed et _ => .Typed (uintOf .U16 et) | .llc _ => .Llc
    data := Slice.from (p.body.data.map Link.toWire) (by
      obtain ⟨_, h⟩ := hp
      have hm : 1996 ≤ Usize.max := by scalar_tac
      have hc := h.2.1
      simp only [List.length_map, Link.Eth.FrameLimit.withoutFcs] at hc ⊢
      omega) }

theorem request_of_from (p : Link.Eth.Request) (hp : ∃ b, Link.Eth.Encodes p b) :
    requestOf (requestFrom p hp) = p := by
  have ht : (p.tag.map controlFrom).map tci = p.tag := by
    cases p.tag <;> simp [tci_from]
  have heta : Link.Eth.Request.mk p.dst p.src p.tag p.body = p := by cases p; rfl
  cases hb : p.body with
  | llc data =>
    simpa [requestOf, requestFrom, hb, mac_from, ht, Link.Eth.Client.data,
      List.map_map, Function.comp_def] using heta
  | typed et data =>
    obtain ⟨_, h⟩ := hp
    have het := (h.2.2.2.1 et data hb).2
    have he : (uintOf .U16 et).val = et := by
      rw [uintOf_val]
      exact Nat.mod_eq_of_lt het
    simpa [requestOf, requestFrom, hb, mac_from, ht, he, Link.Eth.Client.data,
      List.map_map, Function.comp_def] using heta

theorem ethEncodeComplete (p : Link.Eth.Request) (hp : ∃ b, Link.Eth.Encodes p b) :
    ∃ r e b, requestOf r = p ∧ ethernet.encode r = ok (some e) ∧
      Link.Eth.Encodes p b ∧ Writes frameEmitter e (b.map Link.toWire) := by
  let r := requestFrom p hp
  have hr : requestOf r = p := request_of_from p hp
  have hv : Valid r := (valid_iff r).mpr (by rw [hr]; exact hp)
  obtain ⟨out, ho, hw⟩ := encode_refines r
  cases out with
  | none => exact False.elim (hw ((valid_iff r).mp hv))
  | some e =>
    refine ⟨r, e, canonical r, hr, ho, ?_, hw.2⟩
    rw [← hr]
    exact canonical_encodes r hv

#print axioms ethEncodeComplete

end LinkEthEncode
