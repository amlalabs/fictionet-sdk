import FictionetEngineDhcp.Groups.Client_vendor_recognized
import DhcpEngine.Effect.Result

/-! # `Client::vendor_recognized`, the one place proofs read it

Form: Run + iff (`VendorRecognizedRun`, `vendor_recognized_effect`).

`vendor_recognized` locates the vendor class identifier (option 60,
`Client.locate`) and asks whether it is one of the vendors the client
lists (`listed`): the located value, in the payload or the scratch arena,
or the client's own vendor class (`span_octets`) when the message has none.
A client with no vendor class and no option 60 recognizes none. The client
is the one `locate` left. `vendor_recognized_effect` states a run as
`VendorRecognizedRun`. It is the only proof that unfolds
`Client.vendor_recognized`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- The client's own vendor class, for a message without option 60. -/
inductive OwnVendor (c : Client B M V D W S OFFERS OUT) (vals : Slice U8)
    (vendors : Slice server.config.Span) : Bool → Prop
  | none (cls : c.config.vendor_class = none) : OwnVendor c vals vendors false
  | some {v : server.config.Span} {s : Slice U8} {b : Bool}
      (cls : c.config.vendor_class = some v) (span : span_octets vals v = ok s)
      (listed : listed vals vendors s = ok b) : OwnVendor c vals vendors b

/-- A run of `Client::vendor_recognized`: one constructor per place the
vendor class is read from. -/
inductive VendorRecognizedRun (c : Client B M V D W S OFFERS OUT) (m : Received B) :
    Bool × Client B M V D W S OFFERS OUT → Prop
  | absent {c₁ : Client B M V D W S OFFERS OUT} {vals : Slice U8}
      {vendors : Slice server.config.Span} {b : Bool}
      (locate : Client.locate asRef cl inst c m 60#u8 = ok (.Absent, c₁))
      (values : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c₁.arenas.values = ok vals)
      (vendorList : inst.coreconvertAsRefSelf_VendorsSliceSpanInst.as_ref c₁.arenas.vendors =
        ok vendors)
      (own : OwnVendor c₁ vals vendors b) :
      VendorRecognizedRun c m (b, c₁)
  | no_room {c₁ : Client B M V D W S OFFERS OUT} {vals : Slice U8}
      {vendors : Slice server.config.Span} {b : Bool}
      (locate : Client.locate asRef cl inst c m 60#u8 = ok (.NoRoom, c₁))
      (values : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c₁.arenas.values = ok vals)
      (vendorList : inst.coreconvertAsRefSelf_VendorsSliceSpanInst.as_ref c₁.arenas.vendors =
        ok vendors)
      (own : OwnVendor c₁ vals vendors b) :
      VendorRecognizedRun c m (b, c₁)
  | at_ {c₁ : Client B M V D W S OFFERS OUT} {vals sl s : Slice U8}
      {vendors : Slice server.config.Span} {pos n e : Usize} {b : Bool}
      (locate : Client.locate asRef cl inst c m 60#u8 = ok (.At pos n, c₁))
      (values : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c₁.arenas.values = ok vals)
      (vendorList : inst.coreconvertAsRefSelf_VendorsSliceSpanInst.as_ref c₁.arenas.vendors =
        ok vendors)
      (bytes : asRef.as_ref m.payload = ok sl) (stop : pos + n = ok e)
      (value : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) sl
        { start := pos, «end» := e } = ok s)
      (listed : listed vals vendors s = ok b) :
      VendorRecognizedRun c m (b, c₁)
  | held {c₁ : Client B M V D W S OFFERS OUT} {vals sc s : Slice U8}
      {vendors : Slice server.config.Span} {n : Usize} {b : Bool}
      (locate : Client.locate asRef cl inst c m 60#u8 = ok (.Held n, c₁))
      (values : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c₁.arenas.values = ok vals)
      (vendorList : inst.coreconvertAsRefSelf_VendorsSliceSpanInst.as_ref c₁.arenas.vendors =
        ok vendors)
      (scratch : inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref c₁.arenas.scratch = ok sc)
      (value : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) sc
        { «end» := n } = ok s)
      (listed : listed vals vendors s = ok b) :
      VendorRecognizedRun c m (b, c₁)

/-- The effect lemma of `Client::vendor_recognized`. -/
theorem vendor_recognized_effect (c : Client B M V D W S OFFERS OUT) (m : Received B)
    (r : Bool × Client B M V D W S OFFERS OUT) :
    Client.vendor_recognized asRef cl inst c m = ok r ↔
      VendorRecognizedRun asRef cl inst c m r := by
  unfold Client.vendor_recognized
  constructor
  · intro h
    obtain ⟨⟨l, c₁⟩, hl, h⟩ := bind_eq_ok.mp h
    obtain ⟨vals, hvals, h⟩ := bind_eq_ok.mp h
    obtain ⟨vendors, hvs, h⟩ := bind_eq_ok.mp h
    cases l with
    | Absent =>
      cases hv : c₁.config.vendor_class with
      | none =>
        rw [hv] at h
        rw [← ok_inj h]
        exact .absent hl hvals hvs (.none hv)
      | some v =>
        rw [hv] at h
        obtain ⟨s, hs, h⟩ := bind_eq_ok.mp h
        obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
        rw [← ok_inj h]
        exact .absent hl hvals hvs (.some hv hs hb)
    | NoRoom =>
      cases hv : c₁.config.vendor_class with
      | none =>
        rw [hv] at h
        rw [← ok_inj h]
        exact .no_room hl hvals hvs (.none hv)
      | some v =>
        rw [hv] at h
        obtain ⟨s, hs, h⟩ := bind_eq_ok.mp h
        obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
        rw [← ok_inj h]
        exact .no_room hl hvals hvs (.some hv hs hb)
    | At pos n =>
      obtain ⟨sl, hsl, h⟩ := bind_eq_ok.mp h
      obtain ⟨e, he, h⟩ := bind_eq_ok.mp h
      obtain ⟨s, hs, h⟩ := bind_eq_ok.mp h
      obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
      rw [← ok_inj h]
      exact .at_ hl hvals hvs hsl he hs hb
    | Held n =>
      obtain ⟨sc, hsc, h⟩ := bind_eq_ok.mp h
      obtain ⟨s, hs, h⟩ := bind_eq_ok.mp h
      obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
      rw [← ok_inj h]
      exact .held hl hvals hvs hsc hs hb
  · intro run
    cases run with
    | absent hl hvals hvs own =>
      refine bind_eq_ok.mpr ⟨_, hl, bind_eq_ok.mpr ⟨_, hvals, bind_eq_ok.mpr ⟨_, hvs, ?_⟩⟩⟩
      cases own with
      | none hv => simp only [hv]
      | some hv hs hb =>
        simp only [hv]
        exact bind_eq_ok.mpr ⟨_, hs, bind_eq_ok.mpr ⟨_, hb, rfl⟩⟩
    | no_room hl hvals hvs own =>
      refine bind_eq_ok.mpr ⟨_, hl, bind_eq_ok.mpr ⟨_, hvals, bind_eq_ok.mpr ⟨_, hvs, ?_⟩⟩⟩
      cases own with
      | none hv => simp only [hv]
      | some hv hs hb =>
        simp only [hv]
        exact bind_eq_ok.mpr ⟨_, hs, bind_eq_ok.mpr ⟨_, hb, rfl⟩⟩
    | at_ hl hvals hvs hsl he hs hb =>
      exact bind_eq_ok.mpr ⟨_, hl, bind_eq_ok.mpr ⟨_, hvals, bind_eq_ok.mpr ⟨_, hvs,
        bind_eq_ok.mpr ⟨_, hsl, bind_eq_ok.mpr ⟨_, he, bind_eq_ok.mpr ⟨_, hs,
          bind_eq_ok.mpr ⟨_, hb, rfl⟩⟩⟩⟩⟩⟩⟩
    | held hl hvals hvs hsc hs hb =>
      exact bind_eq_ok.mpr ⟨_, hl, bind_eq_ok.mpr ⟨_, hvals, bind_eq_ok.mpr ⟨_, hvs,
        bind_eq_ok.mpr ⟨_, hsc, bind_eq_ok.mpr ⟨_, hs, bind_eq_ok.mpr ⟨_, hb, rfl⟩⟩⟩⟩⟩⟩

end DhcpEffect
