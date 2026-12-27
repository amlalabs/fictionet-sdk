import FictionetEngineDhcp.Groups.Client_new_closure
import DhcpEngine.Effect.Result
import DhcpEngine.Record.Build
import FictionetEngineDhcp.Groups.Client_new
import FictionetEngineDhcp.Groups.Client_new_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeOptionOffer_call_once

/-! # `Client::new`, the one place proofs read it

Form: Run + iff (`NewRun`, `new_effect`).

`Client::new` refuses (answers `none`) a client with no offer slots, a
configuration `sound` rejects, defaults `fallback_sound` rejects, spans
`spans_inside` rejects, values `values_sound` rejects, or a scratch arena
smaller than the layout needs. Otherwise it reads the default rows for the
host (`catalog_rows`), the fallback broadcast row and mask, empties the
offer table and the output queue, and answers a stopped client on the
configuration and arenas it was given.

`new_effect` states a run as `NewRun`: one constructor per outcome, with
the calls it makes and what they answered. It is the only proof that
unfolds `Client.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- The client `Client::new` answers: stopped, on `config`, `index` and
`arenas`, with the offer table `offers`, the queue `outputs` and the
fallback rows it read. -/
def newClient (config : ClientConfig) (arenas : Arenas M V D W S) (host_rows : Codes)
    (fallback_broadcast : Bool) (fallback_mask : Option U32)
    (offers : Std.Array (Option (Offer B)) OFFERS)
    (outputs : fictionet_core.queue.Queue (Output B) OUT) (index : fictionet_proto_dhcp.dhcp.Index) :
    Client B M V D W S OFFERS OUT :=
  DhcpBuild.client config index arenas (phase := .Stopped) (offers := offers)
    (outputs := outputs) (host_rows := host_rows) (fallback_broadcast := fallback_broadcast)
    (fallback_mask := fallback_mask)

/-- A run of `Client::new`: one constructor per outcome. Each refusal
carries the checks that passed before the one that failed. -/
inductive NewRun (config : ClientConfig) (arenas : Arenas M V D W S) :
    Option (Client B M V D W S OFFERS OUT) → Prop
  | no_offers (zero : OFFERS = 0#usize) : NewRun config arenas none
  | unsound (offers : OFFERS ≠ 0#usize) (sound : sound config OUT = ok false) :
      NewRun config arenas none
  | no_fallback {defaults : Slice Parameter} (offers : OFFERS ≠ 0#usize)
      (sound : sound config OUT = ok true)
      (defaults_ref : inst.coreconvertAsRefSelf_DefaultsSliceParameterInst.as_ref
        arenas.defaults = ok defaults)
      (fallback : fallback_sound config defaults = ok false) : NewRun config arenas none
  | spans_out {defaults : Slice Parameter} {values : Slice U8}
      {vendors : Slice server.config.Span} (offers : OFFERS ≠ 0#usize)
      (sound : sound config OUT = ok true)
      (defaults_ref : inst.coreconvertAsRefSelf_DefaultsSliceParameterInst.as_ref
        arenas.defaults = ok defaults)
      (fallback : fallback_sound config defaults = ok true)
      (values_ref : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref arenas.values = ok values)
      (vendors_ref : inst.coreconvertAsRefSelf_VendorsSliceSpanInst.as_ref arenas.vendors =
        ok vendors)
      (spans : spans_inside config values defaults vendors = ok false) :
      NewRun config arenas none
  | values_unsound {defaults : Slice Parameter} {values : Slice U8}
      {vendors : Slice server.config.Span} (offers : OFFERS ≠ 0#usize)
      (sound : sound config OUT = ok true)
      (defaults_ref : inst.coreconvertAsRefSelf_DefaultsSliceParameterInst.as_ref
        arenas.defaults = ok defaults)
      (fallback : fallback_sound config defaults = ok true)
      (values_ref : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref arenas.values = ok values)
      (vendors_ref : inst.coreconvertAsRefSelf_VendorsSliceSpanInst.as_ref arenas.vendors =
        ok vendors)
      (spans : spans_inside config values defaults vendors = ok true)
      (values_ok : values_sound config values = ok false) :
      NewRun config arenas none
  | small_scratch {defaults : Slice Parameter} {values : Slice U8}
      {vendors : Slice server.config.Span} {need : Layout} {scratch : Slice U8}
      (offers : OFFERS ≠ 0#usize)
      (sound : sound config OUT = ok true)
      (defaults_ref : inst.coreconvertAsRefSelf_DefaultsSliceParameterInst.as_ref
        arenas.defaults = ok defaults)
      (fallback : fallback_sound config defaults = ok true)
      (values_ref : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref arenas.values = ok values)
      (vendors_ref : inst.coreconvertAsRefSelf_VendorsSliceSpanInst.as_ref arenas.vendors =
        ok vendors)
      (spans : spans_inside config values defaults vendors = ok true)
      (values_ok : values_sound config values = ok true)
      (layout : layout config = ok need)
      (scratch_ref : inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref arenas.scratch =
        ok scratch)
      (small : Slice.len scratch < need.scratch_bytes) :
      NewRun config arenas none
  | made {defaults : Slice Parameter} {values : Slice U8}
      {vendors : Slice server.config.Span} {need : Layout} {scratch : Slice U8}
      {host_rows : Codes} {row : Usize} {fallback_mask : Option U32}
      {offers_table : Std.Array (Option (Offer B)) OFFERS}
      {outputs : fictionet_core.queue.Queue (Output B) OUT}
      {index : fictionet_proto_dhcp.dhcp.Index}
      (offers : OFFERS ≠ 0#usize)
      (sound : sound config OUT = ok true)
      (defaults_ref : inst.coreconvertAsRefSelf_DefaultsSliceParameterInst.as_ref
        arenas.defaults = ok defaults)
      (fallback : fallback_sound config defaults = ok true)
      (values_ref : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref arenas.values = ok values)
      (vendors_ref : inst.coreconvertAsRefSelf_VendorsSliceSpanInst.as_ref arenas.vendors =
        ok vendors)
      (spans : spans_inside config values defaults vendors = ok true)
      (values_ok : values_sound config values = ok true)
      (layout : layout config = ok need)
      (scratch_ref : inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref arenas.scratch =
        ok scratch)
      (room : ¬ Slice.len scratch < need.scratch_bytes)
      (rows : catalog_rows defaults config.host = ok host_rows)
      (fallback_row : fallback_row defaults 28#u8 = ok row)
      (mask : first_mask defaults = ok fallback_mask)
      (table : core.array.from_fn OFFERS
        (Client.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionOffer OFFERS OUT asRef cl
          inst) () = ok offers_table)
      (queue : fictionet_core.queue.Queue.new (Output B) OUT = ok outputs)
      (index_new : fictionet_proto_dhcp.dhcp.Index.new = ok index) :
      NewRun config arenas
        (some (newClient config arenas host_rows (row < Slice.len defaults) fallback_mask
          offers_table outputs index))

/-- The effect lemma of `Client::new`. -/
theorem new_effect (config : ClientConfig) (arenas : Arenas M V D W S)
    (r : Option (Client B M V D W S OFFERS OUT)) :
    Client.new OFFERS OUT asRef cl inst config arenas = ok r ↔
      NewRun asRef cl inst config arenas r := by
  constructor
  · intro h
    unfold Client.new at h
    by_cases h0 : OFFERS = 0#usize
    · simp only [h0, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .no_offers h0
    simp only [h0, ↓reduceIte] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .unsound h0 hb
    simp only [↓reduceIte] at h
    obtain ⟨defaults, hd, h⟩ := bind_eq_ok.mp h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .no_fallback h0 hb hd hb1
    simp only [↓reduceIte] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok.mp h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
    obtain ⟨b2, hb2, h⟩ := bind_eq_ok.mp h
    cases b2
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .spans_out h0 hb hd hb1 hs hs1 hb2
    simp only [↓reduceIte] at h
    obtain ⟨b3, hb3, h⟩ := bind_eq_ok.mp h
    cases b3
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .values_unsound h0 hb hd hb1 hs hs1 hb2 hb3
    simp only [↓reduceIte] at h
    obtain ⟨need, hneed, h⟩ := bind_eq_ok.mp h
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok.mp h
    by_cases hlt : Slice.len s2 < need.scratch_bytes
    · simp only [hlt, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .small_scratch h0 hb hd hb1 hs hs1 hb2 hb3 hneed hs2 hlt
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨host_rows, hrows, h⟩ := bind_eq_ok.mp h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
    obtain ⟨fm, hfm, h⟩ := bind_eq_ok.mp h
    obtain ⟨a, ha, h⟩ := bind_eq_ok.mp h
    obtain ⟨q, hq, h⟩ := bind_eq_ok.mp h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
    rw [← ok_inj h]
    exact .made h0 hb hd hb1 hs hs1 hb2 hb3 hneed hs2 hlt hrows hi1 hfm ha hq hi3
  · intro run
    unfold Client.new
    cases run with
    | no_offers h0 => simp only [h0, ↓reduceIte]
    | unsound h0 hb => simp only [h0, ↓reduceIte, hb, bind_ok, Bool.false_eq_true]
    | no_fallback h0 hb hd hb1 =>
      simp only [h0, ↓reduceIte, hb, bind_ok, hd, hb1, Bool.false_eq_true]
    | spans_out h0 hb hd hb1 hs hs1 hb2 =>
      simp only [h0, ↓reduceIte, hb, bind_ok, hd, hb1, hs, hs1, hb2, Bool.false_eq_true]
    | values_unsound h0 hb hd hb1 hs hs1 hb2 hb3 =>
      simp only [h0, ↓reduceIte, hb, bind_ok, hd, hb1, hs, hs1, hb2, hb3, Bool.false_eq_true]
    | small_scratch h0 hb hd hb1 hs hs1 hb2 hb3 hneed hs2 hlt =>
      simp only [h0, ↓reduceIte, hb, bind_ok, hd, hb1, hs, hs1, hb2, hb3, hneed, hs2, hlt]
    | made h0 hb hd hb1 hs hs1 hb2 hb3 hneed hs2 hlt hrows hi1 hfm ha hq hi3 =>
      simp only [h0, ↓reduceIte, hb, bind_ok, hd, hb1, hs, hs1, hb2, hb3, hneed, hs2, hlt,
        hrows, hi1, hfm, ha, hq, hi3]
      rfl

end DhcpEffect
