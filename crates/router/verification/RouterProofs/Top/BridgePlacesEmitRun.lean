import RouterProofs.Effect.Interface.PlacesAsks
import RouterProofs.Top.BridgePlacesPrepareStep
import LinkLayer.Effect.FrameType
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_emit

/-! # What `Link::emit` sends on `RouterLink`, and its steps

It is the frame of Neighbor Discovery that is ready, else an ARP request, else the first frame owed. -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

variable {s l' : PLink} {out out' : Slice U8} {c : Nat}

/-- What goes at the link's clock, in at most how many steps. -/
inductive EmitRun (s : PLink) (out : Slice U8) : PLink → Nat → Prop
  | nd {l' : PLink} {out' : Slice U8} {c : Nat} (due : s.due ≤ s.now)
      (run : discovery.Link.write_nd_ready Effect.Places.placesMem s s.now out = ok (true, l', out'))
      (cost : c ≤ 2910) : EmitRun s out l' c
  | arp {l' : PLink} {out' : Slice U8} {c : Nat} (nd : ¬ OwnNd s.now s)
      (run : Link.write_request Effect.Places.placesMem s out = ok (true, l', out')) (cost : c ≤ 539) : EmitRun s out l' c
  | owed {item : Owed} {l' : PLink} {c : Nat} (nd : ¬ OwnNd s.now s) (arp : ¬ OwnArp s.now s)
      (run : Link.pop_owed Effect.Places.placesMem s 0#usize = ok (item, l')) (cost : c ≤ 3074) : EmitRun s out l' c
  | nothing {c : Nat} (none_ : ¬ OwnReady s.now s) : EmitRun s out s c

/-- When no frame of Neighbor Discovery is ready, `write_nd_ready` changes nothing and takes few steps. -/
private theorem write_nd_ready_idle
    (run : (fictionet_layer_link.Counted.discovery.Link.write_nd_ready Effect.Places.placesMem s s.now out).run =
      ok ((false, l', out'), c)) : l' = s ∧ out' = out ∧ c ≤ 120 ∧ NoNd s.now s := by
  have hcl : Bounded (fictionet_layer_link.Counted.nd.Nd.cache_len Effect.Places.placesMem s.nd) 2 := by
    unfold fictionet_layer_link.Counted.nd.Nd.cache_len; bound_done
  have hrs : Bounded (fictionet_layer_link.Counted.discovery.Link.ready_rs Effect.Places.placesMem s s.now) 8 := by
    have hc : 1 + fictionet_layer_link.Counted.elapsed.cost +
        fictionet_layer_link.Counted.when_elapsed.cost ≤ 8 := by cost_norm; omega
    refine Bounded.mono ?_ hc
    unfold fictionet_layer_link.Counted.discovery.Link.ready_rs; bound_done_split
  have wrote : ∀ {α} {t : C α} {f : α → C (Bool × PLink × Slice U8)} {c'}, (∀ x, ∃ a b, f x = _root_.Counted.C.pure (true, a, b)) →
      (t >>= f).run ≠ ok ((false, l', out'), c') := by
    intro _ _ _ _ writes run
    obtain ⟨x, _, _, _, last, _⟩ := _root_.Counted.run_bind_inv_explicit run
    obtain ⟨_, _, is⟩ := writes x
    rw [is] at last
    cases (Prod.mk.inj (_root_.Counted.run_pure_value_ok last).1).1
  unfold fictionet_layer_link.Counted.discovery.Link.write_nd_ready at run
  obtain ⟨_, ct, _, htick, run, spent⟩ := _root_.Counted.run_bind_inv_explicit run
  have hct : ct ≤ 1 := Bounded.tick.run_le htick
  obtain ⟨dad, cd, _, hd, run, spent⟩ := _root_.Counted.run_bind_inv_explicit run
  have hcd := (places_ready_dad_work s s.now).run_le hd
  have hdad := (fictionet_layer_link.Counted.discovery.Link.ready_dad.erase Effect.Places.placesMem s s.now dad).mpr ⟨cd, hd⟩
  split at run
  · exact absurd run (wrote fun ⟨_, _⟩ => ⟨_, _, rfl⟩)
  next hdl =>
  obtain ⟨ns, cn, _, hn, run, spent⟩ := _root_.Counted.run_bind_inv_explicit run
  have hcn := (places_ready_ns_work s s.now).run_le hn
  have hns := (fictionet_layer_link.Counted.discovery.Link.ready_ns.erase Effect.Places.placesMem s s.now ns).mpr ⟨cn, hn⟩
  obtain ⟨len, ccl, _, hlen, run, spent⟩ := _root_.Counted.run_bind_inv_explicit run
  have hccl := hcl.run_le hlen
  have eight := (fictionet_layer_link.Counted.nd.Nd.cache_len.erase Effect.Places.placesMem s.nd len).mpr ⟨ccl, hlen⟩
  rw [Effect.Interface.places_cache_len_eq] at eight
  cases Library.ok_inj eight
  split at run
  · exact absurd run (wrote fun ⟨_, _⟩ => ⟨_, _, rfl⟩)
  next hnl =>
  obtain ⟨b, cb, _, hb, run, spent⟩ := _root_.Counted.run_bind_inv_explicit run
  have hcb := hrs.run_le hb
  cases b with
  | true => exact absurd run (wrote fun ⟨_, _⟩ => ⟨_, _, rfl⟩)
  | false =>
    obtain ⟨same, _⟩ := _root_.Counted.run_pure_value_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj same).2
    refine ⟨rfl, rfl, by omega, ?_, ?_, (fictionet_layer_link.Counted.discovery.Link.ready_rs.erase _ _ _ _).mpr ⟨cb, hb⟩⟩
    · rwa [show dad = l'.nd.own_len from UScalar.eq_of_val_eq (by have := places_ready_dad_le hdad; scalar_tac)] at hdad
    · rwa [show ns = 8#usize from UScalar.eq_of_val_eq (by have := Effect.Interface.places_ready_ns_le hns; scalar_tac)] at hns

/-- What `emit` does once the link asks nothing. -/
private def owedTail (s : PLink) (out : Slice U8) : C (PLink × Slice U8) :=
  if s.owed_len = 0#usize then _root_.Counted.C.pure (s, out) else counted_do
    let (owed, next) ← fictionet_layer_link.Counted.Link.pop_owed Effect.Places.placesMem s 0#usize
    match owed with
    | Owed.Arp arp =>
      let written ← fictionet_layer_link.Counted.Link.write_arp Effect.Places.placesMem next arp out
      _root_.Counted.C.pure (next, written)
    | Owed.Nd message =>
      let headed ← fictionet_layer_link.Counted.write_header out message.to next.address IPV6
      let (body, back) ← _root_.Counted.lift (core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) headed { start := HEADER })
      let written ← fictionet_layer_link.Counted.ndwire.write message next.address body
      let filled := back written
      _root_.Counted.C.pure (next, filled)

/-- What `emit` does once no frame of Neighbor Discovery goes. -/
private def askTail (s : PLink) (out : Slice U8) : C (PLink × Slice U8) :=
  if s.now ≥ s.arp_due then counted_do
    let (wrote, next, written) ← fictionet_layer_link.Counted.Link.write_request Effect.Places.placesMem s out
    if wrote then _root_.Counted.C.pure (next, written) else owedTail next written
  else owedTail s out

private theorem owed_run (hinv : Effect.Interface.PlacesLinkInv s) (hout : out.length ≤ 102) (nd : ¬ OwnNd s.now s)
    (arp : ¬ OwnArp s.now s) {before : Nat} (few : before ≤ 538) (run : (owedTail s out).run = ok ((l', out'), c)) :
    EmitRun s out l' (before + c) := by
  have hpopC : fictionet_layer_link.Counted.popBound 8 ≤ 40 := by unfold fictionet_layer_link.Counted.popBound; omega
  unfold owedTail at run
  split at run
  · next none_ =>
    obtain ⟨same, _⟩ := _root_.Counted.run_pure_value_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact .nothing (not_or.mpr ⟨nd, not_or.mpr ⟨arp, not_not.mpr none_⟩⟩)
  obtain ⟨⟨item, next⟩, cp, cw, pop, run, spent⟩ := _root_.Counted.run_bind_inv_explicit run
  have hcp := ((fictionet_layer_link.Counted.Link.pop_owed_bounded Effect.Places.placesMem s 0#usize
    hinv.owed_len_le).mono hpopC).run_le pop
  have popped := (fictionet_layer_link.Counted.Link.pop_owed.erase _ _ _ _).mpr ⟨cp, pop⟩
  cases item with
  | Arp arp' =>
    obtain ⟨_, ca, _, written, run, spent⟩ := _root_.Counted.run_bind_inv_explicit run
    have hca := (places_write_arp_work next arp' out hout).run_le written
    obtain ⟨same, _⟩ := _root_.Counted.run_pure_value_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact .owed nd arp popped (by omega)
  | Nd message =>
    obtain ⟨headed, ch, _, head, run, spent⟩ := _root_.Counted.run_bind_inv_explicit run
    have hch := (Work.Interface.places_write_header_work out message.to next.address IPV6).run_le head
    obtain ⟨⟨body, _⟩, cl, _, cut, run, spent⟩ := _root_.Counted.run_bind_inv_explicit run
    have hcl : cl ≤ 0 := (Bounded.lift _).run_le cut
    have hbody : body.length ≤ 102 := (slice_mut_from_len_le (_root_.Counted.run_lift_ok cut)).trans
      ((write_header_out_len head).trans_le hout)
    obtain ⟨_, cn, _, written, run, spent⟩ := _root_.Counted.run_bind_inv_explicit run
    have hcn := (ndwire_write_places_work message next.address body hbody).run_le written
    obtain ⟨same, _⟩ := _root_.Counted.run_pure_value_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact .owed nd arp popped (by omega)

private theorem ask_run (hinv : Effect.Interface.PlacesLinkInv s) (hout : out.length ≤ 102) (nd : ¬ OwnNd s.now s)
    {before : Nat} (few : before ≤ 129) (run : (askTail s out).run = ok ((l', out'), c)) : EmitRun s out l' (before + c) := by
  unfold askTail at run
  split at run
  · obtain ⟨⟨wrote, next, _⟩, cw, rest, write, more, spent⟩ := _root_.Counted.run_bind_inv_explicit run
    have hcw := (places_write_request_work s out hout).run_le write
    have native := (fictionet_layer_link.Counted.Link.write_request.erase _ _ _ _).mpr ⟨cw, write⟩
    cases wrote with
    | true =>
      obtain ⟨same, _⟩ := _root_.Counted.run_pure_value_ok more
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact .arp nd native (by omega)
    | false =>
      obtain ⟨⟨⟩, -⟩ | ⟨-, rfl, rfl, _, wanted, len⟩ := LinkEffect.write_request_framed native
      obtain rfl := Library.ok_inj (len.symm.trans (Effect.Interface.places_neighbours_len_eq _))
      rw [spent, ← Nat.add_assoc]
      exact owed_run hinv hout nd (fun own => own.2 wanted) (by omega) more
  · next early => exact owed_run hinv hout nd (fun own => early own.1) (by omega) run

theorem places_emit_run {ms : U64} (hinv : Effect.Interface.PlacesLinkInv s) (hout : out.length ≤ 102)
    (hnow : s.now = LinkEffect.advancedNow s.now ms)
    (run : (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Effect.Places.placesMem s ms out).run = ok ((l', out'), c)) : EmitRun s out l' c := by
  have hadvC : fictionet_layer_link.Counted.Link.advance.cost ≤ 8 := by cost_norm; omega
  have hadvId : LinkEffect.advancedLink s ms = s := by
    unfold LinkEffect.advancedLink; cases s; simp only [← hnow]
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at run
  obtain ⟨_, ct, _, htick, run, spent⟩ := _root_.Counted.run_bind_inv_explicit run
  have hct : ct ≤ 1 := Bounded.tick.run_le htick
  obtain ⟨_, ca, _, advanced, run, rest_spent⟩ := _root_.Counted.run_bind_inv_explicit run
  have hca := ((fictionet_layer_link.Counted.Link.advance.bounded _ _ _).mono hadvC).run_le advanced
  have same := (fictionet_layer_link.Counted.Link.advance.erase Effect.Places.placesMem s ms _).mpr ⟨ca, advanced⟩
  rw [LinkEffect.advance_eq, hadvId] at same
  cases Library.ok_inj same
  rw [spent, rest_spent, ← Nat.add_assoc]
  split at run
  · next due =>
    obtain ⟨⟨wrote, next, _⟩, cw, rest, write, more, spent⟩ := _root_.Counted.run_bind_inv_explicit run
    cases wrote with
    | true =>
      have hcw := (places_write_nd_ready_work s s.now out hout).run_le write
      obtain ⟨same, _⟩ := _root_.Counted.run_pure_value_ok more
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact .nd due ((fictionet_layer_link.Counted.discovery.Link.write_nd_ready.erase _ _ _ _ _).mpr ⟨cw, write⟩) (by omega)
    | false =>
      obtain ⟨rfl, rfl, hcw, none_⟩ := write_nd_ready_idle write
      rw [spent, ← Nat.add_assoc]
      exact ask_run hinv hout (fun own => own.2 none_) (by omega) more
  · next early => exact ask_run hinv hout (fun own => early own.1) (by omega) run

end RouterProofs.Top
