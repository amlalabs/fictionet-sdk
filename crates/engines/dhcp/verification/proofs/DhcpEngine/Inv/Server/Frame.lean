import DhcpEngine.Record.Server
import DhcpEngine.Inv.Server

/-! # Frame lemma for the DHCP server invariant

`Fld` names every field of `DhcpServerInv.Inv`. It carries `holds` (the exact
statement of that field), `inv_iff` (checked in both directions), a `reads`
table of `DhcpServerRecord.Part`s, and `inv_frame`.

A step names only the parts of `server.State` it modifies; every field of
`DhcpServerInv.Inv` that reads no changed part is carried automatically. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerRecord DhcpServerView DhcpServerInv
open DhcpAddress (num)

namespace DhcpServerInvFrame

/-- One field of `DhcpServerInv.Inv`. -/
inductive Fld where
  | sound | now | blen | olen | dlen | rows | offers | keys
  | offerAddrs | declAddrs | declTimes | joined | outsideMax | outsideRows
  | placesGeom | placesCounts
  deriving DecidableEq, Repr

/-- The `Part`s of `server.State` that each field of `Inv` reads. -/
def Fld.reads : Fld → List Part
  | .sound => []
  | .now => [.nowMs]
  | .blen => [.bindingsLen, .bindings]
  | .olen => [.offersLen, .offers]
  | .dlen => [.declinedLen, .declined]
  | .rows => [.bindingsLen, .bindings, .nowMs]
  | .offers => [.offersLen, .offers]
  | .keys => [.bindingsLen, .bindings]
  | .offerAddrs => [.offersLen, .offers]
  | .declAddrs => [.declinedLen, .declined]
  | .declTimes => [.declinedLen, .declined, .nowMs]
  | .joined => [.joined]
  | .outsideMax => [.declinedOutsideMax, .declined]
  | .outsideRows => [.declinedLen, .declined, .declinedOutsideMax]
  | .placesGeom => [.heads, .places]
  | .placesCounts => [.places, .bindingsLen, .bindings, .nowMs]

/-- Whether `f` reads a part in `changed`. -/
def Fld.Touched (f : Fld) (changed : List Part) : Bool :=
  f.reads.any fun p => decide (p ∈ changed)

theorem Fld.untouched {f : Fld} {changed : List Part}
    (h : f.Touched changed = false) : ∀ p ∈ f.reads, p ∉ changed := by
  intro p hp hc
  simp only [Fld.Touched, List.any_eq_false, decide_eq_true_eq] at h
  exact h p hp hc

section Frame

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}
  (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)

/-- Each field's exact statement in `DhcpServerInv.Inv`. -/
def Fld.holds (f : Fld) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) : Prop :=
  match f with
  | .sound => DhcpServerReplyCfg.CfgOk config
  | .now => s.now_ms.val ≤ 2 ^ 62
  | .blen => s.bindings_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.bindings).length
  | .olen => s.offers_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.offers).length
  | .dlen => s.declined_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.declined).length
  | .rows => ∀ b ∈ rowsOf inst s, RowOk config (nowOf s) b
  | .offers => ∀ o ∈ offersOf inst s, OfferOk config o
  | .keys => (rowsOf inst s).Pairwise
      (fun a b => scopedOf config.pools.val a.pool a.key ≠ scopedOf config.pools.val b.pool b.key)
  | .offerAddrs => (offersOf inst s).Pairwise (fun a b => a.address ≠ b.address)
  | .declAddrs => (declinedOf inst s).Pairwise (fun a b => a.address ≠ b.address)
  | .declTimes => ∀ d ∈ declinedOf inst s, d.at_s.val ≤ nowOf s
  | .joined => 196521 ≤
      (viewOf inst.coreconvertAsRefSelf_JoinedSliceU8Inst s.joined).length
  | .outsideMax => s.declined_outside_max.val + poolCount config.pools.val =
      (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.declined).length
  | .outsideRows => (declinedOf inst s).countP
      (fun d => outside config.pools.val (ip (num d.address))) ≤
      s.declined_outside_max.val
  | .placesGeom => PlacesGeom inst s config
  | .placesCounts => PlacesCounts inst s config

theorem inv_iff (config : server.config.Config) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    Inv inst config s ↔ ∀ f : Fld, f.holds inst config s := by
  constructor
  · intro h f
    cases f with
    | sound => exact h.sound
    | now => exact h.now
    | blen => exact h.blen
    | olen => exact h.olen
    | dlen => exact h.dlen
    | rows => exact h.rows
    | offers => exact h.offers
    | keys => exact h.keys
    | offerAddrs => exact h.offerAddrs
    | declAddrs => exact h.declAddrs
    | declTimes => exact h.declTimes
    | joined => exact h.joined
    | outsideMax => exact h.outsideMax
    | outsideRows => exact h.outsideRows
    | placesGeom => exact h.placesGeom
    | placesCounts => exact h.placesCounts
  · intro h
    exact
      { sound := h .sound
        now := h .now
        blen := h .blen
        olen := h .olen
        dlen := h .dlen
        rows := h .rows
        offers := h .offers
        keys := h .keys
        offerAddrs := h .offerAddrs
        declAddrs := h .declAddrs
        declTimes := h .declTimes
        joined := h .joined
        outsideMax := h .outsideMax
        outsideRows := h .outsideRows
        placesGeom := h .placesGeom
        placesCounts := h .placesCounts }

theorem Fld.frame (f : Fld) {config : server.config.Config}
    {s s' : server.State M B O D Pl J Po Va Pa Cl Cs Su}
    (ha : ServerAgree f.reads s s') (h : f.holds inst config s) :
    f.holds inst config s' := by
  cases f with
  | rows =>
    have hb : s'.bindings_len = s.bindings_len := ha .bindingsLen (by decide)
    have ha' : s'.bindings = s.bindings := ha .bindings (by decide)
    have hn : s'.now_ms = s.now_ms := ha .nowMs (by decide)
    simp only [Fld.holds, rowsOf, nowOf, hb, ha', hn] at h ⊢
    exact h
  | offers =>
    have ho : s'.offers_len = s.offers_len := ha .offersLen (by decide)
    have ha' : s'.offers = s.offers := ha .offers (by decide)
    simp only [Fld.holds, offersOf, ho, ha'] at h ⊢
    exact h
  | keys =>
    have hb : s'.bindings_len = s.bindings_len := ha .bindingsLen (by decide)
    have ha' : s'.bindings = s.bindings := ha .bindings (by decide)
    simp only [Fld.holds, rowsOf, hb, ha'] at h ⊢
    exact h
  | offerAddrs =>
    have ho : s'.offers_len = s.offers_len := ha .offersLen (by decide)
    have ha' : s'.offers = s.offers := ha .offers (by decide)
    simp only [Fld.holds, offersOf, ho, ha'] at h ⊢
    exact h
  | declAddrs =>
    have hd : s'.declined_len = s.declined_len := ha .declinedLen (by decide)
    have ha' : s'.declined = s.declined := ha .declined (by decide)
    simp only [Fld.holds, declinedOf, hd, ha'] at h ⊢
    exact h
  | declTimes =>
    have hd : s'.declined_len = s.declined_len := ha .declinedLen (by decide)
    have ha' : s'.declined = s.declined := ha .declined (by decide)
    have hn : s'.now_ms = s.now_ms := ha .nowMs (by decide)
    simp only [Fld.holds, declinedOf, nowOf, hd, ha', hn] at h ⊢
    exact h
  | outsideRows =>
    have hd : s'.declined_len = s.declined_len := ha .declinedLen (by decide)
    have ha' : s'.declined = s.declined := ha .declined (by decide)
    have hm : s'.declined_outside_max = s.declined_outside_max := ha .declinedOutsideMax (by decide)
    simp only [Fld.holds, declinedOf, hd, ha', hm] at h ⊢
    exact h
  | placesGeom =>
    have hh : s'.heads = s.heads := ha .heads (by decide)
    have hp : s'.places = s.places := ha .places (by decide)
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩ <;> simp only [placesOf, hh, hp] at * <;> assumption
  | placesCounts =>
    have hp : s'.places = s.places := ha .places (by decide)
    have hb : s'.bindings_len = s.bindings_len := ha .bindingsLen (by decide)
    have hab : s'.bindings = s.bindings := ha .bindings (by decide)
    have hn : s'.now_ms = s.now_ms := ha .nowMs (by decide)
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · intro a f hf hr
      have hr' : f.row.val < (placesOf inst s).length := by
        simp only [placesOf, hp] at hr; exact hr
      have hf' : server.places.find config.pools a = ok (some f) := hf
      have h1' := h1 a f hf' hr'
      simp only [placesOf, rowsOf, hp, hb, hab] at h1' ⊢
      exact h1'
    · intro a f hf hr
      have hr' : f.row.val < (placesOf inst s).length := by
        simp only [placesOf, hp] at hr; exact hr
      have hf' : server.places.find config.pools a = ok (some f) := hf
      have h2' := h2 a f hf' hr'
      simp only [placesOf, rowsOf, nowOf, hp, hb, hab, hn] at h2' ⊢
      exact h2'
  | _ =>
    simp only [Fld.reads, ServerAgree, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Part.Same] at ha
    simp only [Fld.holds] at h ⊢
    simp_all

/-- Frame theorem for `DhcpServerInv.Inv`: a step that changes only `changed`
keeps every field of `Inv` that reads no changed part. -/
theorem inv_frame {config : server.config.Config}
    {s s' : server.State M B O D Pl J Po Va Pa Cl Cs Su}
    (h : Inv inst config s)
    (changed : List Part)
    (same : ∀ p, p ∉ changed → p.Same s s')
    (rest : ∀ f : Fld, f.Touched changed = true → f.holds inst config s') :
    Inv inst config s' := by
  refine (inv_iff inst config s').2 fun f => ?_
  cases ht : f.Touched changed with
  | true => exact rest f ht
  | false =>
    exact f.frame inst (fun p hp => same p (Fld.untouched ht p hp))
      ((inv_iff inst config s).1 h f)

end Frame

end DhcpServerInvFrame
