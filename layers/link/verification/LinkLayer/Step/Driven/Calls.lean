import LinkLayer.Effect.Call
import LinkLayer.Inv.State.Ring

/-! # Bridge L6, the configuration calls: `address4`, `request`, `report`

`Stack::configure` and `Stack::configure6` call `Link::address4`,
`Link::request` and `Link::report` directly, not through `Link::call`. Each
is `Link::call` with its `LinkCall` at any time that does not move the
link's clock (`call_time(now) ≤ self.now`): `call` starts with
`advance(now)`, which then changes nothing, and `request` is given the
link's own time, as `call` gives it. So a link that meets its RFC spec takes
each of them by the events of its `call` clause. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkDriven

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- `advance` at a time no later than the link's clock changes nothing. -/
theorem advanced_still (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (still : (Machines.callNow now).val ≤ s.now.val) :
    LinkEffect.advancedLink s now = s := by
  unfold LinkEffect.advancedLink LinkEffect.advancedNow
  have : ¬ (Machines.callNow now > s.now) := by
    intro h
    have : s.now.val < (Machines.callNow now).val := h
    omega
  simp only [this, ↓reduceIte]

/-- **L6, `address4`.** `Link::address4` is `Link::call` with
`LinkCall::Address4`, its answer `Done`. -/
theorem address4_is_call (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (still : (Machines.callNow now).val ≤ s.now.val)
    (rq : fictionet_interface_packets.Address4Request) :
    Link.call mem s now (.Address4 rq) =
      (do let s' ← Link.address4 mem s rq; ok (.Done, s')) := by
  rw [LinkEffect.call_eq, advanced_still s now still]
  rfl

/-- **L6, `request`.** `Link::request` at the link's own time is
`Link::call` with `LinkCall::Address`, its answer `Done`. -/
theorem request_is_call (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (still : (Machines.callNow now).val ≤ s.now.val)
    (rq : fictionet_interface_packets.AddressRequest) :
    Link.call mem s now (.Address rq) =
      (do let s' ← discovery.Link.request mem s s.now rq; ok (.Done, s')) := by
  rw [LinkEffect.call_eq, advanced_still s now still]
  rfl

/-- **L6, `report`.** `Link::report` is `Link::call` with
`LinkCall::Report`, the state unchanged. -/
theorem report_is_call (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (still : (Machines.callNow now).val ≤ s.now.val) (address : U128) :
    Link.call mem s now (.Report address) =
      (do let o ← discovery.Link.report mem s address; ok (LinkEffect.reportAnswer o, s)) := by
  rw [LinkEffect.call_eq, advanced_still s now still]
  rfl

/-! ## The calls kept by a link that meets its spec -/

section Kept

variable {E B U W D : Type} {r : Machines.Rfc E B U W D}
  {rd : Machines.Reading B U W D
    (Machines.Calls.Took (fictionet_interface_frames.Wire (Slice U8))
      fictionet_interface_datagrams.SendRefusal)
    (Machines.Calls.Told (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_packets.LinkAnswer fictionet_interface_datagrams.SendRefusal)
    (Machines.Calls.Asked (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken fictionet_interface_packets.LinkCall)
    (Machines.Calls.Item fictionet_interface_frames.Device fictionet_interface_frames.Device)}
  {bound : Nat} {back : fictionet_interface_frames.Device → fictionet_interface_frames.Wire (Slice U8) → Prop}
  {backUp : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
  {Rel : LinkLayerState.ArrayLink → List E →
    List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal) → Prop}
  {sized : fictionet_interface_packets.Frame U32 → Nat → Prop}
  {sizedDown : fictionet_interface_frames.Device → Nat → Prop}

/-- `address4` keeps a relation that meets the spec: its log grows by the
events of the `Address4` call at the call's clock, and what crossed by that
call and its answer `Done`. -/
theorem address4_keeps
    (meets : Machines.Calls.MeetsRfc LinkLayerState.linkTakes LinkLayerState.linkApi r rd bound
      back backUp Rel sized sizedDown)
    {s s' : LinkLayerState.ArrayLink} {l h} (rel : Rel s l h) (now : U64)
    (still : (Machines.callNow now).val ≤ s.now.val)
    (rq : fictionet_interface_packets.Address4Request)
    (run : Link.address4 LinkLayerState.Mem s rq = ok s') :
    ∃ es, Rel s' (l ++ es) (h ++ [.above (.call (.Address4 rq)), .up (.answer .Done)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨x, s'', es, hcall, hrel, hat, hon⟩ := meets.call now (.Address4 rq) trivial rel
  change Link.call LinkLayerState.Mem s now (.Address4 rq) = _ at hcall
  rw [address4_is_call _ s now still, run, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hcall
  obtain ⟨rfl, rfl⟩ := hcall
  exact ⟨es, hrel, hat, hon⟩

/-- `request` at the link's own time keeps a relation that meets the spec. -/
theorem request_keeps
    (meets : Machines.Calls.MeetsRfc LinkLayerState.linkTakes LinkLayerState.linkApi r rd bound
      back backUp Rel sized sizedDown)
    {s s' : LinkLayerState.ArrayLink} {l h} (rel : Rel s l h) (now : U64)
    (still : (Machines.callNow now).val ≤ s.now.val)
    (rq : fictionet_interface_packets.AddressRequest)
    (run : discovery.Link.request LinkLayerState.Mem s s.now rq = ok s') :
    ∃ es, Rel s' (l ++ es) (h ++ [.above (.call (.Address rq)), .up (.answer .Done)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨x, s'', es, hcall, hrel, hat, hon⟩ := meets.call now (.Address rq) trivial rel
  change Link.call LinkLayerState.Mem s now (.Address rq) = _ at hcall
  rw [request_is_call _ s now still, run, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hcall
  obtain ⟨rfl, rfl⟩ := hcall
  exact ⟨es, hrel, hat, hon⟩

/-- `report` keeps a relation that meets the spec, the state unchanged, its
answer the one the spec's `Report` call hands up. -/
theorem report_keeps
    (meets : Machines.Calls.MeetsRfc LinkLayerState.linkTakes LinkLayerState.linkApi r rd bound
      back backUp Rel sized sizedDown)
    {s : LinkLayerState.ArrayLink} {l h} (rel : Rel s l h) (now : U64)
    (still : (Machines.callNow now).val ≤ s.now.val) (address : U128)
    {o : Option fictionet_interface_packets.AddressReport}
    (run : discovery.Link.report LinkLayerState.Mem s address = ok o) :
    ∃ es, Rel s (l ++ es)
        (h ++ [.above (.call (.Report address)), .up (.answer (LinkEffect.reportAnswer o))]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨x, s'', es, hcall, hrel, hat, hon⟩ := meets.call now (.Report address) trivial rel
  change Link.call LinkLayerState.Mem s now (.Report address) = _ at hcall
  rw [report_is_call _ s now still, run, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hcall
  obtain ⟨rfl, rfl⟩ := hcall
  exact ⟨es, hrel, hat, hon⟩

end Kept

end LinkDriven
