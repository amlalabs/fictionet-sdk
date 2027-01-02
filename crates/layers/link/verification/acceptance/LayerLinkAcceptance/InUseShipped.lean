import LayerLinkAcceptance.InUse.BareIp
import LayerLinkAcceptance.InUse.Ethernet
import LayerLinkAcceptance.InUse.New
import LayerLinkAcceptance.InUse.Settings
import LayerLinkAcceptance.InUse.SmallMtu

/-! # The link that ships meets its rules in the running stack -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerForm LinkCalls LinkReceiveLimit
open _root_.Link.Calls (LinkMemory)

set_option autoImplicit false

namespace LinkInUse

/-- The clauses of `Meets` for a link the constructor built, from its kind and the relation at the start. -/
private theorem of_kind {m : LinkMemory} {config : memory.Config} {arenas : m.Arenas} {medium : Medium}
    {address : Std.Array U8 6#usize} {sources : Sources} {mtu : U32} {s₀ : m.State}
    {Base : m.State → List LinkConfigEv → LinkCrossed → Prop}
    {Behind : m.State → U64 → List LinkConfigEv → LinkCrossed → Prop}
    (made : Link.new m.mem config arenas medium address sources mtu = ok (some s₀))
    (kind : Kind medium mtu (configOf config arenas medium address sources mtu) Base Behind)
    (start : Base s₀ [] []) :
    ∃ (Rel : Relation m) (Ahead : AheadRelation m), Rel core.num.Usize.MAX s₀ [] [] ∧
      (∀ limit, Machines.Calls.MeetsRfc m.takes noCalls
        (linkConfigRfc (configOf config arenas medium address sources mtu)) _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor mtu) (fun _ _ => True) (fun _ _ => True) (Rel limit)
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor mtu)
        (arrivalEvidence := some fun frame => frame.bytes.length ≤ limit.val)) ∧
      Limited (shipped m) Rel ∧ Unwraps (shipped m) medium Rel ∧
      Reads (shipped m) medium mtu (configOf config arenas medium address sources mtu) Rel ∧
      Sends (shipped m) medium (configOf config arenas medium address sources mtu) Rel ∧
      Settings (configOf config arenas medium address sources mtu) (shipped m) config medium mtu Rel Ahead := by
  cases LinkEffect.link_new_to_run m.mem _ _ _ _ _ _ _ made with
  | created laid fit _ _ _ _ _ _ _ _ _ fields =>
    have open_ : LinkLayerTop.limited core.num.Usize.MAX s₀ = s₀ := by
      rw [LinkLayerTop.limited, ← fields.receiveLimitEq]
    have settled : Settled mtu config s₀ :=
      ⟨.new made, fields.deviceMtuEq⟩
    exact ⟨related Base mtu config, ahead Behind mtu config,
      ⟨⟨open_.symm ▸ start, fields.receiveLimitEq⟩, settled⟩, kind.meets_limited, kind.limited, kind.unwraps,
      kind.reads, kind.sends, kind.settings config (addresses_le_four laid fit)⟩

/-- **The link that ships meets its rules in the running stack**, on every memory a host's link can have. -/
theorem meets_shipped (m : LinkMemory) : Meets (shipped m) := by
  refine ⟨new_host, link_new_refuses, fun config arenas medium address sources mtu s₀ made => ?_⟩
  cases medium with
  | Ethernet =>
    by_cases large : 1280 ≤ mtu.val
    · obtain ⟨same, start, _⟩ := linkConfigRel_start_of_new config arenas .Ethernet address sources mtu s₀ rfl large made
      exact of_kind made (ethernet_kind same) start.1
    · obtain ⟨same, start, _⟩ :=
        disabledV6EthConfigRel_start_of_new config arenas .Ethernet address sources mtu s₀ rfl (by omega) made
      exact of_kind made (small_mtu_kind same (by omega)) start.1
  | Ip =>
    exact of_kind made (bare_kind (c₀ := configOf config arenas .Ip address sources mtu) rfl)
      (new_ok_bareIpConfigRel config arenas address sources mtu s₀ _ _ made)

end LinkInUse
