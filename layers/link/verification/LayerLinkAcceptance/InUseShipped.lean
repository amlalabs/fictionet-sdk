import LayerLinkAcceptance.InUse.BareIp
import LayerLinkAcceptance.InUse.Ethernet
import LayerLinkAcceptance.InUse.New
import LayerLinkAcceptance.InUse.Settings
import LayerLinkAcceptance.InUse.SmallMtu

/-! # The link that ships meets its rules in the running stack -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerForm LinkCalls LinkReceiveLimit

set_option autoImplicit false

namespace LinkInUse

/-- The clauses of `Meets` for a link the constructor built, from its kind and the relation at the start. -/
private theorem of_kind {config : memory.Config} {arenas : ArrayArenas} {medium : Medium}
    {address : Std.Array U8 6#usize} {sources : Sources} {mtu : U32} {s₀ : ArrayLink}
    {Base : ArrayLink → List LinkConfigEv → LinkCrossed → Prop}
    {Behind : ArrayLink → U64 → List LinkConfigEv → LinkCrossed → Prop}
    (made : Link.new Mem config arenas medium address sources mtu = ok (some s₀))
    (kind : Kind medium mtu (configOf config arenas medium address sources mtu) Base Behind)
    (start : Base s₀ [] []) :
    ∃ (Rel : Relation) (Ahead : AheadRelation), Rel core.num.Usize.MAX s₀ [] [] ∧
      (∀ limit, Machines.Calls.MeetsRfc linkTakes noCalls
        (linkConfigRfc (configOf config arenas medium address sources mtu)) _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor mtu) (fun _ _ => True) (fun _ _ => True) (Rel limit)
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor mtu)
        (arrivalEvidence := some fun frame => frame.bytes.length ≤ limit.val)) ∧
      Limited shipped Rel ∧ Unwraps shipped medium Rel ∧
      Reads shipped medium mtu (configOf config arenas medium address sources mtu) Rel ∧
      Sends shipped medium (configOf config arenas medium address sources mtu) Rel ∧
      Settings shipped config medium mtu Rel Ahead := by
  cases LinkEffect.link_new_to_run Mem _ _ _ _ _ _ _ made with
  | created laid fit _ _ _ _ _ _ _ _ _ fields =>
    have open_ : unboundedReceive s₀ = s₀ := by
      rw [unboundedReceive, ← fields.receiveLimitEq]
    have settled : Settled mtu config.addresses s₀ :=
      ⟨.new made, by rw [LinkLayerArp.settingParts, fields.deviceMtuEq, fields.broadcastsCapacityEq]⟩
    exact ⟨related Base mtu config.addresses, ahead Behind mtu config.addresses,
      ⟨⟨open_.symm ▸ start, fields.receiveLimitEq⟩, settled⟩, kind.meets_limited, kind.limited, kind.unwraps,
      kind.reads, kind.sends, kind.settings config (addresses_le_four laid fit)⟩

/-- **The link that ships meets its rules in the running stack**. -/
theorem meets_shipped : Meets shipped := by
  refine ⟨new_default, fun config arenas medium address sources mtu s₀ made => ?_⟩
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
      (new_ok_bareIpConfigRel config arenas address sources mtu s₀ _ made)

end LinkInUse
