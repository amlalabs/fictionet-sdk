import LinkLayer.Lemmas.StationSend.DestinationSlot
import LinkLayer.Top.HeaderWaits

/-! # What `send_to` answers, and the header it answers from

`send_to`, `header` and `prepare_header` give one answer. Only a ready header may leave another link. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

variable {M A N O N6 R6 D6 Ow OU : Type} {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
  {s next : Link M A N O N6 R6 D6 Ow OU} {request : fictionet_interface_packets.Frame U32}

local notation "header" => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header

/-- What a successful `send_to` says of the other two calls and of the link it leaves. -/
theorem send_to_prepared {answer : SendTo} (ran : Link.send_to mem s request = ok (answer, next)) :
    match answer with
    | .Now mac => ∃ len least, Link.prepare_header mem s request = ok (.Now ⟨len, mac, least⟩, next) ∧
        header mem s request = ok (.Now ⟨len, (), least⟩, next)
    | .Later => next = s ∧ Link.prepare_header mem s request = ok (.Later, s) ∧ header mem s request = ok (.Later, s)
    | .Never why => next = s ∧ Link.prepare_header mem s request = ok (.Never why, s) ∧
        header mem s request = ok (.Never why, s) := by
  unfold Link.send_to at ran
  obtain ⟨⟨ready, after⟩, prepared, ran⟩ := Library.bind_ok_inv ran
  have headed := (LinkEffect.send_to_header mem s request ready after prepared).2
  cases ready with
  | Now hd => cases Library.ok_inj ran; exact ⟨hd.len, hd.least, prepared, headed⟩
  | Later | Never _ =>
    cases Library.ok_inj ran
    cases prepare_header_waits (fun _ same => by cases same) prepared
    exact ⟨rfl, prepared, headed⟩

/-- A next hop the link refuses for good gets no header, and the link stays as it was. -/
theorem header_refused {why} (refused : LinkEffect.HeaderRun mem s request (.Never why)) :
    header mem s request = ok (.Never why, s) := by
  obtain ⟨_, _, decided⟩ := LinkEffect.decide_of_header mem refused
  refine (LinkEffect.send_to_header mem s request (.Never why) s ?_).2
  unfold Link.prepare_header
  rw [LinkEffect.decide_of_run mem decided, Std.bind_ok]
  rfl

/-- On Ethernet a ready header is the 14 octets of Ethernet II, in a frame of at least 60. -/
theorem header_ethernet {hd} (ethernet : s.medium = .Ethernet) (ran : header mem s request = ok (.Now hd, next)) :
    hd = ⟨HEADER, (), MIN_FRAME⟩ := by
  cases (LinkEffect.header_effect mem s request _).mp (LinkEffect.header_answer_of_ok mem s next request _ ran) with
  | bare _ _ ip => rw [ethernet] at ip; cases ip
  | v4 _ _ _ send => cases send; rfl
  | v6 _ _ _ _ send => cases send; rfl

/-- On bare IP no next hop waits for its address. -/
theorem header_bare_not_later (bare : s.medium = .Ip) : header mem s request ≠ ok (.Later, next) := by
  intro ran
  cases (LinkEffect.header_effect mem s request _).mp (LinkEffect.header_answer_of_ok mem s next request _ ran) with
  | v4 _ eth _ _ | v6 _ _ eth _ _ => rw [bare] at eth; cases eth

/-- A packet to 255.255.255.255 never waits: every station on the link is meant. -/
theorem header_limited_not_later (to_ : request.next_hop = .V4 (core.num.U32.to_be_bytes core.num.U32.MAX)) :
    header mem s request ≠ ok (.Later, next) := by
  intro ran
  cases (LinkEffect.header_effect mem s request _).mp (LinkEffect.header_answer_of_ok mem s next request _ ran) with
  | v6 _ _ _ hop => cases to_.symm.trans hop
  | v4 _ _ hop send =>
    cases to_.symm.trans hop
    cases send with
    | waiting dest =>
      obtain ⟨_, slotted⟩ := (LinkEffect.destination_effect mem s _ _).mp dest
      have all := AddressOctets.u32_from_to core.num.U32.MAX
      have cached := LinkEffect.cached_link_eq mem s core.num.U32.MAX s.now
      split at cached
      · have found := LinkEffect.destination_slot_v4_cached mem s _ _ (by rw [all, LinkEffect.link_local_broadcast_eq]; decide) (all.symm ▸ cached)
        cases Library.ok_inj (slotted.symm.trans found)
      · cases Library.ok_inj (slotted.symm.trans (LinkEffect.destination_slot_broadcast mem s _ all cached))

end LinkLayerTop
