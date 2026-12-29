import LayerLinkAcceptance.InUse
import LayerLinkAcceptance.Start
import LinkLayer.Effect.Advance
import LinkLayer.Effect.Header
import LinkLayer.Effect.WrapResolved

/-! # Wrong links `LinkInUse.Meets` refuses

Each is the shipped link with one call changed: a send from another address than the link's own, a
receive limit that is not kept, a hardware address answered for and not taken. The new link of
`LinkLayerAcceptance.started` meets the premises, so none is empty. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkCalls LinkLayerAcceptance
open _root_.Link.Calls (LinkMemory)

set_option autoImplicit false

namespace LinkInUse

/-- 02:00:00:00:00:02. -/
def otherMac : Std.Array U8 6#usize := Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8]

/-- A link that sends from `otherMac`, whatever its own address. -/
def spoofing : Calls .owned := { shipped .owned with
  wrap_resolved := fun s now request mac out => do
    let (_, frame) ← Link.wrap_resolved LinkMemory.owned.mem { s with address := otherMac } now request mac out
    ok (s, frame) }

/-- A link that forgets the receive limit it is given. -/
def unlimited : Calls .owned := { shipped .owned with set_receive_limit := fun s _ => ok s }

/-- A link that answers for a new address and keeps the old one. -/
def fixed : Calls .owned := { shipped .owned with set_hardware_addr := fun s _ => ok (true, s) }

/-- 255.255.255.255. -/
def everyone : Std.Array U8 4#usize := Std.Array.make 4#usize [255#u8, 255#u8, 255#u8, 255#u8]

/-- A datagram of 46 octets to everyone on the link. -/
def toEveryone : Request := { next_hop := .V4 everyone, bytes := 46#u32, tos := 0#u8 }

/-- A frame's room: its header and the datagram. -/
def room : Slice U8 := Slice.from (List.replicate 60 0#u8) (by simp only [List.length_replicate]; scalar_tac)

/-- A new link sends to everyone at once. -/
theorem started_header {s : LinkMemory.owned.State} (start : Started s) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header LinkMemory.owned.mem s toEveryone =
      ok (.Now ⟨HEADER, (), MIN_FRAME⟩, s) := by
  have broadcast : core.num.U32.from_be_bytes everyone = core.num.U32.MAX := by decide
  have cold : Link.cached_link LinkMemory.owned.mem s core.num.U32.MAX s.now = ok none := by
    unfold Link.cached_link
    simp [start.hint, start.now, NeighbourHint.EMPTY]
  have slot : Link.destination_slot LinkMemory.owned.mem s toEveryone.next_hop =
      ok (some BROADCAST, core.num.Usize.MAX) := by
    unfold toEveryone Link.destination_slot
    simp [lift, broadcast, cold]
  have ready : LinkEffect.HeaderRun LinkMemory.owned.mem s toEveryone (.Now LinkEffect.resolvedHeader) :=
    .v4 (by simp [toEveryone, LinkEffect.sendMtu, start.device_mtu, MTU]) start.medium rfl
      (.resolved (LinkStationSend.destination_broadcast _ _ _ rfl
        (Or.inl (by rw [start.hint]; unfold NeighbourHint.EMPTY; rfl))))
  have decided := LinkEffect.decide_of_run LinkMemory.owned.mem (.now ready start.medium slot)
  rw [LinkEffect.header_prepared_now LinkMemory.owned.mem s toEveryone HEADER MIN_FRAME BROADCAST
    core.num.Usize.MAX decided]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]

/-- The link must send from its own address. -/
theorem spoofing_refused : ¬ Meets spoofing := by
  rintro ⟨-, -, meets⟩
  obtain ⟨s₀, made, start⟩ := started
  obtain ⟨Rel, Ahead, rel, -, -, -, -, sends, -⟩ := meets _ _ _ _ _ _ s₀ made
  obtain ⟨answer, s', header, -, then_⟩ := sends.send_to toEveryone rel
  have run := started_header start
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header LinkMemory.owned.mem s₀ toEveryone =
    _ at header
  rw [run] at header
  cases Result.ok_injective header
  obtain ⟨mac, -, -, -, writes⟩ := then_
  obtain ⟨frame, wrote, octets⟩ := writes everyone 0#u64 room rfl rfl (by simp [room])
  change (do
    let (_, frame) ← Link.wrap_resolved LinkMemory.owned.mem { s₀ with address := otherMac } 0#u64 toEveryone mac room
    ok (s₀, frame)) = ok (s₀, frame) at wrote
  obtain ⟨⟨changed, out⟩, ran, wrote⟩ := Library.bind_ok_inv wrote
  cases Result.ok_injective wrote
  cases LinkEffect.wrap_resolved_to_run LinkMemory.owned.mem ran with
  | bare ip => rw [show _ = Medium.Ethernet from start.medium] at ip; cases ip
  | v6 _ hop => cases hop
  | v4 _ _ _ write =>
    obtain ⟨_, again, wire⟩ := LinkStationSend.ok_of_spec
      (LinkStationSend.write_header_spec room mac otherMac _ (by simp [room]))
    rw [again] at write
    cases Result.ok_injective write
    rw [wire, start.address] at octets
    simp only [List.append_assoc] at octets
    have source := congrArg (List.take 6) (List.append_cancel_left octets)
    simp [otherMac, defaultMac] at source

/-- The link must keep the limit it is given. -/
theorem unlimited_refused : ¬ Meets unlimited := by
  rintro ⟨-, -, meets⟩
  obtain ⟨s₀, made, start⟩ := started
  obtain ⟨Rel, Ahead, rel, -, -, -, reads, -, settings⟩ := meets _ _ _ _ _ _ s₀ made
  obtain ⟨s', ran, -, ahead⟩ := settings.set_receive_limit 0#usize (settings.here rel)
  cases Result.ok_injective ran
  obtain ⟨s', _, told, -, -, rel', -⟩ := settings.advance 0#u64 ahead (by rw [start.now]; simp)
  have limit := reads.receive_limit rel'
  have advanced := LinkEffect.advance_eq LinkMemory.owned.mem s₀ 0#u64
  change Link.advance LinkMemory.owned.mem s₀ 0#u64 = _ at told
  rw [advanced] at told
  cases Result.ok_injective told
  change Link.impl.receive_limit LinkMemory.owned.mem _ = _ at limit
  unfold Link.impl.receive_limit at limit
  have same := Result.ok_injective limit
  change s₀.receive_limit = 0#usize at same
  rw [start.receive_limit] at same
  have := congrArg UScalar.val same
  scalar_tac

/-- A link that answers `true` has the address. -/
theorem fixed_refused : ¬ Meets fixed := by
  rintro ⟨-, -, meets⟩
  obtain ⟨s₀, made, start⟩ := started
  obtain ⟨Rel, Ahead, rel, -, -, -, -, -, settings⟩ := meets _ _ _ _ _ _ s₀ made
  rcases settings.set_hardware_addr (some otherMac) (settings.here rel) with ⟨-, refused⟩ | ⟨-, -, taken, -⟩
  · cases Result.ok_injective refused
  · have same := congrArg Link.address (Prod.mk.inj (Result.ok_injective taken)).2
    change s₀.address = otherMac at same
    rw [start.address] at same
    exact absurd same (by decide)

end LinkInUse
