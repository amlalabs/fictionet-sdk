import LayerLinkAcceptance.InUse
import LayerRfc.Restrict
import LinkLayer.Step.Called

/-! # What every call of the link in use keeps -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerTop LinkLayerArp

set_option autoImplicit false

namespace LinkInUse

/-- Calls lead to the link, and the device MTU and the room for directed broadcasts are the constructor's. -/
structure Settled (mtu : U32) (room : Usize) (s : ArrayLink) : Prop where
  called : LinkCalled s
  settings : settingParts s = (mtu, room)

variable {mtu : U32} {room : Usize} {s s' : ArrayLink}

theorem Settled.device_mtu (settled : Settled mtu room s) : s.device_mtu = mtu := congrArg (·.1) settled.settings

theorem Settled.broadcasts_capacity (settled : Settled mtu room s) : s.broadcasts_capacity = room :=
  congrArg (·.2) settled.settings

/-- A call that is made of the link's steps, and so keeps the settings. -/
theorem Settled.after (settled : Settled mtu room s) (called : LinkCalled s → LinkCalled s')
    (keeps : ∀ {P : ArrayLink → Prop}, Keeper P → P s → P s') : Settled mtu room s' :=
  ⟨called settled.called, keeps (settingsKeeper (R := (· = (mtu, room)))) settled.settings⟩

/-- Every call of the layer keeps it. -/
theorem settled_keeps (R : ArrayLink → Prop) :
    Machines.Calls.Keeps linkTakes noCalls R (Settled mtu room) where
  arrive _ p ran := p.after (.arrive · ran) fun K old => arrive_preserves K old ran
  refused {s _ now why} _ p ran := p.after (.refused (now := now) (why := why) · ran) fun _ old =>
    Library.ok_inj ((LinkEffect.refused_eq Mem s now why).symm.trans ran) ▸ old
  call _ p ran := (Library.ok_pair_inj ran).2 ▸ p
  pull _ p ran := p.after (.pull · ran) fun K old => pull_preserves K old ran
  header _ p ran := ⟨.header p.called ran, by
    obtain ⟨frame, -⟩ := header_preserves_coherent p.called.ready.2.1.1 ran
    rw [frame]; exact p.settings⟩
  wrap _ p ran := p.after (.wrap · ran) fun K old => wrap_preserves K old ran
  want _ p ran := p.after (.want · ran) fun K old => want_preserves K old ran
  prepare _ p ran := p.after (.prepare · ran) fun K old => prepare_preserves K old ran
  emit _ p ran := p.after (.emit · ran) fun K old => emit_preserves K old ran
  unsent {_ _ _ why} _ p ran :=
    p.after (.unsent (why := why) · ran) fun K old => unsent_preserves (why := why) K old ran
  deferred _ p ran := p.after (.deferred · ran) fun K old => deferred_preserves K old ran
  unblocked _ p ran := p.after (.unblocked · ran) fun K old => unblocked_preserves K old ran
  release {_ _ _ _} p ran := Library.ok_inj ran ▸ p

end LinkInUse
