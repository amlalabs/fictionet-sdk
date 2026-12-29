import LayerLinkAcceptance.InUse
import LayerRfc.Restrict
import LinkLayer.Step.Called

/-! # What every call of the link in use keeps -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerTop LinkLayerArp

set_option autoImplicit false

namespace LinkInUse

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Calls lead to the link, and its device MTU is the constructor's. -/
structure Settled (mtu : U32) (config : memory.Config) (s : lm.State) : Prop where
  called : LinkCalled config True s
  device_mtu : s.device_mtu = mtu

variable {mtu : U32} {config : memory.Config} {s s' : lm.State}

/-- A call that is made of the link's steps, and so keeps its MTU. -/
theorem Settled.after (settled : Settled mtu config s) (called : LinkCalled config True s → LinkCalled config True s')
    (keeps : ∀ {P : lm.State → Prop}, Keeper P → P s → P s') : Settled mtu config s' :=
  ⟨called settled.called, keeps (heldKeeper fun same old => (congrArg (·.1.1) same).trans old) settled.device_mtu⟩

/-- Every call of the layer keeps it. -/
theorem settled_keeps (R : lm.State → Prop) :
    Machines.Calls.Keeps lm.takes noCalls R (Settled mtu config) where
  arrive _ p ran := p.after (.arrive · ran) fun K old => arrive_preserves K old ran
  refused {s _ now why} _ p ran := p.after (.refused (now := now) (why := why) · ran) fun _ old =>
    Library.ok_inj ((LinkEffect.refused_eq lm.mem s now why).symm.trans ran) ▸ old
  call _ p ran := (Library.ok_pair_inj ran).2 ▸ p
  pull _ p ran := p.after (.pull · ran) fun K old => pull_preserves K old ran
  header _ p ran := ⟨.header p.called ran, by
    obtain ⟨frame, -⟩ := header_preserves_coherent p.called.ready.2.1.1 ran
    rw [frame]; exact p.device_mtu⟩
  wrap _ p ran := p.after (.wrap · ran) fun K old => wrap_preserves K.sending old ran
  want _ p ran := p.after (.want · ran) fun K old => want_preserves K.sending old ran
  prepare _ p ran := p.after (.prepare · ran) fun K old => prepare_preserves K.sending old ran
  emit _ p ran := p.after (.emit · ran) fun K old => emit_preserves K.sending old ran
  unsent {_ _ _ why} _ p ran :=
    p.after (.unsent (why := why) · ran) fun K old => unsent_preserves (why := why) K.sending old ran
  deferred _ p ran := p.after (.deferred trivial · ran) fun K old => deferred_preserves K old ran
  unblocked _ p ran := p.after (.unblocked · ran) fun K old => unblocked_preserves K old ran
  release {_ _ _ _} p ran := Library.ok_inj ran ▸ p

end LinkInUse
