import DnsEngine.Effect.Responder.Store.Kinds
import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::dname_at_cut`, the one place proofs read it

It asks for a DNAME record at the owner of a new NS record below the origin, and for an NS record at the owner of a new DNAME record. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- What `dname_at_cut` answers. `other` is the TYPE that it looks for beside a record of the TYPE `kind`. -/
inductive DnameAtCut (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8) (kind : U16) : Bool → Prop
  | free (notNs : ¬ kind = responder.store.NS) (notDname : ¬ kind = responder.store.DNAME) : DnameAtCut s zone x kind false
  | asked {other : U16} {zr : responder.ZoneRow} {o : Slice U8} {strict : Bool} {found : Option Usize}
      (pair : kind = responder.store.NS ∧ other = responder.store.DNAME ∨ kind = responder.store.DNAME ∧ other = responder.store.NS)
      (read : responder.store.Server.zone MI s zone = ok zr) (octets : responder.store.Server.octets MI s = ok o)
      (below : responder.names.strictly_below x 0#usize o zr.origin = ok strict)
      (first : responder.store.Server.first_at MI s zone x 0#usize (some other) = ok found) :
      DnameAtCut s zone x kind (strict && found.isSome)

theorem dname_at_cut_effect (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8) (kind : U16) (b : Bool) :
    responder.store.Server.dname_at_cut MI s zone x kind = ok b ↔ DnameAtCut MI s zone x kind b := by
  have apart : ¬ responder.store.DNAME = responder.store.NS := by simp [DNAME_eq, NS_eq]
  unfold responder.store.Server.dname_at_cut
  constructor
  · intro run
    split_ifs at run
    rotate_right
    · obtain rfl := DnsEffect.Lib.ok_inj run
      exact .free ‹_› ‹_›
    all_goals
      obtain ⟨_, read, run⟩ := bind_ok_iff.mp run
      obtain ⟨_, octets, run⟩ := bind_ok_iff.mp run
      obtain ⟨_, below, run⟩ := bind_ok_iff.mp run
      obtain ⟨_, first, run⟩ := bind_ok_iff.mp run
      obtain rfl := DnsEffect.Lib.ok_inj run
      exact .asked (by tauto) read octets below first
  · rintro (⟨notNs, notDname⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, read, octets, below, first⟩)
    · simp only [notNs, notDname, ↓reduceIte]
    all_goals simp only [apart, ↓reduceIte, read, octets, below, first, bind_ok]; rfl

end DnsEffect.Responder.Store
