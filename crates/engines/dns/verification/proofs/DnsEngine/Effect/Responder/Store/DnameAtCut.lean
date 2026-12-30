import DnsEngine.Effect.Responder.Store.Kinds

/-! # `Server::dname_at_cut`, the one place proofs read it

It asks for a DNAME record at the owner of a new NS record below the origin, and for an NS record at the owner of a new DNAME record. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- What `dname_at_cut` answers, for the TYPEs but DNAME. -/
inductive DnameAtCut (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8) (kind : U16) : Bool → Prop
  | other (notNs : ¬ kind = responder.store.NS) : DnameAtCut s zone x kind false
  | ns {zr : responder.ZoneRow} {o : Slice U8} {strict : Bool} {dname : Option Usize} (isNs : kind = responder.store.NS)
      (read : responder.store.Server.zone MI s zone = ok zr) (octets : responder.store.Server.octets MI s = ok o)
      (below : responder.names.strictly_below x 0#usize o zr.origin = ok strict)
      (first : responder.store.Server.first_at MI s zone x 0#usize (some responder.store.DNAME) = ok dname) :
      DnameAtCut s zone x kind (strict && dname.isSome)

theorem dname_at_cut_runs {s : responder.Server M Z R B O S X} {zone : Usize} {x : Slice U8} {kind : U16} {b : Bool}
    (notDname : ¬ kind = responder.store.DNAME) (run : DnameAtCut MI s zone x kind b) :
    responder.store.Server.dname_at_cut MI s zone x kind = ok b := by
  unfold responder.store.Server.dname_at_cut
  cases run with
  | other notNs => simp only [notNs, notDname, ↓reduceIte]
  | ns isNs read octets below first => simp only [isNs, ↓reduceIte, read, octets, below, first, bind_ok]; rfl

end DnsEffect.Responder.Store
