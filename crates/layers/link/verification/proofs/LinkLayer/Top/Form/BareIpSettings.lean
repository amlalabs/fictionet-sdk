import LinkLayer.Top.Form.BareIp.Rel

/-! # A bare IP link tests no address and supports no address lifetimes

RFC 4862 performs autoconfiguration "only on multicast-capable links" (section 4) and defines DupAddrDetectTransmits "for
each multicast-capable interface" (section 5.1). A bare IP link has the setting 0, and "An interface whose
DupAddrDetectTransmits variable is set to zero does not perform Duplicate Address Detection" (section 5.4).
No link supports a finite lifetime on an install (`supportsLifetimes`). -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory} {ahead : Prop} {c₀ : _root_.Link.Calls.Config} {s : lm.State}
  {l : List LinkConfigEv} {h : LinkCrossed}

theorem BareIpLogRel.transmits_zero (rel : BareIpLogRel ahead c₀ s l h) : c₀.transmits = 0 :=
  let ⟨_, body⟩ := rel; body.inv.transmits_zero

theorem BareIpLogRel.no_lifetimes (rel : BareIpLogRel ahead c₀ s l h) : c₀.supportsLifetimes = false :=
  let ⟨_, body⟩ := rel; body.inv.supportsLifetimes_eq

#print axioms BareIpLogRel.transmits_zero
#print axioms BareIpLogRel.no_lifetimes

end LinkLayerForm
