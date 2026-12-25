import IpLayer.Inv.IpInv.FrameTactic

/-! # Frame lemma for `IpInv` across a configuration change (`inv_frame_cfg`)

A step that changes IP's configuration or its IPv6 addresses (the stack's
`configure6`) states `IpInv` for the new configuration `c'` and addresses
`e6'`. `inv_frame_cfg`: the step proves only the fields that read a changed
native or RFC-state part, or the configuration or addresses themselves
(`cfgReads`); every other field is carried from the old state. -/

open Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpRecord IpInvFrame PartFrame

set_option autoImplicit false

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

namespace IpInvFrame

/-- Whether an `IpInv` field's statement reads the configuration or the IPv6 addresses. -/
def cfgReads : InvFld → Bool
  | .base .cfgEq | .base .cfgOk | .base .pmax | .base .addr6 | .base .last4 | .base .last6
  | .base .reasm | .base .reasmV4Ok | .base .icmpSizeMtu | .base .owedOk | .base .paths
  | .base .anyIp | .base .expiry6Min | .base .expiry4Min | .base .dataRoom | .base .pmtu => true
  | .base .ident4Clock | .base .ident4Deadline | .base .sent4Ids | .base .six
  | .base .redirGateway | .base .redirStands | .base .loopback | .base .gateway4 | .base .timeout4 | .base .timeoutHalf => true
  | _ => false

/-- A field that reads neither the configuration nor the IPv6 addresses states the same of
any. -/
theorem InvFld.holds_cfg {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c c' : Config} {e4 : List Cidr4} {e6 e6' : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (f : InvFld)
    (hr : cfgReads f = false) (h : f.holds mem c e4 e6 g4 g6 s q) :
    f.holds mem c' e4 e6' g4 g6 s q := by
  cases f with
  | holdNone => exact h
  | base g => cases g <;> first | exact h | simp [cfgReads] at hr

/-- **Frame lemma across a configuration change.** A step that changes only the native parts
`changed` and the RFC-state parts `specChanged`, and may change the configuration to `c'` and
the IPv6 addresses to `e6'`, keeps every field that reads none of them. -/
theorem inv_frame_cfg
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c c' : Config} {e4 : List Cidr4}
    {e6 e6' : Addresses6} {g4 : List U32} {g6 : List U128}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q' : Whole.State}
    (h : IpInv mem c e4 e6 g4 g6 s q) (changed : List Part) (specChanged : List SpecPart)
    (same : ∀ p, p ∉ changed → p.Same s s')
    (specSame : ∀ p, p ∉ specChanged → p.Same q q')
    (rest : ∀ f : InvFld, (f.Touched changed specChanged || cfgReads f) = true →
      f.holds mem c' e4 e6' g4 g6 s' q') :
    IpInv mem c' e4 e6' g4 g6 s' q' := by
  refine (inv_iff mem c' e4 e6' g4 g6 s' q').2 fun f => ?_
  cases ht : (f.Touched changed specChanged || cfgReads f) with
  | true => exact rest f ht
  | false =>
    have hboth := Bool.or_eq_false_iff.mp ht
    exact InvFld.holds_cfg f hboth.2
      (f.frame (fun p hp => same p (untouched_parts hboth.1 p hp))
        (fun p hp => specSame p (untouched_spec hboth.1 p hp)) (InvFld.ofInv h f))

/-- The IPv6 path MTU relation reads only the cache's storage, its counts, whether anything is
learned, and the expiry: a host that keeps them keeps it. -/
theorem pmtu6Related_of_host {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {count link aged : Nat} {paths : List PathEntry}
    (hp : h'.pmtu6 = h.pmtu6) (hn : h'.path_mtu_entries = h.path_mtu_entries)
    (hh : h'.has_pmtu6 = h.has_pmtu6)
    (hexp : h'.config.path_mtu_expiry_ms = h.config.path_mtu_expiry_ms)
    (e : Pmtu6Related mem h count link aged paths) : Pmtu6Related mem h' count link aged paths := by
  obtain ⟨en, v, c1, p1, t1⟩ := e
  refine ⟨en, ?_, by rw [hn]; exact c1, by rw [hexp]; exact p1, t1⟩
  unfold IpLayerPmtu.Pmtu6View at v ⊢
  rw [hp, hn, hh]
  exact v

/-- The IPv4 path MTU relation reads only the cache's storage, its counts, whether anything is
learned, the link MTU and the expiry: a host that keeps them keeps it. -/
theorem pmtu4Related_of_host {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {aged : Nat} {cache : Whole.Pmtu4Cache}
    (hp : h'.pmtu4 = h.pmtu4) (hn : h'.path_mtu_entries = h.path_mtu_entries)
    (hh : h'.has_pmtu4 = h.has_pmtu4) (hmtu : h'.config.mtu = h.config.mtu)
    (hexp : h'.config.path_mtu_expiry_ms = h.config.path_mtu_expiry_ms)
    (e : Pmtu4Related mem h aged cache) : Pmtu4Related mem h' aged cache := by
  obtain ⟨en, v, c1, f1, t1⟩ := e
  refine ⟨en, ?_, by rw [hn, hexp]; exact c1, by rw [hmtu]; exact f1, by rw [hn, hexp]; exact t1⟩
  unfold IpLayerPmtu.Pmtu4View at v ⊢
  rw [hp, hn, hh]
  exact v

end IpInvFrame
