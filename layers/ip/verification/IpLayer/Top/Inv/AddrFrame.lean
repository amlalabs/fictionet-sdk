import IpLayer.Top.Inv.CfgFrame

/-! # Frame lemma for `IpInv` across a change of configuration and IPv4 addresses (`inv_frame_addrs`)

A step that replaces IP's configuration and its IPv4 addresses (the stack's
`configure`) states `IpInv` for the new configuration `c'`, IPv4 addresses
`e4'` and IPv6 addresses `e6'`. `inv_frame_addrs`: the step proves only the
fields that read a changed native or RFC-state part, the configuration or the
addresses (`addrReads`); every other field is carried from the old state. -/

open Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpRecord IpInvFrame PartFrame

set_option autoImplicit false

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

namespace IpInvFrame

/-- Whether an `IpInv` field's statement reads the configuration or the IPv4 or IPv6
addresses. -/
def addrReads : InvFld → Bool
  | .base .addr4 => true
  | f => cfgReads f

/-- A field that reads neither the configuration nor the addresses states the same of any. -/
theorem InvFld.holds_addrs {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c c' : Config} {e4 e4' : List Cidr4} {e6 e6' : Addresses6} {g4 : List U32}
    {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (f : InvFld)
    (hr : addrReads f = false) (h : f.holds mem c e4 e6 g4 g6 s q) :
    f.holds mem c' e4' e6' g4 g6 s q := by
  cases f with
  | holdNone => exact h
  | base g => cases g <;> first | exact h | simp [addrReads, cfgReads] at hr

/-- **Frame lemma across a change of configuration and addresses.** A step that changes only
the native parts `changed` and the RFC-state parts `specChanged`, and may change the
configuration to `c'`, the IPv4 addresses to `e4'` and the IPv6 addresses to `e6'`, keeps
every field that reads none of them. -/
theorem inv_frame_addrs
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c c' : Config} {e4 e4' : List Cidr4}
    {e6 e6' : Addresses6} {g4 : List U32} {g6 : List U128}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q' : Whole.State}
    (h : IpInv mem c e4 e6 g4 g6 s q) (changed : List Part) (specChanged : List SpecPart)
    (same : ∀ p, p ∉ changed → p.Same s s')
    (specSame : ∀ p, p ∉ specChanged → p.Same q q')
    (rest : ∀ f : InvFld, (f.Touched changed specChanged || addrReads f) = true →
      f.holds mem c' e4' e6' g4 g6 s' q') :
    IpInv mem c' e4' e6' g4 g6 s' q' := by
  refine (inv_iff mem c' e4' e6' g4 g6 s' q').2 fun f => ?_
  cases ht : (f.Touched changed specChanged || addrReads f) with
  | true => exact rest f ht
  | false =>
    have hboth := Bool.or_eq_false_iff.mp ht
    exact InvFld.holds_addrs f hboth.2
      (f.frame (fun p hp => same p (untouched_parts hboth.1 p hp))
        (fun p hp => specSame p (untouched_spec hboth.1 p hp)) (InvFld.ofInv h f))

end IpInvFrame
