import IpLayer.Inv.IpInv.Fld

/-! # Frame lemmas for `IpInv0` and `IpInv`

`inv0_iff` and `inv_iff` check in both directions that the fields' `holds`
are exactly `IpInv0` and `IpInv`.

`IpInv0.frame` and `IpInv.frame`: a step names the native `Part`s and
RFC-state `SpecPart`s it changes and proves only the fields that read one of
them; every other field is carried from the old state. -/

open Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpRecord IpInvFrame PartFrame

set_option autoImplicit false

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}

namespace IpInvFrame

theorem inv0_iff (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (c : Config) (e4 : List Cidr4)
    (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (q : Whole.State) :
    IpInv0 mem c e4 e6 g4 g6 s q ↔ ∀ f : Fld, f.holds mem c e4 e6 g4 g6 s q := by
  constructor
  · exact Fld.ofInv
  · intro h
    exact
      { memLaws := h .memLaws,
        cfgEq := h .cfgEq,
        cfgOk := h .cfgOk,
        pmax := h .pmax,
        addr4 := h .addr4,
        addr6 := h .addr6,
        groups4Len := h .groups4Len,
        groups4Take := h .groups4Take,
        groups6Len := h .groups6Len,
        groups6Take := h .groups6Take,
        last4 := h .last4,
        last4Redir := h .last4Redir,
        last6 := h .last6,
        reasm := h .reasm,
        reasmV4Ok := h .reasmV4Ok,
        owed := h .owed,
        icmpCountHalf := h .icmpCountHalf,
        icmpSizeMtu := h .icmpSizeMtu,
        icmpSizeMax := h .icmpSizeMax,
        owedOk := h .owedOk,
        limit := h .limit,
        limit4 := h .limit4,
        limitLeNow := h .limitLeNow,
        nowBelowMax := h .nowBelowMax,
        paths := h .paths,
        sent4Atomic := h .sent4Atomic,
        heldNone := h .heldNone,
        anyIpOff := h .anyIpOff,
        routes4Empty := h .routes4Empty,
        routes6Empty := h .routes6Empty,
        slotsFrozen := h .slotsFrozen,
        ringFrozen := h .ringFrozen,
        dataRoom := h .dataRoom,
        sound := h .sound,
        v4Live := h .v4Live,
        pmtu6Paths := h .pmtu6Paths,
        pmtu6Table := h .pmtu6Table,
        pmtu4Cache := h .pmtu4Cache,
        pmtu4Floor := h .pmtu4Floor,
        acquiring4 := h .acquiring4 }

theorem inv_iff (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (c : Config) (e4 : List Cidr4)
    (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (q : Whole.State) :
    IpInv mem c e4 e6 g4 g6 s q ↔ ∀ f : InvFld, f.holds mem c e4 e6 g4 g6 s q := by
  constructor
  · exact InvFld.ofInv
  · intro h
    exact
      { memLaws := h (.base .memLaws),
        cfgEq := h (.base .cfgEq),
        cfgOk := h (.base .cfgOk),
        pmax := h (.base .pmax),
        addr4 := h (.base .addr4),
        addr6 := h (.base .addr6),
        groups4Len := h (.base .groups4Len),
        groups4Take := h (.base .groups4Take),
        groups6Len := h (.base .groups6Len),
        groups6Take := h (.base .groups6Take),
        last4 := h (.base .last4),
        last4Redir := h (.base .last4Redir),
        last6 := h (.base .last6),
        reasm := h (.base .reasm),
        reasmV4Ok := h (.base .reasmV4Ok),
        owed := h (.base .owed),
        icmpCountHalf := h (.base .icmpCountHalf),
        icmpSizeMtu := h (.base .icmpSizeMtu),
        icmpSizeMax := h (.base .icmpSizeMax),
        owedOk := h (.base .owedOk),
        limit := h (.base .limit),
        limit4 := h (.base .limit4),
        limitLeNow := h (.base .limitLeNow),
        nowBelowMax := h (.base .nowBelowMax),
        paths := h (.base .paths),
        sent4Atomic := h (.base .sent4Atomic),
        heldNone := h (.base .heldNone),
        anyIpOff := h (.base .anyIpOff),
        routes4Empty := h (.base .routes4Empty),
        routes6Empty := h (.base .routes6Empty),
        slotsFrozen := h (.base .slotsFrozen),
        ringFrozen := h (.base .ringFrozen),
        dataRoom := h (.base .dataRoom),
        sound := h (.base .sound),
        v4Live := h (.base .v4Live),
        pmtu6Paths := h (.base .pmtu6Paths),
        pmtu6Table := h (.base .pmtu6Table),
        pmtu4Cache := h (.base .pmtu4Cache),
        pmtu4Floor := h (.base .pmtu4Floor),
        acquiring4 := h (.base .acquiring4),
        holdNone := h .holdNone }

end IpInvFrame

namespace IpLayerSend

/-- Frame lemma for `IpInv0`: a step that changes only the native parts
`changed` and the RFC-state parts `specChanged` keeps every field that reads
none of them. -/
theorem IpInv0.frame
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb} {c : Config} {e4 : List Cidr4}
    {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q q' : Whole.State}
    (h : IpInv0 mem c e4 e6 g4 g6 s q) (changed : List Part) (specChanged : List SpecPart)
    (same : ∀ p, p ∉ changed → p.Same s s')
    (specSame : ∀ p, p ∉ specChanged → p.Same q q')
    (rest : ∀ f : Fld, touched f.reads f.specReads changed specChanged = true → f.holds mem c e4 e6 g4 g6 s' q') :
    IpInv0 mem c e4 e6 g4 g6 s' q' := by
  refine (inv0_iff mem c e4 e6 g4 g6 s' q').2 fun f => ?_
  cases ht : touched f.reads f.specReads changed specChanged with
  | true => exact rest f ht
  | false =>
    exact f.frame (fun p hp => same p (untouched_parts ht p hp))
      (fun p hp => specSame p (untouched_spec ht p hp)) (Fld.ofInv h f)

/-- Frame lemma for `IpInv`: a step that changes only the native parts
`changed` and the RFC-state parts `specChanged` keeps every field that reads
none of them. -/
theorem IpInv.frame
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb} {c : Config} {e4 : List Cidr4}
    {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q q' : Whole.State}
    (h : IpInv mem c e4 e6 g4 g6 s q) (changed : List Part) (specChanged : List SpecPart)
    (same : ∀ p, p ∉ changed → p.Same s s')
    (specSame : ∀ p, p ∉ specChanged → p.Same q q')
    (rest : ∀ f : InvFld, touched f.reads f.specReads changed specChanged = true →
      f.holds mem c e4 e6 g4 g6 s' q') :
    IpInv mem c e4 e6 g4 g6 s' q' := by
  refine (inv_iff mem c e4 e6 g4 g6 s' q').2 fun f => ?_
  cases ht : touched f.reads f.specReads changed specChanged with
  | true => exact rest f ht
  | false =>
    exact f.frame (fun p hp => same p (untouched_parts ht p hp))
      (fun p hp => specSame p (untouched_spec ht p hp)) (InvFld.ofInv h f)

end IpLayerSend
