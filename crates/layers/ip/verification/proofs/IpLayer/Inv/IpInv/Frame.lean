import IpLayer.Inv.IpInv.Fld
import IpLayer.Top.PlacesTaken

/-! # Frame lemmas for `IpInv0` and `IpInv`

`inv0_iff` and `inv_iff` check in both directions that the fields' `holds`
are exactly `IpInv0` and `IpInv`.

`inv0_frame` and `inv_frame`: a step names the native `Part`s and
RFC-state `SpecPart`s it changes and proves only the fields that read one of
them; every other field is carried from the old state. -/

open Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpRecord IpInvFrame PartFrame

set_option autoImplicit false

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

namespace IpInvFrame

theorem inv0_iff (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (e4 : List Cidr4)
    (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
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
        redirGateway := h .redirGateway,
        redirStands := h .redirStands,
        last6 := h .last6,
        reasm := h .reasm,
        reasmV4Ok := h .reasmV4Ok,
        owed := h .owed,
        icmpCountHalf := h .icmpCountHalf,
        icmpSizeData := h .icmpSizeData,
        owedOk := h .owedOk,
        limit := h .limit,
        limit4 := h .limit4,
        limitLeNow := h .limitLeNow,
        nowBelowMax := h .nowBelowMax,
        paths := h .paths,
        ident4Key := h .ident4Key,
        counts6 := h .counts6,
        heldNone := h .heldNone,
        anyIp := h .anyIp,
        routes4Empty := h .routes4Empty,
        routes6Empty := h .routes6Empty,
        noReports := h .noReports,
        expiry6Min := h .expiry6Min,
        expiry4Min := h .expiry4Min,
        agedLe := h .agedLe,
        slotsFrozen := h .slotsFrozen,
        ringFrozen := h .ringFrozen,
        placesFrozen := h .placesFrozen,
        ringPos := h .ringPos,
        waits := h .waits,
        dataRoom := h .dataRoom,
        reassemblyData4 := h .reassemblyData4,
        sound := h .sound,
        v4Live := h .v4Live,
        pmtu := h .pmtu,
        pmtu4 := h .pmtu4,
        acquiring4 := h .acquiring4,
        loopback := h .loopback,
        gateway4 := h .gateway4,
        timeout4 := h .timeout4,
        timeoutHalf := h .timeoutHalf,
        sixLen := h .sixLen,
        six := h .six,
        sixFit := h .sixFit }

theorem inv_iff (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (e4 : List Cidr4)
    (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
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
        redirGateway := h (.base .redirGateway),
        redirStands := h (.base .redirStands),
        last6 := h (.base .last6),
        reasm := h (.base .reasm),
        reasmV4Ok := h (.base .reasmV4Ok),
        owed := h (.base .owed),
        icmpCountHalf := h (.base .icmpCountHalf),
        icmpSizeData := h (.base .icmpSizeData),
        owedOk := h (.base .owedOk),
        limit := h (.base .limit),
        limit4 := h (.base .limit4),
        limitLeNow := h (.base .limitLeNow),
        nowBelowMax := h (.base .nowBelowMax),
        paths := h (.base .paths),
        ident4Key := h (.base .ident4Key),
        counts6 := h (.base .counts6),
        heldNone := h (.base .heldNone),
        anyIp := h (.base .anyIp),
        routes4Empty := h (.base .routes4Empty),
        routes6Empty := h (.base .routes6Empty),
        noReports := h (.base .noReports),
        expiry6Min := h (.base .expiry6Min),
        expiry4Min := h (.base .expiry4Min),
        agedLe := h (.base .agedLe),
        slotsFrozen := h (.base .slotsFrozen),
        ringFrozen := h (.base .ringFrozen),
        placesFrozen := h (.base .placesFrozen),
        ringPos := h (.base .ringPos),
        waits := h (.base .waits),
        dataRoom := h (.base .dataRoom),
        reassemblyData4 := h (.base .reassemblyData4),
        sound := h (.base .sound),
        v4Live := h (.base .v4Live),
        pmtu := h (.base .pmtu),
        pmtu4 := h (.base .pmtu4),
        acquiring4 := h (.base .acquiring4),
        loopback := h (.base .loopback),
        gateway4 := h (.base .gateway4),
        timeout4 := h (.base .timeout4),
        timeoutHalf := h (.base .timeoutHalf),
        sixLen := h (.base .sixLen),
        six := h (.base .six),
        sixFit := h (.base .sixFit),
        holdNone := h .holdNone }


/-- Frame lemma for `IpInv0`: a step that changes only the native parts
`changed` and the RFC-state parts `specChanged` keeps every field that reads
none of them. -/
theorem inv0_frame
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q' : Whole.State}
    (h : IpInv0 mem c e4 e6 g4 g6 s q) (changed : List Part) (specChanged : List SpecPart)
    (same : ∀ p, p ∉ changed → p.Same s s')
    (specSame : ∀ p, p ∉ specChanged → p.Same q q')
    (rest : ∀ f : Fld, f.Touched changed specChanged = true → f.holds mem c e4 e6 g4 g6 s' q') :
    IpInv0 mem c e4 e6 g4 g6 s' q' := by
  refine (inv0_iff mem c e4 e6 g4 g6 s' q').2 fun f => ?_
  cases ht : f.Touched changed specChanged with
  | true => exact rest f ht
  | false =>
    exact f.frame (fun p hp => same p (untouched_parts ht p hp))
      (fun p hp => specSame p (untouched_spec ht p hp)) (Fld.ofInv h f)

/-- Frame lemma for `IpInv`: a step that changes only the native parts
`changed` and the RFC-state parts `specChanged` keeps every field that reads
none of them. -/
theorem inv_frame
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q' : Whole.State}
    (h : IpInv mem c e4 e6 g4 g6 s q) (changed : List Part) (specChanged : List SpecPart)
    (same : ∀ p, p ∉ changed → p.Same s s')
    (specSame : ∀ p, p ∉ specChanged → p.Same q q')
    (rest : ∀ f : InvFld, f.Touched changed specChanged = true →
      f.holds mem c e4 e6 g4 g6 s' q') :
    IpInv mem c e4 e6 g4 g6 s' q' := by
  refine (inv_iff mem c e4 e6 g4 g6 s' q').2 fun f => ?_
  cases ht : f.Touched changed specChanged with
  | true => exact rest f ht
  | false =>
    exact f.frame (fun p hp => same p (untouched_parts ht p hp))
      (fun p hp => specSame p (untouched_spec ht p hp)) (InvFld.ofInv h f)

end IpInvFrame
