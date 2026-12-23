import FictionetLayerLink
import Library
import LinkLayer.Effect.LongestFrame
import LinkLayer.Effect.Ipv6Disabled

/-! # `Link::arrive` (the `Takes` impl), the one place proofs read it

`arrive` drops any frame longer than `receive_limit` (IEEE 802.3 clause
4.2.4.2.1), passes bare-IP frames straight to `arrive_ip`, advances timers and
caches on Ethernet frames, and dispatches direct IPv4, complete short
frames, or general Ethernet decode.

`arrive_effect` characterizes its run as `ArriveRun` through the actual
callee results. Ethernet first tests `unicast4_here`, then routes short
frames through `arrive_short`. The general decoder uses `longest_frame`
past the envelope and `ethernet::decode_up_to` (together `decodeAt`),
then dispatches recognized frames through `Link::client`. This is the only file that unfolds
`Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Result of `Link::arrive`. -/
abbrev ArriveOut (M A N O N6 R6 D6 Ow OU : Type) :=
  fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
    fictionet_interface_frames.Device ×
  Link M A N O N6 R6 D6 Ow OU

/-- Every `Slice U8` fits within `Usize.MAX`. -/
theorem slice_len_not_gt_max (s : Slice U8) : ¬ Slice.len s > core.num.Usize.MAX := by
  have hle : (Slice.len s).val ≤ core.num.Usize.MAX.val := by scalar_tac
  exact Nat.not_lt_of_ge hle

/-- Whether a link-layer destination classification is unicast. -/
def isUnicastBool : fictionet_interface_packets.LinkCast → Bool
  | .Unicast => true
  | .Multicast => false
  | .Broadcast => false

/-- Ethernet dispatch inside `Link::arrive` once `advance` has run and the
frame fits within `receive_limit`. -/
inductive ArriveEth
    {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s1 : Link M A N O N6 R6 D6 Ow OU) (below : fictionet_interface_frames.Wire (Slice U8)) :
    ArriveOut M A N O N6 R6 D6 Ow OU → Prop
  | decodeErr {err : fictionet_proto_link.ethernet.Error}
      (dec : decodeAt mem s1 below.bytes = ok (.Err err)) :
      ArriveEth mem s1 below (.Done, s1)
  | tagged {frame : fictionet_proto_link.ethernet.Frame}
      (dec : decodeAt mem s1 below.bytes = ok (.Ok frame))
      (hasTag : core.option.Option.is_some frame.tag = true) :
      ArriveEth mem s1 below (.Done, s1)
  | otherUnicast {frame : fictionet_proto_link.ethernet.Frame}
      (dec : decodeAt mem s1 below.bytes = ok (.Ok frame))
      (untagged : core.option.Option.is_some frame.tag = false)
      (isUnicast : cast_of frame.destination = ok .Unicast)
      (other : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        frame.destination s1.address = ok true) :
      ArriveEth mem s1 below (.Done, s1)
  | llc {frame : fictionet_proto_link.ethernet.Frame}
      {cast : fictionet_interface_packets.LinkCast} {neq : Bool}
      {llcPayload : fictionet_codec.parse.Span}
      (dec : decodeAt mem s1 below.bytes = ok (.Ok frame))
      (untagged : core.option.Option.is_some frame.tag = false)
      (castEq : cast_of frame.destination = ok cast)
      (neqEq : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        frame.destination s1.address = ok neq)
      (recognized : (isUnicastBool cast && neq) = false)
      (payloadEq : frame.payload = .Llc llcPayload) :
      ArriveEth mem s1 below (.Done, s1)
  | client {frame : fictionet_proto_link.ethernet.Frame}
      {cast : fictionet_interface_packets.LinkCast} {neq : Bool}
      {kind : U16} {span : fictionet_codec.parse.Span}
      {sub : Slice U8} {a : fictionet_core.layer.Arrival
        (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device}
      {s2 : Link M A N O N6 R6 D6 Ow OU}
      (dec : decodeAt mem s1 below.bytes = ok (.Ok frame))
      (untagged : core.option.Option.is_some frame.tag = false)
      (castEq : cast_of frame.destination = ok cast)
      (neqEq : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        frame.destination s1.address = ok neq)
      (recognized : (isUnicastBool cast && neq) = false)
      (payloadEq : frame.payload = .Typed kind span)
      (sliceEq : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeUsizeSlice U8) below.bytes
        { start := span.start, «end» := span.end } = ok sub)
      (clientRun : Link.client mem s1 frame.source kind cast sub = ok (a, s2)) :
      ArriveEth mem s1 below (a, s2)

/-- Complete branching effect relation of `Link::arrive`. -/
inductive ArriveRun
    {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8)) :
    ArriveOut M A N O N6 R6 D6 Ow OU → Prop
  | overLimitIp {now1 : U64}
      (time : fictionet_core.layer.call_time now = ok now1)
      (med : self.medium = .Ip)
      (over : Slice.len below.bytes > self.receive_limit) :
      ArriveRun mem self now below (.Done, { self with medium := .Ip })
  | ip {now1 : U64}
      {a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
        fictionet_interface_frames.Device}
      (time : fictionet_core.layer.call_time now = ok now1)
      (med : self.medium = .Ip)
      (fits : ¬ Slice.len below.bytes > self.receive_limit)
      (arriveIp : arrive_ip below.bytes (decide (self.device_mtu < nd.MIN_LINK_MTU)) = ok a) :
      ArriveRun mem self now below (a, { self with medium := .Ip })
  | overLimitEth {now1 : U64} {s1 : Link M A N O N6 R6 D6 Ow OU}
      (time : fictionet_core.layer.call_time now = ok now1)
      (med : self.medium = .Ethernet)
      (adv : Link.advance mem { self with medium := .Ethernet } now1 = ok s1)
      (over : Slice.len below.bytes > self.receive_limit) :
      ArriveRun mem self now below (.Done, s1)
  | fast4 {now1 : U64} {s1 : Link M A N O N6 R6 D6 Ow OU} {packet : Slice U8}
      (time : fictionet_core.layer.call_time now = ok now1)
      (med : self.medium = .Ethernet)
      (adv : Link.advance mem { self with medium := .Ethernet } now1 = ok s1)
      (fits : ¬ Slice.len below.bytes > self.receive_limit)
      (fast : Link.unicast4_here mem s1 below.bytes = ok true)
      (data : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) below.bytes { start := HEADER } = ok packet) :
      ArriveRun mem self now below (.Up (.Packet (.Ipv4 packet .Unicast)), s1)
  | short {now1 : U64} {s1 : Link M A N O N6 R6 D6 Ow OU}
      {res : ArriveOut M A N O N6 R6 D6 Ow OU}
      (time : fictionet_core.layer.call_time now = ok now1)
      (med : self.medium = .Ethernet)
      (adv : Link.advance mem { self with medium := .Ethernet } now1 = ok s1)
      (fits : ¬ Slice.len below.bytes > self.receive_limit)
      (fast : Link.unicast4_here mem s1 below.bytes = ok false)
      (short : Slice.len below.bytes < MIN_FRAME)
      (run : Link.arrive_short mem s1 below.bytes = ok res) :
      ArriveRun mem self now below res
  | eth {now1 : U64} {s1 : Link M A N O N6 R6 D6 Ow OU} {res : ArriveOut M A N O N6 R6 D6 Ow OU}
      (time : fictionet_core.layer.call_time now = ok now1)
      (med : self.medium = .Ethernet)
      (adv : Link.advance mem { self with medium := .Ethernet } now1 = ok s1)
      (fits : ¬ Slice.len below.bytes > self.receive_limit)
      (ethRun : ArriveEth mem s1 below res)
      (fast : Link.unicast4_here mem s1 below.bytes = ok false)
      (long : ¬ Slice.len below.bytes < MIN_FRAME) :
      ArriveRun mem self now below res

/-- Simplifies `Link::arrive` on bare IP (`Medium::Ip`) when the frame fits
within `receive_limit`. -/
theorem arrive_ip_eq
    {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (now now1 : U64)
    (below : fictionet_interface_frames.Wire (Slice U8))
    (htime : fictionet_core.layer.call_time now = ok now1)
    (hmed : self.medium = .Ip)
    (hfits : ¬ Slice.len below.bytes > self.receive_limit) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      mem self now below =
      (do let a ← arrive_ip below.bytes (decide (self.device_mtu < nd.MIN_LINK_MTU))
          ok (a, { self with medium := .Ip })) := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
  rw [htime, Std.bind_ok, hmed]
  dsimp only
  simp only [Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
  rw [ite_eq_right hfits]
  rw [ipv6_disabled_eq]
  simp only [Std.bind_ok]

/-- Simplifies `Link::arrive` on Ethernet (`Medium::Ethernet`) when the frame
fits within `receive_limit` and reaches the general Ethernet decoder. -/
theorem arrive_eth_eq_at
    {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (now now1 : U64)
    (below : fictionet_interface_frames.Wire (Slice U8))
    (s1 : Link M A N O N6 R6 D6 Ow OU)
    (htime : fictionet_core.layer.call_time now = ok now1)
    (hmed : self.medium = .Ethernet)
    (hadv : Link.advance mem { self with medium := .Ethernet } now1 = ok s1)
    (hfits : ¬ Slice.len below.bytes > self.receive_limit)
    (hfast : Link.unicast4_here mem s1 below.bytes = ok false)
    (hlength : ¬ Slice.len below.bytes < MIN_FRAME) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      mem self now below =
      (do
        let r ← decodeAt mem s1 below.bytes
        match r with
        | .Ok frame =>
          if core.option.Option.is_some frame.tag
          then ok (.Done, s1)
          else do
            let cast ← cast_of frame.destination
            let b1 ← match cast with
              | .Unicast => ok true
              | .Multicast => ok false
              | .Broadcast => ok false
            let b2 ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
              frame.destination s1.address
            if b1 && b2
            then ok (.Done, s1)
            else
              match frame.payload with
              | .Typed kind span =>
                let sub ← core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice U8) below.bytes
                  { start := span.start, «end» := span.end }
                Link.client mem s1 frame.source kind cast sub
              | .Llc _ => ok (.Done, s1)
        | .Err _ => ok (.Done, s1)) := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
  rw [htime, Std.bind_ok, hmed]
  dsimp only
  simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  rw [hadv, Std.bind_ok, ite_eq_right hfits, hfast, Std.bind_ok,
    ite_eq_right Bool.false_ne_true, ite_eq_right hlength]
  unfold decodeAt longestAt
  conv_rhs => simp only [Std.bind_assoc_eq, Std.bind_assoc]
  congr 1

/-- Simplifies `Link::arrive` on Ethernet (`Medium::Ethernet`) when the frame
fits within `receive_limit`, reaches general decode, and `longest_frame` succeeds. -/
theorem arrive_eth_eq
    {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (now now1 : U64)
    (below : fictionet_interface_frames.Wire (Slice U8))
    (s1 : Link M A N O N6 R6 D6 Ow OU)
    (htime : fictionet_core.layer.call_time now = ok now1)
    (hmed : self.medium = .Ethernet)
    (hadv : Link.advance mem { self with medium := .Ethernet } now1 = ok s1)
    (hfits : ¬ Slice.len below.bytes > self.receive_limit)
    (hfast : Link.unicast4_here mem s1 below.bytes = ok false)
    (hlength : ¬ Slice.len below.bytes < MIN_FRAME) {l : Usize}
    (hlong : Link.longest_frame mem s1 = ok l) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      mem self now below =
      (do
        let r ← fictionet_proto_link.ethernet.decode_up_to below.bytes l
        match r with
        | .Ok frame =>
          if core.option.Option.is_some frame.tag
          then ok (.Done, s1)
          else do
            let cast ← cast_of frame.destination
            let b1 ← match cast with
              | .Unicast => ok true
              | .Multicast => ok false
              | .Broadcast => ok false
            let b2 ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
              frame.destination s1.address
            if b1 && b2
            then ok (.Done, s1)
            else
              match frame.payload with
              | .Typed kind span =>
                let sub ← core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice U8) below.bytes
                  { start := span.start, «end» := span.end }
                Link.client mem s1 frame.source kind cast sub
              | .Llc _ => ok (.Done, s1)
        | .Err _ => ok (.Done, s1)) := by
  rw [arrive_eth_eq_at mem self now now1 below s1 htime hmed hadv hfits hfast hlength, decodeAt_eq hlong]

/-- A short frame either goes to the same client as a decoded frame, or
is dropped without changing the link. -/
theorem arrive_short_client_or_drop
    {M A N O N6 R6 D6 Ow OU : Type}
    {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
    {s : Link M A N O N6 R6 D6 Ow OU} {octets : Slice U8}
    {res : ArriveOut M A N O N6 R6 D6 Ow OU}
    (h : Link.arrive_short mem s octets = ok res) :
    res = (.Done, s) ∨ ∃ source kind cast bytes,
      Link.client mem s source kind cast bytes = ok res := by
  unfold Link.arrive_short at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · iterate 6
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    split at h
    · exact Or.inl (Result.ok_injective h).symm
    · iterate 15
        obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · exact Or.inl (Result.ok_injective h).symm
      · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        exact Or.inr ⟨_, _, _, _, h⟩
  · exact Or.inl (Result.ok_injective h).symm

theorem arrive_to_run
    {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8))
    (res : ArriveOut M A N O N6 R6 D6 Ow OU)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      mem self now below = ok res) :
    ArriveRun mem self now below res := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive at h
  obtain ⟨now1, htime, h⟩ := Library.bind_ok_inv h
  cases hmed : self.medium with
  | Ip =>
    rw [hmed] at h
    dsimp only at h
    simp only [Std.bind_ok, uncurry_apply_pair, ↓reduceIte] at h
    by_cases hover : Slice.len below.bytes > self.receive_limit
    · rw [ite_eq_left hover] at h
      obtain rfl := Result.ok_injective h
      exact .overLimitIp htime hmed hover
    · rw [ite_eq_right hover] at h
      rw [ipv6_disabled_eq] at h
      simp only [Std.bind_ok] at h
      obtain ⟨a, ha, h⟩ := Library.bind_ok_inv h
      obtain rfl := Result.ok_injective h
      exact .ip htime hmed hover ha
  | Ethernet =>
    rw [hmed] at h
    dsimp only at h
    simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s1, hadv, h⟩ := Library.bind_ok_inv h
    by_cases hover : Slice.len below.bytes > self.receive_limit
    · rw [ite_eq_left hover] at h
      obtain rfl := Result.ok_injective h
      exact .overLimitEth htime hmed hadv hover
    · rw [ite_eq_right hover] at h
      obtain ⟨fast, hfast, h⟩ := Library.bind_ok_inv h
      cases fast with
      | true =>
        rw [ite_eq_left rfl] at h
        obtain ⟨packet, hs, h⟩ := Library.bind_ok_inv h
        obtain rfl := Result.ok_injective h
        exact .fast4 htime hmed hadv hover hfast hs
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at h
        by_cases hshort : Slice.len below.bytes < MIN_FRAME
        · rw [ite_eq_left hshort] at h
          exact .short htime hmed hadv hover hfast hshort h
        · rw [ite_eq_right hshort] at h
          obtain ⟨l, hlong, h⟩ := Library.bind_ok_inv h
          obtain ⟨r, hdec, h⟩ := Library.bind_ok_inv h
          replace hdec := decodeAt_of_at (mem := mem) (s := s1) (bytes := below.bytes) hlong hdec
          cases r with
          | Err err =>
            obtain rfl := Result.ok_injective h
            exact .eth htime hmed hadv hover (.decodeErr hdec) hfast hshort
          | Ok frame =>
            dsimp only at h
            cases htag : core.option.Option.is_some frame.tag with
            | true =>
              rw [htag, ite_eq_left rfl] at h
              obtain rfl := Result.ok_injective h
              exact .eth htime hmed hadv hover (.tagged hdec htag) hfast hshort
            | false =>
              rw [htag, ite_eq_right Bool.false_ne_true] at h
              obtain ⟨cast, hcast, h⟩ := Library.bind_ok_inv h
              obtain ⟨b1, hb1, h⟩ := Library.bind_ok_inv h
              have hb1_eq : b1 = isUnicastBool cast := by
                cases cast <;> simp only [isUnicastBool, ok.injEq] at hb1 ⊢ <;> exact hb1.symm
              subst hb1_eq
              obtain ⟨neq, hneq, h⟩ := Library.bind_ok_inv h
              cases hrec : (isUnicastBool cast && neq) with
              | true =>
                rw [hrec, ite_eq_left rfl] at h
                obtain rfl := Result.ok_injective h
                cases cast with
                | Unicast =>
                  simp only [isUnicastBool, Bool.true_and] at hrec
                  subst hrec
                  exact .eth htime hmed hadv hover (.otherUnicast hdec htag hcast hneq) hfast hshort
                | Multicast => simp [isUnicastBool] at hrec
                | Broadcast => simp [isUnicastBool] at hrec
              | false =>
                rw [hrec, ite_eq_right Bool.false_ne_true] at h
                cases hpl : frame.payload with
                | Llc llcPayload =>
                  rw [hpl] at h
                  dsimp only at h
                  obtain rfl := Result.ok_injective h
                  exact .eth htime hmed hadv hover (.llc hdec htag hcast hneq hrec hpl) hfast hshort
                | Typed kind span =>
                  rw [hpl] at h
                  dsimp only at h
                  obtain ⟨sub, hsub, h⟩ := Library.bind_ok_inv h
                  exact .eth htime hmed hadv hover (.client hdec htag hcast hneq hrec hpl hsub h) hfast hshort

theorem arrive_of_run
    {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8))
    (res : ArriveOut M A N O N6 R6 D6 Ow OU)
    (r : ArriveRun mem self now below res) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      mem self now below = ok res := by
  cases r with
  | overLimitIp htime hmed hover =>
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    rw [htime, Std.bind_ok, hmed]
    dsimp only
    simp only [Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
    rw [ite_eq_left hover]
  | ip htime hmed hover ha =>
    rw [arrive_ip_eq mem self now _ below htime hmed hover, ha, Std.bind_ok]
  | overLimitEth htime hmed hadv hover =>
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    rw [htime, Std.bind_ok, hmed]
    dsimp only
    simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [hadv, Std.bind_ok, ite_eq_left hover]
  | fast4 htime hmed hadv hover hfast hdata =>
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    rw [htime, Std.bind_ok, hmed]
    dsimp only
    simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [hadv, Std.bind_ok, ite_eq_right hover, hfast, Std.bind_ok, ite_eq_left rfl, hdata, Std.bind_ok]
  | short htime hmed hadv hover hfast hshort hrun =>
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    rw [htime, Std.bind_ok, hmed]
    dsimp only
    simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [hadv, Std.bind_ok, ite_eq_right hover, hfast, Std.bind_ok,
      ite_eq_right Bool.false_ne_true, ite_eq_left hshort, hrun]
  | eth htime hmed hadv hover heth hfast hlength =>
    rw [arrive_eth_eq_at mem self now _ below _ htime hmed hadv hover hfast hlength]
    cases heth with
    | decodeErr hdec =>
      rw [hdec, Std.bind_ok]
    | tagged hdec htag =>
      rw [hdec, Std.bind_ok]
      dsimp only
      rw [htag, ite_eq_left rfl]
    | otherUnicast hdec htag hcast hneq =>
      rw [hdec, Std.bind_ok]
      dsimp only
      rw [htag, ite_eq_right Bool.false_ne_true, hcast, Std.bind_ok]
      dsimp only
      rw [Std.bind_ok, hneq, Std.bind_ok, Bool.true_and, ite_eq_left rfl]
    | llc hdec htag hcast hneq hrec hpl =>
      rw [hdec, Std.bind_ok]
      dsimp only
      rw [htag, ite_eq_right Bool.false_ne_true, hcast, Std.bind_ok]
      obtain ⟨c, hc⟩ : ∃ c, cast_of _ = ok c := ⟨_, hcast⟩
      rw [hcast, ok.injEq] at hc
      rw [hc] at hrec ⊢
      cases c
      · simp only [isUnicastBool, Bool.true_and] at hrec
        dsimp only
        rw [Std.bind_ok, hneq, Std.bind_ok, hrec, Bool.true_and, ite_eq_right Bool.false_ne_true, hpl]
      · dsimp only
        rw [Std.bind_ok, hneq, Std.bind_ok, Bool.false_and, ite_eq_right Bool.false_ne_true, hpl]
      · dsimp only
        rw [Std.bind_ok, hneq, Std.bind_ok, Bool.false_and, ite_eq_right Bool.false_ne_true, hpl]
    | client hdec htag hcast hneq hrec hpl hsub hcli =>
      rw [hdec, Std.bind_ok]
      dsimp only
      rw [htag, ite_eq_right Bool.false_ne_true, hcast, Std.bind_ok]
      obtain ⟨c, hc⟩ : ∃ c, cast_of _ = ok c := ⟨_, hcast⟩
      rw [hcast, ok.injEq] at hc
      rw [hc] at hrec hcli ⊢
      cases c
      · simp only [isUnicastBool, Bool.true_and] at hrec
        dsimp only
        rw [Std.bind_ok, hneq, Std.bind_ok, hrec, Bool.true_and, ite_eq_right Bool.false_ne_true, hpl]
        dsimp only
        rw [hsub, Std.bind_ok, hcli]
      · dsimp only
        rw [Std.bind_ok, hneq, Std.bind_ok, Bool.false_and, ite_eq_right Bool.false_ne_true, hpl]
        dsimp only
        rw [hsub, Std.bind_ok, hcli]
      · dsimp only
        rw [Std.bind_ok, hneq, Std.bind_ok, Bool.false_and, ite_eq_right Bool.false_ne_true, hpl]
        dsimp only
        rw [hsub, Std.bind_ok, hcli]

/-- Characterization of `Link::arrive` in terms of `ArriveRun`. -/
theorem arrive_effect
    {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8))
    (res : ArriveOut M A N O N6 R6 D6 Ow OU) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      mem self now below = ok res ↔
      ArriveRun mem self now below res :=
  ⟨arrive_to_run mem self now below res, arrive_of_run mem self now below res⟩

end LinkEffect
