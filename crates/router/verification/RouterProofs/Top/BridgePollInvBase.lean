import RouterProofs.Top.BridgeSimple
import RouterProofs.Top.BridgePollFlows
import RouterProofs.Top.GlueSettlePres
import RouterProofs.Effect.Router.Basic
import RouterProofs.Effect.Router.Copy
import RouterProofs.Effect.Router.Pass
import RouterProofs.Effect.Router.Poll
import RouterProofs.Effect.Router.PollSteps
import RouterProofs.Effect.Router.PollSettle
import RouterProofs.Effect.Header.Read
import RouterProofs.Effect.Header.Header4
import RouterProofs.Effect.Header.Ipv4HeaderLen
import RouterProofs.Effect.Header.IsEchoRequest
import RouterProofs.Effect.Header.MayBeCut
import RouterProofs.Effect.Header.MayBeTold
import RouterProofs.Effect.Options.EndOf
import RouterProofs.Effect.Options.HasRoute
import RouterProofs.Effect.Options.IsStrict
import RouterProofs.Effect.Options.Record
import RouterProofs.Effect.Options.FollowRoute
import RouterProofs.Effect.Cuts.Piece
import RouterProofs.Effect.Cuts.Write
import RouterProofs.Effect.Cuts.Seal
import RouterProofs.Effect.Flows.Write
import RouterProofs.Effect.Message.Write
import RouterProofs.Effect.Message.AnswerEcho
import RouterProofs.Effect.View.Of
import RouterProofs.Effect.Table.BroadcastPort
import RouterProofs.Effect.Table.Find
import RouterProofs.Effect.Table.Settle
import RouterProofs.Effect.Table.Report
import RouterProofs.Effect.Table.MtuBy
import RouterProofs.Effect.Table.Answerer
import RouterProofs.Effect.Table.SourceTowards
import RouterProofs.Effect.Table.Clock
import RouterProofs.Effect.Interface.AddressScans
import RouterProofs.Effect.Interface.Mutate
import RouterProofs.Effect.Interface.PlacesInv
import RouterProofs.Effect.Interface.PlacesUsedSettle
import IpLayer.Lemmas.Queue.SlotPush
import LinkLayer.Effect.Advance
import LinkLayer.Effect.Deferred
import LinkLayer.Effect.Unblocked
import Library

/-! # Poll and send invariant, link contract, and table/packet adapters

Defines `WaitingSlotValid`, `PollReachInv`, `PollInv`, `PollPlacesContract`,
and `PlacesSettleLinkContract`, proves packet/header/option/cut/flow adapters
and `PollInv`-preserving table and queue-step contracts shared by
`Top/BridgePollInvSteps` and `Top/BridgePollInv`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

open RouterProofs.Effect.Places (placesMem)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. Reachable poll/send state invariant and link contracts -/

/-- Packet validity invariant carried on every waiting queue slot so
`send_from` (`cuts::piece` + `cuts::write`) always returns and terminates. -/
structure WaitingSlotValid {MTU : Usize} (sl : memory.Slot MTU) : Prop where
  len_pos : 0 < sl.len.val
  len_le_max : sl.len.val ≤ 65575
  v4_valid : sl.octets.val[0]!.val / 16 = 4 →
    20 ≤ (sl.octets.val[0]!.val % 16) * 4 ∧
    (sl.octets.val[0]!.val % 16) * 4 + sl.held.sent.val ≤ sl.len.val
  v4_hop_v4 : sl.octets.val[0]!.val / 16 = 4 →
    ∀ port addr, sl.held.hop = .Port port addr → ∃ a, addr = .V4 a
  non4_sent : sl.octets.val[0]!.val / 16 ≠ 4 → sl.held.sent.val = 0

/-- Size-independent reachable router invariant: `RouterBaseInv` strengthened
with `WaitingSlotValid` on every waiting slot, `link.now ≤ table.now_ms` on
every active port, and rate-limit token counts `≤ 10`. -/
structure PollReachInv {Ports Routes Slots R D : Type} {MTU : Usize}
    (portsIn : Ports → List (interface.Port (Recorded D)))
    (slotsIn : Slots → List (memory.Slot MTU))
    (slots : Slots)
    (s : router.Router Ports Routes Slots R) : Prop where
  base : RouterBaseInv portsIn slotsIn slots s
  waiting_valid : ∀ waiting free, Queue.Valid slotsIn s.queue s.read_by_net waiting free →
    ∀ i ∈ waiting, ∀ (h : i < (slotsIn s.queue.slots).length),
      WaitingSlotValid ((slotsIn s.queue.slots)[i]'h)
  link_now_le : ∀ p ∈ portsIn s.table.ports, ∀ used, p.used = some used →
    used.link.now.val ≤ s.table.now.micros.val.toNat / 1000
  host_limit_le : s.table.limit.tokens.val ≤ 10
  port_limit_le : ∀ p ∈ portsIn s.table.ports, ∀ used, p.used = some used →
    used.limit.tokens.val ≤ 10
  extra_link : ∀ p ∈ portsIn s.table.ports, ∀ used, p.used = some used →
    ExtraSettleInv used.link

/-- Fixed-size poll/send invariant: `PollReachInv` together with preserved port
count and route container. -/
structure PollInv {Ports Routes Slots R D : Type} {MTU : Usize}
    (portsIn : Ports → List (interface.Port (Recorded D)))
    (slotsIn : Slots → List (memory.Slot MTU))
    (slots : Slots)
    (numPorts : Nat) (routes : Routes)
    (s : router.Router Ports Routes Slots R) : Prop where
  reach : PollReachInv portsIn slotsIn slots s
  ports_len : (portsIn s.table.ports).length = numPorts
  routes_eq : s.table.routes = routes

/-- Minimal router-`RouterLink` link totality, invariant preservation, clock bound,
and loop-measure contract needed by `Router::poll` and `Device::send`. -/
structure PollPlacesContract : Type where
  unansweredMeasure : Effect.Interface.PlacesLink → Nat
  ownMeasure : U64 → Effect.Interface.PlacesLink → Nat
  unanswered_ok : ∀ {D : Type} (u : interface.Used D) (ms : U64),
    PlacesLinkInv u.link → ExtraSettleInv u.link →
    ∃ o u', interface.Used.unanswered u ms = ok (o, u') ∧
      u' = { u with link := u'.link } ∧
      PlacesLinkInv u'.link ∧ ExtraSettleInv u'.link ∧
      u'.link.now.val ≤ max u.link.now.val ms.val ∧
      (o.isSome → unansweredMeasure u'.link < unansweredMeasure u.link)
  arrive_ok : ∀ (l : Effect.Interface.PlacesLink) (ms : U64) (bytes : Slice U8),
    PlacesLinkInv l → ExtraSettleInv l →
    ∃ a l',
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        placesMem l ms { bytes } = ok (a, l') ∧
      PlacesLinkInv l' ∧ ExtraSettleInv l' ∧
      l'.now.val ≤ max l.now.val ms.val
  header_wrap_ok : ∀ (l : Effect.Interface.PlacesLink)
      (f : fictionet_interface_packets.Frame U32),
    PlacesLinkInv l → ExtraSettleInv l →
    ∃ s1 l',
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        placesMem l f = ok (s1, l') ∧
      PlacesLinkInv l' ∧ ExtraSettleInv l' ∧
      l'.now = l.now ∧
      ∀ link, s1 = .Now link →
        link.len.val ≤ 14 ∧ link.least.val ≤ 64 ∧
        ∀ (ms : U64) (out : Slice U8),
          link.len.val + f.bytes.val ≤ out.length →
          link.least.val ≤ out.length →
          ∃ l2 out',
            fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
              placesMem l' ms f out = ok (l2, out') ∧
            PlacesLinkInv l2 ∧ ExtraSettleInv l2 ∧
            out'.length = out.length ∧
            l2.now.val ≤ max l'.now.val ms.val
  want_ok : ∀ (l : Effect.Interface.PlacesLink) (ms : U64)
      (f : fictionet_interface_packets.Frame U32),
    PlacesLinkInv l → ExtraSettleInv l →
    ∃ l',
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
        placesMem l ms f = ok l' ∧
      PlacesLinkInv l' ∧ ExtraSettleInv l' ∧
      l'.now.val ≤ max l.now.val ms.val
  resolving_ok : ∀ (l : Effect.Interface.PlacesLink) (nh : fictionet_core.addresses.Address),
    PlacesLinkInv l →
    ∃ b, fictionet_layer_link.Link.resolving placesMem l nh = ok b
  resolution_failed_ok : ∀ (l : Effect.Interface.PlacesLink) (nh : fictionet_core.addresses.Address),
    PlacesLinkInv l →
    ∃ b, fictionet_layer_link.Link.resolution_failed placesMem l nh = ok b
  prepare_emit_ok : ∀ (l : Effect.Interface.PlacesLink) (ms : U64),
    PlacesLinkInv l → ExtraSettleInv l →
    ∃ o l',
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        placesMem l ms = ok (o, l') ∧
      PlacesLinkInv l' ∧ ExtraSettleInv l' ∧
      l'.now.val ≤ max l.now.val ms.val ∧
      ∀ own, o = some own →
        ∀ (s : Slice U8), s.length = own.len.val →
          ∃ l2 s',
            fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
              placesMem l' ms s = ok (l2, s') ∧
            PlacesLinkInv l2 ∧ ExtraSettleInv l2 ∧
            l2.now.val ≤ max l'.now.val ms.val ∧
            ownMeasure ms l2 < ownMeasure ms l
  supports_family_ok : ∀ (l : Effect.Interface.PlacesLink) (a : fictionet_core.addresses.Address),
    PlacesLinkInv l →
    ∃ b, fictionet_layer_link.Link.supports_family placesMem l a = ok b
  nd_resolved_ok : ∀ (l : Effect.Interface.PlacesLink) (a : U128),
    PlacesLinkInv l →
    ∃ hw, fictionet_layer_link.nd.Nd.resolved placesMem l.nd a = ok hw
  nd_assigned_source_ok : ∀ (l : Effect.Interface.PlacesLink),
    PlacesLinkInv l →
    ∃ src, fictionet_layer_link.nd.Nd.assigned_source placesMem l.nd = ok src
  nd_has_tentative_ok : ∀ (l : Effect.Interface.PlacesLink),
    PlacesLinkInv l →
    ∃ b, fictionet_layer_link.nd.Nd.has_tentative placesMem l.nd = ok b
  set_ip_addrs_now_limit : ∀ {D : Type} (u u' : interface.Used D) (now : U64)
      (cidrs : Slice IpCidr) (b : Bool),
    u.link.now.val ≤ now.val →
    interface.Used.set_ip_addrs u now cidrs = ok (b, u') →
    u'.link.now.val ≤ now.val ∧ u'.limit = u.limit

/-- Link-layer settling contract feeding into `Effect.Router.SettleContract`
with `LinkPre ms l := PlacesLinkInv l ∧ l.now.val ≤ ms`. -/
structure PlacesSettleLinkContract
    (TimersSettled : Nat → Effect.Interface.PlacesLink → Prop) : Prop where
  unanswered_none : ∀ {D : Type} (u u' : interface.Used D) (ms : U64),
    PlacesLinkInv u.link → ExtraSettleInv u.link → u.link.now.val ≤ ms.val → ms.val < U64.max - 1 →
    interface.Used.unanswered u ms = ok (none, u') →
    u'.device = u.device ∧ TimersSettled ms.val u'.link
  unanswered_some : ∀ {D : Type} (u u' : interface.Used D) (ms : U64) hop,
    PlacesLinkInv u.link → ExtraSettleInv u.link → u.link.now.val ≤ ms.val → ms.val < U64.max - 1 →
    interface.Used.unanswered u ms = ok (some hop, u') →
    PlacesLinkInv u'.link ∧ ExtraSettleInv u'.link ∧ u'.link.now.val ≤ ms.val
  link_unblocked : ∀ (l l' : Effect.Interface.PlacesLink) (ms : Nat),
    TimersSettled ms l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked placesMem l = ok l' →
    TimersSettled ms l'
  link_advance : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64),
    TimersSettled ms.val l →
    fictionet_layer_link.Link.advance placesMem l ms = ok l' →
    TimersSettled ms.val l'
  link_header : ∀ (l l' : Effect.Interface.PlacesLink) (ms : Nat) f s1,
    TimersSettled ms l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header placesMem l f = ok (s1, l') →
    TimersSettled ms l'
  link_wrap : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64) f out out',
    TimersSettled ms.val l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap placesMem l ms f out = ok (l', out') →
    TimersSettled ms.val l'
  link_want : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64) f,
    TimersSettled ms.val l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want placesMem l ms f = ok l' →
    TimersSettled ms.val l'
  link_deferred : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64),
    TimersSettled ms.val l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred placesMem l ms = ok l' →
    TimersSettled ms.val l' ∧ Effect.Router.PortLinkSettled ms.val l'
  link_prepare_none : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64),
    TimersSettled ms.val l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare placesMem l ms = ok (none, l') →
    Effect.Router.PortLinkSettled ms.val l'
  link_prepare_some : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64) own,
    TimersSettled ms.val l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare placesMem l ms = ok (some own, l') →
    TimersSettled ms.val l'
  link_emit : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64) s s',
    TimersSettled ms.val l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit placesMem l ms s = ok (l', s') →
    TimersSettled ms.val l'

/-! ## 2. Basic helpers: `header.read`, `cuts.piece`, `flows.write` -/

theorem poll_at_mut_frame_ok {D : Type} (sl : Slice (Port D)) (p : Usize) :
    ∃ cur back, interface.at_mut sl p = ok (cur, back) ∧ Table.AtMutFrame sl p cur back := by
  obtain ⟨cur, back, hok, hcur, hrest⟩ := Effect.Interface.at_mut_ok sl p
  exact ⟨cur, back, hok, fun o' => (hrest o').1, fun o' j hj => (hrest o').2.2 j hj,
    fun o' => (hrest o').2.1, hcur⟩

theorem header_read_total (bytes : Slice U8) :
    ∃ o, header.read bytes = ok o ∧
      ∀ seen, o = some seen →
        Effect.Header.ValidSeen seen ∧ seen.octets.length ≤ bytes.length ∧
        0 < bytes.length ∧ seen.octets.val[0]! = bytes.val[0]! ∧
        ((∃ a, seen.source = .V4 a) ↔ bytes.val[0]!.val / 16 = 4) ∧
        ((∃ a, seen.source = .V6 a) ↔ bytes.val[0]!.val / 16 = 6) := by
  obtain ⟨o, ho, hspec⟩ := Library.ok_of_spec (Effect.Header.read_spec bytes)
  refine ⟨o, ho, fun seen hseen => ?_⟩
  subst hseen
  obtain ⟨hval, hle⟩ := hspec
  have h20 : 20 ≤ seen.octets.length := Effect.Header.validSeen_len_ge20 hval
  have hpos : 0 < bytes.length := by omega
  have hb0_ver : ((∃ a, seen.source = .V4 a) ↔ bytes.val[0]!.val / 16 = 4) ∧
      ((∃ a, seen.source = .V6 a) ↔ bytes.val[0]!.val / 16 = 6) ∧
      seen.octets.val[0]! = bytes.val[0]! := by
    unfold header.read at ho
    have hne : core.slice.Slice.is_empty bytes = ok false := by
      simp only [core.slice.Slice.is_empty, ok.injEq, decide_eq_false_iff_not]; omega
    rw [hne, Std.bind_ok] at ho
    simp only [Bool.false_eq_true, ↓reduceIte] at ho
    obtain ⟨b0, hb0, ho1⟩ := Library.bind_ok_inv ho
    have hb0eq : b0 = bytes.val[0]! := by
      have hidx := Library.ok_of_spec (Slice.index_usize_spec bytes 0#usize hpos)
      obtain ⟨b0', hb0', hget⟩ := hidx
      obtain rfl := Library.ok_inj (hb0.symm.trans hb0')
      have h0 : (0#usize).val = 0 := by decide
      rw [hget, getElem!_pos bytes.val 0 hpos]; simp only [h0]
    obtain ⟨ver, hver, ho2⟩ := Library.bind_ok_inv ho1
    have hverv : ver.val = bytes.val[0]!.val / 16 := by
      obtain ⟨v', hv', hvv, _⟩ := Library.ok_of_spec
        (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
      obtain rfl := Library.ok_inj (hver.symm.trans hv')
      have h16 : 2 ^ (4#i32).toNat = 16 := by decide
      rw [hvv, hb0eq, Nat.shiftRight_eq_div_pow, h16]
    split at ho2
    · have hdiv4 : bytes.val[0]!.val / 16 = 4 := by rw [← hverv]; decide
      unfold header.read4 at ho2
      obtain ⟨r, _, ho3⟩ := Library.bind_ok_inv ho2
      have htail :
          (do
            let i ← Slice.index_usize bytes 2#usize
            let i1 ← Slice.index_usize bytes 3#usize
            let i2 ← Std.lift (core.num.U16.from_be_bytes (Array.make 2#usize [ i, i1 ]))
            let total ← Std.lift (UScalar.cast .Usize i2)
            let hdr ← header.header4 bytes
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes
                { «end» := total }
            let a ← options.quad bytes 12#usize
            let a1 ← options.quad bytes 16#usize
            let i3 ← Slice.index_usize bytes 8#usize
            let i4 := Slice.len hdr
            let o ← options.fault hdr
            ok (some
              {
                octets := s,
                source := (fictionet_core.addresses.Address.V4 a),
                destination := (fictionet_core.addresses.Address.V4 a1),
                hops := i3,
                is_plain := (i4 = fictionet_proto_ip.ipv4.HEADER_MIN),
                fault := o
              })) = ok (some seen) →
          (∃ a, seen.source = .V4 a) ∧ seen.octets.val[0]! = bytes.val[0]! := by
        intro htailEq
        obtain ⟨_, _, ht1⟩ := Library.bind_ok_inv htailEq
        obtain ⟨_, _, ht2⟩ := Library.bind_ok_inv ht1
        obtain ⟨_, _, ht3⟩ := Library.bind_ok_inv ht2
        obtain ⟨_, _, ht4⟩ := Library.bind_ok_inv ht3
        obtain ⟨_, _, ht5⟩ := Library.bind_ok_inv ht4
        obtain ⟨s, hs, ht6⟩ := Library.bind_ok_inv ht5
        obtain ⟨a, _, ht7⟩ := Library.bind_ok_inv ht6
        obtain ⟨_, _, ht8⟩ := Library.bind_ok_inv ht7
        obtain ⟨_, _, ht9⟩ := Library.bind_ok_inv ht8
        obtain ⟨_, _, ht10⟩ := Library.bind_ok_inv ht9
        have hseq := Option.some.inj (Library.ok_inj ht10)
        refine ⟨⟨a, by rw [← hseq]⟩, ?_⟩
        rw [← hseq] at h20 ⊢
        simp only [core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeToUsizeSlice.index] at hs
        split at hs
        · obtain rfl := Library.ok_inj hs
          simp only [Slice.length, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero,
            List.length_take] at h20
          simp only [Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero,
            List.getElem!_eq_getElem?_getD]
          rw [List.getElem?_take_of_lt (by omega)]
        · simp at hs
      have ⟨hv4s, hs0⟩ : (∃ a, seen.source = .V4 a) ∧ seen.octets.val[0]! = bytes.val[0]! := by
        cases r with
        | Ok _ => exact htail ho3
        | Err e =>
          cases e with
          | Option => exact htail ho3
          | Truncated | BadVersion | BadIhl | BadChecksum | BadTotalLength =>
            cases Library.ok_inj ho3
      refine ⟨⟨fun _ => hdiv4, fun _ => hv4s⟩, ⟨fun ⟨_, hc⟩ => ?_, fun h6 => by omega⟩, hs0⟩
      obtain ⟨_, hv4eq⟩ := hv4s; rw [hc] at hv4eq; cases hv4eq
    · have hdiv6 : bytes.val[0]!.val / 16 = 6 := by rw [← hverv]; decide
      unfold header.read6 at ho2
      obtain ⟨o6, _, ho3⟩ := Library.bind_ok_inv ho2
      cases o6 with
      | none => cases Library.ok_inj ho3
      | some hdr6 =>
        obtain ⟨_, _, ho4⟩ := Library.bind_ok_inv ho3
        obtain ⟨len, _, ho5⟩ := Library.bind_ok_inv ho4
        dsimp only at ho5
        split at ho5
        · cases Library.ok_inj ho5
        · obtain ⟨s, hs, ho6⟩ := Library.bind_ok_inv ho5
          obtain ⟨src6, hsrc6, ho7⟩ := Library.bind_ok_inv ho6
          obtain ⟨_, _, ho8⟩ := Library.bind_ok_inv ho7
          have hseq := Option.some.inj (Library.ok_inj ho8)
          have hs0 : seen.octets.val[0]! = bytes.val[0]! := by
            rw [← hseq] at h20 ⊢
            simp only [core.slice.index.Slice.index,
              core.slice.index.SliceIndexRangeToUsizeSlice.index] at hs
            split at hs
            · obtain rfl := Library.ok_inj hs
              simp only [Slice.length, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero,
                List.length_take] at h20
              simp only [Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero,
                List.getElem!_eq_getElem?_getD]
              rw [List.getElem?_take_of_lt (by omega)]
            · simp at hs
          have hv6s : ∃ a, seen.source = .V6 a := by
            unfold fictionet_core.addresses.Address.v6 at hsrc6
            simp only [Std.lift, Std.bind_ok] at hsrc6
            exact ⟨_, by rw [← hseq]; exact (Library.ok_inj hsrc6).symm⟩
          refine ⟨⟨fun ⟨_, hc⟩ => ?_, fun h4 => by omega⟩, ⟨fun _ => hdiv6, fun _ => hv6s⟩, hs0⟩
          obtain ⟨_, hv6eq⟩ := hv6s; rw [hc] at hv6eq; cases hv6eq
    · cases Library.ok_inj ho2
  exact ⟨hval, hle, hpos, hb0_ver.2.2, hb0_ver.1, hb0_ver.2.1⟩

theorem header_read_v4_prefix (bytes : Slice U8) (seen : header.Seen)
    (ho : header.read bytes = ok (some seen)) (hv4 : bytes.val[0]!.val / 16 = 4) :
    seen.octets.val = bytes.val.take seen.octets.length := by
  unfold header.read at ho
  obtain ⟨hval, hle, hpos, _, _, _⟩ := (header_read_total bytes).choose_spec.2 seen
    (Library.ok_inj ((header_read_total bytes).choose_spec.1.symm.trans ho))
  have hne : core.slice.Slice.is_empty bytes = ok false := by
    simp only [core.slice.Slice.is_empty, ok.injEq, decide_eq_false_iff_not]; omega
  rw [hne, Std.bind_ok] at ho; simp only [Bool.false_eq_true, ↓reduceIte] at ho
  obtain ⟨b0, hb0, ho1⟩ := Library.bind_ok_inv ho
  have hb0eq : b0 = bytes.val[0]! := by
    obtain ⟨b0', hb0', hget⟩ := Library.ok_of_spec (Slice.index_usize_spec bytes 0#usize hpos)
    obtain rfl := Library.ok_inj (hb0.symm.trans hb0')
    have h0 : (0#usize).val = 0 := by decide
    rw [hget, getElem!_pos bytes.val 0 hpos]; simp only [h0]
  obtain ⟨ver, hver, ho2⟩ := Library.bind_ok_inv ho1
  have hver4 : ver = 4#u8 := UScalar.eq_of_val_eq (by
    obtain ⟨v', hv', hvv, _⟩ := Library.ok_of_spec
      (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
    obtain rfl := Library.ok_inj (hver.symm.trans hv')
    have h16 : 2 ^ (4#i32).toNat = 16 := by decide
    rw [hvv, hb0eq, Nat.shiftRight_eq_div_pow, h16]; exact hv4)
  split at ho2
  · unfold header.read4 at ho2
    obtain ⟨r, _, ho3⟩ := Library.bind_ok_inv ho2
    have htail :
        (do
          let i ← Slice.index_usize bytes 2#usize
          let i1 ← Slice.index_usize bytes 3#usize
          let i2 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [ i, i1 ]))
          let total ← lift (UScalar.cast .Usize i2)
          let hdr ← header.header4 bytes
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes
              { «end» := total }
          let a ← options.quad bytes 12#usize
          let a1 ← options.quad bytes 16#usize
          let i3 ← Slice.index_usize bytes 8#usize
          let i4 := Slice.len hdr
          let o ← options.fault hdr
          ok (some
            {
              octets := s,
              source := (fictionet_core.addresses.Address.V4 a),
              destination := (fictionet_core.addresses.Address.V4 a1),
              hops := i3,
              is_plain := (i4 = fictionet_proto_ip.ipv4.HEADER_MIN),
              fault := o
            })) = ok (some seen) →
        seen.octets.val = bytes.val.take seen.octets.length := by
      intro htailEq
      obtain ⟨_, _, ht1⟩ := Library.bind_ok_inv htailEq
      obtain ⟨_, _, ht2⟩ := Library.bind_ok_inv ht1
      obtain ⟨_, _, ht3⟩ := Library.bind_ok_inv ht2
      obtain ⟨_, _, ht4⟩ := Library.bind_ok_inv ht3
      obtain ⟨_, _, ht5⟩ := Library.bind_ok_inv ht4
      obtain ⟨s, hs, ht6⟩ := Library.bind_ok_inv ht5
      obtain ⟨_, _, ht7⟩ := Library.bind_ok_inv ht6
      obtain ⟨_, _, ht8⟩ := Library.bind_ok_inv ht7
      obtain ⟨_, _, ht9⟩ := Library.bind_ok_inv ht8
      obtain ⟨_, _, ht10⟩ := Library.bind_ok_inv ht9
      have hseq := Option.some.inj (Library.ok_inj ht10)
      rw [← hseq]
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index] at hs
      split at hs
      · obtain rfl := Library.ok_inj hs
        rename_i hc
        rw [Slice.length] at hc
        simp only [Slice.length, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero,
          List.length_take, Nat.min_eq_left hc]
      · simp at hs
    cases r with
    | Ok _ => exact htail ho3
    | Err e =>
      cases e with
      | Option => exact htail ho3
      | Truncated | BadVersion | BadIhl | BadChecksum | BadTotalLength => cases Library.ok_inj ho3
  · exact absurd (congrArg UScalar.val hver4) (by decide)
  · cases Library.ok_inj ho2

theorem cuts_piece_header_eq (octs : Slice U8) (sent : Usize) (mtu : U32) (piece : cuts.Piece)
    (h0 : 0 < octs.length)
    (hp : cuts.piece octs sent mtu = ok piece) :
    (octs.val[0]!.val / 16 = 4 →
      piece.header.val = (octs.val[0]!.val % 16) * 4 ∧ piece.header.val ≤ 60) ∧
    (octs.val[0]!.val / 16 ≠ 4 → piece.header = 0#usize) := by
  unfold cuts.piece at hp
  obtain ⟨b0, hb0, hp1⟩ := Library.bind_ok_inv hp
  have hb0eq : b0 = octs.val[0]! := by
    obtain ⟨b0', hb0', hget⟩ := Library.ok_of_spec (Slice.index_usize_spec octs 0#usize h0)
    obtain rfl := Library.ok_inj (hb0.symm.trans hb0')
    have h0z : (0#usize).val = 0 := by decide
    rw [hget, getElem!_pos octs.val 0 h0]; simp only [h0z]
  obtain ⟨ver, hver, hp2⟩ := Library.bind_ok_inv hp1
  have hverv : ver.val = octs.val[0]!.val / 16 := by
    obtain ⟨v', hv', hvv, _⟩ := Library.ok_of_spec
      (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
    obtain rfl := Library.ok_inj (hver.symm.trans hv')
    have h16 : 2 ^ (4#i32).toNat = 16 := by decide
    rw [hvv, hb0eq, Nat.shiftRight_eq_div_pow, h16]
  obtain ⟨hdr, hhdr, hp3⟩ := Library.bind_ok_inv hp2
  obtain ⟨_, _, hp4⟩ := Library.bind_ok_inv hp3
  obtain ⟨_, _, hp5⟩ := Library.bind_ok_inv hp4
  obtain ⟨_, _, hp6⟩ := Library.bind_ok_inv hp5
  obtain ⟨_, _, hp7⟩ := Library.bind_ok_inv hp6
  have hpeq : piece.header = hdr := by
    split at hp7
    · obtain ⟨_, _, hp8⟩ := Library.bind_ok_inv hp7
      obtain ⟨_, _, hp9⟩ := Library.bind_ok_inv hp8
      rw [← Library.ok_inj hp9]
    · rw [← Library.ok_inj hp7]
  rw [hpeq]
  constructor
  · intro hv4
    have hveq : ver = 4#u8 := UScalar.eq_of_val_eq (by rw [hverv, hv4]; rfl)
    rw [hveq] at hhdr; simp only [↓reduceIte] at hhdr
    obtain ⟨hl, hhl, hhlv, hhl60⟩ := Library.ok_of_spec (Effect.Header.ipv4_header_len_spec octs h0)
    obtain rfl := Library.ok_inj (hhdr.symm.trans hhl)
    exact ⟨hhlv, hhl60⟩
  · intro hne4
    have hvne : ver ≠ 4#u8 := fun hc => hne4 (by rw [← hverv, hc]; rfl)
    rw [ite_eq_right hvne] at hhdr
    exact (Library.ok_inj hhdr).symm

theorem endOfProgress_60 : Cuts.EndOfProgress 60 := by
  intro hdr at_ hle hlt
  have hfit : hdr.length + 256 ≤ Usize.max := by
    have : 316 ≤ Usize.max := by scalar_tac
    omega
  exact Library.ok_of_spec (Effect.Options.end_of_progress hdr at_ hlt hfit)

theorem is_shared_v4_forces_v4 {D : Type} (u : interface.Used D)
    (a : fictionet_core.addresses.Address) (o4 : Array U8 4#usize)
    (h : interface.Used.is_shared u a (.V4 o4) = ok true) :
    ∃ x, a = .V4 x := by
  have hloop : ∀ (own : Slice fictionet_core.addresses.Cidr) (at_ : Usize),
      interface.Used.is_shared_loop a (.V4 o4) own at_ = ok true → ∃ x, a = .V4 x := by
    intro own at_
    generalize hk : (Slice.len own).val - at_.val = k
    induction k using Nat.strong_induction_on generalizing at_ with
    | _ k ih =>
      subst hk
      intro hl
      rw [interface.Used.is_shared_loop] at hl
      by_cases hlt : at_ < Slice.len own
      · simp only [hlt, ↓reduceIte] at hl
        obtain ⟨gc, _, hl1⟩ := Library.bind_ok_inv hl
        obtain ⟨b1, hb1, hl2⟩ := Library.bind_ok_inv hl1
        obtain ⟨b2, hb2, hl3⟩ := Library.bind_ok_inv hl2
        by_cases hboth : b1 && b2
        · simp only [Bool.and_eq_true] at hboth
          cases haddr : gc.address with
          | V4 _ =>
            cases ha : a with
            | V4 x => exact ⟨x, rfl⟩
            | V6 _ =>
              rw [ha] at hb1; unfold fictionet_core.addresses.Cidr.contains at hb1
              rw [haddr] at hb1; cases Library.ok_inj hb1; cases hboth.1
          | V6 _ =>
            unfold fictionet_core.addresses.Cidr.contains at hb2
            rw [haddr] at hb2; cases Library.ok_inj hb2; cases hboth.2
        · simp only [hboth, Bool.false_eq_true, ↓reduceIte] at hl3
          obtain ⟨nxt, hnxt, hl4⟩ := Library.bind_ok_inv hl3
          obtain ⟨z, hz, hzv⟩ := Loop.loopIndex_next at_ (Slice.len own) (by scalar_tac)
          obtain rfl := Library.ok_inj (hnxt.symm.trans hz)
          exact ih ((Slice.len own).val - nxt.val) (by scalar_tac) nxt rfl hl4
      · simp only [hlt, ↓reduceIte] at hl; cases Library.ok_inj hl
  unfold interface.Used.is_shared at h
  obtain ⟨s, _, h1⟩ := Library.bind_ok_inv h
  exact hloop s 0#usize h1

theorem used_source_for_same_family {D : Type} (u : interface.Used D)
    (to_ me : fictionet_core.addresses.Address)
    (h : interface.Used.source_for u to_ = ok (some me)) :
    Flows.SameFamily me to_ := by
  unfold interface.Used.source_for at h
  obtain ⟨⟨v4, n4, v6, n6⟩, _, h1⟩ := Library.bind_ok_inv h
  cases to_ with
  | V4 a =>
    simp only [Std.lift, Std.bind_ok] at h1
    obtain ⟨res, _, h3⟩ := Library.bind_ok_inv h1
    cases res with
    | none => cases Library.ok_inj h3
    | some own =>
      unfold fictionet_core.addresses.Address.v4 at h3
      simp only [Std.lift, Std.bind_ok] at h3
      obtain rfl := Option.some.inj (Library.ok_inj h3)
      exact Or.inl ⟨_, a, rfl, rfl⟩
  | V6 a =>
    simp only [Std.lift, Std.bind_ok] at h1
    obtain ⟨res, _, h3⟩ := Library.bind_ok_inv h1
    cases res with
    | none => cases Library.ok_inj h3
    | some own =>
      unfold fictionet_core.addresses.Address.v6 at h3
      simp only [Std.lift, Std.bind_ok] at h3
      obtain rfl := Option.some.inj (Library.ok_inj h3)
      exact Or.inr ⟨_, a, rfl, rfl⟩

theorem source_for_same_family {D : Type} (ports : Slice (Port D)) (port : Usize)
    (to_ me : fictionet_core.addresses.Address)
    (h : interface.source_for ports port to_ = ok (some me)) :
    Flows.SameFamily me to_ := by
  unfold interface.source_for at h
  obtain ⟨o, _, h1⟩ := Library.bind_ok_inv h
  cases o with
  | none => cases Library.ok_inj h1
  | some u => exact used_source_for_same_family u to_ me h1

theorem source_towards_same_family {Ports Routes D : Type}
    (portRoom : room.Room Ports (Port D)) (routeRoom : room.Room Routes RouteBy)
    (t : table.Table Ports Routes) (hop : rules.Hop) (to_ me : fictionet_core.addresses.Address)
    (h : table.Table.source_towards portRoom routeRoom t hop to_ = ok (some me)) :
    Flows.SameFamily me to_ := by
  have hloop0 : ∀ (ports : Slice (Port D)) (p : Usize),
      table.Table.source_towards_loop0 to_ ports p = ok (some me) → Flows.SameFamily me to_ := by
    intro ports p
    generalize hk : (Slice.len ports).val - p.val = k
    induction k using Nat.strong_induction_on generalizing p with
    | _ k ih =>
      subst hk; intro hl; rw [table.Table.source_towards_loop0] at hl
      by_cases hlt : p < Slice.len ports
      · simp only [hlt, ↓reduceIte] at hl
        obtain ⟨src, hsrc, hl1⟩ := Library.bind_ok_inv hl
        cases src with
        | some s0 =>
          simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at hl1
          obtain rfl := (Option.some.inj (Library.ok_inj hl1)).symm
          exact source_for_same_family ports p to_ me hsrc
        | none =>
          simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hl1
          obtain ⟨p1, hp1, hl2⟩ := Library.bind_ok_inv hl1
          obtain ⟨z, hz, _⟩ := Loop.loopIndex_next p (Slice.len ports) (by scalar_tac)
          obtain rfl := Library.ok_inj (hp1.symm.trans hz)
          exact ih ((Slice.len ports).val - p1.val) (by scalar_tac) p1 rfl hl2
      · simp only [hlt, ↓reduceIte] at hl; cases Library.ok_inj hl
  have hloop1 : ∀ (ports : Slice (Port D)) (p : Usize),
      table.Table.source_towards_loop1 to_ ports p = ok (some me) → Flows.SameFamily me to_ := by
    intro ports p
    generalize hk : (Slice.len ports).val - p.val = k
    induction k using Nat.strong_induction_on generalizing p with
    | _ k ih =>
      subst hk; intro hl; rw [table.Table.source_towards_loop1] at hl
      by_cases hlt : p < Slice.len ports
      · simp only [hlt, ↓reduceIte] at hl
        obtain ⟨src, hsrc, hl1⟩ := Library.bind_ok_inv hl
        cases src with
        | some s0 =>
          simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at hl1
          obtain rfl := (Option.some.inj (Library.ok_inj hl1)).symm
          exact source_for_same_family ports p to_ me hsrc
        | none =>
          simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hl1
          obtain ⟨p1, hp1, hl2⟩ := Library.bind_ok_inv hl1
          obtain ⟨z, hz, _⟩ := Loop.loopIndex_next p (Slice.len ports) (by scalar_tac)
          obtain rfl := Library.ok_inj (hp1.symm.trans hz)
          exact ih ((Slice.len ports).val - p1.val) (by scalar_tac) p1 rfl hl2
      · simp only [hlt, ↓reduceIte] at hl; cases Library.ok_inj hl
  unfold table.Table.source_towards at h
  obtain ⟨ports, _, h1⟩ := Library.bind_ok_inv h
  cases hop with
  | Host => exact hloop0 ports 0#usize h1
  | Port port _ =>
    obtain ⟨src, hsrc, h2⟩ := Library.bind_ok_inv h1
    cases src with
    | some s0 =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at h2
      obtain rfl := (Option.some.inj (Library.ok_inj h2)).symm
      exact source_for_same_family ports port to_ me hsrc
    | none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h2
      exact hloop1 ports 0#usize h2

theorem answerer_same_family {Ports Routes D : Type}
    (portRoom : room.Room Ports (Port D)) (routeRoom : room.Room Routes RouteBy)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (me : fictionet_core.addresses.Address) (hvalid : Effect.Header.ValidSeen seen)
    (h : table.Table.answerer portRoom routeRoom t from_ seen = ok (some me)) :
    Flows.SameFamily me seen.source := by
  have hsd : Flows.SameFamily seen.destination seen.source := by
    rcases hvalid with ⟨a, b, hs, hd, _⟩ | ⟨a, b, hs, hd, _⟩
    · exact Or.inl ⟨b, a, hd, hs⟩
    · exact Or.inr ⟨b, a, hd, hs⟩
  unfold table.Table.answerer at h
  obtain ⟨ports, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨b, _, h2⟩ := Library.bind_ok_inv h1
  cases b with
  | true =>
    simp only [↓reduceIte] at h2
    obtain rfl := Option.some.inj (Library.ok_inj h2)
    exact hsd
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    obtain ⟨b1, _, h3⟩ := Library.bind_ok_inv h2
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h3
      cases from_ with
      | Host => exact source_towards_same_family portRoom routeRoom t .Host seen.source me h3
      | Port port => exact source_for_same_family ports port seen.source me h3
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h3
      obtain ⟨b2, _, h4⟩ := Library.bind_ok_inv h3
      cases b2 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h4; cases Library.ok_inj h4
      | true =>
        simp only [↓reduceIte] at h4
        cases from_ with
        | Host => exact source_towards_same_family portRoom routeRoom t .Host seen.source me h4
        | Port port => exact source_for_same_family ports port seen.source me h4

end RouterProofs.Top
