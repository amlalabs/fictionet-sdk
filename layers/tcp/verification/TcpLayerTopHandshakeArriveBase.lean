import TcpLayerTopHandshakeHostSpecs
import TcpLayerStepClock
import TcpLayerHost
import TcpLayerTopArriveOver

/-! # Phase 1 arrival foundation: datagram reading, `Dropped`, and `Ignored`

Reusable transport-arrival setup and complete `ArriveObl` discharges for:
* `netSwap` and `received_swap` (TCP checksum symmetry under swapping source/destination)
* `arrive_transport_setup` (exact alignment between translated `Datagram` helpers
  and `RfcFormTcpReading.tcpReading.below`)
* `arrive_transport_discarded_same` (any decode error where `Tcp.take`/`take_with_ce`
  leaves `s` unchanged)
* `arrive_transport_ignored` (any `syn_ignored = true` arrival, including when `s`
  holds `Established` rows, via `take_falls_to_general_of_syn` + `TcpLayerHost.syn_ignored_rfc`)
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveBase

/-! ## Network swap and checksum / `Received` symmetry -/

def netOf : fictionet_proto_tcp.segment.Network → TcpProtoSpec.Network
  | .V4 s d => .ipv4 s.bv d.bv
  | .V6 s d => .ipv6 s.bv d.bv

def netSwap : TcpProtoSpec.Network → TcpProtoSpec.Network
  | .ipv4 s d => .ipv4 d s
  | .ipv6 s d => .ipv6 d s

/-- The source in the decoded network is the source address read from IP. -/
theorem netOf_source_of_network {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network}
    (h : network_of src dst = ok (some net)) : (netOf net).localAddress = tcpToAddr src := by
  cases src with
  | V4 a =>
    cases dst with
    | V4 b =>
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at h
      subst net
      rfl
    | V6 _ => simp [network_of] at h
  | V6 a =>
    cases dst with
    | V4 _ => simp [network_of] at h
    | V6 b =>
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at h
      subst net
      rfl

private theorem beBytes_length : ∀ (n v : Nat), (TcpProtoSpec.beBytes n v).length = n
  | 0, _ => rfl
  | n + 1, v => by simp [TcpProtoSpec.beBytes, beBytes_length n]

private theorem words16_append_even : ∀ (xs ys : TcpProtoSpec.Bytes), xs.length % 2 = 0 →
    TcpProtoSpec.words16 (xs ++ ys) = TcpProtoSpec.words16 xs ++ TcpProtoSpec.words16 ys
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | x :: y :: rest, ys, h => by
    simp only [List.cons_append, TcpProtoSpec.words16]
    rw [words16_append_even rest ys (by simp at h; omega)]

private theorem onesAdd_lt {a b : Nat} (ha : a < 65536) (hb : b < 65536) :
    TcpProtoSpec.onesAdd a b < 65536 := by
  unfold TcpProtoSpec.onesAdd
  dsimp only
  split <;> omega

private theorem onesAdd_comm (a b : Nat) :
    TcpProtoSpec.onesAdd a b = TcpProtoSpec.onesAdd b a := by
  unfold TcpProtoSpec.onesAdd
  simp only [Nat.add_comm]

private theorem onesAdd_assoc {a b c : Nat} (ha : a < 65536) (hb : b < 65536) (hc : c < 65536) :
    TcpProtoSpec.onesAdd (TcpProtoSpec.onesAdd a b) c =
      TcpProtoSpec.onesAdd a (TcpProtoSpec.onesAdd b c) := by
  unfold TcpProtoSpec.onesAdd
  dsimp only
  split <;> split <;> split <;> split <;> omega

private theorem onesAdd_zero_left {a : Nat} (ha : a < 65536) :
    TcpProtoSpec.onesAdd 0 a = a := by
  unfold TcpProtoSpec.onesAdd
  simp [ha]

private theorem words16_lt : ∀ (bs : TcpProtoSpec.Bytes) (w : Nat),
    w ∈ TcpProtoSpec.words16 bs → w < 65536
  | [], _, h => by simp [TcpProtoSpec.words16] at h
  | [x], w, h => by
    simp only [TcpProtoSpec.words16, List.mem_singleton] at h
    subst h
    have := x.toNat_lt
    omega
  | x :: y :: rest, w, h => by
    simp only [TcpProtoSpec.words16, List.mem_cons] at h
    rcases h with rfl | hr
    · have := x.toNat_lt; have := y.toNat_lt; omega
    · exact words16_lt rest w hr

private theorem foldl_onesAdd_lt : ∀ (ws : List Nat) (acc : Nat),
    acc < 65536 → (∀ w ∈ ws, w < 65536) → ws.foldl TcpProtoSpec.onesAdd acc < 65536
  | [], _, ha, _ => ha
  | w :: ws, _, ha, hws =>
    foldl_onesAdd_lt ws _ (onesAdd_lt ha (hws w List.mem_cons_self))
      (fun x hx => hws x (List.mem_cons_of_mem _ hx))

private theorem foldl_onesAdd_init : ∀ (ws : List Nat) (acc : Nat),
    acc < 65536 → (∀ w ∈ ws, w < 65536) →
    ws.foldl TcpProtoSpec.onesAdd acc = TcpProtoSpec.onesAdd acc (ws.foldl TcpProtoSpec.onesAdd 0)
  | [], acc, ha, _ => by
    simp only [List.foldl_nil]
    rw [onesAdd_comm, onesAdd_zero_left ha]
  | w :: ws, acc, ha, hws => by
    have hw := hws w List.mem_cons_self
    have hrest : ∀ x ∈ ws, x < 65536 := fun x hx => hws x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons]
    rw [foldl_onesAdd_init ws (TcpProtoSpec.onesAdd acc w) (onesAdd_lt ha hw) hrest,
      foldl_onesAdd_init ws (TcpProtoSpec.onesAdd 0 w) (onesAdd_lt (by omega) hw) hrest,
      onesAdd_zero_left hw,
      onesAdd_assoc ha hw (foldl_onesAdd_lt ws 0 (by omega) hrest)]

private theorem onesSum_append (xs ys : List Nat) (hxs : ∀ w ∈ xs, w < 65536)
    (hys : ∀ w ∈ ys, w < 65536) :
    TcpProtoSpec.onesSum (xs ++ ys) =
      TcpProtoSpec.onesAdd (TcpProtoSpec.onesSum xs) (TcpProtoSpec.onesSum ys) := by
  unfold TcpProtoSpec.onesSum
  rw [List.foldl_append]
  exact foldl_onesAdd_init ys _ (foldl_onesAdd_lt xs 0 (by omega) hxs) hys

private theorem onesSum_lt (ws : List Nat) (hws : ∀ w ∈ ws, w < 65536) :
    TcpProtoSpec.onesSum ws < 65536 :=
  foldl_onesAdd_lt ws 0 (by omega) hws

private theorem pseudoHeader_onesSum_swap (net : TcpProtoSpec.Network) (len : Nat) :
    TcpProtoSpec.onesSum (TcpProtoSpec.words16 (TcpProtoSpec.pseudoHeader (netSwap net) len)) =
      TcpProtoSpec.onesSum (TcpProtoSpec.words16 (TcpProtoSpec.pseudoHeader net len)) := by
  cases net with
  | ipv4 s d =>
    simp only [netSwap, TcpProtoSpec.pseudoHeader, List.append_assoc]
    have h4s : (TcpProtoSpec.beBytes 4 s.toNat).length % 2 = 0 := by simp [beBytes_length]
    have h4d : (TcpProtoSpec.beBytes 4 d.toNat).length % 2 = 0 := by simp [beBytes_length]
    rw [words16_append_even _ _ h4d, words16_append_even _ _ h4s,
      words16_append_even _ _ h4s, words16_append_even _ _ h4d]
    rw [onesSum_append _ _ (words16_lt _) (fun w hw => by
        rw [List.mem_append] at hw; rcases hw with h | h <;> exact words16_lt _ _ h),
      onesSum_append _ _ (words16_lt _) (words16_lt _),
      onesSum_append _ _ (words16_lt _) (fun w hw => by
        rw [List.mem_append] at hw; rcases hw with h | h <;> exact words16_lt _ _ h),
      onesSum_append _ _ (words16_lt _) (words16_lt _)]
    have h1 := onesSum_lt _ (words16_lt (TcpProtoSpec.beBytes 4 d.toNat))
    have h2 := onesSum_lt _ (words16_lt (TcpProtoSpec.beBytes 4 s.toNat))
    have h3 := onesSum_lt _ (words16_lt ([0, TcpProtoSpec.protocolTcp] ++ TcpProtoSpec.beBytes 2 len))
    rw [← onesAdd_assoc h1 h2 h3, ← onesAdd_assoc h2 h1 h3, onesAdd_comm (TcpProtoSpec.onesSum _)]
  | ipv6 s d =>
    simp only [netSwap, TcpProtoSpec.pseudoHeader, List.append_assoc]
    have h16s : (TcpProtoSpec.beBytes 16 s.toNat).length % 2 = 0 := by simp [beBytes_length]
    have h16d : (TcpProtoSpec.beBytes 16 d.toNat).length % 2 = 0 := by simp [beBytes_length]
    rw [words16_append_even _ _ h16d, words16_append_even _ _ h16s,
      words16_append_even _ _ h16s, words16_append_even _ _ h16d]
    rw [onesSum_append _ _ (words16_lt _) (fun w hw => by
        rw [List.mem_append] at hw; rcases hw with h | h <;> exact words16_lt _ _ h),
      onesSum_append _ _ (words16_lt _) (words16_lt _),
      onesSum_append _ _ (words16_lt _) (fun w hw => by
        rw [List.mem_append] at hw; rcases hw with h | h <;> exact words16_lt _ _ h),
      onesSum_append _ _ (words16_lt _) (words16_lt _)]
    have h1 := onesSum_lt _ (words16_lt (TcpProtoSpec.beBytes 16 d.toNat))
    have h2 := onesSum_lt _ (words16_lt (TcpProtoSpec.beBytes 16 s.toNat))
    have h3 := onesSum_lt _ (words16_lt (TcpProtoSpec.beBytes 4 len ++ [0, 0, 0, TcpProtoSpec.protocolTcp]))
    rw [← onesAdd_assoc h1 h2 h3, ← onesAdd_assoc h2 h1 h3, onesAdd_comm (TcpProtoSpec.onesSum _)]

private theorem pseudoHeader_even (net : TcpProtoSpec.Network) (len : Nat) :
    (TcpProtoSpec.pseudoHeader net len).length % 2 = 0 := by
  cases net <;> simp [TcpProtoSpec.pseudoHeader, beBytes_length]

theorem checksumOk_swap (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes) :
    TcpProtoSpec.checksumOk (netSwap net) bs = TcpProtoSpec.checksumOk net bs := by
  unfold TcpProtoSpec.checksumOk TcpProtoSpec.computedChecksum
  rw [words16_append_even _ _ (pseudoHeader_even _ _),
    words16_append_even _ _ (pseudoHeader_even _ _),
    onesSum_append _ _ (words16_lt _) (words16_lt _),
    onesSum_append _ _ (words16_lt _) (words16_lt _),
    pseudoHeader_onesSum_swap]

theorem maxSegmentLen_swap (net : TcpProtoSpec.Network) :
    TcpProtoSpec.maxSegmentLen (netSwap net) = TcpProtoSpec.maxSegmentLen net := by
  cases net <;> rfl

theorem hasError_swap (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes)
    (e : TcpProtoSpec.DecodeError) :
    TcpProtoSpec.HasError net bs e → TcpProtoSpec.HasError (netSwap net) bs e := by
  cases e <;> simp [TcpProtoSpec.HasError, maxSegmentLen_swap, checksumOk_swap]

theorem received_swap (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes)
    (out : TcpProtoSpec.RxOutcome) :
    TcpProtoSpec.Received net bs out → TcpProtoSpec.Received (netSwap net) bs out := by
  cases out with
  | accept seg =>
    simp only [TcpProtoSpec.Received, maxSegmentLen_swap, checksumOk_swap]
    exact id
  | drop e => exact hasError_swap net bs e
  | reset e => rintro ⟨hk, he⟩; exact ⟨hk, hasError_swap net bs e he⟩

/-! ## Transport datagram setup aligned with `tcpReading.below` -/

/-- Unpack any incoming `Upward (.Transport proto dg)` into its translated
`src`, `dst`, `net`, `bytes`, `syns`, `ce`, and the exact `TcpProtoSpec.SegmentIn`
matching `tcpReading.below`. -/
theorem arrive_transport_setup {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (h : List LayerEv) :
    ∃ (srcA dstA : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (syns : Syns) (ce : Bool) (segIn : TcpProtoSpec.SegmentIn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA) ∧
      network_of srcA dstA = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      syns_of dg = ok syns ∧
      ce_of net dg = ok ce ∧
      segIn.bytes = tcpOcts bytes.val ∧
      segIn.ip.localAddress = tcpToAddr dstA ∧
      segIn.facts.broadcastDestination =
        (dg.directed_broadcast ||
          (match dg.link with | .Unicast => false | _ => true) ||
          (netSwap (netOf net)).localGroup) ∧
      segIn.facts.sourceValid =
        (!dg.source_directed_broadcast &&
          !dg.source_anycast &&
          !(netSwap (netOf net)).remoteGroup) ∧
      (∀ sp dp : UInt16,
        HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
          some (netSwap (netOf net))) ∧
      tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
        .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn) ∧
      (∀ (s : Tcp M Bf Rn Rw Ow Ls) (now eff : U64),
        segIn.facts.broadcastDestination = true →
        Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) →
        (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) =
          ok (.Done, { s with clock := eff })) ∧
      (∀ (s s' : Tcp M Bf Rn Rw Ow Ls) (now : U64) (r : Arrived),
        segIn.facts.broadcastDestination = false →
        (if ce then Tcp.take_with_ce mem s net bytes syns true now
         else Tcp.take mem s net bytes syns now) = ok (r, s') →
        (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) := by
  obtain ⟨srcA, dstA, net, haddr, hnet_of, hsrc_eq, hdst_eq, hfam⟩ := dg_addresses_spec dg
  obtain ⟨bytes, hbytes, hbytes_val⟩ := dg_datagram_spec dg
  let syns : Syns := if (dg.directed_broadcast || (match dg.link with
      | .Unicast => false | _ => true)) || (dg.source_directed_broadcast || dg.source_anycast)
    then Syns.Ignored else Syns.Taken
  have hsyns : syns_of dg = ok syns := TcpLayerHost.syns_of_eq dg
  obtain ⟨ce, hce⟩ := ce_of_spec net dg
  have hsrc_dst_net :
      (match tcpToAddr srcA, tcpToAddr dstA with
        | .v4 s, .v4 d => TcpProtoSpec.Network.ipv4 d s
        | .v6 s, .v6 d => TcpProtoSpec.Network.ipv6 d s
        | _, _ => TcpProtoSpec.Network.ipv4 0#32 0#32) = netSwap (netOf net) := by
    rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
  have hnet_pair : ∀ (sp dp : UInt16),
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)) := by
    intro sp dp
    rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;>
      simp [HostForm.network, netSwap, netOf, tcpToAddr]
  let segIn : TcpProtoSpec.SegmentIn :=
    { bytes := tcpOcts bytes.val
      facts :=
        { segment := ()
          broadcastDestination :=
            dg.directed_broadcast ||
            (match dg.link with | .Unicast => false | _ => true) ||
            (netSwap (netOf net)).localGroup
          sourceValid :=
            !dg.source_directed_broadcast &&
            !dg.source_anycast &&
            !(netSwap (netOf net)).remoteGroup
          more := false
          ce :=
            if dg.packet.val.length < 2 then false
            else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
              (((dg.packet.val.getD 0 0#u8).val % 16 * 16 +
                (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3
            else ((dg.packet.val.getD 1 0#u8).val % 4) == 3
          returnRoute := none
          sourceUnspecified := unspecifiedSource (tcpToAddr srcA) }
      ip := { localAddress := tcpToAddr dstA, ipOptions := [] } }
  have hbelow_eq :
      tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
        .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn) := by
    dsimp only [tcpReading, segIn]
    simp only [← hsrc_eq, ← hdst_eq, hbytes_val]
    have hbytes_b :
        (if dg.start.val ≤ dg.«end».val ∧ dg.«end».val ≤ dg.packet.val.length then
          tcpOcts (List.slice dg.start.val dg.«end».val dg.packet.val) else []) =
        tcpOcts (if dg.start.val ≤ dg.«end».val ∧ dg.«end».val ≤ dg.packet.val.length then
          List.slice dg.start.val dg.«end».val dg.packet.val else []) := by
      by_cases hc : dg.start.val ≤ dg.«end».val ∧ dg.«end».val ≤ dg.packet.val.length <;>
        simp [hc, tcpOcts]
    have hbd :
        ((dg.directed_broadcast ||
            match dg.link with | .Unicast => false | _ => true) ||
          (match tcpToAddr srcA, tcpToAddr dstA with
            | .v4 s, .v4 d => Network.ipv4 d s
            | .v6 s, .v6 d => Network.ipv6 d s
            | _, _ => Network.ipv4 0#32 0#32).localGroup) =
        ((dg.directed_broadcast ||
            match dg.link with | .Unicast => false | _ => true) ||
          (netSwap (netOf net)).localGroup) := by
      rw [hsrc_dst_net]
    have hsv :
        (!dg.source_directed_broadcast && !dg.source_anycast &&
          !(match tcpToAddr srcA, tcpToAddr dstA with
            | .v4 s, .v4 d => Network.ipv4 d s
            | .v6 s, .v6 d => Network.ipv6 d s
            | _, _ => Network.ipv4 0#32 0#32).remoteGroup) =
        (!dg.source_directed_broadcast && !dg.source_anycast &&
          !(netSwap (netOf net)).remoteGroup) := by
      rw [hsrc_dst_net]
    exact congrArg CallsBelow.host (congrArg (Below.segment (tcpToAddr srcA) (tcpToAddr dstA))
      (congrArg₂ (fun (b : TcpProtoSpec.Bytes) (f : StackBoundary.Arrival Unit) =>
        ({ bytes := b, facts := f, ip := { localAddress := tcpToAddr dstA, ipOptions := [] } } :
          TcpProtoSpec.SegmentIn))
        hbytes_b
        (congrArg₂ (fun (bd sv : Bool) =>
          ({ segment := (), broadcastDestination := bd, sourceValid := sv, more := false,
             ce := if dg.packet.val.length < 2 then false
               else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
                 (((dg.packet.val.getD 0 0#u8).val % 16 * 16 +
                   (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3
               else ((dg.packet.val.getD 1 0#u8).val % 4) == 3,
             returnRoute := none
             sourceUnspecified := unspecifiedSource (tcpToAddr srcA) } : StackBoundary.Arrival Unit)) hbd hsv)))
  refine ⟨srcA, dstA, net, bytes, syns, ce, segIn,
    haddr, hnet_of, hbytes, hsyns, hce, rfl, rfl, rfl, rfl, hnet_pair, hbelow_eq, ?_, ?_⟩
  · intro s now eff group clock
    have arrived := TcpLayerHost.arrive_discard_group mem s now proto dg srcA dstA net
      haddr hnet_of (by cases net <;> exact group)
    rw [arrived]
    rw [TcpLayerStepClock.step_clock_ite] at clock
    by_cases advance : now > s.clock
    · simp only [advance, ↓reduceIte] at clock ⊢
      obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj clock)
      rfl
    · simp only [advance, ↓reduceIte] at clock ⊢
      obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj clock)
      rfl
  · intro s s' now r group taken
    exact TcpLayerHost.arrive_take_unicast mem s now proto dg srcA dstA net bytes syns ce r s'
      haddr hnet_of (by cases net <;> exact group) hbytes hsyns hce taken

/-! ## `ArriveObl` for malformed/dropped segments (unchanged `s`) -/

def decodeErrorOf : fictionet_proto_tcp.segment.DecodeError → TcpProtoSpec.DecodeError
  | .TooShort => .tooShort
  | .TooLong => .tooLong
  | .DataOffsetTooSmall => .dataOffsetTooSmall
  | .DataOffsetBeyondSegment => .dataOffsetBeyondSegment
  | .BadChecksum => .badChecksum
  | .IllegalOptionLength k => .illegalOptionLength (UInt8.ofNat k.val)
  | .NonZeroPadding => .nonZeroPadding

/-- `ArriveObl` for any `Upward (.Transport proto dg)` whose `segment.decode`
returns `.Err decErr` and where `(tcpTakes mem).arrive` advances `clock` to `eff`. -/
theorem arrive_transport_discarded_same_with {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (segIn : TcpProtoSpec.SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, { s with clock := eff }))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf decErr)))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key
      (TcpLayerTopArriveOver.RowsKeptAt mem laws config key s cs) s l h now
      (.Upward (.Transport proto dg)) := by
  let t := (tcpHostForm config.receive_bytes key).clock l now
  let he : HostEv Msg := .discarded t (tcpToAddr srcA) (tcpToAddr dstA) segIn (decodeErrorOf decErr)
  have hrec := received_swap (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf decErr)) hrec_raw
  obtain ⟨hRel', hAt, hOT, hwit⟩ := step_host_non_conn_event_with
    (xs := .below (.Upward (.Transport proto dg)) :: answer .Done) now eff he hRel heff hhost_le
    (fun _ _ hc => by simp [he] at hc) rfl rfl
    (fun _ _ _ => ⟨hloc_eq, netSwap (netOf net), hnet_pair _ _, by rwa [hbytes_eq]⟩)
    (fun _ _ _ hc => by simp [he] at hc)
    (by simp [he, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
    (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
    (by simp [he, CallsEv.up, HostEv.up, ups, answer])
    (by simp [he, CallsEv.down, HostEv.down, downs, answer]) hreads hrows hnb hdue
  exact ⟨.Done, { s with clock := eff }, harr, trivial, Or.inl ⟨[.host he], ⟨hRel', rfl, hwit⟩, hAt, hOT,
    (fun h => by cases h), (fun _ h => by cases h)⟩⟩

/-- `arrive_transport_discarded_same_with` at the relation's own witness. -/
theorem arrive_transport_discarded_same {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (segIn : TcpProtoSpec.SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, { s with clock := eff }))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf decErr))) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.toArriveObl_of_rowsKept
    (arrive_transport_discarded_same_with now eff proto dg srcA dstA net bytes segIn decErr hRel heff
      hhost_le harr hbytes_eq hloc_eq hnet_pair hbelow_eq hrec_raw hreads hrows hnb hdue)

/-- A decoded group arrival records silent discard, with only the native
host clock advanced. This holds for every connection phase. -/
theorem arrive_transport_group_with {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (input : TcpProtoSpec.SegmentIn) (seg : TcpProtoSpec.Segment)
    (rel : TcpTopRel mem laws config key s l h)
    (effVal : eff.val = max s.clock.val now.val)
    (hostTime : ∀ e ∈ toHostLog l, ∀ t, e.time = some t →
      t ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (arrived : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) =
      ok (.Done, { s with clock := eff }))
    (group : input.facts.broadcastDestination = true)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (localAddress : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
        some (netSwap (netOf net)))
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (wire : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key
      (TcpLayerTopArriveOver.RowsKeptAt mem laws config key s cs) s l h now
      (.Upward (.Transport proto dg)) := by
  let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, seg⟩
  let t := (tcpHostForm config.receive_bytes key).clock l now
  let event : HostEv Msg := .ignored t arriving
  have accepted : arriving.Accepted :=
    ⟨netSwap (netOf net), pairNet _ _, by rw [inputBytes]; exact received_swap _ _ _ wire⟩
  obtain ⟨nextRel, timing, onTime, hwit⟩ := step_host_non_conn_event_with
    (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    now eff event rel effVal hostTime
    (fun _ _ hc => by simp [event] at hc) rfl rfl
    (fun _ cs _ => HostForm.evOk_ignored_group cs (toHostLog l) t arriving localAddress accepted group)
    (fun _ _ _ hc => by simp [event] at hc)
    (by simp [event, arriving, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, below])
    (by simp [event, CallsEv.above, HostEv.above, tookAbove, answer])
    (by simp [event, CallsEv.up, HostEv.up, ups, answer])
    (by simp [event, CallsEv.down, HostEv.down, downs, answer]) hreads hrows hnb hdue
  exact ⟨.Done, _, arrived, trivial, Or.inl ⟨[.host event], ⟨nextRel, rfl, hwit⟩, timing, onTime,
    (fun h => by cases h), (fun _ h => by cases h)⟩⟩

/-- `arrive_transport_group_with` at the relation's own witness. -/
theorem arrive_transport_group {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (input : TcpProtoSpec.SegmentIn) (seg : TcpProtoSpec.Segment)
    (rel : TcpTopRel mem laws config key s l h)
    (effVal : eff.val = max s.clock.val now.val)
    (hostTime : ∀ e ∈ toHostLog l, ∀ t, e.time = some t →
      t ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (arrived : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) =
      ok (.Done, { s with clock := eff }))
    (group : input.facts.broadcastDestination = true)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (localAddress : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
        some (netSwap (netOf net)))
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (wire : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg)) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := rel.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.toArriveObl_of_rowsKept
    (arrive_transport_group_with now eff proto dg src dst net bytes input seg rel effVal hostTime
      arrived group inputBytes localAddress pairNet below wire hreads hrows hnb hdue)

#print axioms arrive_transport_setup
#print axioms arrive_transport_group

/-! ## `ArriveObl` for MUST-57 / MUST-63 `syn_ignored` segments (any `s`) -/

/-! ## `Tcp.take` always falls through to `take_general` when `SYN` is set -/

private theorem be32_layer_spec (bytes : Slice U8) (at' : Usize) (hlt : at'.val + 4 ≤ bytes.val.length) :
    ∃ w : U32, be32 bytes at' = ok w ∧
      w.val =
        (bytes.val[at'.val]'(by omega)).val * 16777216 +
        (bytes.val[at'.val + 1]'(by omega)).val * 65536 +
        (bytes.val[at'.val + 2]'(by omega)).val * 256 +
        (bytes.val[at'.val + 3]'(by omega)).val := by
  have heq : be32 bytes at' = fictionet_proto_tcp.segment.be32 bytes at' := by
    unfold be32 fictionet_proto_tcp.segment.be32
    rfl
  rw [heq]
  have hlt' : at'.val + 4 ≤ bytes.length := hlt
  obtain ⟨w, hw, hwv⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes at' hlt')
  refine ⟨w, hw, ?_⟩
  have hget : ∀ (k : Nat) (hk : k < bytes.val.length), (bytes.val[k]!).val = (bytes.val[k]'hk).val := by
    intro k hk
    rw [getElem!_pos bytes.val k hk]
  rw [hwv, hget at'.val (by omega), hget (at'.val + 1) (by omega),
    hget (at'.val + 2) (by omega), hget (at'.val + 3) (by omega)]
  omega

/-- Whenever `bytes` has a valid header length `≥ 20` and its TCP flags byte
(at offset 13) has the `SYN` bit (`0x02`) set, `Tcp.take` cannot take the
pure-ACK fast path and reduces directly to `Tcp.take_general ... false now`. -/
private theorem take_falls_to_general_of_syn {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (s : Tcp M Bf Rn Rw Ow Ls)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (now : U64)
    (hsyn : ∀ (h20 : 20 ≤ bytes.val.length), (bytes.val[13]'(by omega)).val &&& 2 ≠ 0) :
    ∃ eff, Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      Tcp.take mem s net bytes syns now =
        Tcp.take_general mem { s with clock := eff } net bytes syns false eff := by
  obtain ⟨eff, hclk, -, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  refine ⟨eff, hclk, ?_⟩
  unfold Tcp.take
  rw [hclk, bind_ok]
  simp only [uncurry_apply_pair]
  by_cases h20 : Slice.len bytes >= 20#usize
  · simp only [h20, ↓reduceIte]
    have hblen : 20 ≤ bytes.val.length := by
      have : (Slice.len bytes).val ≥ 20 := by scalar_tac
      simpa [Slice.len_val] using this
    obtain ⟨w0, hw0, _⟩ := be32_layer_spec bytes 0#usize (by change 0 + 4 ≤ bytes.val.length; omega)
    obtain ⟨seqw, hseqw, _⟩ := be32_layer_spec bytes 4#usize (by change 4 + 4 ≤ bytes.val.length; omega)
    obtain ⟨ackw, hackw, _⟩ := be32_layer_spec bytes 8#usize (by change 8 + 4 ≤ bytes.val.length; omega)
    obtain ⟨w3, hw3, hw3v⟩ := be32_layer_spec bytes 12#usize (by change 12 + 4 ≤ bytes.val.length; omega)
    obtain ⟨w4, hw4, _⟩ := be32_layer_spec bytes 16#usize (by change 16 + 4 ≤ bytes.val.length; omega)
    rw [hw0, bind_ok]
    obtain ⟨i1, hi1, -, -⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec w0 16#i32 (by decide) (by decide))
    rw [hi1, bind_ok]
    simp only [lift, bind_ok]
    rw [hseqw, bind_ok, hackw, bind_ok, hw3, bind_ok]
    obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec w3 28#i32 (by decide) (by decide))
    rw [hi3, bind_ok]
    obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec w3 16#i32 (by decide) (by decide))
    rw [hi4, bind_ok]
    rw [hw4, bind_ok]
    have hdo_le : (UScalar.cast .Usize i3).val ≤ 15 := by
      rw [UScalar.cast_val_eq]
      have : i3.val ≤ 15 := by
        rw [hi3v, Nat.shiftRight_eq_div_pow]
        have : w3.val < 2 ^ 32 := by scalar_tac
        have : (28#i32 : I32).toNat = 28 := rfl
        rw [this]; omega
      exact le_trans (Nat.mod_le _ _) this
    obtain ⟨hlen, hhlen, _⟩ := ok_of_spec
      (UScalar.mul_spec (x := UScalar.cast .Usize i3) (y := 4#usize) (by
        have := usize_max_ge_40; scalar_tac))
    rw [hhlen, bind_ok]
    have hfl_syn : ((UScalar.cast .U8 (i4 &&& 255#u32)).val &&& 2) ≠ 0 := by
      have hb13 : (bytes.val[13]'(by omega)).val &&& 2 ≠ 0 := hsyn hblen
      have hb12 : (bytes.val[12]'(by omega)).val < 256 := by scalar_tac
      have hb13lt : (bytes.val[13]'(by omega)).val < 256 := by scalar_tac
      have hb14 : (bytes.val[14]'(by omega)).val < 256 := by scalar_tac
      have hb15 : (bytes.val[15]'(by omega)).val < 256 := by scalar_tac
      have hi4_eq : i4.val = (bytes.val[12]'(by omega)).val * 256 + (bytes.val[13]'(by omega)).val := by
        rw [hi4v, Nat.shiftRight_eq_div_pow]
        have h16 : (16#i32 : I32).toNat = 16 := rfl
        have hw3v' : w3.val =
            (bytes.val[12]'(by omega)).val * 16777216 +
            (bytes.val[13]'(by omega)).val * 65536 +
            (bytes.val[14]'(by omega)).val * 256 +
            (bytes.val[15]'(by omega)).val := hw3v
        rw [h16, hw3v']
        omega
      have hcast_eq : (UScalar.cast .U8 (i4 &&& 255#u32)).val = (bytes.val[13]'(by omega)).val := by
        rw [UScalar.cast_val_eq, UScalar.val_and]
        have h255 : (255#u32 : U32).val = 2 ^ 8 - 1 := rfl
        rw [h255, Nat.and_two_pow_sub_one_eq_mod, hi4_eq]
        have hmod : ((bytes.val[12]'(by omega)).val * 256 + (bytes.val[13]'(by omega)).val) % 256 =
            (bytes.val[13]'(by omega)).val := by omega
        have h256 : 2 ^ 8 = 256 := rfl
        rw [h256, hmod]
        exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
      rwa [hcast_eq]
    have hmask :
        ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) ||| arrive.ECE) |||
          arrive.CWR) ||| arrive.ACK) = 247#u8 := by
      apply UScalar.eq_of_val_eq
      simp [arrive.SYN, arrive.RST, arrive.FIN, arrive.URG, arrive.ECE, arrive.CWR, arrive.ACK]
    rw [hmask]
    have hne : ((UScalar.cast .U8 (i4 &&& 255#u32)) &&& 247#u8) ≠ arrive.ACK := by
      intro heq
      have hbit := congrArg (fun x : U8 => x.val.testBit 1) heq
      simp only [UScalar.val_and, Nat.testBit_and, arrive.ACK] at hbit
      have h247 : (247#u8 : U8).val.testBit 1 = true := by decide
      have h16 : (16#u8 : U8).val.testBit 1 = false := by decide
      rw [h247, Bool.and_true, h16] at hbit
      apply hfl_syn
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_and, Nat.zero_testBit]
      by_cases hk : k = 1
      · subst hk; rw [hbit]; rfl
      · have : (2 : Nat).testBit k = false := by
          cases k with
          | zero => decide
          | succ k' =>
            cases k' with
            | zero => exact False.elim (hk rfl)
            | succ k'' =>
              exact Nat.testBit_lt_two_pow (by
                calc 2 < 2 ^ 2 := by decide
                _ ≤ 2 ^ (k'' + 2) := Nat.pow_le_pow_right (by omega) (by omega))
        simp [this]
    simp [hne]
  · simp only [h20, ↓reduceIte]

/-- `ArriveObl` for any `Upward (.Transport proto dg)` whose decoded segment is
discarded by `syn_ignored = ok true`. Works for ANY `s` (even with `Established`
rows) because `SYN = true` prevents `Tcp.take` from entering the fast path! -/
theorem arrive_transport_ignored {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key s l h)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok true)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow Ls),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow Ls := { s with clock := eff }
  have hclk_idem : Tcp.step_clock mem s1 eff = ok (eff, s1) := by
    rw [TcpLayerStepClock.step_clock_ite]; simp [s1]
  have hrec := received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1
    rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, -, -, gfl, -, -, -, -, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  have hseg_flags : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := by
    rw [hseg_hdr, gfl]
  -- Extract `SYN` bit from `syn_ignored = ok true` so `Tcp.take` falls through to `take_general`
  have hsyn_bit : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).syn = true := by
    unfold syn_ignored at hign
    rw [TcpLayerHost.has_syn, bind_ok] at hign
    cases hs : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).syn with
    | true => rfl
    | false => simp [hs] at hign
  have hsyn_bytes : ∀ (h20 : 20 ≤ bytes.val.length), (bytes.val[13]'(by omega)).val &&& 2 ≠ 0 := by
    intro h20
    have hph : TcpProtoSpec.parseHeader (tcpOcts bytes.val) = seg.header := hrec_raw.2.2.2.2.2.1.symm
    have hfl_eq : (TcpProtoSpec.parseHeader (tcpOcts bytes.val)).flags =
        TcpProtoSpec.Flags.ofNat decoded.fields.flags.val := by
      rw [hph, hseg_hdr]
    have h13 : (tcpOcts bytes.val).getD 13 0 = UInt8.ofNat (bytes.val[13]'(by omega)).val := by
      have hlt : 13 < (tcpOcts bytes.val).length := by simp [tcpOcts]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      simp [tcpOcts]
    have hfl_b13 : (TcpProtoSpec.parseHeader (tcpOcts bytes.val)).flags =
        TcpProtoSpec.Flags.ofNat (bytes.val[13]'(by omega)).val := by
      unfold TcpProtoSpec.parseHeader TcpProtoSpec.byteAt
      dsimp only
      rw [h13]
      have hlt256 : (bytes.val[13]'(by omega)).val < 256 := by scalar_tac
      simp [UInt8.toNat_ofNat_of_lt' hlt256]
    have hsyn13 : (TcpProtoSpec.Flags.ofNat (bytes.val[13]'(by omega)).val).syn = true := by
      rw [← hfl_b13, hfl_eq]; exact hsyn_bit
    simp only [TcpProtoSpec.Flags.ofNat] at hsyn13
    intro hzero
    have hb1 : ((bytes.val[13]'(by omega)).val &&& 2).testBit 1 = false := by rw [hzero]; rfl
    rw [Nat.testBit_and] at hb1
    have h2b : (2 : Nat).testBit 1 = true := by decide
    rw [h2b, Bool.and_true] at hb1
    rw [hb1] at hsyn13
    cases hsyn13
  have htg_s : Tcp.take_general mem s net bytes syns ce now = ok (.Ignored, s1) := by
    unfold Tcp.take_general
    rw [hclk, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hdec, bind_ok]
    dsimp only
    rw [hsg, bind_ok, gfl, hign, bind_ok]
    rfl
  have htg_s1 : Tcp.take_general mem s1 net bytes syns false eff = ok (.Ignored, s1) := by
    unfold Tcp.take_general
    rw [hclk_idem, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hdec, bind_ok]
    dsimp only
    rw [hsg, bind_ok, gfl, hign, bind_ok]
    rfl
  have htake_ok :
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (.Ignored, s1) := by
    cases ce with
    | true =>
      simp only [↓reduceIte]
      unfold Tcp.take_with_ce
      simp only [↓reduceIte]
      exact htg_s
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨eff', hclk', hfall⟩ := take_falls_to_general_of_syn mem s net bytes syns now hsyn_bytes
      rw [hclk] at hclk'
      obtain ⟨rfl, -⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj hclk'.symm)
      rw [hfall]
      exact htg_s1
  have harr := htake_arr .Ignored s1 htake_ok
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, by rwa [hbytes_eq]⟩
  obtain ⟨syns', hsyns', hign_rfc⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg hseg_flags
  rw [hsyns] at hsyns'
  have hsyns_eq : syns' = syns := TcpLayerScoreboard.ok_inj hsyns'.symm
  subst hsyns_eq
  rw [gfl, hign] at hign_rfc
  have hSource : (netOf net).localAddress = tcpToAddr srcA := by
    have hPair := hnet_pair 0 0
    cases hs : tcpToAddr srcA <;> cases hd : tcpToAddr dstA <;>
      simp [HostForm.network, hs, hd] at hPair
    all_goals
      have hAddr := congrArg (fun n : TcpProtoSpec.Network => (netSwap n).localAddress) hPair
      cases net <;> exact hAddr.symm
  have hdisc_true : TcpProtoSpec.discardsSyn arr.arrival = true := by
    have h1 : TcpProtoSpec.discardsSyn
        ({ segment := seg
           broadcastDestination :=
             dg.directed_broadcast ||
               (match dg.link with | .Unicast => false | _ => true) ||
               (netSwap (netOf net)).localGroup
           sourceValid :=
             !dg.source_directed_broadcast &&
               !dg.source_anycast &&
               !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : TcpProtoSpec.Arrival) = true := by
      cases net <;> exact (TcpLayerScoreboard.ok_inj hign_rfc).symm
    unfold TcpProtoSpec.discardsSyn at h1 ⊢
    simpa [HostForm.Arriving.arrival, arr, hbcast_eq, hsrcv_eq,
      hSource] using h1
  let t := (tcpHostForm config.receive_bytes key).clock l now
  let he : HostEv Msg := .ignored t arr
  obtain ⟨hRel', hAt, hOT⟩ := step_host_non_conn_event
    (xs := .below (.Upward (.Transport proto dg)) :: answer .Done) now eff he hRel heff hhost_le
    (fun _ _ hc => by simp [he] at hc) rfl rfl
    (fun _ _ _ => ⟨hloc_eq, hacc, by simp [TcpProtoSpec.Lookup.Dispatch, Lookup.discardsIngress, hdisc_true]⟩)
    (fun _ _ _ hc => by simp [he] at hc)
    (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
    (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
    (by simp [he, CallsEv.up, HostEv.up, ups, answer])
    (by simp [he, CallsEv.down, HostEv.down, downs, answer])
  exact ⟨.Done, s1, harr, trivial, Or.inl ⟨[.host he], hRel', hAt, hOT,
    (fun h => by cases h), (fun _ h => by cases h)⟩⟩

theorem owe_with_ts_clock {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {s s' : Tcp M Bf Rn Rw Ow Ls} {ends : conn.Ends} {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tp : Bool} {tv te : U32}
    (howe : Tcp.owe_with_ts mem s ends reply tos hop tp tv te = ok s') :
    s'.clock = s.clock := by
  unfold Tcp.owe_with_ts at howe
  obtain ⟨⟨places, back⟩, -, howe⟩ := TcpLayerScoreboard.bind_ok_inv howe
  change (if s.owed_len >= Slice.len places then _ else _) = ok s' at howe
  split at howe
  · rw [← TcpLayerScoreboard.ok_inj howe]
  · cases reply with
    | None => rw [← TcpLayerScoreboard.ok_inj howe]
    | Reset sq =>
      obtain ⟨_, _, howe⟩ := TcpLayerScoreboard.bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := TcpLayerScoreboard.bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := TcpLayerScoreboard.bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := TcpLayerScoreboard.bind_ok_inv howe
      rw [← TcpLayerScoreboard.ok_inj howe]
    | ResetAck ak =>
      simp only [lift, bind_ok] at howe
      obtain ⟨_, _, howe⟩ := TcpLayerScoreboard.bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := TcpLayerScoreboard.bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := TcpLayerScoreboard.bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := TcpLayerScoreboard.bind_ok_inv howe
      rw [← TcpLayerScoreboard.ok_inj howe]

end TcpLayerTopHandshakeArriveBase

namespace TcpLayerTopCloseHelpers

theorem tos_mask_div4 (tos : U8) :
    (tos &&& 252#u8).val / 4 = tos.val / 4 := by
  rw [UScalar.val_and]
  have h252v : (252#u8).val = 252 := rfl
  rw [h252v]
  have hlt : tos.val < 256 := tos.hBounds
  apply Nat.eq_of_testBit_eq
  intro k
  change ((tos.val &&& 252) / 2 ^ 2).testBit k = (tos.val / 2 ^ 2).testBit k
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and]
  by_cases hk : k < 6
  · have h252 : (252 : Nat).testBit (k + 2) = true := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h252, Bool.and_true]
  · have hpow : 256 ≤ 2 ^ (k + 2) := by
      have h8 : 2 ^ 8 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hz : tos.val.testBit (k + 2) = false := Nat.testBit_lt_two_pow (by omega)
    rw [hz, Bool.false_and]

theorem network_of_endsToPair {e : conn.Ends} {p : Lookup.Pair AddressesRoutes.Address}
    (h : endsToPair e = p) :
    let net := match e.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
    network p = some net ∧
    p.localSocket.address = (match e.network with | .V4 l _ => .v4 l.bv | .V6 l _ => .v6 l.bv) ∧
    p.remoteSocket.address = (match e.network with | .V4 _ r => .v4 r.bv | .V6 _ r => .v6 r.bv) ∧
    p.localSocket.port = UInt16.ofNat e.local_port.val ∧
    p.remoteSocket.port = UInt16.ofNat e.remote_port.val ∧
    net.localAddress = p.localSocket.address := by
  subst h
  cases hn : e.network with
  | V4 l r => simp [endsToPair, hn, network, TcpProtoSpec.Network.localAddress]
  | V6 l r => simp [endsToPair, hn, network, TcpProtoSpec.Network.localAddress]

end TcpLayerTopCloseHelpers

namespace TcpLayerTopCloseArriveUntaken

theorem takes_arrive_of_take_with_ce {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (s s' : Tcp M Bf Rn Rw Ow Ls) (now : U64)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {r : Arrived}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsy : syns_of dg = ok sy)
    (hce : ce_of net dg = ok ce)
    (ht : Tcp.take_with_ce mem s net bytes sy ce now = ok (r, s'))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false) :
    (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') := by
  apply TcpLayerHost.arrive_take_unicast mem s now proto dg src dst net bytes sy ce r s'
    haddr hnet (by cases net <;> exact unicast) hbytes hsy hce
  cases ce
  · simpa [Tcp.take_with_ce] using ht
  · exact ht

end TcpLayerTopCloseArriveUntaken

namespace TcpLayerTopHandshakeArriveDispatch

open TcpLayerTopHandshakeArriveBase
open TcpLayerArrive (ok_inj)

theorem matchesPeerConn_iff_endsToPair {B E : Type} (row : conn.Conn B E)
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (hnet_of : network_of srcA dstA = ok (some net)) :
    MatchesPeerConn row net sp dp ↔
      HasFourTuple row.state ∧
      endsToPair row.ends =
        ⟨⟨tcpToAddr dstA, UInt16.ofNat dp.val⟩, ⟨tcpToAddr srcA, UInt16.ofNat sp.val⟩⟩ := by
  cases srcA with
  | V4 a =>
    cases dstA with
    | V6 _ => simp [network_of] at hnet_of
    | V4 b =>
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
      subst hnet_of
      constructor
      · rintro ⟨hft, hlp, hrp, hnet_m⟩
        refine ⟨hft, ?_⟩
        cases hrn : row.ends.network with
        | V4 l r =>
          rw [hrn] at hnet_m; obtain ⟨rfl, rfl⟩ := hnet_m
          simp only [endsToPair, hrn, hlp, hrp, tcpToAddr]
        | V6 _ _ => rw [hrn] at hnet_m; exact False.elim hnet_m
      · rintro ⟨hft, heq⟩
        have hlp : row.ends.local_port = dp :=
          (TcpLayerDispatch.u16_ofNat_inj _ _).mp (congrArg (fun x => x.localSocket.port) heq)
        have hrp : row.ends.remote_port = sp :=
          (TcpLayerDispatch.u16_ofNat_inj _ _).mp (congrArg (fun x => x.remoteSocket.port) heq)
        have hloc := congrArg (fun x => x.localSocket.address) heq
        have hrem := congrArg (fun x => x.remoteSocket.address) heq
        refine ⟨hft, hlp, hrp, ?_⟩
        cases hrn : row.ends.network with
        | V4 l r =>
          simp only [endsToPair, hrn, tcpToAddr, AddressesRoutes.Address.v4.injEq] at hloc hrem
          exact ⟨(TcpLayerDispatch.bv32_inj _ _).mp hloc, (TcpLayerDispatch.bv32_inj _ _).mp hrem⟩
        | V6 l r => simp [endsToPair, hrn, tcpToAddr] at hloc
  | V6 a =>
    cases dstA with
    | V4 _ => simp [network_of] at hnet_of
    | V6 b =>
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
      subst hnet_of
      constructor
      · rintro ⟨hft, hlp, hrp, hnet_m⟩
        refine ⟨hft, ?_⟩
        cases hrn : row.ends.network with
        | V4 _ _ => rw [hrn] at hnet_m; exact False.elim hnet_m
        | V6 l r =>
          rw [hrn] at hnet_m; obtain ⟨rfl, rfl⟩ := hnet_m
          simp only [endsToPair, hrn, hlp, hrp, tcpToAddr]
      · rintro ⟨hft, heq⟩
        have hlp : row.ends.local_port = dp :=
          (TcpLayerDispatch.u16_ofNat_inj _ _).mp (congrArg (fun x => x.localSocket.port) heq)
        have hrp : row.ends.remote_port = sp :=
          (TcpLayerDispatch.u16_ofNat_inj _ _).mp (congrArg (fun x => x.remoteSocket.port) heq)
        have hloc := congrArg (fun x => x.localSocket.address) heq
        have hrem := congrArg (fun x => x.remoteSocket.address) heq
        refine ⟨hft, hlp, hrp, ?_⟩
        cases hrn : row.ends.network with
        | V4 l r => simp [endsToPair, hrn, tcpToAddr] at hloc
        | V6 l r =>
          simp only [endsToPair, hrn, tcpToAddr, AddressesRoutes.Address.v6.injEq] at hloc hrem
          exact ⟨(TcpLayerDispatch.bv128_inj _ _).mp hloc, (TcpLayerDispatch.bv128_inj _ _).mp hrem⟩

/-! ## Helper: decoded Phase 1 arrival always falls through `Tcp.take` to `Tcp.take_general` -/

theorem take_eq_take_general_of_phase1 {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnot_est : ∀ at_ row,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) →
      SlotSome mem s at_ row → row.state ≠ .Established)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val }) :
    ∃ (eff : U64) (s0 : Tcp M Bf Rn Rw Ow Ls),
      Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      TcpRowsEquiv mem s0 { s with clock := eff } ∧
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) =
        Tcp.take_general mem s0 net bytes syns ce eff := by
  obtain ⟨eff, hclk, -, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow Ls := { s with clock := eff }
  cases ce with
  | true =>
    have hclk_idem : Tcp.step_clock mem s1 eff = ok (eff, s1) := by
      rw [TcpLayerStepClock.step_clock_ite]; simp [s1]
    refine ⟨eff, s1, hclk, tcpRowsEquiv_refl mem s1, ?_⟩
    simp only [↓reduceIte, Tcp.take_with_ce]
    unfold Tcp.take_general
    rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
    rw [hclk_idem, bind_ok]; simp only [uncurry_apply_pair]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    suffices h : ∃ s0, TcpRowsEquiv mem s0 s1 ∧
        Tcp.take mem s net bytes syns now = Tcp.take_general mem s0 net bytes syns false eff by
      obtain ⟨s0, heq, htk⟩ := h
      exact ⟨eff, s0, hclk, heq, htk⟩
    obtain ⟨cs, -, hrows, -, -⟩ := hRel.witness
    obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
    have h20_ports : 20 ≤ bytes.length →
        ∃ w0 i2, be32 bytes 0#usize = ok w0 ∧
          w0 >>> 16#i32 = ok i2 ∧
          UScalar.cast .U16 i2 = decoded.fields.source_port ∧
          UScalar.cast .U16 (w0 &&& 65535#u32) = decoded.fields.destination_port := by
      intro h20
      have hbe0 : be32 bytes 0#usize = fictionet_proto_tcp.segment.be32 bytes 0#usize := rfl
      obtain ⟨w0, hw0, hw0v⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes 0#usize (by simp [Slice.length] at h20 ⊢; omega))
      obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w0 16#i32 (by decide) (by decide))
      have hph : TcpProtoSpec.parseHeader (tcpOcts bytes.val) = seg.header := hrec_raw.2.2.2.2.2.1.symm
      have hb_get : ∀ k, k < 4 → TcpProtoSpec.byteAt (tcpOcts bytes.val) k = bytes.val[k]!.val := fun k hk =>
        TcpSegmentRfc.byteAt_tb bytes.val k (by simp [Slice.length] at h20; omega)
      have hb_lt : ∀ k, k < 4 → bytes.val[k]!.val < 256 := fun k _ => by scalar_tac
      have hb0 := hb_lt 0 (by omega); have hb1 := hb_lt 1 (by omega)
      have hb2 := hb_lt 2 (by omega); have hb3 := hb_lt 3 (by omega)
      have hw0_eq : w0.val = ((bytes.val[0]!.val * 256 + bytes.val[1]!.val) * 256 +
          bytes.val[2]!.val) * 256 + bytes.val[3]!.val := by simpa using hw0v
      have hu16_nat : ∀ n, n < 65536 → (UInt16.ofNat n).toNat = n := fun n hn => by
        simp only [UInt16.toNat, UInt16.ofNat, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hn
      have hsp_nat : (UScalar.cast .U16 i2).val = decoded.fields.source_port.val := by
        have h1 := congrArg (fun x => x.srcPort.toNat) (hph.trans hseg_hdr)
        simp only [TcpProtoSpec.parseHeader, TcpProtoSpec.be16At] at h1
        rw [hb_get 0 (by omega), hb_get 1 (by omega)] at h1
        have hsp_lt : decoded.fields.source_port.val < 65536 := by scalar_tac
        rw [hu16_nat _ hsp_lt, hu16_nat _ (by omega)] at h1
        rw [UScalar.cast_val_eq, hi2v, Nat.shiftRight_eq_div_pow]
        simp only [UScalarTy.numBits]
        have h16 : (16#i32 : I32).toNat = 16 := by decide
        rw [hw0_eq, h16]; simp only [Nat.reducePow]; omega
      have hdp_nat : (UScalar.cast .U16 (w0 &&& 65535#u32)).val = decoded.fields.destination_port.val := by
        have h1 := congrArg (fun x => x.dstPort.toNat) (hph.trans hseg_hdr)
        simp only [TcpProtoSpec.parseHeader, TcpProtoSpec.be16At] at h1
        rw [hb_get 2 (by omega), hb_get 3 (by omega)] at h1
        have hdp_lt : decoded.fields.destination_port.val < 65536 := by scalar_tac
        rw [hu16_nat _ hdp_lt, hu16_nat _ (by omega)] at h1
        rw [UScalar.cast_val_eq, UScalar.val_and]
        have hm : (65535#u32 : U32).val = 2 ^ 16 - 1 := by decide
        rw [hm, Nat.and_two_pow_sub_one_eq_mod]
        simp only [UScalarTy.numBits]
        rw [Nat.mod_mod, hw0_eq]; simp only [Nat.reducePow]; omega
      exact ⟨w0, i2, by rwa [hbe0], hi2, UScalar.eq_of_val_eq hsp_nat, UScalar.eq_of_val_eq hdp_nat⟩
    unfold Tcp.take
    rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
    by_cases h20 : Slice.len bytes >= 20#usize
    · simp only [h20, ↓reduceIte]
      have hge : 20 ≤ bytes.length := by
        have : 20 ≤ (Slice.len bytes).val := h20; rwa [Slice.len_val] at this
      have hbe : ∀ (at' : Usize), at'.val + 4 ≤ bytes.length → ∃ w, be32 bytes at' = ok w := fun at' hlt' => by
        have eq : be32 bytes at' = fictionet_proto_tcp.segment.be32 bytes at' := rfl
        rw [eq]; obtain ⟨w, hw, -⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes at' hlt'); exact ⟨w, hw⟩
      obtain ⟨w0, i2, hw0, hi2, hsp_eq, hdp_eq⟩ := h20_ports hge
      obtain ⟨w1, hw1⟩ := hbe 4#usize (by simp [Slice.length] at hge ⊢; omega)
      obtain ⟨w2, hw2⟩ := hbe 8#usize (by simp [Slice.length] at hge ⊢; omega)
      obtain ⟨w3, hw3⟩ := hbe 12#usize (by simp [Slice.length] at hge ⊢; omega)
      obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 28#i32 (by decide) (by decide))
      obtain ⟨i5, hi5, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 16#i32 (by decide) (by decide))
      obtain ⟨w4, hw4⟩ := hbe 16#usize (by simp [Slice.length] at hge ⊢; omega)
      have hi4_le : (UScalar.cast .Usize i4).val * 4 ≤ UScalar.max .Usize := by
        rw [usize_max_eq]
        have hw3b : w3.val < 2 ^ 32 := by have := w3.hBounds; simpa using this
        have hi4_lt : i4.val < 16 := by rw [hi4v, Nat.shiftRight_eq_div_pow]; simp; omega
        have hcast : (UScalar.cast .Usize i4).val = i4.val := by
          rw [UScalar.cast_val_eq]
          rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h]; try omega)
        rw [Usize.max_def]
        rcases System.Platform.numBits_eq with h | h <;> (simp [Usize.numBits, h]; omega)
      obtain ⟨hlen, hhlen, -⟩ := ok_of_spec (UScalar.mul_spec (x := UScalar.cast .Usize i4) (y := 4#usize)
        (by simpa using hi4_le))
      rw [hw0, bind_ok, hi2, bind_ok]
      simp only [lift, bind_ok]
      rw [hw1, bind_ok, hw2, bind_ok, hw3, bind_ok, hi4, bind_ok, hi5, bind_ok, hw4, bind_ok, hhlen, bind_ok]
      by_cases hfast : ((((UScalar.cast .Usize i4 = 5#usize) || (UScalar.cast .Usize i4 = 8#usize)) &&
          (hlen <= Slice.len bytes)) &&
          ((UScalar.cast .U8 (i5 &&& 255#u32) &&&
            ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) ||| arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) =
            arrive.ACK)) = true
      · simp only [hfast, ↓reduceIte, hsp_eq, hdp_eq]
        obtain ⟨o, hfind, -, -⟩ := find_for_spec laws.rows s1 n_cnt hcnt net decoded.fields.source_port decoded.fields.destination_port
        have hfind_s : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok o := by
          simpa [Tcp.find_for, s1] using hfind
        rw [hfind, bind_ok]
        cases o with
        | none => exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩
        | some at_ =>
          dsimp only
          obtain ⟨o1, back, ho1, hmut1⟩ := laws.rows.1 s1.rows at_
          rw [hmut1, bind_ok]; simp only [uncurry_apply_pair]
          cases o1 with
          | none =>
            have hb := laws.rows.2.2.2 s1.rows at_ back hmut1
            rw [hb]; exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩
          | some row =>
            dsimp only
            have hat_lt : at_.val < n_cnt.val := by
              by_contra hge2
              have hn := laws.rows.2.2.1 s1.rows n_cnt at_ hcnt (Nat.le_of_not_lt hge2)
              rw [ho1] at hn; cases ok_inj hn
            have hslot : SlotSome mem s at_ row := ⟨n_cnt, hcnt, hat_lt, ho1⟩
            have hne_est : row.state ≠ .Established := hnot_est at_ row hfind_s hslot
            obtain ⟨w_rx, hwire⟩ : ∃ w, seq.wire row.recv.next = ok w := by
              unfold seq.wire; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
            obtain ⟨b_rch, hb_rch⟩ : ∃ b, seq.reached row.timers.wake eff = ok b := by
              unfold seq.reached; exact ⟨_, rfl⟩
            obtain ⟨hcnt', hrow'⟩ := laws.rows.2.1 s1.rows at_ row back hmut1 row
            have heq_row : TcpRowsEquiv mem { s1 with rows := back (some row) } s1 := by
              refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt', fun j => ?_⟩
              rw [hrow' j]
              by_cases hja : j = at_
              · subst hja; simp [ho1]
              · simp [hja]
            refine ⟨{ s1 with rows := back (some row) }, heq_row, ?_⟩
            cases hst : row.state with
            | Established => exact absurd hst hne_est
            | Closed | Listen | SynSent | SynReceived | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
              simp only [hst, bind_ok, uncurry_apply_pair, hwire]
              cases hfin : row.send.fin <;> (
                simp only [hfin, bind_ok, uncurry_apply_pair]
                cases hidl : row.idle <;> (
                  simp only [hidl, bind_ok, uncurry_apply_pair, hb_rch,
                    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  rw [← hst, ← hfin, ← hidl]))
      · simp only [hfast, ↓reduceIte]
        exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩
    · simp only [h20, ↓reduceIte]
      exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩

end TcpLayerTopHandshakeArriveDispatch
