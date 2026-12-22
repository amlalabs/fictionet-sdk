import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Handshake.Host.Specs.StepHostNonConnEventWith
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Lemmas.Flow.TakeByFindFor
import TcpLayer.Effect.Tcp.TakePredictedStateAckDue
import TcpLayer.Lemmas.Cookie.Tag
import TcpSegmentRfc.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeHostSpecs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveBase

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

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
      simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at h
      subst net
      rfl
    | V6 _ => simp [TcpEffect.network_of_eq] at h
  | V6 a =>
    cases dst with
    | V4 _ => simp [TcpEffect.network_of_eq] at h
    | V6 b =>
      simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at h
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

/-! ## `ArriveObl` for malformed/dropped segments (unchanged `s`) -/

def decodeErrorOf : fictionet_proto_tcp.segment.DecodeError → TcpProtoSpec.DecodeError
  | .TooShort => .tooShort
  | .TooLong => .tooLong
  | .DataOffsetTooSmall => .dataOffsetTooSmall
  | .DataOffsetBeyondSegment => .dataOffsetBeyondSegment
  | .BadChecksum => .badChecksum
  | .IllegalOptionLength k => .illegalOptionLength (UInt8.ofNat k.val)
  | .NonZeroPadding => .nonZeroPadding

variable {M Bf Rn Rw Ow : Type}

/-- `ArriveObl` for any `Upward (.Transport proto dg)` whose `segment.decode`
returns `.Err decErr` and where `(tcpTakes mem).arrive` advances `clock` to `eff`. -/
theorem arrive_transport_discarded_same_with {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (segIn : TcpProtoSpec.SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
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
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (TcpLayerTopArriveOver.RowsKeptAt mem laws config key cookieKey deviceMtu s cs) s l h now
      (.Upward (.Transport proto dg)) := by
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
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
theorem arrive_transport_discarded_same {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (segIn : TcpProtoSpec.SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, { s with clock := eff }))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf decErr))) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.toArriveObl_of_rowsKept
    (arrive_transport_discarded_same_with now eff proto dg srcA dstA net bytes segIn decErr hRel heff
      hhost_le harr hbytes_eq hloc_eq hnet_pair hbelow_eq hrec_raw hreads hrows hnb hdue)

/-- A decoded group arrival records silent discard, with only the native
host clock advanced. This holds for every connection phase. -/
theorem arrive_transport_group_with {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (input : TcpProtoSpec.SegmentIn) (seg : TcpProtoSpec.Segment)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (effVal : eff.val = max s.clock.val (callTime now))
    (hostTime : ∀ e ∈ toHostLog l, ∀ t, e.time = some t →
      t ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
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
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (TcpLayerTopArriveOver.RowsKeptAt mem laws config key cookieKey deviceMtu s cs) s l h now
      (.Upward (.Transport proto dg)) ∧
    TcpLayerTopHandshakeSynSentDue.TakenArriveObl mem laws config key cookieKey deviceMtu s l h now
      (.Upward (.Transport proto dg)) := by
  let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, seg⟩
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  let event : HostEv Msg := .ignored t arriving
  have accepted : arriving.Accepted :=
    ⟨netSwap (netOf net), pairNet _ _, by rw [inputBytes]; exact received_swap _ _ _ wire⟩
  obtain ⟨nextRel, timing, onTime, hwit⟩ := step_host_non_conn_event_with
    (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    now eff event rel effVal hostTime
    (fun _ _ hc => by simp [event] at hc) rfl rfl
    (fun _ cs _ => HostForm.evOk_ignored_group (mmsS := (tcpLocalConfigOf config.receive_bytes deviceMtu key).mmsSAtOpen) cs (toHostLog l) t arriving localAddress accepted group)
    (fun _ _ _ hc => by simp [event] at hc)
    (by simp [event, arriving, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, below])
    (by simp [event, CallsEv.above, HostEv.above, tookAbove, answer])
    (by simp [event, CallsEv.up, HostEv.up, ups, answer])
    (by simp [event, CallsEv.down, HostEv.down, downs, answer]) hreads hrows hnb hdue
  exact ⟨⟨.Done, _, arrived, trivial, Or.inl ⟨[.host event], ⟨nextRel, rfl, hwit⟩, timing, onTime,
    (fun h => by cases h), (fun _ h => by cases h)⟩⟩, ⟨_, [.host event], arrived, nextRel, timing, onTime⟩⟩

/-- `arrive_transport_group_with` at the relation's own witness. -/
theorem arrive_transport_group {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (input : TcpProtoSpec.SegmentIn) (seg : TcpProtoSpec.Segment)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (effVal : eff.val = max s.clock.val (callTime now))
    (hostTime : ∀ e ∈ toHostLog l, ∀ t, e.time = some t →
      t ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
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
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := rel.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.toArriveObl_of_rowsKept
    (arrive_transport_group_with now eff proto dg src dst net bytes input seg rel effVal hostTime
      arrived group inputBytes localAddress pairNet below wire hreads hrows hnb hdue).1

#print axioms arrive_transport_group

theorem owe_with_ts_clock {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tp : Bool} {tv te : U32}
    (howe : Tcp.owe_with_ts mem s ends reply tos hop tp tv te = ok s') :
    s'.clock = s.clock := by
  obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem howe
  rfl

end TcpLayerTopHandshakeArriveBase

namespace TcpLayerTopCloseHelpers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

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

/-- Endpoints and network agreed by a native connection and its recorded pair. -/
structure NetworkOfEndsPair (e : conn.Ends) (p : Lookup.Pair AddressesRoutes.Address)
    (net : TcpProtoSpec.Network) : Prop where
  network_eq : network p = some net
  local_address : p.localSocket.address = (match e.network with | .V4 l _ => .v4 l.bv | .V6 l _ => .v6 l.bv)
  remote_address : p.remoteSocket.address = (match e.network with | .V4 _ r => .v4 r.bv | .V6 _ r => .v6 r.bv)
  local_port : p.localSocket.port = UInt16.ofNat e.local_port.val
  remote_port : p.remoteSocket.port = UInt16.ofNat e.remote_port.val
  network_local : net.localAddress = p.localSocket.address

theorem network_of_endsToPair {e : conn.Ends} {p : Lookup.Pair AddressesRoutes.Address}
    (h : endsToPair e = p) :
    let net := match e.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
    NetworkOfEndsPair e p net := by
  subst h
  cases hn : e.network <;> constructor <;> simp [endsToPair, hn, network, TcpProtoSpec.Network.localAddress]

end TcpLayerTopCloseHelpers

namespace TcpLayerTopHandshakeArriveDispatch

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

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
    | V6 _ => simp [TcpEffect.network_of_eq] at hnet_of
    | V4 b =>
      simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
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
    | V4 _ => simp [TcpEffect.network_of_eq] at hnet_of
    | V6 b =>
      simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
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

/-! ## Helper: decoded Phase 1 arrival always falls through `Tcp.take` to `Tcp.take_general`

It falls through when the row `find_for` names is not ESTABLISHED and, in
SYN-RECEIVED, FIN-WAIT-1, CLOSE-WAIT, CLOSING and LAST-ACK, has its timer due:
otherwise `take` hands a pure ACK on that row to `take_predicted_state_ack`, whose
host equals `take_general`'s only up to `TcpObsEq`. `dueAck_of_none` and
`dueAck_of_slot` give that premise from the row the caller found. -/

variable {M Bf Rn Rw Ow : Type}

/-- The five states `take_predicted_state_ack` takes a pure ACK in. -/
@[simp] def AckFive (st : conn.State) : Prop :=
  st = .SynReceived ∨ st = .FinWait1 ∨ st = .CloseWait ∨ st = .Closing ∨ st = .LastAck

theorem dueAck_of_none {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {now : U64}
    (hfind : Tcp.find_for mem s net sp dp = ok none) :
    ∀ (at_ : Usize) (row : conn.Conn Bf Rn), Tcp.find_for mem s net sp dp = ok (some at_) →
      SlotSome mem s at_ row → AckFive row.state →
      row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR := by
  intro _ _ hf _ _; rw [hfind] at hf; cases ok_inj hf

theorem dueAck_of_slot {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {now : U64}
    {at0 : Usize} {row0 : conn.Conn Bf Rn}
    (hfind : Tcp.find_for mem s net sp dp = ok (some at0)) (hslot : SlotSome mem s at0 row0)
    (h : AckFive row0.state →
      row0.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row0.timers.wake < seq.FAR) :
    ∀ (at_ : Usize) (row : conn.Conn Bf Rn), Tcp.find_for mem s net sp dp = ok (some at_) →
      SlotSome mem s at_ row → AckFive row.state →
      row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR := by
  intro j r hf hs
  rw [hfind] at hf; obtain rfl := Option.some.inj (ok_inj hf)
  obtain ⟨_, _, _, r1⟩ := hslot; obtain ⟨_, _, _, r2⟩ := hs
  obtain rfl := Option.some.inj (ok_inj (r1.symm.trans r2))
  exact h

theorem dueAck_of_read {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {now : U64}
    {at0 : Usize} {row0 : conn.Conn Bf Rn}
    (hfind : Tcp.find_for mem s net sp dp = ok (some at0))
    (hread : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at0 = ok (some row0))
    (h : AckFive row0.state →
      row0.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row0.timers.wake < seq.FAR) :
    ∀ (at_ : Usize) (row : conn.Conn Bf Rn), Tcp.find_for mem s net sp dp = ok (some at_) →
      SlotSome mem s at_ row → AckFive row.state →
      row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR := by
  intro j r hf hs
  rw [hfind] at hf; obtain rfl := Option.some.inj (ok_inj hf)
  obtain ⟨_, _, _, r2⟩ := hs
  obtain rfl := Option.some.inj (ok_inj (hread.symm.trans r2))
  exact h

/-- `take_eq_take_general_of_phase1` from the host's row table alone
(`RowsInv`): the take reads no other field before the general path, so it
holds as well on a host the relation does not cover, such as one with a device
MTU in `cookie_ack_mtu`. An ESTABLISHED row the segment finds has a timer due,
so the header-predicted path (`take_predicted`, which reads `!reached(wake, now)`)
declines it. -/
theorem take_eq_take_general_of_rows_due {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (now : U64)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hest_due : ∀ at_ row,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) →
      SlotSome mem s at_ row → row.state = .Established →
      row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)
    (hdue_ack : ∀ at_ row,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) →
      SlotSome mem s at_ row → AckFive row.state →
      row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)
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
    ∃ (eff : U64) (s0 : Tcp M Bf Rn Rw Ow),
      Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      TcpRowsEquiv mem s0 { s with clock := eff } ∧
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) =
        Tcp.take_general mem s0 net bytes syns ce eff := by
  obtain ⟨eff, hclk, -, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  cases ce with
  | true =>
    refine ⟨eff, s1, hclk, tcpRowsEquiv_refl mem s1, ?_⟩
    simp only [↓reduceIte, TcpLayerTakeWithCe.take_with_ce_eq]
    have hstep := TcpLayerStepClock.step_clock_eq mem s now
    rw [hclk] at hstep
    obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hstep)
    exact TcpLayerTakeGeneral.take_general_step mem s net bytes syns true now
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    suffices h : ∃ s0, TcpRowsEquiv mem s0 s1 ∧
        Tcp.take mem s net bytes syns now = Tcp.take_general mem s0 net bytes syns false eff by
      obtain ⟨s0, heq, htk⟩ := h
      exact ⟨eff, s0, hclk, heq, htk⟩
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
    rw [TcpLayerFlow.take_by_find_for laws.rows ⟨n_cnt, hcnt⟩ net
        (TcpLayerFlow.oneConnection_of_rowsInv hrows net) bytes syns now,
      TcpLayerFlow.takeWith_of_clock _ hclk]
    simp only [TcpLayerFlow.takeAfterClock, TcpLayerFlow.scanPredicted]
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
          rw [← TcpLayerFindFor.find_for_of_rows (show s1.rows = s.rows from rfl)]; exact hfind
        rw [hfind, bind_ok]
        cases o with
        | none => exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩
        | some at_ =>
          dsimp only
          obtain ⟨o1, back, ho1, hmut1⟩ := laws.rows.1 s1.rows at_
          rw [TcpEffect.Tcp.take_predicted_eq, hmut1, bind_ok]; simp only [uncurry_apply_pair]
          cases o1 with
          | none =>
            have hb := laws.rows.2.2.2 s1.rows at_ back hmut1
            simp only [bind_ok, uncurry_apply_pair]
            rw [hb]; exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩
          | some row =>
            dsimp only
            have hat_lt : at_.val < n_cnt.val := by
              by_contra hge2
              have hn := laws.rows.2.2.1 s1.rows n_cnt at_ hcnt (Nat.le_of_not_lt hge2)
              rw [ho1] at hn; cases ok_inj hn
            have hslot : SlotSome mem s at_ row := ⟨n_cnt, hcnt, hat_lt, ho1⟩
            obtain ⟨w_rx, hwire⟩ : ∃ w, seq.wire row.recv.next = ok w := by
              exact ⟨_, TcpEffect.wire_eq _⟩
            obtain ⟨b_rch, hb_rch⟩ : ∃ b, seq.reached row.timers.wake eff = ok b := by
              exact TcpLayerTier1.reached_ok _ _
            obtain ⟨hcnt', hrow'⟩ := laws.rows.2.1 s1.rows at_ row back hmut1 row
            have heq_row : TcpRowsEquiv mem { s1 with rows := back (some row) } s1 := by
              refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt', fun j => ?_, rfl, rfl, rfl, rfl, rfl⟩
              rw [hrow' j]
              by_cases hja : j = at_
              · subst hja; simp [ho1]
              · simp [hja]
            have hdue_reached : row.timers.wake.val ≤ max (callTime now) s.clock.val ∧
                row.timers.wake < seq.FAR → seq.reached row.incarnation.timers.wake eff = ok true := by
              intro ⟨hle, hlt⟩
              have heff_val : eff.val = max (callTime now) s.clock.val := by
                obtain ⟨e2, h2, he2, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
                rw [hclk] at h2; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h2)
                rw [he2, Nat.max_comm]
              exact TcpLayerTier1.reached_true (by rw [heff_val]; exact hle) hlt
            have hfive_due : AckFive row.state →
                seq.reached row.incarnation.timers.wake eff = ok true := fun hfive =>
              hdue_reached (hdue_ack at_ row hfind_s hslot hfive)
            have hfive_take : AckFive row.state →
                ∃ back2 : Option (conn.Conn Bf Rn) → Rw,
                  TcpRowsEquiv mem { s1 with rows := back2 (some row) } s1 ∧
                  Tcp.take_predicted_state_ack mem { s1 with rows := back (some row) } at_ bytes eff =
                    ok (none, { s1 with rows := back2 (some row) }) := by
              intro hfive
              obtain ⟨o2, back2, hrd2, hmut2⟩ := laws.rows.1 (back (some row)) at_
              rw [hrow' at_] at hrd2
              simp only [↓reduceIte] at hrd2
              obtain rfl := (ok_inj hrd2).symm
              obtain ⟨hcnt2, hget2⟩ := laws.rows.2.1 (back (some row)) at_ row back2 hmut2 row
              have hge' : ¬ (Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN) := by
                rewrite [fictionet_proto_tcp.segment.FIXED_LEN_eq]; exact not_lt.mpr h20
              refine ⟨back2, ?_, TcpLayerTakePredictedStateAckDeclined.take_predicted_state_ack_due mem _ at_ bytes eff
                row back2 w1 w2 w3 w4 i4 i5 hlen hge' hw1 hw2 hw3 hi4 hi5 hw4 hhlen hmut2 (hfive_due hfive)⟩
              refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt2.trans hcnt', fun j => ?_, rfl, rfl, rfl, rfl, rfl⟩
              rw [hget2 j, hrow' j]
              by_cases hja : j = at_
              · subst hja; simp [ho1]
              · simp [hja]
            cases hst : row.state with
            | Established =>
              have hb_true := hdue_reached (hest_due at_ row hfind_s hslot hst)
              refine ⟨{ s1 with rows := back (some row) }, heq_row, ?_⟩
              simp only [hst, bind_ok, uncurry_apply_pair, hwire]
              cases hfin : row.send.fin <;> (
                simp only [hfin, bind_ok, uncurry_apply_pair]
                cases hidl : row.idle <;> (
                  simp only [hidl, bind_ok, uncurry_apply_pair, hb_true, Bool.not_true,
                    not_true_eq_false, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  rw [← hst, ← hfin, ← hidl]))
            | SynReceived | FinWait1 | CloseWait | Closing | LastAck =>
              obtain ⟨back2, heq2, htf⟩ := hfive_take (by simp [hst])
              refine ⟨{ s1 with rows := back2 (some row) }, heq2, ?_⟩
              simp only [hst, bind_ok, uncurry_apply_pair, hwire]
              cases hfin : row.send.fin <;> (
                simp only [hfin, bind_ok, uncurry_apply_pair]
                cases hidl : row.idle <;> (
                  simp only [hidl, bind_ok, uncurry_apply_pair, hb_rch,
                    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  rw [← hst, ← hfin, ← hidl, htf]
                  simp only [bind_ok, uncurry_apply_pair]))
            | Closed | Listen | SynSent | FinWait2 | TimeWait =>
              refine ⟨{ s1 with rows := back (some row) }, heq_row, ?_⟩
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


/-- `take_eq_take_general_of_rows_due` when the segment finds no ESTABLISHED row. -/
theorem take_eq_take_general_of_rows {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (now : U64)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnot_est : ∀ at_ row,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) →
      SlotSome mem s at_ row → row.state ≠ .Established)
    (hdue_ack : ∀ at_ row,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) →
      SlotSome mem s at_ row → AckFive row.state →
      row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)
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
    ∃ (eff : U64) (s0 : Tcp M Bf Rn Rw Ow),
      Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      TcpRowsEquiv mem s0 { s with clock := eff } ∧
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) =
        Tcp.take_general mem s0 net bytes syns ce eff :=
  take_eq_take_general_of_rows_due now net bytes syns ce decoded seg hrows
    (fun at_ row found slot est => absurd est (hnot_est at_ row found slot)) hdue_ack hrec_raw hseg_hdr

theorem take_eq_take_general_of_phase1 {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hnot_est : ∀ at_ row,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) →
      SlotSome mem s at_ row → row.state ≠ .Established)
    (hdue_ack : ∀ at_ row,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) →
      SlotSome mem s at_ row → AckFive row.state →
      row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)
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
    ∃ (eff : U64) (s0 : Tcp M Bf Rn Rw Ow),
      Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      TcpRowsEquiv mem s0 { s with clock := eff } ∧
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) =
        Tcp.take_general mem s0 net bytes syns ce eff := by
  obtain ⟨_, -, hrows, -, -⟩ := hRel.witness
  exact take_eq_take_general_of_rows now net bytes syns ce decoded seg hrows hnot_est hdue_ack
    hrec_raw hseg_hdr

end TcpLayerTopHandshakeArriveDispatch
