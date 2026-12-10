import AddressesRoutes
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import LayerRfc
import AddressOctets
import RfcFormTcpHost
import Pool
import TcpProtoSpec.SackRecovery
import RttProofs
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Dispatch.MatchesPeer
import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Lemmas.Queue.ChooseLenQueue
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Tcp.OwedWireLen
import TcpLayer.Lemmas.Flow.FindFor

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option warningAsError false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerDispatch

open TcpLayerArrive (bind_ok_inv ok_inj has_rst has_syn has_fin has_ack segment_length_spec ofNat32
  ofNat32_eq)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerUser (connSynTimestampOffer)

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as `rfc/tcp`'s `Network`. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d =>
    TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d =>
    TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-- A connection's `Ends` (local-first `network`, `local_port`, `remote_port`)
as `rfc/tcp`'s `Lookup.Pair AddressesRoutes.Address`. -/
local notation "endsPair " e:max =>
  ({ localSocket :=
       { address := match conn.Ends.network e with
           | fictionet_proto_tcp.segment.Network.V4 s _ => AddressesRoutes.Address.v4 (UScalar.bv s)
           | fictionet_proto_tcp.segment.Network.V6 s _ => AddressesRoutes.Address.v6 (UScalar.bv s),
         port := UInt16.ofNat (UScalar.val (conn.Ends.local_port e)) },
     remoteSocket :=
       { address := match conn.Ends.network e with
           | fictionet_proto_tcp.segment.Network.V4 _ d => AddressesRoutes.Address.v4 (UScalar.bv d)
           | fictionet_proto_tcp.segment.Network.V6 _ d => AddressesRoutes.Address.v6 (UScalar.bv d),
         port := UInt16.ofNat (UScalar.val (conn.Ends.remote_port e)) } } :
    TcpProtoSpec.Lookup.Pair AddressesRoutes.Address)

/-- What a row in `LISTEN` awaits, as `rfc/tcp`'s `Lookup.Awaits`. -/
local notation "rowAwaits " r:max =>
  ({ address := match conn.Conn.bound r with
       | conn.Bound.Any => none
       | conn.Bound.V4 a => some (AddressesRoutes.Address.v4 (UScalar.bv a))
       | conn.Bound.V6 a => some (AddressesRoutes.Address.v6 (UScalar.bv a)),
     port := UInt16.ofNat (UScalar.val (conn.Ends.local_port (conn.Incarnation.ends (conn.Conn.incarnation r)))),
     remote := none } : TcpProtoSpec.Lookup.Awaits AddressesRoutes.Address)

/-- The `Lookup.Records` of a list of optional rows. -/
local notation "rowsRecords " rs:max =>
  ({ tcbs := List.filterMap (fun o => match o with
       | some r => match conn.Incarnation.state (conn.Conn.incarnation r) with
         | conn.State.Closed | conn.State.Listen => none
         | _ => some (endsPair (conn.Incarnation.ends (conn.Conn.incarnation r)))
       | none => none) rs,
     listening := List.filterMap (fun o => match o with
       | some r => match conn.Incarnation.state (conn.Conn.incarnation r) with
         | conn.State.Listen => some (rowAwaits r)
         | _ => none
       | none => none) rs } : TcpProtoSpec.Lookup.Records AddressesRoutes.Address)

variable {M Bf Rn Rw Ow : Type}

/-- `Tcp.write_reset` on a twenty-octet buffer always completes when the owed
arena is lawful and non-empty, and encodes the front reset `o` cleanly
(`TcpProtoSpec.Encodes`). -/
theorem write_reset_encodes {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s : Tcp M Bf Rn Rw Ow) (out : Slice U8)
    (hq : TcpLayerQueue.HostOk lw s) (hpos : 0 < s.owed_len.val) (hout : out.length = 20)
    (hts : ((lw.view s.owed).val[s.owed_start.val]'hq.1).ts_present = false)
    (reset : ((lw.view s.owed).val[s.owed_start.val]'hq.1).syn_mss = 0#u16) :
    ∃ (s' : Tcp M Bf Rn Rw Ow) (out' : Slice U8) (r : TcpProtoSpec.Segment),
      Tcp.write_reset mem s out = ok (s', out') ∧
      out'.length = 20 ∧
      TcpLayerQueue.HostOk lw s' ∧
      let o := (lw.view s.owed).val[s.owed_start.val]'hq.1
      TcpProtoSpec.Encodes net⟦o.ends.network⟧ r ⟪out'.val⟫ ∧
      r.header.srcPort = UInt16.ofNat o.ends.local_port.val ∧
      r.header.dstPort = UInt16.ofNat o.ends.remote_port.val ∧
      r.header.seq = UInt32.ofNat o.seq.val ∧
      r.header.ack = UInt32.ofNat o.ack.val ∧
      r.header.flags = TcpProtoSpec.Flags.ofNat o.flags.val ∧
      r.data = [] := by
  obtain ⟨o, s1, htake, ho, hq1⟩ := take_owed_spec lw s hq hpos
  obtain ⟨ab, hab⟩ : ∃ ab, fictionet_proto_tcp.segment.Summary.absent = ok ab := ⟨_, rfl⟩
  have hab_fields : ab.mss = none ∧ ab.window_scale = none ∧ ab.timestamps = none ∧
      ab.sack_permitted = .No ∧ ab.sack_len.val = 0 := by
    unfold fictionet_proto_tcp.segment.Summary.absent at hab
    obtain rfl := ok_inj hab
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  let outgoing : fictionet_proto_tcp.segment.Outgoing :=
    { source_port := o.ends.local_port,
      destination_port := o.ends.remote_port,
      sequence := o.seq,
      acknowledgment := o.ack,
      flags := o.flags,
      window := 0#u16,
      urgent := 0#u16,
      options := ab }
  have hemp : ⟪((Std.Array.empty U8).to_slice).val⟫ = TcpProtoSpec.WireRoundTrip.optionBytes [] := by
    simp [Std.Array.empty, TcpProtoSpec.WireRoundTrip.optionBytes]
  obtain ⟨⟨b, out'⟩, hw, hm⟩ := TcpSegmentRfc.write_rfc o.ends.network outgoing
    (Std.Array.empty U8).to_slice 20#usize out [] hemp
    (fun _ hx => by simp at hx)
  have hfix : (fictionet_proto_tcp.segment.FIXED_LEN : Usize).val = 20 := by
    simp [fictionet_proto_tcp.segment.FIXED_LEN]
  have h20v : (20#usize).val = 20 := rfl
  have hdrop : out.val.drop 20 = [] := by
    rw [List.drop_eq_nil_iff]
    exact Nat.le_of_eq hout
  cases b with
  | false =>
    exfalso
    simp only [outgoing, hab_fields.1, hab_fields.2.1, hab_fields.2.2.1, hab_fields.2.2.2.1,
      hab_fields.2.2.2.2, hfix, h20v, hdrop, List.nil_append, List.map_nil, List.length_nil,
      Nat.lt_irrefl, ↓reduceIte] at hm
    apply hm.2
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · simp only [TcpProtoSpec.WireRoundTrip.OptionsEncodable]
      exact ⟨fun _ hx => by simp at hx, by decide⟩
    · decide
    · cases o.ends.network <;>
        simp [TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.WireRoundTrip.optionAreaOf,
          TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.maxSegmentLen]
  | true =>
    simp only [outgoing, hab_fields.1, hab_fields.2.1, hab_fields.2.2.1, hab_fields.2.2.2.1,
      hab_fields.2.2.2.2, hfix, h20v, hdrop, List.nil_append, List.map_nil, Nat.lt_irrefl,
      ↓reduceIte] at hm
    obtain ⟨-, henc_eq, henc⟩ := hm
    have hts' : o.ts_present = false := by rw [ho]; exact hts
    have hmss : o.syn_mss = 0#u16 := by rw [ho]; exact reset
    have hwr : Tcp.write_reset mem s out = ok (s1, out') := by
      unfold Tcp.write_reset
      simp [htake, hab, hts', lift, hw, outgoing, TcpEffect.owed_wire_len_eq, TcpEffect.wireLen, hmss]
    have hlen' : out'.length = 20 := by
      have h1 : ⟪out'.val⟫.length = out'.length := by simp [Slice.length]
      rw [← h1, henc_eq]
      simp [TcpProtoSpec.WireRoundTrip.encode, TcpProtoSpec.WireRoundTrip.frame,
        TcpProtoSpec.WireRoundTrip.headerBytes, TcpProtoSpec.WireRoundTrip.optionAreaOf,
        TcpProtoSpec.WireRoundTrip.optionBytes, hdrop]
    rw [← ho]
    exact ⟨s1, out', _, hwr, hlen', hq1, henc, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- RFC 9293 section 3.5.2 (`RstFormOk`): when `Tcp.write_reset` writes the
reset that `arrive.reset_for` built for a non-RST segment `s_in`, the twenty
octets it writes encode (`TcpProtoSpec.Encodes`) a segment `r` meeting
`TcpProtoSpec.RstFormOk s_in r`. -/
theorem write_reset_rfc {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s : Tcp M Bf Rn Rw Ow) (out : Slice U8) (sg : arrive.Seg) (s_in : TcpProtoSpec.Segment)
    (rep : arrive.Reply)
    (hstart : s.owed_start.val < (lw.view s.owed).length)
    (hlen : s.owed_len.val ≤ (lw.view s.owed).length)
    (hpos : 0 < s.owed_len.val) (hout : out.length = 20)
    (hts : ((lw.view s.owed).val[s.owed_start.val]'hstart).ts_present = false)
    (hseq : s_in.header.seq = UInt32.ofNat sg.seq.val)
    (hack : s_in.header.ack = UInt32.ofNat sg.ack.val)
    (hf : s_in.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (ht : sg.text.val = s_in.data.length) (hlt : sg.text.val < 4294967296)
    (hrst : s_in.header.flags.rst = false)
    (hrep : arrive.reset_for sg = ok rep)
    (hports :
      let o := (lw.view s.owed).val[s.owed_start.val]'hstart
      UInt16.ofNat o.ends.local_port.val = s_in.header.dstPort ∧
      UInt16.ofNat o.ends.remote_port.val = s_in.header.srcPort)
    (howed :
      let o := (lw.view s.owed).val[s.owed_start.val]'hstart
      match rep with
      | .None => False
      | .Advise => False
      | .Reset q => o.seq = q ∧ o.ack = 0#u32 ∧ o.flags = arrive.RST
      | .ResetAck a => o.seq = 0#u32 ∧ o.ack = a ∧ o.flags = (arrive.RST ||| arrive.ACK)) :
    ∃ (s' : Tcp M Bf Rn Rw Ow) (out' : Slice U8) (r : TcpProtoSpec.Segment),
      Tcp.write_reset mem s out = ok (s', out') ∧
      TcpProtoSpec.Encodes net⟦((lw.view s.owed).val[s.owed_start.val]'hstart).ends.network⟧ r
        ⟪out'.val⟫ ∧
      TcpProtoSpec.RstFormOk s_in r := by
  have hq : TcpLayerQueue.HostOk lw s := ⟨hstart, hlen⟩
  obtain ⟨rep', hrep', _, hrf_ack, hrf_noack⟩ := reset_for_spec sg s_in hseq hf ht hlt
  rw [hrep] at hrep'
  obtain rfl := ok_inj hrep'
  obtain ⟨s', out', r, hwr, -, -, henc, hsp, hdp, hsq, hak, hfl, -⟩ :=
    write_reset_encodes lw s out hq hpos hout hts
      -- P2 (cookie SYN,ACK written): `write_reset_rfc` is restated there for a cookie item.
      sorry
  refine ⟨s', out', r, hwr, henc, ?_⟩
  unfold TcpProtoSpec.RstFormOk
  cases ha : s_in.header.flags.ack with
  | true =>
    have e := hrf_ack hrst ha
    subst e
    obtain ⟨h1, -, h3⟩ := howed
    have hfl' : r.header.flags = TcpProtoSpec.Flags.ofNat 4 := by
      rw [hfl, h3]; simp [arrive.RST_eq]
    refine ⟨hsp.trans hports.1, hdp.trans hports.2, by rw [hfl']; rfl, by rw [hfl']; rfl,
      by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
    simp only [↓reduceIte]
    exact ⟨by rw [hfl']; rfl, by rw [hsq, h1, hack]⟩
  | false =>
    obtain ⟨a, e, ha_eq⟩ := hrf_noack hrst ha
    subst e
    obtain ⟨h1, h2, h3⟩ := howed
    have hfl' : r.header.flags = TcpProtoSpec.Flags.ofNat 20 := by
      rw [hfl, h3]; simp [arrive.RST_eq, arrive.ACK_eq, UScalar.val_or]
    refine ⟨hsp.trans hports.1, hdp.trans hports.2, by rw [hfl']; rfl, by rw [hfl']; rfl,
      by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [hfl']; rfl, by rw [hsq, h1]; rfl, by rw [hak, h2, ha_eq]⟩

/-- RFC 9293 section 3.10.7.1 (`ClosedOk`): for any non-ignored segment
`arr` (`discardsSyn arr = false`), `arrive.reset_for` answers `Reply.None`
for an incoming RST (giving `ClosedOk arr none`), and for any other segment
answers a reset whose `Tcp.write_reset` encoding `r` satisfies
`TcpProtoSpec.ClosedOk arr (some r)`. -/
theorem closed_rfc {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (sg : arrive.Seg) (arr : TcpProtoSpec.Arrival)
    (admitted : TcpProtoSpec.Lookup.discardsIngress arr = false)
    (hseq : arr.segment.header.seq = UInt32.ofNat sg.seq.val)
    (hack : arr.segment.header.ack = UInt32.ofNat sg.ack.val)
    (hf : arr.segment.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (ht : sg.text.val = arr.segment.data.length) (hlt : sg.text.val < 4294967296) :
    ∃ rep, arrive.reset_for sg = ok rep ∧
      (rep = .None → TcpProtoSpec.ClosedOk arr none) ∧
      (rep ≠ .None → ∀ (s : Tcp M Bf Rn Rw Ow) (out : Slice U8)
          (hstart : s.owed_start.val < (lw.view s.owed).length),
          s.owed_len.val ≤ (lw.view s.owed).length →
          0 < s.owed_len.val → out.length = 20 →
          ((lw.view s.owed).val[s.owed_start.val]'hstart).ts_present = false →
          (let o := (lw.view s.owed).val[s.owed_start.val]'hstart
           UInt16.ofNat o.ends.local_port.val = arr.segment.header.dstPort ∧
           UInt16.ofNat o.ends.remote_port.val = arr.segment.header.srcPort) →
          (let o := (lw.view s.owed).val[s.owed_start.val]'hstart
           match rep with
           | .None => False
           | .Advise => False
           | .Reset q => o.seq = q ∧ o.ack = 0#u32 ∧ o.flags = arrive.RST
           | .ResetAck a => o.seq = 0#u32 ∧ o.ack = a ∧ o.flags = (arrive.RST ||| arrive.ACK)) →
          ∃ (s' : Tcp M Bf Rn Rw Ow) (out' : Slice U8) (r : TcpProtoSpec.Segment),
            Tcp.write_reset mem s out = ok (s', out') ∧
            TcpProtoSpec.Encodes net⟦((lw.view s.owed).val[s.owed_start.val]'hstart).ends.network⟧ r
              ⟪out'.val⟫ ∧
            TcpProtoSpec.ClosedOk arr (some r)) := by
  obtain ⟨group, hdisc⟩ := Bool.or_eq_false_iff.mp admitted
  obtain ⟨rep, hrep, hrf_rst, hrf_ack, hrf_noack⟩ := reset_for_spec sg arr.segment hseq hf ht hlt
  refine ⟨rep, hrep, ?_, ?_⟩
  · intro hnone
    cases hrst : arr.segment.header.flags.rst with
    | true => simp [TcpProtoSpec.ClosedOk, hdisc, group, hrst]
    | false =>
      exfalso
      cases ha : arr.segment.header.flags.ack with
      | true =>
        have := hrf_ack hrst ha
        rw [hnone] at this
        cases this
      | false =>
        obtain ⟨a, heq, -⟩ := hrf_noack hrst ha
        rw [hnone] at heq
        cases heq
  · intro hne s out hstart hlen hpos hout hts hports howed
    have hrst : arr.segment.header.flags.rst = false := by
      cases hr : arr.segment.header.flags.rst with
      | false => rfl
      | true => exact absurd (hrf_rst hr) hne
    obtain ⟨s', out', r, hwr, henc, hrst_ok⟩ :=
      write_reset_rfc lw s out sg arr.segment rep hstart hlen hpos hout hts hseq hack hf ht hlt hrst hrep
        hports howed
    refine ⟨s', out', r, hwr, henc, ?_⟩
    simp only [TcpProtoSpec.ClosedOk, hdisc, group, hrst, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨r, rfl, hrst_ok⟩

/-! ## `Tcp.find_for` against `Lookup.Dispatch` -/

theorem same_ends_iff (a b : conn.Ends) :
    same_ends a b = ok (decide (endsPair a = endsPair b)) := by
  unfold same_ends
  by_cases hp : a.local_port = b.local_port ∧ a.remote_port = b.remote_port
  · obtain ⟨h1, h2⟩ := hp
    have hb : ((a.local_port != b.local_port) || (a.remote_port != b.remote_port)) = false := by
      simp [h1, h2]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    cases ha : a.network with
    | V4 s1 d1 =>
      cases hb' : b.network with
      | V4 s2 d2 =>
        simp only [ok.injEq]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨rfl, rfl⟩; simp [h1, h2]
        · intro he
          have hloc := congrArg (fun p => p.localSocket.address) he
          have hrem := congrArg (fun p => p.remoteSocket.address) he
          simp only [AddressesRoutes.Address.v4.injEq] at hloc hrem
          exact ⟨(bv32_inj s1 s2).mp hloc, (bv32_inj d1 d2).mp hrem⟩
      | V6 s2 d2 =>
        simp only [ok.injEq]
        symm
        simp only [decide_eq_false_iff_not]
        intro he
        have hloc := congrArg (fun p => p.localSocket.address) he
        simp at hloc
    | V6 s1 d1 =>
      cases hb' : b.network with
      | V4 s2 d2 =>
        simp only [ok.injEq]
        symm
        simp only [decide_eq_false_iff_not]
        intro he
        have hloc := congrArg (fun p => p.localSocket.address) he
        simp at hloc
      | V6 s2 d2 =>
        simp only [ok.injEq]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨rfl, rfl⟩; simp [h1, h2]
        · intro he
          have hloc := congrArg (fun p => p.localSocket.address) he
          have hrem := congrArg (fun p => p.remoteSocket.address) he
          simp only [AddressesRoutes.Address.v6.injEq] at hloc hrem
          exact ⟨(bv128_inj s1 s2).mp hloc, (bv128_inj d1 d2).mp hrem⟩
  · have hb : ((a.local_port != b.local_port) || (a.remote_port != b.remote_port)) = true := by
      by_cases h1 : a.local_port = b.local_port
      · have h2 : a.remote_port ≠ b.remote_port := fun e => hp ⟨h1, e⟩
        simp [h1, h2]
      · simp [h1]
    simp only [hb, ↓reduceIte, ok.injEq]
    symm
    simp only [decide_eq_false_iff_not]
    intro he
    have hlp := (u16_ofNat_inj a.local_port b.local_port).mp
      (congrArg (fun p => p.localSocket.port) he)
    have hrp := (u16_ofNat_inj a.remote_port b.remote_port).mp
      (congrArg (fun p => p.remoteSocket.port) he)
    exact hp ⟨hlp, hrp⟩

theorem bound_to_spec (bd : conn.Bound) (net : fictionet_proto_tcp.segment.Network) :
    ∃ b, bound_to bd net = ok b ∧
      (b = true ↔ ∀ a, (match bd with
          | conn.Bound.Any => none
          | conn.Bound.V4 x => some (AddressesRoutes.Address.v4 x.bv)
          | conn.Bound.V6 x => some (AddressesRoutes.Address.v6 x.bv)) = some a →
        a = match net with
          | fictionet_proto_tcp.segment.Network.V4 s _ => AddressesRoutes.Address.v4 s.bv
          | fictionet_proto_tcp.segment.Network.V6 s _ => AddressesRoutes.Address.v6 s.bv) := by
  cases bd with
  | Any => exact ⟨true, rfl, by simp⟩
  | V4 x =>
    cases net with
    | V4 s d =>
      refine ⟨decide (x = s), rfl, ?_⟩
      simp only [decide_eq_true_eq, Option.some.injEq, forall_eq', AddressesRoutes.Address.v4.injEq]
      exact (bv32_inj x s).symm
    | V6 s d =>
      exact ⟨false, rfl, by simp⟩
  | V6 x =>
    cases net with
    | V4 s d =>
      exact ⟨false, rfl, by simp⟩
    | V6 s d =>
      refine ⟨decide (x = s), rfl, ?_⟩
      simp only [decide_eq_true_eq, Option.some.injEq, forall_eq', AddressesRoutes.Address.v6.injEq]
      exact (bv128_inj x s).symm

theorem matches_row_spec {B E : Type} (row : conn.Conn B E) (ends : conn.Ends) :
    ∃ m, matches_row row ends = ok m ∧
      (m = .Connection ↔
        row.incarnation.state ≠ .Closed ∧ row.incarnation.state ≠ .Listen ∧
        endsPair row.incarnation.ends = endsPair ends) ∧
      (m = .Listener ↔
        row.incarnation.state = .Listen ∧ (rowAwaits row).takes (endsPair ends)) := by
  unfold matches_row
  cases hs : row.incarnation.state with
  | Listen =>
    have hbd_spec : ∃ b1, bound_to row.bound ends.network = ok b1 ∧
        (b1 = true ↔ ∀ a, (match row.bound with
            | conn.Bound.Any => none
            | conn.Bound.V4 x => some (AddressesRoutes.Address.v4 x.bv)
            | conn.Bound.V6 x => some (AddressesRoutes.Address.v6 x.bv)) = some a →
          a = match ends.network with
            | fictionet_proto_tcp.segment.Network.V4 s _ => AddressesRoutes.Address.v4 s.bv
            | fictionet_proto_tcp.segment.Network.V6 s _ => AddressesRoutes.Address.v6 s.bv) := by
      cases row.bound with
      | Any => exact ⟨true, rfl, by simp⟩
      | V4 x =>
        cases ends.network with
        | V4 s d =>
          refine ⟨decide (x = s), rfl, ?_⟩
          simp only [decide_eq_true_eq, Option.some.injEq, forall_eq', AddressesRoutes.Address.v4.injEq]
          exact (bv32_inj x s).symm
        | V6 s d => exact ⟨false, rfl, by simp⟩
      | V6 x =>
        cases ends.network with
        | V4 s d => exact ⟨false, rfl, by simp⟩
        | V6 s d =>
          refine ⟨decide (x = s), rfl, ?_⟩
          simp only [decide_eq_true_eq, Option.some.injEq, forall_eq', AddressesRoutes.Address.v6.injEq]
          exact (bv128_inj x s).symm
    obtain ⟨b1, hb1, hb1_iff⟩ := hbd_spec
    simp only [bind_ok, ↓reduceIte, hb1]
    by_cases hc : ((row.incarnation.ends.local_port = ends.local_port) && b1) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨.Listener, rfl, by simp, ?_⟩
      simp only [true_iff, true_and, TcpProtoSpec.Lookup.Awaits.takes]
      exact ⟨by rw [hc.1], hb1_iff.mp hc.2, fun _ h => by cases h⟩
    · simp only [hc, ↓reduceIte]
      refine ⟨.No, rfl, by simp, ?_⟩
      simp only [reduceCtorEq, false_iff, true_and, TcpProtoSpec.Lookup.Awaits.takes]
      rintro ⟨hp, ha, -⟩
      apply hc
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(u16_ofNat_inj _ _).mp hp, hb1_iff.mpr ha⟩
  | Closed =>
    refine ⟨.No, ?_, by simp, by simp⟩
    simp
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    by_cases hc : endsPair row.incarnation.ends = endsPair ends
    · refine ⟨.Connection, ?_, by simp [hc], by simp⟩
      simp [same_ends_iff, hc]
    · refine ⟨.No, ?_, by simp [hc], by simp⟩
      simp [same_ends_iff, hc]

theorem mem_tcbs_iff {B E : Type} (rs : List (Option (conn.Conn B E))) (p : TcpProtoSpec.Lookup.Pair AddressesRoutes.Address) :
    p ∈ (rowsRecords rs).tcbs ↔
      ∃ i, i < rs.length ∧ ∃ r, rs[i]? = some (some r) ∧
        r.state ≠ .Closed ∧ r.state ≠ .Listen ∧ endsPair r.ends = p := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, hmap⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    cases h : rs[i] with
    | none => simp [h] at hmap
    | some r =>
      rw [h] at hmap
      cases hs : r.state <;> simp [hs] at hmap
      all_goals exact ⟨i, hi, r, by rw [List.getElem?_eq_getElem hi, h], by simp [hs], by simp [hs], hmap⟩
  · rintro ⟨i, hi, r, hget, h1, h2, he⟩
    refine ⟨some r, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem hi] at hget
      have : rs[i] = some r := Option.some.inj hget
      rw [← this]
      exact List.getElem_mem hi
    · cases hs : r.state <;> simp_all

theorem mem_listening_iff {B E : Type} (rs : List (Option (conn.Conn B E)))
    (l : TcpProtoSpec.Lookup.Awaits AddressesRoutes.Address) :
    l ∈ (rowsRecords rs).listening ↔
      ∃ i, i < rs.length ∧ ∃ r, rs[i]? = some (some r) ∧
        r.state = .Listen ∧ rowAwaits r = l := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, hmap⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    cases h : rs[i] with
    | none => simp [h] at hmap
    | some r =>
      rw [h] at hmap
      cases hs : r.state <;> simp [hs] at hmap
      exact ⟨i, hi, r, by rw [List.getElem?_eq_getElem hi, h], hs, hmap⟩
  · rintro ⟨i, hi, r, hget, hs, he⟩
    refine ⟨some r, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem hi] at hget
      have : rs[i] = some r := Option.some.inj hget
      rw [← this]
      exact List.getElem_mem hi
    · simp [hs, he]

/-- What `find_for` picks, against the rows `rs` the host holds and the
segment's ends: a row with those ends that is neither CLOSED nor LISTEN;
else a LISTEN row that takes the segment, with no such connection anywhere;
else none, with no connection and no listener that takes it. Read through
`find_for_effect`. -/
theorem find_for_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (s : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn)))
    (network : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hends : ends_of network sp dp = ok ends) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (rs[i.val]?.join)) :
    ∃ res, Tcp.find_for mem s network sp dp = ok res ∧
      match res with
      | some idx => idx.val < rs.length ∧ ∃ r, rs[idx.val]? = some (some r) ∧
          ((r.state ≠ .Closed ∧ r.state ≠ .Listen ∧ endsPair r.ends = endsPair ends) ∨
           (r.state = .Listen ∧ (rowAwaits r).takes (endsPair ends) ∧
             ∀ j, j < rs.length → ∀ r', rs[j]? = some (some r') →
               ¬ (r'.state ≠ .Closed ∧ r'.state ≠ .Listen ∧ endsPair r'.ends = endsPair ends)))
      | none =>
          (∀ j, j < rs.length → ∀ r, rs[j]? = some (some r) →
            ¬ (r.state ≠ .Closed ∧ r.state ≠ .Listen ∧ endsPair r.ends = endsPair ends)) ∧
          (∀ j, j < rs.length → ∀ r, rs[j]? = some (some r) →
            ¬ (r.state = .Listen ∧ (rowAwaits r).takes (endsPair ends))) := by
  -- A slot answers what `matches_row` says of its row; an empty slot `No`.
  have peer : ∀ r : conn.Conn Bf Rn, matches_peer r network sp dp = matches_row r ends :=
    fun r => TcpLayerCalls.matches_peer_eq_matches_row r network sp dp ends hends
  have slot : ∀ (j : Usize) (m : Match), j.val < rs.length →
      TcpLayerFindFor.Answers mem s.rows network sp dp j m →
      (rs[j.val]?.join = none ∧ m = .No) ∨
        ∃ r, rs[j.val]? = some (some r) ∧ matches_row r ends = ok m := by
    intro j m hj hans
    rcases hans with ⟨hn, hm⟩ | ⟨r, hr, hm⟩
    · rw [hrow j hj] at hn
      exact Or.inl ⟨ok_inj hn, hm⟩
    · rw [hrow j hj] at hr
      have hjoin := ok_inj hr
      refine Or.inr ⟨r, ?_, by rw [← peer r]; exact hm⟩
      cases hq : rs[j.val]? with
      | none => rw [hq] at hjoin; cases hjoin
      | some o =>
        rw [hq] at hjoin
        cases o with
        | none => cases hjoin
        | some r' => simp only [Option.join_some, Option.some.injEq] at hjoin; rw [hjoin]
  have every : ∀ j : Usize, j.val < count.val →
      ∃ m, TcpLayerFindFor.Answers mem s.rows network sp dp j m := by
    intro j hj
    have hj' : j.val < rs.length := by omega
    cases hq : rs[j.val]?.join with
    | none => exact ⟨.No, Or.inl ⟨by rw [hrow j hj', hq], rfl⟩⟩
    | some r =>
      obtain ⟨m, hm, -, -⟩ := matches_row_spec r ends
      exact ⟨m, Or.inr ⟨r, by rw [hrow j hj', hq], by rw [peer r]; exact hm⟩⟩
  obtain ⟨res, hres⟩ := TcpLayerFindFor.find_for_ok_of_answers s network sp dp hcnt every
  obtain ⟨count', hc', picks⟩ := (TcpLayerFindFor.find_for_effect s network sp dp res).mp hres
  rw [hcnt] at hc'
  obtain rfl := ok_inj hc'
  -- The Nat index `j` below the count as a slot index.
  have slotAt : ∀ j, j < rs.length → ∃ u : Usize, u.val = j := by
    intro j hj
    have bound : j < 2 ^ UScalarTy.Usize.numBits := Nat.lt_trans (by omega) count.hBounds
    exact ⟨UScalar.ofNatCore j bound, UScalar.ofNatCore_val_eq bound⟩
  -- A slot that answers other than `Connection` holds no connection with the ends.
  have notConn : ∀ (j : Usize) (m : Match), j.val < rs.length → m ≠ .Connection →
      TcpLayerFindFor.Answers mem s.rows network sp dp j m →
      ∀ r, rs[j.val]? = some (some r) →
        ¬ (r.state ≠ .Closed ∧ r.state ≠ .Listen ∧ endsPair r.ends = endsPair ends) := by
    intro j m hj hne hans r hr hc
    rcases slot j m hj hans with ⟨hn, -⟩ | ⟨r', hr', hm⟩
    · rw [hr] at hn; simp at hn
    · rw [hr] at hr'
      obtain rfl := Option.some.inj (Option.some.inj hr')
      obtain ⟨m', hm', hmC, -⟩ := matches_row_spec r ends
      rw [hm] at hm'
      obtain rfl := ok_inj hm'
      exact hne (hmC.mpr hc)
  -- A slot that answers `No` holds no listener that takes the segment.
  have notList : ∀ j : Usize, j.val < rs.length →
      TcpLayerFindFor.Answers mem s.rows network sp dp j .No →
      ∀ r, rs[j.val]? = some (some r) → ¬ (r.state = .Listen ∧ (rowAwaits r).takes (endsPair ends)) := by
    intro j hj hans r hr hl
    rcases slot j .No hj hans with ⟨hn, -⟩ | ⟨r', hr', hm⟩
    · rw [hr] at hn; simp at hn
    · rw [hr] at hr'
      obtain rfl := Option.some.inj (Option.some.inj hr')
      obtain ⟨m', hm', -, hmL⟩ := matches_row_spec r ends
      rw [hm] at hm'
      obtain rfl := ok_inj hm'
      cases hmL.mpr hl
  -- The row a slot that answered `m` holds, with what `matches_row` says of it.
  have found : ∀ (i : Usize) (m : Match), i.val < count.val → m ≠ .No →
      TcpLayerFindFor.Answers mem s.rows network sp dp i m →
      ∃ r, rs[i.val]? = some (some r) ∧ matches_row r ends = ok m := by
    intro i m hi hne hans
    rcases slot i m (by omega) hans with ⟨-, rfl⟩ | h
    · exact absurd rfl hne
    · exact h
  refine ⟨res, hres, ?_⟩
  cases picks with
  | @connection i lt ans _ =>
    obtain ⟨r, hr, hm⟩ := found i .Connection lt (fun same => Match.noConfusion same) ans
    obtain ⟨m', hm', hmC, -⟩ := matches_row_spec r ends
    rw [hm] at hm'
    obtain rfl := ok_inj hm'
    exact ⟨by omega, r, hr, Or.inl (hmC.mp rfl)⟩
  | @listener i lt ans before after =>
    obtain ⟨r, hr, hm⟩ := found i .Listener lt (fun same => Match.noConfusion same) ans
    obtain ⟨m', hm', -, hmL⟩ := matches_row_spec r ends
    rw [hm] at hm'
    obtain rfl := ok_inj hm'
    obtain ⟨hst, htk⟩ := hmL.mp rfl
    refine ⟨by omega, r, hr, Or.inr ⟨hst, htk, fun j hj r' hr' => ?_⟩⟩
    obtain ⟨u, rfl⟩ := slotAt j hj
    rcases Nat.lt_trichotomy u.val i.val with lt' | eq' | gt'
    · exact notConn u .No hj (fun same => Match.noConfusion same) (before u lt') r' hr'
    · have same : u = i := UScalar.eq_of_val_eq eq'
      subst same
      exact notConn u .Listener hj (fun same => Match.noConfusion same) ans r' hr'
    · rcases after u gt' (by omega) with a | a
      · exact notConn u .Listener hj (fun same => Match.noConfusion same) a r' hr'
      · exact notConn u .No hj (fun same => Match.noConfusion same) a r' hr'
  | none all =>
    refine ⟨fun j hj r hr => ?_, fun j hj r hr => ?_⟩
    · obtain ⟨u, rfl⟩ := slotAt j hj
      exact notConn u .No hj (fun same => Match.noConfusion same) (all u (by omega)) r hr
    · obtain ⟨u, rfl⟩ := slotAt j hj
      exact notList u hj (all u (by omega)) r hr

/-- RFC 9293 sections 3.3.1, 3.9.1.1 and 3.10.7 (`Lookup.Dispatch`): for any
host `s` whose rows arena holds the list `rs`, any ends `ends`, and any
non-ignored arrival `arr` from `network` with ports `sp`/`dp` (whose ends are
`ends`), `Tcp.find_for` completes and matches `Lookup.Dispatch`:
* `some idx` with a non-CLOSED, non-LISTEN row: `Dispatch ... (.tcb pair)`;
* `some idx` with a LISTEN row: `Dispatch ... (.listen (rowAwaits r))`;
* `none`: `Dispatch ... (.closed reply)` for every `ClosedOk` reply. -/
theorem find_dispatch_rfc {mem : memory.Memory M Bf Rn Rw Ow}
    (s : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn)))
    (network : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hends : ends_of network sp dp = ok ends)
    (arr : TcpProtoSpec.Arrival) (hkept : TcpProtoSpec.Lookup.discardsIngress arr = false) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (rs[i.val]?.join)) :
    ∃ res, Tcp.find_for mem s network sp dp = ok res ∧
      match res with
      | some idx =>
          idx.val < rs.length ∧ ∃ r, rs[idx.val]? = some (some r) ∧
            ((r.incarnation.state ≠ .Closed ∧ r.incarnation.state ≠ .Listen ∧
                TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) (endsPair ends) arr (.tcb (endsPair ends))) ∨
             (r.incarnation.state = .Listen ∧
                TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) (endsPair ends) arr (.listen (rowAwaits r))))
      | none =>
          ∀ reply, TcpProtoSpec.ClosedOk arr reply →
            TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) (endsPair ends) arr (.closed reply) := by
  obtain ⟨res, hfind, hpost⟩ := find_for_spec s rs network sp dp ends hends count hcnt hlen hrow
  refine ⟨res, hfind, ?_⟩
  cases res with
  | some idx =>
    obtain ⟨hidx, r, hr, hcases⟩ := hpost
    refine ⟨hidx, r, hr, ?_⟩
    rcases hcases with ⟨h1, h2, he⟩ | ⟨h1, htk, hno⟩
    · left
      refine ⟨h1, h2, hkept, rfl, (mem_tcbs_iff rs (endsPair ends)).mpr ⟨idx.val, hidx, r, hr, h1, h2, he⟩⟩
    · right
      refine ⟨h1, hkept, ?_, (mem_listening_iff rs (rowAwaits r)).mpr ⟨idx.val, hidx, r, hr, h1, rfl⟩, htk⟩
      intro hmem
      obtain ⟨j, hj, r', hr', hc1, hc2, he'⟩ := (mem_tcbs_iff rs (endsPair ends)).mp hmem
      exact hno j hj r' hr' ⟨hc1, hc2, he'⟩
  | none =>
    obtain ⟨hnoC, hnoL⟩ := hpost
    intro reply hcl
    refine ⟨?_, ?_, hcl⟩
    · intro hmem
      obtain ⟨j, hj, r', hr', hc1, hc2, he'⟩ := (mem_tcbs_iff rs (endsPair ends)).mp hmem
      exact hnoC j hj r' hr' ⟨hc1, hc2, he'⟩
    · intro l hl htk
      obtain ⟨j, hj, r', hr', hs, rfl⟩ := (mem_listening_iff rs l).mp hl
      exact hnoL j hj r' hr' ⟨hs, htk⟩

#print axioms write_reset_rfc
#print axioms closed_rfc
/-- A row the flow table names for a segment is dispatched as the `some`
answer of `find_dispatch_rfc` says: a record past LISTEN, and the segment's
pair is a TCB. The table names only a place answering `Connection`, and the
scan then names a place answering `Connection` too. -/
theorem dispatch_of_filed {mem : memory.Memory M Bf Rn Rw Ow}
    (s : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn)))
    (network : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hends : ends_of network sp dp = ok ends)
    (arr : TcpProtoSpec.Arrival) (hkept : TcpProtoSpec.Lookup.discardsIngress arr = false) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (rs[i.val]?.join))
    {idx : Usize} (filed : Tcp.find_filed mem s network sp dp = ok (some idx)) :
    idx.val < rs.length ∧ ∃ r, rs[idx.val]? = some (some r) ∧
      ((r.incarnation.state ≠ .Closed ∧ r.incarnation.state ≠ .Listen ∧
          TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) (endsPair ends) arr (.tcb (endsPair ends))) ∨
       (r.incarnation.state = .Listen ∧
          TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) (endsPair ends) arr (.listen (rowAwaits r)))) := by
  obtain ⟨count', counted', below, answer⟩ := TcpLayerFlow.find_filed_connection filed
  rw [hcnt] at counted'
  cases Result.ok_injective counted'
  have hidx : idx.val < rs.length := hlen ▸ below
  obtain ⟨row, hread, matched⟩ := TcpLayerFlow.conn_row_of_answers answer
  rw [hrow idx hidx] at hread
  have hjoin := Result.ok_injective hread
  have hrs : rs[idx.val]? = some (some row) := by
    cases h : rs[idx.val]? with
    | none => rw [h] at hjoin; cases hjoin
    | some o =>
      rw [h] at hjoin
      cases o with
      | none => cases hjoin
      | some r => cases hjoin; rfl
  have live : row.incarnation.state ≠ .Closed ∧ row.incarnation.state ≠ .Listen := by
    constructor
    · intro closed
      have four := matched.1
      rw [show row.state = .Closed from closed] at four
      exact four
    · intro listening
      have four := matched.1
      rw [show row.state = .Listen from listening] at four
      exact four
  obtain ⟨res, hres, hdisp⟩ := find_dispatch_rfc s rs network sp dp ends hends arr hkept count hcnt hlen hrow
  obtain ⟨count'', counted'', picks⟩ := (TcpLayerFindFor.find_for_effect s network sp dp res).mp hres
  rw [hcnt] at counted''
  cases Result.ok_injective counted''
  cases picks with
  | none all => cases TcpLayerFindFor.answers_unique answer (all idx below)
  | @listener i _ listening before after =>
    exfalso
    rcases Nat.lt_trichotomy idx.val i.val with lower | same | higher
    · cases TcpLayerFindFor.answers_unique answer (before idx lower)
    · cases UScalar.eq_of_val_eq same
      cases TcpLayerFindFor.answers_unique answer listening
    · rcases after idx higher below with other | other <;>
        cases TcpLayerFindFor.answers_unique answer other
  | @connection i lt connected _ =>
    obtain ⟨_, r', hr', hcase⟩ := hdisp
    rcases hcase with ⟨_, _, tcb⟩ | ⟨listening, _⟩
    · exact ⟨hidx, row, hrs, Or.inl ⟨live.1, live.2, tcb⟩⟩
    · exfalso
      obtain ⟨r2, hread2, matched2⟩ := TcpLayerFlow.conn_row_of_answers connected
      rw [hrow i (hlen ▸ lt), hr'] at hread2
      obtain rfl : r' = r2 := Option.some.inj (Result.ok_injective hread2)
      have four := matched2.1
      rw [show r'.state = .Listen from listening] at four
      exact four

#print axioms find_dispatch_rfc
#print axioms dispatch_of_filed

end TcpLayerDispatch
