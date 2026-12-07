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
import TcpLayer.Lemmas.Queue.ChooseLenQueue
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Tcp.MatchesRow
import TcpLayer.Effect.Tcp.SameEnds
import TcpLayer.Effect.Tcp.WriteReset
import TcpLayer.Effect.Tcp.Find
import TcpLayer.Effect.Tcp.FindLoop

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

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
    (hts : ((lw.view s.owed).val[s.owed_start.val]'hq.1).ts_present = false) :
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
    (Std.Array.empty U8).to_slice fictionet_proto_tcp.segment.FIXED_LEN out [] hemp
    (fun _ hx => by simp at hx)
  have hfix : (fictionet_proto_tcp.segment.FIXED_LEN : Usize).val = 20 := by
    simp [fictionet_proto_tcp.segment.FIXED_LEN]
  have hdrop : out.val.drop 20 = [] := by
    rw [List.drop_eq_nil_iff]
    exact Nat.le_of_eq hout
  cases b with
  | false =>
    exfalso
    simp only [outgoing, hab_fields.1, hab_fields.2.1, hab_fields.2.2.1, hab_fields.2.2.2.1,
      hab_fields.2.2.2.2, hfix, hdrop, List.nil_append, List.map_nil, List.length_nil,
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
      hab_fields.2.2.2.2, hfix, hdrop, List.nil_append, List.map_nil, Nat.lt_irrefl,
      ↓reduceIte] at hm
    obtain ⟨-, henc_eq, henc⟩ := hm
    have hts' : o.ts_present = false := by rw [ho]; exact hts
    have hwr : Tcp.write_reset mem s out = ok (s1, out') := by
      simp only [TcpEffect.Tcp.write_reset_eq]
      simp [htake, hab, hts', lift, hw, outgoing]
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

/-! ## `Tcp.find` against `Lookup.Dispatch` -/

theorem same_ends_iff (a b : conn.Ends) :
    same_ends a b = ok (decide (endsPair a = endsPair b)) := by
  simp only [TcpEffect.same_ends_eq]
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
  simp only [TcpEffect.matches_row_eq]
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

theorem find_loop_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (t : Rw) (rs : List (Option (conn.Conn Bf Rn))) (ends : conn.Ends) (count : Usize)
    (hcnt : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok (rs[i.val]?.join))
    (k : Nat) :
    ∀ (at' listener : Usize), count.val - at'.val ≤ k →
      (∀ j, j < at'.val → ∀ r, rs[j]? = some (some r) →
        ¬ (r.state ≠ .Closed ∧ r.state ≠ .Listen ∧ endsPair r.ends = endsPair ends)) →
      (listener = count → ∀ j, j < at'.val → ∀ r, rs[j]? = some (some r) →
        ¬ (r.state = .Listen ∧ (rowAwaits r).takes (endsPair ends))) →
      (listener ≠ count → listener.val < count.val ∧
        ∃ r, rs[listener.val]? = some (some r) ∧
          r.state = .Listen ∧ (rowAwaits r).takes (endsPair ends)) →
      ∃ res, Tcp.find_loop mem t ends count listener at' = ok res ∧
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
  induction k with
  | zero =>
    intro at' listener hk hnoConn hnoList hhasList
    rw [TcpEffect.Tcp.find_loop_eq]
    have hge : ¬ (at' < count) := by
      intro hlt
      have : at'.val < count.val := hlt
      omega
    simp only [hge, ↓reduceIte]
    have hat : count.val ≤ at'.val := by omega
    by_cases hl : listener < count
    · simp only [hl, ↓reduceIte]
      have hne : listener ≠ count := fun e => by subst e; exact Nat.lt_irrefl _ hl
      obtain ⟨hlt, r, hr, hst, htk⟩ := hhasList hne
      refine ⟨some listener, rfl, by omega, r, hr, Or.inr ⟨hst, htk, ?_⟩⟩
      intro j hj r' hr'
      exact hnoConn j (by omega) r' hr'
    · simp only [hl, ↓reduceIte]
      have heq : listener = count := by
        by_contra hne
        have := (hhasList hne).1
        exact hl this
      refine ⟨none, rfl, ?_, ?_⟩
      · intro j hj r hr; exact hnoConn j (by omega) r hr
      · intro j hj r hr; exact hnoList heq j (by omega) r hr
  | succ k ih =>
    intro at' listener hk hnoConn hnoList hhasList
    rw [TcpEffect.Tcp.find_loop_eq]
    by_cases hlt : at' < count
    · simp only [hlt, ↓reduceIte]
      have hat_lt : at'.val < rs.length := by rw [← hcnt]; exact hlt
      rw [hrow at' hat_lt, bind_ok]
      have h1v : (1#usize : Usize).val = 1 := rfl
      have hadd_le : at'.val + (1#usize).val ≤ UScalar.max .Usize := by
        have hc := count.hBounds
        have : at'.val < count.val := hlt
        scalar_tac
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize) hadd_le)
      cases hget : rs[at'.val]?.join with
      | none =>
        dsimp only
        have hnone : ∀ r, rs[at'.val]? ≠ some (some r) := by
          intro r hr; rw [hr] at hget; simp at hget
        simp only [hat1, bind_ok]
        exact ih at1 listener (by omega)
          (fun j hj r hr => by
            by_cases je : j = at'.val
            · subst je; exact absurd hr (hnone r)
            · exact hnoConn j (by omega) r hr)
          (fun hl j hj r hr => by
            by_cases je : j = at'.val
            · subst je; exact absurd hr (hnone r)
            · exact hnoList hl j (by omega) r hr)
          hhasList
      | some row =>
        dsimp only
        have hsome : rs[at'.val]? = some (some row) := by
          rw [List.getElem?_eq_getElem hat_lt] at hget ⊢
          simp only [Option.join_some] at hget
          rw [hget]
        obtain ⟨m, hm, hmC, hmL⟩ := matches_row_spec row ends
        rw [hm, bind_ok]
        cases m with
        | Connection =>
          refine ⟨some at', rfl, hat_lt, row, hsome, Or.inl (hmC.mp rfl)⟩
        | Listener =>
          have hnc : ¬ (row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ endsPair row.ends = endsPair ends) := by
            intro h; exact absurd (hmC.mpr h) (by simp)
          have hli := hmL.mp rfl
          by_cases hl : listener = count
          · simp only [hl, ↓reduceIte, bind_ok, hat1]
            exact ih at1 at' (by omega)
              (fun j hj r hr => by
                by_cases je : j = at'.val
                · subst je; rw [hsome] at hr; cases hr; exact hnc
                · exact hnoConn j (by omega) r hr)
              (fun he => absurd (congrArg UScalar.val he) (by omega))
              (fun _ => ⟨hlt, row, hsome, hli⟩)
          · simp only [hl, ↓reduceIte, bind_ok, hat1]
            exact ih at1 listener (by omega)
              (fun j hj r hr => by
                by_cases je : j = at'.val
                · subst je; rw [hsome] at hr; cases hr; exact hnc
                · exact hnoConn j (by omega) r hr)
              (fun he => absurd he hl)
              hhasList
        | No =>
          have hnc : ¬ (row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ endsPair row.ends = endsPair ends) := by
            intro h; exact absurd (hmC.mpr h) (by simp)
          have hnl : ¬ (row.state = .Listen ∧ (rowAwaits row).takes (endsPair ends)) := by
            intro h; exact absurd (hmL.mpr h) (by simp)
          simp only [hat1, bind_ok]
          exact ih at1 listener (by omega)
            (fun j hj r hr => by
              by_cases je : j = at'.val
              · subst je; rw [hsome] at hr; cases hr; exact hnc
              · exact hnoConn j (by omega) r hr)
            (fun hl j hj r hr => by
              by_cases je : j = at'.val
              · subst je; rw [hsome] at hr; cases hr; exact hnl
              · exact hnoList hl j (by omega) r hr)
            hhasList
    · simp only [hlt, ↓reduceIte]
      have hat : count.val ≤ at'.val := by
        have : ¬ (at'.val < count.val) := hlt; omega
      by_cases hl : listener < count
      · simp only [hl, ↓reduceIte]
        have hne : listener ≠ count := fun e => by subst e; exact Nat.lt_irrefl _ hl
        obtain ⟨hlt', r, hr, hst, htk⟩ := hhasList hne
        refine ⟨some listener, rfl, by omega, r, hr, Or.inr ⟨hst, htk, ?_⟩⟩
        intro j hj r' hr'
        exact hnoConn j (by omega) r' hr'
      · simp only [hl, ↓reduceIte]
        have heq : listener = count := by
          by_contra hne
          have := (hhasList hne).1
          exact hl this
        refine ⟨none, rfl, ?_, ?_⟩
        · intro j hj r hr; exact hnoConn j (by omega) r hr
        · intro j hj r hr; exact hnoList heq j (by omega) r hr

/-- RFC 9293 sections 3.3.1, 3.9.1.1 and 3.10.7 (`Lookup.Dispatch`): for any
host `s` whose rows arena holds the list `rs`, any ends `ends`, and any
non-ignored arrival `arr`, `Tcp.find` completes and matches `Lookup.Dispatch`:
* `some idx` with a non-CLOSED, non-LISTEN row: `Dispatch ... (.tcb pair)`;
* `some idx` with a LISTEN row: `Dispatch ... (.listen (rowAwaits r))`;
* `none`: `Dispatch ... (.closed reply)` for every `ClosedOk` reply. -/
theorem find_dispatch_rfc {mem : memory.Memory M Bf Rn Rw Ow}
    (s : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn))) (ends : conn.Ends)
    (arr : TcpProtoSpec.Arrival) (hkept : TcpProtoSpec.Lookup.discardsIngress arr = false) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (rs[i.val]?.join)) :
    ∃ res, Tcp.find mem s ends = ok res ∧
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
  obtain ⟨res, hloop, hpost⟩ := find_loop_spec s.rows rs ends count hlen hrow count.val 0#usize count
    (by simp) (fun j hj => by simp at hj) (fun _ j hj => by simp at hj)
    (fun h => absurd rfl h)
  have hfind : Tcp.find mem s ends = ok res := by
    simp only [TcpEffect.Tcp.find_eq]
    rw [hcnt, bind_ok]
    exact hloop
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
#print axioms find_dispatch_rfc

end TcpLayerDispatch
