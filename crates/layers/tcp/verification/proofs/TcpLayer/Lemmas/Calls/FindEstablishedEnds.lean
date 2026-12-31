import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import StorageLaws
import TcpProtoSpec.Cubic
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import LayerRfc
import AddressOctets
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import RttProofs
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Dispatch.FindDispatchRfc
import TcpLayer.Lemmas.Dispatch.MatchesPeer
import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Effect.Tcp.MatchesRow
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Lemmas.Flow.Sound
import TcpLayer.Effect.Tcp.SameEnds

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerCalls

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)

local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

local notation "net⟦" n "⟧" => (match (generalizing := false) n with
  | fictionet_proto_tcp.segment.Network.V4 s d =>
    TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d =>
    TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

local notation "RFCERR " e:max => (match e with
  | user.CallError.ConnectionDoesNotExist => TcpProtoSpec.CallError.connectionDoesNotExist
  | user.CallError.ConnectionClosing => TcpProtoSpec.CallError.connectionClosing
  | user.CallError.ConnectionAlreadyExists => TcpProtoSpec.CallError.connectionAlreadyExists
  | user.CallError.RemoteSocketUnspecified => TcpProtoSpec.CallError.remoteSocketUnspecified
  | user.CallError.InvalidRemote => TcpProtoSpec.CallError.invalidRemote
  | user.CallError.InsufficientResources => TcpProtoSpec.CallError.insufficientResources
  | user.CallError.ConnectionReset => TcpProtoSpec.CallError.connectionReset
  | user.CallError.ConnectionRefused => TcpProtoSpec.CallError.connectionRefused
  | user.CallError.ConnectionTimedOut => TcpProtoSpec.CallError.connectionTimedOut
  | user.CallError.PortInUse => TcpProtoSpec.CallError.connectionAlreadyExists)

local notation "LIVE " a:max tr:max =>
  TcpProtoSpec.connectionLive a tr = true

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

local notation "inPair(" n ", " seg ")" =>
  ({ localSocket :=
       { address := match (generalizing := false) n with
           | fictionet_proto_tcp.segment.Network.V4 _ d => AddressesRoutes.Address.v4 (UScalar.bv d)
           | fictionet_proto_tcp.segment.Network.V6 _ d => AddressesRoutes.Address.v6 (UScalar.bv d),
         port := (TcpProtoSpec.Segment.header seg).dstPort },
     remoteSocket :=
       { address := match (generalizing := false) n with
           | fictionet_proto_tcp.segment.Network.V4 s _ => AddressesRoutes.Address.v4 (UScalar.bv s)
           | fictionet_proto_tcp.segment.Network.V6 s _ => AddressesRoutes.Address.v6 (UScalar.bv s),
         port := (TcpProtoSpec.Segment.header seg).srcPort } } :
    TcpProtoSpec.Lookup.Pair AddressesRoutes.Address)

local notation "rowAwaits " r:max =>
  ({ address := match conn.Conn.bound r with
       | conn.Bound.Any => none
       | conn.Bound.V4 a => some (AddressesRoutes.Address.v4 (UScalar.bv a))
       | conn.Bound.V6 a => some (AddressesRoutes.Address.v6 (UScalar.bv a)),
     port := UInt16.ofNat (UScalar.val (conn.Ends.local_port (conn.Incarnation.ends (conn.Conn.incarnation r)))),
     remote := none } : TcpProtoSpec.Lookup.Awaits AddressesRoutes.Address)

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

local notation "inArrival(" d ", " n ", " seg ")" =>
  ({ segment := seg,
     broadcastDestination :=
       ((match (generalizing := false) fictionet_interface_datagrams.Datagram.delivery d with | .Unicast => false | _ => true)) ||
       TcpProtoSpec.Network.localGroup (match (generalizing := false) n with
         | fictionet_proto_tcp.segment.Network.V4 src dst =>
           TcpProtoSpec.Network.ipv4 (UScalar.bv dst) (UScalar.bv src)
         | fictionet_proto_tcp.segment.Network.V6 src dst =>
           TcpProtoSpec.Network.ipv6 (UScalar.bv dst) (UScalar.bv src)),
     sourceValid :=
       (match (generalizing := false) fictionet_interface_datagrams.Datagram.source_class d with | .Broadcast | .Anycast => false | _ => true) &&
       !(TcpProtoSpec.Network.remoteGroup (match (generalizing := false) n with
         | fictionet_proto_tcp.segment.Network.V4 src dst =>
           TcpProtoSpec.Network.ipv4 (UScalar.bv dst) (UScalar.bv src)
         | fictionet_proto_tcp.segment.Network.V6 src dst =>
           TcpProtoSpec.Network.ipv6 (UScalar.bv dst) (UScalar.bv src))),
     sourceUnspecified := TcpProtoSpec.unspecifiedSource (match (generalizing := false) n with
       | fictionet_proto_tcp.segment.Network.V4 src _ => AddressesRoutes.Address.v4 src.bv
       | fictionet_proto_tcp.segment.Network.V6 src _ => AddressesRoutes.Address.v6 src.bv) } :
    TcpProtoSpec.Arrival)

variable {M Bf Rn Rw Ow : Type}

/-- A row neither CLOSED nor LISTEN that `matches_row` reads as `Connection`
has the segment's ends: in those states it answers `Connection` exactly when
`same_ends` holds. -/
theorem connection_ends {B E : Type} (row : conn.Conn B E) (ends : conn.Ends)
    (hcl : row.incarnation.state ≠ .Closed) (hli : row.incarnation.state ≠ .Listen)
    (hm : matches_row row ends = ok .Connection) :
    row.incarnation.ends = ends := by
  simp only [TcpEffect.matches_row_eq] at hm
  cases hc : row.incarnation.state
  all_goals first
    | exact absurd hc hcl
    | exact absurd hc hli
    | (rw [hc] at hm
       simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hm
       obtain ⟨b2, hb2, hm⟩ := bind_ok_inv hm
       cases b2 with
       | false => simp at hm
       | true =>
         obtain ⟨_, run, is⟩ := TcpEffect.same_ends_spec row.incarnation.ends ends
         exact is.mp (Library.ok_inj (run.symm.trans hb2)))

/-- A row `find_for` picks in a state other than CLOSED and LISTEN has the
segment's ends: in those states it answers `Connection` exactly when
`same_ends` holds, and it never answers `Listener`. -/
theorem find_connection_ends {mem : memory.Memory M Bf Rn Rw Ow}
    (s : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn)))
    (network : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hends : ends_of network sp dp = ok ends) (idx : Usize) (row : conn.Conn Bf Rn)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (rs[i.val]?.join))
    (hfind : Tcp.find_for mem s network sp dp = ok (some idx))
    (hidx : rs[idx.val]? = some (some row))
    (hcl : row.incarnation.state ≠ .Closed) (hli : row.incarnation.state ≠ .Listen) :
    row.ends = ends := by
  obtain ⟨_, -, picks⟩ := (TcpLayerFindFor.find_for_effect s network sp dp _).mp hfind
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hidx
  have answered : ∀ m, TcpLayerFindFor.Answers mem s.rows network sp dp idx m →
      matches_row row ends = ok m := by
    intro m hans
    rcases hans with ⟨hn, -⟩ | ⟨r, hr, hm⟩
    · rw [hrow idx hi, hidx] at hn; simp at hn
    · rw [hrow idx hi, hidx] at hr
      have same : row = r := by simpa using ok_inj hr
      subst same
      rw [← TcpLayerCalls.matches_peer_eq_matches_row row network sp dp ends hends]
      exact hm
  cases picks with
  | connection _ ans _ => exact connection_ends row ends hcl hli (answered .Connection ans)
  | listener _ ans _ _ =>
    obtain ⟨m', hm', -, hmL⟩ := TcpLayerDispatch.matches_row_spec row ends
    rw [answered .Listener ans] at hm'
    obtain rfl := ok_inj hm'
    exact absurd (hmL.mp rfl).1 hli

/-- A row the flow table names in a state other than CLOSED and LISTEN has
the segment's ends: the table names only a place whose row `matches_peer`
reads as `Connection`. -/
theorem filed_connection_ends {mem : memory.Memory M Bf Rn Rw Ow}
    (s : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn)))
    (network : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hends : ends_of network sp dp = ok ends) (idx : Usize) (row : conn.Conn Bf Rn)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (rs[i.val]?.join))
    (filed : Tcp.find_filed mem s network sp dp = ok (some idx))
    (hidx : rs[idx.val]? = some (some row))
    (hcl : row.incarnation.state ≠ .Closed) (hli : row.incarnation.state ≠ .Listen) :
    row.ends = ends := by
  obtain ⟨_, -, -, ans⟩ := TcpLayerFlow.find_filed_connection filed
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hidx
  have hm : matches_row row ends = ok .Connection := by
    rcases ans with ⟨hn, -⟩ | ⟨r, hr, hm⟩
    · rw [hrow idx hi, hidx] at hn; simp at hn
    · rw [hrow idx hi, hidx] at hr
      have same : row = r := by simpa using ok_inj hr
      subst same
      rw [← TcpLayerCalls.matches_peer_eq_matches_row row network sp dp ends hends]
      exact hm
  exact connection_ends row ends hcl hli hm

/-- The header fields `parseHeader` reads from octets whose first words
`take`'s header prediction read: the ports, the data offset (5 or 8 words),
and no SYN when the control bits are exactly ACK. -/
theorem take_predicted_header_facts (bytes : Slice U8) (w0 w3 i2 i4 i5 : U32) (header_len : Usize)
    (h20 : 20 ≤ bytes.length)
    (hw0 : be32 bytes 0#usize = ok w0)
    (hi2 : w0 >>> 16#i32 = ok i2)
    (hw3 : be32 bytes 12#usize = ok w3)
    (hi4 : w3 >>> 28#i32 = ok i4)
    (hi5 : w3 >>> 16#i32 = ok i5)
    (hhlen : UScalar.cast UScalarTy.Usize i4 * 4#usize = ok header_len)
    (hdo_cases : UScalar.cast UScalarTy.Usize i4 = 5#usize ∨ UScalar.cast UScalarTy.Usize i4 = 8#usize)
    (hfl_eq : UScalar.cast UScalarTy.U8 (i5 &&& 255#u32) &&&
        (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE ||| arrive.CWR ||| arrive.ACK) =
      arrive.ACK) :
    let h := TcpProtoSpec.parseHeader ⟪bytes.val⟫
    (header_len.val = 20 ∨ header_len.val = 32) ∧
    h.srcPort = UInt16.ofNat (UScalar.cast UScalarTy.U16 i2).val ∧
    h.dstPort = UInt16.ofNat (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val ∧
    h.dataOffset = header_len.val / 4 ∧
    h.flags.syn = false := by
  intro h
  obtain ⟨-, hw0v, -⟩ := be32_facts bytes 0#usize 0 rfl w0 hw0
  obtain ⟨-, hw3v, -⟩ := be32_facts bytes 12#usize 12 rfl w3 hw3
  simp only [Nat.reduceAdd] at hw0v hw3v
  have hb_lt : ∀ k : Nat, (bytes.val[k]! : U8).val < 256 := fun k => by
    have := (bytes.val[k]! : U8).hBounds; simpa using this
  have h20' : 20 ≤ bytes.val.length := h20
  have hpow32 : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have hi2v : i2.val = bytes.val[0]!.val * 256 + bytes.val[1]!.val := by
    have := TcpLayerSegmentOut.shr32_ok w0 16#i32 16 rfl (by decide) i2 hi2
    rw [show (2 : Nat) ^ 16 = 65536 by decide] at this
    rw [this, hw0v]; have := hb_lt 0; have := hb_lt 1; have := hb_lt 2; have := hb_lt 3; omega
  have hspv : (UScalar.cast UScalarTy.U16 i2).val = bytes.val[0]!.val * 256 + bytes.val[1]!.val := by
    rw [UScalar.cast_val_eq, hi2v]; simp only [UScalarTy.numBits]
    have := hb_lt 0; have := hb_lt 1; exact Nat.mod_eq_of_lt (by omega)
  have hdpv : (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val = bytes.val[2]!.val * 256 + bytes.val[3]!.val := by
    rw [UScalar.cast_val_eq, UScalar.val_and]
    change (w0.val &&& (2 ^ 16 - 1)) % 65536 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, hw0v, show (2 : Nat) ^ 16 = 65536 by decide]
    have := hb_lt 0; have := hb_lt 1; have := hb_lt 2; have := hb_lt 3; omega
  have hi4v : i4.val = bytes.val[12]!.val / 16 := by
    have := TcpLayerSegmentOut.shr32_ok w3 28#i32 28 rfl (by decide) i4 hi4
    rw [show (2 : Nat) ^ 28 = 268435456 by decide] at this
    rw [this, hw3v]; have := hb_lt 12; have := hb_lt 13; have := hb_lt 14; have := hb_lt 15; omega
  have hdo_val : (UScalar.cast UScalarTy.Usize i4).val = bytes.val[12]!.val / 16 := by
    rw [UScalar.cast_val_eq, hi4v]; simp only [UScalarTy.numBits]
    have := hb_lt 12; exact Nat.mod_eq_of_lt (by omega)
  have hi5v : i5.val = bytes.val[12]!.val * 256 + bytes.val[13]!.val := by
    have := TcpLayerSegmentOut.shr32_ok w3 16#i32 16 rfl (by decide) i5 hi5
    rw [show (2 : Nat) ^ 16 = 65536 by decide] at this
    rw [this, hw3v]; have := hb_lt 12; have := hb_lt 13; have := hb_lt 14; have := hb_lt 15; omega
  have hflv : (UScalar.cast UScalarTy.U8 (i5 &&& 255#u32)).val = bytes.val[13]!.val := by
    rw [UScalar.cast_val_eq, UScalar.val_and]
    change (i5.val &&& (2 ^ 8 - 1)) % 256 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, hi5v, show (2 : Nat) ^ 8 = 256 by decide]
    have := hb_lt 12; have := hb_lt 13; omega
  have hhl_val : header_len.val = (UScalar.cast UScalarTy.Usize i4).val * 4 := by
    have := TcpLayerArrive.mul_ok _ _ _ hhlen; simpa using this
  have hhl_cases : header_len.val = 20 ∨ header_len.val = 32 := by
    rcases hdo_cases with h5 | h8
    · left; rw [hhl_val, h5]; rfl
    · right; rw [hhl_val, h8]; rfl
  have hsrc : h.srcPort = UInt16.ofNat (UScalar.cast UScalarTy.U16 i2).val := by
    simp only [h, TcpProtoSpec.parseHeader, hspv]
    have := TcpSegmentRfc.be16At_tb bytes.val 0 (by omega)
    simpa [TcpSegmentRfc.tb] using congrArg UInt16.ofNat this
  have hdst : h.dstPort = UInt16.ofNat (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val := by
    simp only [h, TcpProtoSpec.parseHeader, hdpv]
    have := TcpSegmentRfc.be16At_tb bytes.val 2 (by omega)
    simpa [TcpSegmentRfc.tb] using congrArg UInt16.ofNat this
  have hdo_eq : h.dataOffset = header_len.val / 4 := by
    simp only [h, TcpProtoSpec.parseHeader, hhl_val]
    have := TcpSegmentRfc.byteAt_tb bytes.val 12 (by omega)
    simp only [TcpSegmentRfc.tb] at this
    rw [this, ← hdo_val]; omega
  have hsyn_false : h.flags.syn = false := by
    have hfl_b := congrArg UScalar.val hfl_eq
    rw [UScalar.val_and, hflv] at hfl_b
    have hmask : (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE ||| arrive.CWR ||| arrive.ACK).val = 247 := by
      simp [arrive.SYN_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq, arrive.ACK_eq, UScalar.val_or]
    have hack16 : arrive.ACK.val = 16 := arrive.ACK_val
    rw [hmask, hack16] at hfl_b
    have htb : bytes.val[13]!.val.testBit 1 = false := by
      have := congrArg (fun n => n.testBit 1) hfl_b
      rw [Nat.testBit_and, show Nat.testBit 247 1 = true by decide,
        show Nat.testBit 16 1 = false by decide] at this
      simpa using this
    simp only [h, TcpProtoSpec.parseHeader, TcpProtoSpec.Flags.ofNat]
    have := TcpSegmentRfc.byteAt_tb bytes.val 13 (by omega)
    simp only [TcpSegmentRfc.tb] at this
    rw [this]; exact htb
  exact ⟨hhl_cases, hsrc, hdst, hdo_eq, hsyn_false⟩

theorem take_predicted_decode_facts (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (row_tx_base_sum : U64) (row_tx_max_len : Usize) (pc : U64)
    (w0 seq_wire ack_wire w3 w4 : U32) (i2 i4 i5 : U32) (header_len : Usize)
    (opt_sum hdr_total : U64) (stamps : Option (U32 × U32))
    (h20 : 20 ≤ bytes.length)
    (hlen_le_max : bytes.length ≤ row_tx_max_len.val)
    (hpc : fictionet_proto_tcp.segment.pseudo_const network = ok pc)
    (hml : fictionet_proto_tcp.segment.max_segment_len network = ok row_tx_max_len)
    (hw0 : be32 bytes 0#usize = ok w0)
    (hi2 : w0 >>> 16#i32 = ok i2)
    (hseqw : be32 bytes 4#usize = ok seq_wire)
    (hackw : be32 bytes 8#usize = ok ack_wire)
    (hw3 : be32 bytes 12#usize = ok w3)
    (hi4 : w3 >>> 28#i32 = ok i4)
    (hi5 : w3 >>> 16#i32 = ok i5)
    (hw4 : be32 bytes 16#usize = ok w4)
    (hhlen : UScalar.cast UScalarTy.Usize i4 * 4#usize = ok header_len)
    (hhdr_ok : (((UScalar.cast UScalarTy.Usize i4 = 5#usize || UScalar.cast UScalarTy.Usize i4 = 8#usize) &&
      decide (header_len ≤ Slice.len bytes)) &&
      UScalar.cast UScalarTy.U8 (i5 &&& 255#u32) &&&
        (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE ||| arrive.CWR ||| arrive.ACK) = arrive.ACK) = true)
    (htxsum : row_tx_base_sum.val = pc.val + (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val +
      (UScalar.cast UScalarTy.U16 i2).val)
    (paws : Option (U32 × U32) → Result Bool)
    (hopt : (if UScalar.cast UScalarTy.Usize i4 = 8#usize then do
        let o0 ← be32 bytes 20#usize
        let o11 ← be32 bytes 24#usize
        let o2 ← be32 bytes 28#usize
        let i19 ← core.convert.num.FromU64U32.from o0 + core.convert.num.FromU64U32.from o11
        let sum ← i19 + core.convert.num.FromU64U32.from o2
        let (ok_ts, ts) ←
          if o0 = 16844810#u32 then ok (true, some (o11, o2))
          else do
            let i23 ← o0 >>> 16#i32
            if (i23 = 2058#u32) && (UScalar.cast .U16 o2 = 0#u16) then do
              let i25 ← o0 <<< 16#i32
              let i26 ← o11 >>> 16#i32
              let i28 ← o11 <<< 16#i32
              let i29 ← o2 >>> 16#i32
              ok (true, some (i25 ||| i26, i28 ||| i29))
            else ok (false, none)
        let b4 ← paws ts
        ok (ok_ts && !b4, sum, ts)
      else ok (true, 0#u64, none)) = ok (true, opt_sum, stamps))
    (hhdr_tot : (do
        let i19 ← row_tx_base_sum + UScalar.cast UScalarTy.U64 (Slice.len bytes)
        let i21 ← i19 + core.convert.num.FromU64U32.from seq_wire
        let i23 ← i21 + core.convert.num.FromU64U32.from ack_wire
        let i25 ← i23 + core.convert.num.FromU64U32.from w3
        let i27 ← i25 + core.convert.num.FromU64U32.from w4
        i27 + opt_sum) = ok hdr_total) :
    let h := TcpProtoSpec.parseHeader ⟪bytes.val⟫
    bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) ∧
    (header_len.val = 20 ∨ header_len.val = 32) ∧
    header_len.val ≤ bytes.length ∧
    h.srcPort = UInt16.ofNat (UScalar.cast UScalarTy.U16 i2).val ∧
    h.dstPort = UInt16.ofNat (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val ∧
    h.dataOffset = header_len.val / 4 ∧
    h.flags.syn = false ∧
    (∃ os, TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea ⟪bytes.val⟫) = .ok os) ∧
    (∀ sum, fictionet_codec.checksum.Internet.of_total hdr_total = ok sum →
      CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val.take header_len.val)) := by
  intro h
  have hmlv : row_tx_max_len.val = TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) := by
    cases network <;> simp [fictionet_proto_tcp.segment.max_segment_len] at hml <;>
      rw [← hml] <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  have hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) := by
    rw [← hmlv]; exact hlen_le_max
  have hmx65 : bytes.length ≤ 65535 := by
    have : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) ≤ 65535 := by
      cases network <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
    omega
  obtain ⟨-, hw0v, hw0m⟩ := be32_facts bytes 0#usize 0 rfl w0 hw0
  obtain ⟨-, hsqv, hsqm⟩ := be32_facts bytes 4#usize 4 rfl seq_wire hseqw
  obtain ⟨-, hakv, hakm⟩ := be32_facts bytes 8#usize 8 rfl ack_wire hackw
  obtain ⟨-, hw3v, hw3m⟩ := be32_facts bytes 12#usize 12 rfl w3 hw3
  obtain ⟨-, hw4v, hw4m⟩ := be32_facts bytes 16#usize 16 rfl w4 hw4
  simp only [Nat.reduceAdd] at hw0v hw0m hsqv hsqm hakv hakm hw3v hw3m hw4v hw4m
  have hfrom32 : ∀ x : U32, (core.convert.num.FromU64U32.from x).val = x.val := fun x =>
    core.convert.num.FromU64U32.from_val_eq x
  have hpow32 : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have hb_lt : ∀ k : Nat, (bytes.val[k]! : U8).val < 256 := fun k => by
    have := (bytes.val[k]! : U8).hBounds; simpa using this
  have h20' : 20 ≤ bytes.val.length := h20
  have hi2v : i2.val = bytes.val[0]!.val * 256 + bytes.val[1]!.val := by
    have := TcpLayerSegmentOut.shr32_ok w0 16#i32 16 rfl (by decide) i2 hi2
    rw [show (2 : Nat) ^ 16 = 65536 by decide] at this
    rw [this, hw0v]; have := hb_lt 0; have := hb_lt 1; have := hb_lt 2; have := hb_lt 3; omega
  have hspv : (UScalar.cast UScalarTy.U16 i2).val = bytes.val[0]!.val * 256 + bytes.val[1]!.val := by
    rw [UScalar.cast_val_eq, hi2v]; simp only [UScalarTy.numBits]
    have := hb_lt 0; have := hb_lt 1; exact Nat.mod_eq_of_lt (by omega)
  have hdpv : (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val = bytes.val[2]!.val * 256 + bytes.val[3]!.val := by
    rw [UScalar.cast_val_eq, UScalar.val_and]
    change (w0.val &&& (2 ^ 16 - 1)) % 65536 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, hw0v, show (2 : Nat) ^ 16 = 65536 by decide]
    have := hb_lt 0; have := hb_lt 1; have := hb_lt 2; have := hb_lt 3; omega
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hhdr_ok
  obtain ⟨⟨hdo_cases, hhl_le⟩, hfl_eq⟩ := hhdr_ok
  have hhl_val : header_len.val = (UScalar.cast UScalarTy.Usize i4).val * 4 := by
    have := TcpLayerArrive.mul_ok _ _ _ hhlen; simpa using this
  have hhl_le_len : header_len.val ≤ bytes.length := by
    simpa [Slice.len_val, TcpLayerArrive.uscalar_le_iff] using hhl_le
  have hhl_cases : header_len.val = 20 ∨ header_len.val = 32 := by
    rcases hdo_cases with h5 | h8
    · left; rw [hhl_val, h5]; rfl
    · right; rw [hhl_val, h8]; rfl
  obtain ⟨-, hsrc, hdst, hdo_eq, hsyn_false⟩ := take_predicted_header_facts bytes w0 w3 i2 i4 i5 header_len
    h20 hw0 hi2 hw3 hi4 hi5 hhlen hdo_cases hfl_eq
  -- Option parsing and option checksum sum mod 65535.
  have hopt_facts : (∃ os, TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea ⟪bytes.val⟫) = .ok os) ∧
      opt_sum.val % 65535 = (Wire.words16 ((bytes.val.drop 20).take (header_len.val - 20))).sum % 65535 := by
    have harea : TcpProtoSpec.optionArea ⟪bytes.val⟫ =
        ⟪(bytes.val.drop 20).take (header_len.val - 20)⟫ := by
      unfold TcpProtoSpec.optionArea TcpProtoSpec.headerLen TcpProtoSpec.fixedHeaderLen
      have hdo' : TcpProtoSpec.byteAt ⟪bytes.val⟫ 12 / 16 = header_len.val / 4 := hdo_eq
      rw [hdo']
      have h4d : 4 * (header_len.val / 4) = header_len.val := by rcases hhl_cases with e | e <;> omega
      rw [h4d, List.map_take, List.map_drop]
    rw [harea]
    rcases hdo_cases with h5 | h8
    · have hne8 : (UScalar.cast UScalarTy.Usize i4 = 8#usize) = false := by
        rw [h5]; decide
      simp only [hne8, Bool.false_eq_true, ↓reduceIte] at hopt
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj (ok_inj hopt)
      have hhl20 : header_len.val = 20 := by rw [hhl_val, h5]; rfl
      rw [hhl20]
      exact ⟨⟨[], by simp [TcpProtoSpec.parseOptions]⟩, by simp [Wire.words16]⟩
    · simp only [h8, ↓reduceIte] at hopt
      have hhl32 : header_len.val = 32 := by rw [hhl_val, h8]; rfl
      rw [hhl32]
      have h32 : 32 ≤ bytes.val.length := by show 32 ≤ bytes.length; omega
      obtain ⟨o0, ho0, hopt⟩ := bind_ok_inv hopt
      obtain ⟨o11, ho11, hopt⟩ := bind_ok_inv hopt
      obtain ⟨o2, ho2, hopt⟩ := bind_ok_inv hopt
      obtain ⟨i19, hi19, hopt⟩ := bind_ok_inv hopt
      obtain ⟨sum0, hsum0, hopt⟩ := bind_ok_inv hopt
      obtain ⟨⟨ok_ts, ts⟩, hots, hopt⟩ := bind_ok_inv hopt
      simp only [uncurry_apply_pair] at hopt
      obtain ⟨b4, -, hopt⟩ := bind_ok_inv hopt
      obtain ⟨hok_b4, rfl, -⟩ := Prod.mk.inj (ok_inj hopt)
      have hok_true : ok_ts = true := (Bool.and_eq_true _ _).mp hok_b4 |>.1
      subst hok_true
      obtain ⟨-, ho0v, ho0m⟩ := be32_facts bytes 20#usize 20 rfl o0 ho0
      obtain ⟨-, ho11v, ho11m⟩ := be32_facts bytes 24#usize 24 rfl o11 ho11
      obtain ⟨-, ho2v, ho2m⟩ := be32_facts bytes 28#usize 28 rfl o2 ho2
      simp only [Nat.reduceAdd] at ho0v ho0m ho11v ho11m ho2v ho2m
      have hsum_mod : opt_sum.val % 65535 = (Wire.words16 ((bytes.val.drop 20).take 12)).sum % 65535 := by
        rw [words16_take12_mod bytes.val h32, TcpLayerArrive.add_ok _ _ _ hsum0,
          TcpLayerArrive.add_ok _ _ _ hi19, hfrom32, hfrom32, hfrom32]
        exact TcpLayerSegmentOut.add_mod3 ho0m.symm ho11m.symm ho2m.symm
      rw [list_drop20_take12 bytes.val h32]
      have hb20 := hb_lt 20; have hb21 := hb_lt 21; have hb22 := hb_lt 22; have hb23 := hb_lt 23
      have hb28 := hb_lt 28; have hb29 := hb_lt 29; have hb30 := hb_lt 30; have hb31 := hb_lt 31
      split at hots
      · rename_i heq0
        have ho0_c : o0.val = 16844810 := by rw [heq0]; rfl
        have h0 : bytes.val[20]!.val = 1 := by omega
        have h1 : bytes.val[21]!.val = 1 := by omega
        have h2 : bytes.val[22]!.val = 8 := by omega
        have h3 : bytes.val[23]!.val = 10 := by omega
        refine ⟨?_, by rw [← list_drop20_take12 bytes.val h32]; exact hsum_mod⟩
        simp only [List.map_cons, List.map_nil, h0, h1, h2, h3]
        exact parseOptions_nop_nop_ts _ _ _ _ _ _ _ _
      · obtain ⟨i21, hi21, hots⟩ := bind_ok_inv hots
        split at hots
        · rename_i hc2
          obtain ⟨i23, _, hots⟩ := bind_ok_inv hots
          obtain ⟨i24, _, hots⟩ := bind_ok_inv hots
          obtain ⟨i26, _, hots⟩ := bind_ok_inv hots
          obtain ⟨i27, _, hots⟩ := bind_ok_inv hots
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
          have hi21v := TcpLayerSegmentOut.shr32_ok o0 16#i32 16 rfl (by decide) i21 hi21
          rw [show (2 : Nat) ^ 16 = 65536 by decide] at hi21v
          have hc2a : i21.val = 2058 := by rw [hc2.1]; rfl
          have hc2b : (UScalar.cast UScalarTy.U16 o2).val = 0 := by rw [hc2.2]; rfl
          rw [UScalar.cast_val_eq] at hc2b; simp only [UScalarTy.numBits] at hc2b
          rw [show (2 : Nat) ^ 16 = 65536 by decide] at hc2b
          have h0 : bytes.val[20]!.val = 8 := by omega
          have h1 : bytes.val[21]!.val = 10 := by omega
          have h10 : bytes.val[30]!.val = 0 := by omega
          have h11 : bytes.val[31]!.val = 0 := by omega
          refine ⟨?_, by rw [← list_drop20_take12 bytes.val h32]; exact hsum_mod⟩
          simp only [List.map_cons, List.map_nil, h0, h1, h10, h11]
          exact parseOptions_ts_eol_eol _ _ _ _ _ _ _ _
        · simp at hots
  -- Header total checksum `Holds`.
  have hhdr_holds : ∀ sum, fictionet_codec.checksum.Internet.of_total hdr_total = ok sum →
      CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val.take header_len.val) := by
    intro sum hsum
    obtain ⟨i19, hi19, hhdr_tot⟩ := bind_ok_inv hhdr_tot
    obtain ⟨i21, hi21, hhdr_tot⟩ := bind_ok_inv hhdr_tot
    obtain ⟨i23, hi23, hhdr_tot⟩ := bind_ok_inv hhdr_tot
    obtain ⟨i25, hi25, hhdr_tot⟩ := bind_ok_inv hhdr_tot
    obtain ⟨i27, hi27, hhdr_tot⟩ := bind_ok_inv hhdr_tot
    have htotv : hdr_total.val = (pc.val + bytes.length) +
        (((UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val + (UScalar.cast UScalarTy.U16 i2).val) +
          seq_wire.val + ack_wire.val + w3.val + w4.val) + opt_sum.val := by
      have : ∀ x : Usize, (UScalar.cast UScalarTy.U64 x).val = x.val := TcpLayerArrive.cast_usize_u64
      rw [TcpLayerArrive.add_ok _ _ _ hhdr_tot, TcpLayerArrive.add_ok _ _ _ hi27,
        TcpLayerArrive.add_ok _ _ _ hi25, TcpLayerArrive.add_ok _ _ _ hi23,
        TcpLayerArrive.add_ok _ _ _ hi21, TcpLayerArrive.add_ok _ _ _ hi19,
        htxsum, this, Slice.len_val, hfrom32, hfrom32, hfrom32, hfrom32]
      omega
    obtain ⟨ps, hps, hps_mod, hps_ge, hps_wge, -⟩ := ok_of_spec
      (TcpSegmentRfc.pseudo_sum_spec network (Slice.len bytes) (by simp only [Slice.len_val]; omega))
    have hps_val : ps.val = pc.val + bytes.length := by
      unfold fictionet_proto_tcp.segment.pseudo_sum at hps
      rw [hpc, bind_ok] at hps; simp only [lift, bind_ok] at hps
      rw [TcpLayerArrive.add_ok _ _ _ hps, TcpLayerArrive.cast_usize_u64, Slice.len_val]
    rw [Slice.len_val] at hps_mod hps_wge
    rw [hps_val] at hps_mod hps_ge
    have hw0_sp_dp : ((UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val + (UScalar.cast UScalarTy.U16 i2).val) % 65535 =
        (Wire.words16 [bytes.val[0]!, bytes.val[1]!, bytes.val[2]!, bytes.val[3]!]).sum % 65535 := by
      rw [hdpv, hspv]; simp only [Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact congrArg (· % 65535) (Nat.add_comm _ _)
    have h20_mod : ((UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val + (UScalar.cast UScalarTy.U16 i2).val +
        seq_wire.val + ack_wire.val + w3.val + w4.val) % 65535 =
        (Wire.words16 (bytes.val.take 20)).sum % 65535 := by
      rw [words16_take20_mod bytes.val h20']
      exact TcpLayerSegmentOut.add_mod2
        (TcpLayerSegmentOut.add_mod2
          (TcpLayerSegmentOut.add_mod2
            (TcpLayerSegmentOut.add_mod2 hw0_sp_dp hsqm.symm) hakm.symm) hw3m.symm) hw4m.symm
    have htake_split : bytes.val.take header_len.val =
        bytes.val.take 20 ++ (bytes.val.drop 20).take (header_len.val - 20) := by
      rcases hhl_cases with e | e
      · rw [e]; simp
      · rw [e]
        conv_lhs => rw [← List.take_append_drop 20 (bytes.val.take 32)]
        rw [List.take_take, List.drop_take]; simp
    have htake_len : (bytes.val.take header_len.val).length = header_len.val := by
      simp [List.length_take]; omega
    have hmod_all : hdr_total.val % 65535 =
        (Wire.words16 (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val.take header_len.val)).sum % 65535 := by
      rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _), htake_split,
        Wire.words16_sum_append _ _ (by simp [List.length_take]; omega), ← Nat.add_assoc, htotv]
      exact TcpLayerSegmentOut.add_mod3 hps_mod h20_mod hopt_facts.2
    have hpos_all : 0 < (Wire.words16 (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val.take header_len.val)).sum := by
      rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _)]; omega
    obtain ⟨t, ht, hth⟩ := ok_of_spec (CodecMeaning.holds_of_total hdr_total
      (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val.take header_len.val)
      (by rw [List.length_append, htake_len]
          have := TcpSegmentRfc.pseudoBytes_even network bytes.length
          rcases hhl_cases with e | e <;> omega)
      (CodecMeaning.foldCarries_congr hmod_all (by omega)))
    rw [hsum] at ht; rw [ok_inj ht]; exact hth
  exact ⟨hmax, hhl_cases, hhl_le_len, hsrc, hdst, hdo_eq, hsyn_false, hopt_facts.1, hhdr_holds⟩

end TcpLayerCalls
