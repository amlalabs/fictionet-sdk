import TcpLayerHost
import TcpLayerArrive
import AddressesRoutes
import TcpLayerTier1

/-! # Host dispatch, CLOSED and LISTEN, against `rfc/tcp`

The host-level arrival rules of RFC 9293 sections 3.3.1, 3.9.1.1, 3.5.2 and
3.10.7.1 to 3.10.7.2, proved over the translated functions of `layers/tcp`:

* `write_reset_rfc`: a reset built from `arrive.reset_for` and written by
  `Tcp.write_reset` into a twenty-octet buffer encodes (`TcpProtoSpec.Encodes`)
  a valid TCP segment satisfying `TcpProtoSpec.RstFormOk` (section 3.5.2).
* `closed_rfc`: `arrive.reset_for` with `Tcp.write_reset` meets
  `TcpProtoSpec.ClosedOk` (section 3.10.7.1): an incoming RST is discarded
  (`Reply.None`), and any other non-ignored segment is answered with the
  `RstFormOk` reset.
* `listen_rfc`: `fictionet_layer_tcp.listen` meets `TcpProtoSpec.ListenOk`
  (section 3.10.7.2): an incoming RST is ignored, an ACK is answered with
  `<SEQ=SEG.ACK><CTL=RST>`, a SYN opens a connection into `SYN-RECEIVED`,
  and any other segment is ignored.
* `find_dispatch_rfc`: `Tcp.find` over any rows arena represented by a list
  `rs` meets `TcpProtoSpec.Lookup.Dispatch` (sections 3.3.1, 3.9.1.1,
  3.10.7): an exact TCB match takes precedence over every listener, else the
  first matching listener in `LISTEN` takes the segment, else no TCB or
  listener matches (`CLOSED`). -/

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

/-! ## Notations into `rfc/tcp` (no package definitions in statements) -/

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

/-! ## Small bit and arithmetic lemmas -/

theorem u16_ofNat_inj (a b : U16) :
    UInt16.ofNat a.val = UInt16.ofNat b.val ↔ a = b := by
  constructor
  · intro h
    have ha : a.val < 65536 := by have := a.hBounds; simpa using this
    have hb : b.val < 65536 := by have := b.hBounds; simpa using this
    have e := congrArg UInt16.toNat h
    rw [UInt16.toNat_ofNat_of_lt' ha, UInt16.toNat_ofNat_of_lt' hb] at e
    exact UScalar.eq_of_val_eq e
  · intro h; rw [h]

theorem bv32_inj (a b : U32) : a.bv = b.bv ↔ a = b := by
  constructor
  · intro h
    have hv : a.val = b.val := congrArg BitVec.toNat h
    exact UScalar.eq_of_val_eq hv
  · intro h; rw [h]

theorem bv128_inj (a b : U128) : a.bv = b.bv ↔ a = b := by
  constructor
  · intro h
    have hv : a.val = b.val := congrArg BitVec.toNat h
    exact UScalar.eq_of_val_eq hv
  · intro h; rw [h]

theorem seq_wire_spec (p : U64) :
    ∃ v : U32, seq.wire p = ok v ∧ v.val = p.val % 4294967296 := by
  unfold seq.wire
  simp only [lift, bind_ok]
  refine ⟨UScalar.cast .U32 (p &&& 4294967295#u64), rfl, ?_⟩
  have hm : (4294967295#u64 : U64).val = 2 ^ 32 - 1 := by decide
  rw [UScalar.cast_val_eq, UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  simp only [UScalarTy.numBits]
  rw [Nat.mod_mod]

theorem segLen_eq (s : TcpProtoSpec.Segment) (sg : arrive.Seg)
    (hf : s.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (ht : sg.text.val = s.data.length) :
    s.segLen = sg.text.val + (if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn then 1 else 0) +
      (if (TcpProtoSpec.Flags.ofNat sg.flags.val).fin then 1 else 0) := by
  unfold TcpProtoSpec.Segment.segLen
  rw [hf, ht]

theorem ofNat32_add (a b : Nat) :
    UInt32.ofNat (a + b) = UInt32.ofNat a + UInt32.ofNat b := by
  apply UInt32.toNat.inj
  simp [UInt32.toNat_add, UInt32.toNat_ofNat]

/-! ## `arrive.reset_for` and `Tcp.write_reset` against `RstFormOk` and `ClosedOk` -/

theorem reset_for_spec (sg : arrive.Seg) (s : TcpProtoSpec.Segment)
    (hseq : s.header.seq = UInt32.ofNat sg.seq.val)
    (hf : s.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (ht : sg.text.val = s.data.length)
    (hlt : sg.text.val < 4294967296) :
    ∃ rep, arrive.reset_for sg = ok rep ∧
      (s.header.flags.rst = true → rep = .None) ∧
      (s.header.flags.rst = false → s.header.flags.ack = true → rep = .Reset sg.ack) ∧
      (s.header.flags.rst = false → s.header.flags.ack = false →
        ∃ a : U32, rep = .ResetAck a ∧ UInt32.ofNat a.val = s.header.seq + UInt32.ofNat s.segLen) := by
  unfold arrive.reset_for
  rw [has_rst, bind_ok, ← hf]
  cases hrst : s.header.flags.rst with
  | true =>
    simp only [↓reduceIte]
    refine ⟨.None, rfl, fun _ => rfl, ?_, ?_⟩ <;> simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [has_ack, bind_ok, ← hf]
    cases hackf : s.header.flags.ack with
    | true =>
      simp only [↓reduceIte]
      refine ⟨.Reset sg.ack, rfl, ?_, fun _ _ => rfl, ?_⟩ <;> simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
      obtain ⟨L, hL, hLv⟩ := ok_of_spec (segment_length_spec sg hlt)
      rw [hL, bind_ok]
      have hcast : (UScalar.cast UScalarTy.U64 sg.seq).val = sg.seq.val := by
        rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
        exact Nat.mod_eq_of_lt (by have := sg.seq.hBounds; simp at this; omega)
      have hadd_le : (UScalar.cast UScalarTy.U64 sg.seq).val + L.val ≤ UScalar.max .U64 := by
        rw [hcast, hLv]
        have hs := sg.seq.hBounds
        simp at hs
        have h1 : (if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true then 1 else 0) ≤ 1 := by
          split <;> omega
        have h2 : (if (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true then 1 else 0) ≤ 1 := by
          split <;> omega
        simp only [UScalar.max, UScalarTy.numBits]
        omega
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
        (UScalar.add_spec (x := UScalar.cast UScalarTy.U64 sg.seq) (y := L) hadd_le)
      rw [hi2, bind_ok]
      obtain ⟨i3, hi3, hi3v⟩ := seq_wire_spec i2
      rw [hi3, bind_ok]
      refine ⟨.ResetAck i3, rfl, by simp, by simp, fun _ _ => ⟨i3, rfl, ?_⟩⟩
      rw [hseq, segLen_eq s sg hf ht, ← hLv, ← ofNat32_add, ofNat32_eq]
      rw [hi3v, hi2v, hcast, Nat.mod_mod]

/-- Taking the front reset off a non-empty lawful owed arena always succeeds
and returns the element at `owed_start`. -/
theorem take_owed_spec {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s : Tcp M Bf Rn Rw Ow Ls) (hq : TcpLayerQueue.HostOk lw s) (hpos : 0 < s.owed_len.val) :
    ∃ o s', Tcp.take_owed mem s = ok (o, s') ∧
      o = (lw.view s.owed).val[s.owed_start.val]'hq.1 ∧
      TcpLayerQueue.HostOk lw s' := by
  obtain ⟨o, ho, hov⟩ := ok_of_spec (Slice.index_usize_spec (lw.view s.owed) s.owed_start hq.1)
  have h1 : s.owed_start.val + (1#usize).val ≤ UScalar.max .Usize := by
    have hc := (Slice.len (lw.view s.owed)).hBounds
    have hlt : s.owed_start.val < (Slice.len (lw.view s.owed)).val := hq.1
    have h1v : (1#usize : Usize).val = 1 := rfl
    simp only [UScalar.max]
    omega
  obtain ⟨a, ha⟩ : ∃ a, after s.owed_start (Slice.len (lw.view s.owed)) = ok a := by
    unfold after
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := 1#usize) h1)
    rw [hi, bind_ok]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := s.owed_len) (y := 1#usize) (by simp; omega))
  let dm := s.deferred_mask &&& ~~~DEFERRED_OWED
  let s' : Tcp M Bf Rn Rw Ow Ls :=
    { s with owed_start := a, owed_len := d, deferred_mask := dm,
             deferred_at := if dm = 0#u8 then seq.FAR else s.deferred_at }
  have htake : Tcp.take_owed mem s = ok (o, s') := by
    unfold Tcp.take_owed
    rw [lw.as_ref, bind_ok, ho, bind_ok]
    dsimp only
    rw [ha, bind_ok, hd, bind_ok]
    simp only [lift, bind_ok]
    split <;> simp [s', dm, *]
  have hq' := TcpLayerQueue.take_owed_queue lw s s' o hq htake
  exact ⟨o, s', htake, hov, hq'⟩

/-- `Tcp.write_reset` on a twenty-octet buffer always completes when the owed
arena is lawful and non-empty, and encodes the front reset `o` cleanly
(`TcpProtoSpec.Encodes`). -/
theorem write_reset_encodes {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s : Tcp M Bf Rn Rw Ow Ls) (out : Slice U8)
    (hq : TcpLayerQueue.HostOk lw s) (hpos : 0 < s.owed_len.val) (hout : out.length = 20)
    (hts : ((lw.view s.owed).val[s.owed_start.val]'hq.1).ts_present = false) :
    ∃ (s' : Tcp M Bf Rn Rw Ow Ls) (out' : Slice U8) (r : TcpProtoSpec.Segment),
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
      unfold Tcp.write_reset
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
theorem write_reset_rfc {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s : Tcp M Bf Rn Rw Ow Ls) (out : Slice U8) (sg : arrive.Seg) (s_in : TcpProtoSpec.Segment)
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
    ∃ (s' : Tcp M Bf Rn Rw Ow Ls) (out' : Slice U8) (r : TcpProtoSpec.Segment),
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
      rw [hfl, h3]; simp [arrive.RST]
    refine ⟨hsp.trans hports.1, hdp.trans hports.2, by rw [hfl']; rfl, by rw [hfl']; rfl,
      by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
    simp only [↓reduceIte]
    exact ⟨by rw [hfl']; rfl, by rw [hsq, h1, hack]⟩
  | false =>
    obtain ⟨a, e, ha_eq⟩ := hrf_noack hrst ha
    subst e
    obtain ⟨h1, h2, h3⟩ := howed
    have hfl' : r.header.flags = TcpProtoSpec.Flags.ofNat 20 := by
      rw [hfl, h3]; simp [arrive.RST, arrive.ACK, UScalar.val_or]
    refine ⟨hsp.trans hports.1, hdp.trans hports.2, by rw [hfl']; rfl, by rw [hfl']; rfl,
      by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [hfl']; rfl, by rw [hsq, h1]; rfl, by rw [hak, h2, ha_eq]⟩

/-- RFC 9293 section 3.10.7.1 (`ClosedOk`): for any non-ignored segment
`arr` (`discardsSyn arr = false`), `arrive.reset_for` answers `Reply.None`
for an incoming RST (giving `ClosedOk arr none`), and for any other segment
answers a reset whose `Tcp.write_reset` encoding `r` satisfies
`TcpProtoSpec.ClosedOk arr (some r)`. -/
theorem closed_rfc {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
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
      (rep ≠ .None → ∀ (s : Tcp M Bf Rn Rw Ow Ls) (out : Slice U8)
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
          ∃ (s' : Tcp M Bf Rn Rw Ow Ls) (out' : Slice U8) (r : TcpProtoSpec.Segment),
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

/-! ## `listen` against `ListenOk` (RFC 9293 section 3.10.7.2) -/

section ZeroSendMss

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8))
  (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
  (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem sat_sub_val (a b : U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub]
  have ha := a.hBounds
  simp only [UScalar.val, BitVec.toNat_ofNat] at *
  simp only [UScalarTy.numBits] at *
  omega

private theorem min64_val {a b m : U64} (h : seq.min64 a b = ok m) : m.val = min a.val b.val := by
  unfold seq.min64 at h
  by_cases hl : a < b
  · have hv : a.val < b.val := hl
    simp only [hl, ↓reduceIte] at h
    obtain rfl := ok_inj h; omega
  · have hv : ¬ (a.val < b.val) := hl
    simp only [hl, ↓reduceIte] at h
    obtain rfl := ok_inj h; omega

/-- `arm_idle` leaves the send state's cold half and the agreed values. -/
private theorem arm_idle_cold (x d : conn.Conn B E) (h : alive.Conn.arm_idle iR iM eR eM x = ok d) :
    d.send_cold = x.send_cold := by
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨s, _⟩, hs, h⟩ := bind_ok_inv h
  have hseq : s = x.state := by
    cases hx : x.state <;> simp only [hx] at hs <;> exact (Prod.mk.inj (ok_inj hs)).1.symm
  subst hseq
  simp only [uncurry_apply_pair] at h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]

/-- `start_sending` resets the path MSS and the prior active SYN offer. -/
private theorem start_sending_path_and_offer (x d : conn.Conn B E)
    (h : user.Conn.start_sending iR iM eR eM x = ok d) :
    d.send_cold.path_mss = seq.FAR ∧ d.send_cold.active_ts_offer = .Current := by
  unfold user.Conn.start_sending at h
  iterate 12 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨settled, settleRun, h⟩ := bind_ok_inv h
  obtain ⟨started, startRun, h⟩ := bind_ok_inv h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM started d h
  unfold alive.Conn.start_idle at startRun
  rw [arm_idle_cold iR iM eR eM _ _ startRun]
  unfold alive.Conn.settle_idle at settleRun
  simp only [lift, bind_ok] at settleRun
  split at settleRun <;> rw [← ok_inj settleRun] <;> simp [conn.Conn.send_cold, conn.SendCold.EMPTY]

/-- `seat_iss` leaves the Timestamps setting. -/
private theorem seat_iss_offer (x d : conn.Conn B E) (iss : U32)
    (h : user.Conn.seat_iss iR iM eR eM x iss = ok d) : d.offer_timestamps = x.offer_timestamps := by
  unfold user.Conn.seat_iss at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    rw [← ok_inj h]
  · rw [← ok_inj h]

/-- `arm_idle` leaves the Timestamps setting. -/
private theorem arm_idle_offer (x d : conn.Conn B E) (h : alive.Conn.arm_idle iR iM eR eM x = ok d) :
    d.offer_timestamps = x.offer_timestamps := by
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨s, _⟩, hs, h⟩ := bind_ok_inv h
  have hseq : s = x.state := by
    cases hx : x.state <;> simp only [hx] at hs <;> exact (Prod.mk.inj (ok_inj hs)).1.symm
  subst hseq
  simp only [uncurry_apply_pair] at h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]

/-- `start_sending` leaves the Timestamps setting. -/
private theorem start_sending_offer (x d : conn.Conn B E)
    (h : user.Conn.start_sending iR iM eR eM x = ok d) : d.offer_timestamps = x.offer_timestamps := by
  unfold user.Conn.start_sending at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  iterate 11 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨settled, settleRun, h⟩ := bind_ok_inv h
  obtain ⟨started, startRun, h⟩ := bind_ok_inv h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM started d h
  unfold alive.Conn.start_idle at startRun
  rw [arm_idle_offer iR iM eR eM _ _ startRun]
  unfold alive.Conn.settle_idle at settleRun
  simp only [lift, bind_ok] at settleRun
  have unchanged := seat_iss_offer iR iM eR eM _ _ _ hs1
  split at settleRun <;> (rw [← ok_inj settleRun]; exact unchanged)

/-- RFC 9293 section 3.7.1 on `send_mss_for`: with a path MSS above the
twelve octets of the Timestamps option, Eff.snd.MSS is zero only for an MSS
option of 0, or of at most 12 when this end offers Timestamps and the segment
carries them. -/
theorem send_mss_for_zero (c : conn.Conn B E) (mss : Option U16) (b : Bool) (v : U64)
    (h : arrive.Conn.send_mss_for iR iM eR eM c mss b = ok v)
    (hpath : 12 < c.incarnation.send_cold.path_mss.val) (hzero : v.val = 0) :
    ∃ m : U16, mss = some m ∧
      (m.val = 0 ∨ (m.val ≤ 12 ∧ connSynTimestampOffer c = true ∧ b = true)) := by
  have hv := TcpLayerTier1.send_mss_for_val iR iM eR eM c mss b v h
  have hown : 12 < TcpLayerTier1.ownMss c.incarnation.ends.network := by
    cases c.incarnation.ends.network <;> simp [TcpLayerTier1.ownMss, conn.MSS_V4, conn.MSS_V6]
  cases mss with
  | none =>
    exfalso
    have hdef : 12 < TcpLayerTier1.peerSendMss c.incarnation.ends.network none := by
      cases c.incarnation.ends.network <;>
        simp [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4, conn.DEFAULT_MSS_V6]
    split at hv <;> omega
  | some m =>
    refine ⟨m, rfl, ?_⟩
    have hm : TcpLayerTier1.peerSendMss c.incarnation.ends.network (some m) = m.val := rfl
    rw [hm] at hv
    by_cases hc : (connSynTimestampOffer c && b) = true
    · simp only [hc, ↓reduceIte] at hv
      right
      simp only [Bool.and_eq_true] at hc
      exact ⟨by omega, hc.1, hc.2⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hv
      left; omega

/-- `accept_syn` agrees a send MSS of zero only for a SYN whose MSS option is
0, or at most 12 when the row offers Timestamps and the SYN carries them (RFC
9293 section 3.7.1); the path MSS it starts from is `FAR`. -/
theorem accept_syn_zero (row row1 : conn.Conn B E) (mss : Option U16) (window_scale : Option U8)
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (sg : arrive.Seg) (ends : conn.Ends)
    (now : U64)
    (h : user.Conn.accept_syn iR iM eR eM row mss window_scale sack_permitted sg ends now = ok row1)
    (hzero : row1.agreed.send_mss = 0#u64) :
    ∃ m : U16, mss = some m ∧
      (m.val = 0 ∨ (m.val ≤ 12 ∧ row.offer_timestamps = true ∧ sg.stamps.isSome = true)) := by
  unfold user.Conn.accept_syn at h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  iterate 5 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rename_i a ha
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
  obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ hs3
  obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result iR iM eR eM _ _ hs4
  have ha_mss : a.send_mss = s2.agreed.send_mss := by
    split at ha <;> obtain rfl := ok_inj ha <;> rfl
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp only [seq.FAR, core.num.U64.MAX, UScalar.val]; decide
  have hmss := (TcpLayerTier1.agree_parts iR iM eR eM _ _ _ _ _ _ s2 hs2).1
  have hoff := start_sending_offer iR iM eR eM _ _ hs1
  obtain ⟨hpath, hsnap⟩ := start_sending_path_and_offer iR iM eR eM _ _ hs1
  obtain ⟨m, hm, hmv⟩ := send_mss_for_zero iR iM eR eM _ mss _ _ hmss
    (by show 12 < s1.send_cold.path_mss.val; rw [hpath, hfar]; omega)
    (by have hz : (0#u64 : U64).val = 0 := rfl; rw [← ha_mss, ← hz, ← hzero])
  refine ⟨m, hm, ?_⟩
  rcases hmv with h0 | ⟨h12, ho, hst⟩
  · exact Or.inl h0
  · have hrow : connSynTimestampOffer s1 = true := ho
    unfold connSynTimestampOffer at hrow
    rw [hsnap, hoff] at hrow
    exact Or.inr ⟨h12, hrow, hst⟩

/-- The MSS option the decoder takes from a segment is one of its MSS options,
and it takes a Timestamps option only from a segment that carries one
(`TcpSegmentRfc.Rep`, `seg_of`). -/
theorem decoded_mss_ts (d : fictionet_proto_tcp.segment.Decoded) (s : TcpProtoSpec.Segment)
    (len : Usize) (sg : arrive.Seg) (hrep : TcpSegmentRfc.Rep d.options s.options)
    (hsg : arrive.seg_of d len = ok sg) :
    (∀ m : U16, d.options.mss = some m → m.val ∈ s.mssValues) ∧
    (sg.stamps.isSome = true → s.tsValues ≠ []) := by
  obtain ⟨-, -, -, -, -, -, -, hst⟩ := TcpLayerArrive.seg_of_facts d len sg hsg
  refine ⟨fun m hm => ?_, fun hs => ?_⟩
  · have h := hrep.mss
    rw [hm] at h
    have hmem := List.mem_of_mem_head? h.symm
    exact hmem
  · rw [hst] at hs
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (by simpa using hs)
    have h := hrep.ts
    rw [ht] at h
    have hmem := List.mem_of_mem_head? h.symm
    exact List.ne_nil_of_mem hmem

/-- An effective send MSS of zero from `send_mss_for` on the decoder's MSS
and Timestamps options is the spec's `noSendRoom` for the segment the decoder
read, with Timestamps counted when this end's offer is `ourTs`'s (RFC 9293
section 3.7.1). -/
theorem noSendRoom_of_send_mss_zero (c : conn.Conn B E) (d : fictionet_proto_tcp.segment.Decoded)
    (s : TcpProtoSpec.Segment) (len : Usize) (sg : arrive.Seg) (ourTs : Bool) (v : U64)
    (hrep : TcpSegmentRfc.Rep d.options s.options) (hsg : arrive.seg_of d len = ok sg)
    (h : arrive.Conn.send_mss_for iR iM eR eM c d.options.mss sg.stamps.isSome = ok v)
    (hpath : 12 < c.incarnation.send_cold.path_mss.val) (hzero : v.val = 0)
    (hours : connSynTimestampOffer c = true → ourTs = true) :
    TcpProtoSpec.noSendRoom (TcpProtoSpec.tsUsedWith ourTs s) s = true := by
  obtain ⟨hmss, hts⟩ := decoded_mss_ts d s len sg hrep hsg
  obtain ⟨m, hm, hmv⟩ := send_mss_for_zero iR iM eR eM c _ _ v h hpath hzero
  unfold TcpProtoSpec.noSendRoom
  refine List.any_eq_true.mpr ⟨m.val, hmss m hm, decide_eq_true ?_⟩
  unfold TcpProtoSpec.synHdrSize TcpProtoSpec.tsUsedWith
  rcases hmv with h0 | ⟨h12, hoff, hst⟩
  · split <;> omega
  · have hne := hts hst
    have hemp : s.tsValues.isEmpty = false := by
      cases hl : s.tsValues with
      | nil => exact absurd hl hne
      | cons _ _ => rfl
    rw [hemp, hours hoff]; simp only [Bool.not_false, Bool.and_self, ↓reduceIte]; omega

end ZeroSendMss

/-- RFC 9293 section 3.10.7.2 (`ListenOk`): for any non-ignored segment
`arr` (`discardsSyn arr = false`), `fictionet_layer_tcp.listen` on a row in
LISTEN:
* ignores an incoming RST (`ListenOk arr .ignore`, row unchanged);
* answers an ACK (without RST) with `Reply.Reset seg.ack` (row unchanged),
  so any `RstFormOk` reset it builds meets `ListenOk arr (.reply r)`;
* takes a SYN (without RST or ACK) into `State.SynReceived` (`ListenOk arr .opens`),
  except, by the named rule of `TcpProtoSpec.noSendRoom` (RFC 9293 section
  3.7.1), a SYN whose effective send MSS would be zero: that one is answered
  with the reset of `arrive.reset_for`, which `ListenOk arr (.reply r)` allows;
* ignores any other segment (`ListenOk arr .ignore`, row unchanged).
The listener's setting `tsForNew` of `ListenOk` is the row's: it offers
Timestamps (`offer_timestamps`). `arr.segment` is the segment the decoder read
(`hhdr`, `hrep`: what `decode_received` gives, `TcpLayerCalls`), and `sg` its
fields (`seg_of`). -/
theorem listen_rfc {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E)
    (key : Array U8 32#usize)
    (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (arr : TcpProtoSpec.Arrival) (rep : arrive.Reply) (row' : conn.Conn B E) (len : Usize)
    (admitted : TcpProtoSpec.Lookup.discardsIngress arr = false)
    (hhdr : ({
      srcPort := UInt16.ofNat d.fields.source_port.val,
      dstPort := UInt16.ofNat d.fields.destination_port.val,
      seq := UInt32.ofNat d.fields.sequence.val, ack := UInt32.ofNat d.fields.acknowledgment.val,
      dataOffset := d.fields.data_offset.val, reserved := d.fields.reserved.val,
      flags := TcpProtoSpec.Flags.ofNat d.fields.flags.val, window := UInt16.ofNat d.fields.window.val,
      checksum := UInt16.ofNat d.fields.checksum.val,
      urgent := UInt16.ofNat d.fields.urgent.val } : TcpProtoSpec.Header) = arr.segment.header)
    (optionsRead : d.options.mss.map (·.val) = arr.segment.mssValues.head? ∧
      d.options.window_scale.map (·.val) = arr.segment.wsValues.head? ∧
      d.options.timestamps.map (fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)) =
        arr.segment.tsValues.head? ∧
      (match d.options.sack_permitted with | .Yes => true | .No => false) = arr.segment.hasSackPermitted ∧
      d.options.sack_len.val ≤ 4 ∧
      ((d.options.sack.val.take d.options.sack_len.val).map (fun block =>
        (⟨UInt32.ofNat block.left.val, UInt32.ofNat block.right.val⟩ : TcpProtoSpec.SackBlock))) =
        arr.segment.sackValues.flatten)
    (hsg : arrive.seg_of d len = ok sg)
    (h : fictionet_layer_tcp.listen iR iM eR eM row key d.options.mss d.options.window_scale
      d.options.sack_permitted sg ends now = ok (rep, row')) :
    (arr.segment.header.flags.rst = true →
      rep = .None ∧ row' = row ∧ TcpProtoSpec.ListenOk row.settings.offer_timestamps arr .ignore) ∧
    (arr.segment.header.flags.rst = false → arr.segment.header.flags.ack = true →
      rep = .Reset sg.ack ∧ row' = row ∧
        ∀ r, TcpProtoSpec.RstFormOk arr.segment r →
          TcpProtoSpec.ListenOk row.settings.offer_timestamps arr (.reply r)) ∧
    (arr.segment.header.flags.rst = false → arr.segment.header.flags.ack = false →
      arr.segment.header.flags.syn = true →
      (rep = .None ∧ row'.incarnation.state = .SynReceived ∧ TcpProtoSpec.ListenOk row.settings.offer_timestamps arr .opens) ∨
      (arrive.reset_for sg = ok rep ∧
        ∀ r, TcpProtoSpec.RstFormOk arr.segment r →
          TcpProtoSpec.ListenOk row.settings.offer_timestamps arr (.reply r))) ∧
    (arr.segment.header.flags.rst = false → arr.segment.header.flags.ack = false →
      arr.segment.header.flags.syn = false →
      rep = .None ∧ row' = row ∧ TcpProtoSpec.ListenOk row.settings.offer_timestamps arr .ignore) := by
  obtain ⟨group, hdisc⟩ := Bool.or_eq_false_iff.mp admitted
  have hf : arr.segment.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := by
    rw [← hhdr, (TcpLayerArrive.seg_of_facts d len sg hsg).2.2.1]
  obtain ⟨mss, ws, stamps, permitted, sackLength, sack⟩ := optionsRead
  have hrep : TcpSegmentRfc.Rep d.options arr.segment.options := ⟨mss, ws, stamps, permitted, sackLength, sack⟩
  obtain ⟨hmss, hts⟩ := decoded_mss_ts d arr.segment len sg hrep hsg
  unfold fictionet_layer_tcp.listen at h
  rw [has_rst, bind_ok, ← hf] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hr
    rw [hr] at h
    simp only [↓reduceIte] at h
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨e1.symm, e2.symm, Or.inr (Or.inr (Or.inl hr))⟩
  · intro hr ha
    rw [hr] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [has_ack, bind_ok, ← hf, ha] at h
    simp only [↓reduceIte] at h
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨e1.symm, e2.symm, fun r hok => ⟨hdisc, group, hr, Or.inl ha, hok⟩⟩
  · intro hr ha hs
    rw [hr] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [has_ack, bind_ok, ← hf, ha] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [has_syn, bind_ok, ← hf, hs] at h
    simp only [↓reduceIte] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨row1, hacc, h⟩ := bind_ok_inv h
    split at h
    · -- The effective send MSS is zero: the SYN is answered with a reset.
      rename_i hzero
      right
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨r0, hr0, h⟩ := bind_ok_inv h
      obtain ⟨e1, -⟩ := Prod.mk.inj (ok_inj h)
      refine ⟨by rw [hr0, e1], fun r hok => ⟨hdisc, group, hr, Or.inr ⟨hs, ?_⟩, hok⟩⟩
      obtain ⟨m, hm, hmv⟩ := accept_syn_zero iR iM eR eM _ _ _ _ _ _ _ _ hacc hzero
      unfold TcpProtoSpec.noSendRoom
      refine List.any_eq_true.mpr ⟨m.val, hmss m hm, decide_eq_true ?_⟩
      unfold TcpProtoSpec.synHdrSize TcpProtoSpec.tsUsedWith
      rcases hmv with h0 | ⟨h12, hoff, hst⟩
      · split <;> omega
      · have hne := hts hst
        have hemp : arr.segment.tsValues.isEmpty = false := by
          cases hl : arr.segment.tsValues with
          | nil => exact absurd hl hne
          | cons _ _ => rfl
        change row.settings.offer_timestamps = true at hoff
        rw [hemp, hoff]; simp only [Bool.not_false, Bool.and_self, ↓reduceIte]; omega
    · left
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
      have hst : row1.state = .SynReceived := by
        unfold user.Conn.accept_syn at hacc
        iterate 18 (obtain ⟨_, _, hacc⟩ := bind_ok_inv hacc)
        obtain ⟨r3, hr3, hacc⟩ := bind_ok_inv hacc
        obtain ⟨r4, hr4, hacc⟩ := bind_ok_inv hacc
        rw [← ok_inj hacc]
        have hr3_st : r3.state = .SynReceived := by
          obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ _ _ hr3
          rfl
        obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result _ _ _ _ _ _ hr4
        exact hr3_st
      exact ⟨e1.symm, by rw [← e2]; exact hst, ⟨hdisc, group, hr, ha, hs⟩⟩
  · intro hr ha hs
    rw [hr] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [has_ack, bind_ok, ← hf, ha] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [has_syn, bind_ok, ← hf, hs] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨e1.symm, e2.symm, Or.inr (Or.inr (Or.inr ⟨hr, ha, hs⟩))⟩

/-! ## `Tcp.find` against `Lookup.Dispatch` -/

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

theorem find_loop_spec {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (t : Rw) (rs : List (Option (conn.Conn Bf Rn))) (ends : conn.Ends) (count : Usize)
    (hcnt : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row t i = ok (rs[i.val]?.join))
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
    unfold Tcp.find_loop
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
    unfold Tcp.find_loop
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
theorem find_dispatch_rfc {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (s : Tcp M Bf Rn Rw Ow Ls) (rs : List (Option (conn.Conn Bf Rn))) (ends : conn.Ends)
    (arr : TcpProtoSpec.Arrival) (hkept : TcpProtoSpec.Lookup.discardsIngress arr = false) (count : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (rs[i.val]?.join)) :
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
    unfold Tcp.find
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
#print axioms listen_rfc
#print axioms find_dispatch_rfc

end TcpLayerDispatch
