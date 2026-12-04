import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataKept TcpLayerTopDataTake
open TcpLayerTopRecoverable

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArrivePrep

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerAcceptable (ok_of_spec)

private theorem within_spec (p : Slice U8) (start «end» : Usize) :
    ∃ s, fictionet_interface_datagrams.within p start «end» = ok s ∧
      s.val = if start.val ≤ «end».val ∧ «end».val ≤ p.val.length then
        p.val.slice start.val «end».val else [] := by
  unfold fictionet_interface_datagrams.within
  cases hc : ((start > «end») || («end» > Slice.len p)) with
  | true =>
    simp only [hc, ↓reduceIte]
    obtain ⟨s, hs, hsv, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize } p (by simp))
    have hnot : ¬ (start.val ≤ «end».val ∧ «end».val ≤ p.val.length) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      rintro ⟨h1, h2⟩
      rcases hc with hlt | hlt
      · have : «end».val < start.val := hlt; omega
      · have : (Slice.len p).val < «end».val := hlt; rw [Slice.len_val] at this; simp [Slice.length] at this; omega
    exact ⟨s, hs, by simp [hnot, hsv, List.slice]⟩
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc
    have h1 : start.val ≤ «end».val := by
      have := hc.1; change ¬ «end».val < start.val at this; omega
    have h2 : «end».val ≤ p.val.length := by
      have := hc.2; change ¬ (Slice.len p).val < «end».val at this
      rw [Slice.len_val] at this; simpa [Slice.length] using (Nat.le_of_not_lt this)
    obtain ⟨s, hs, hsv, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := start, «end» := «end» }
        p h1 (by simpa [Slice.length] using h2))
    exact ⟨s, hs, by simp [h1, h2, hsv]⟩

theorem dg_datagram_spec (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ s, fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok s ∧
      s.val = if d.start.val ≤ d.end.val ∧ d.end.val ≤ d.packet.val.length then
        d.packet.val.slice d.start.val d.end.val else [] := by
  unfold fictionet_interface_datagrams.DatagramSharedASliceU8.datagram
  simp only [lift, bind_ok]
  have hcast : ∀ x : U32, (UScalar.cast .Usize x).val = x.val := fun x => by
    rw [UScalar.cast_val_eq]
    have hx := x.hBounds
    rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h] at hx ⊢; try omega)
  obtain ⟨s, hs, hsv⟩ := within_spec d.packet (UScalar.cast .Usize d.start) (UScalar.cast .Usize d.end)
  rw [hcast, hcast] at hsv
  exact ⟨s, hs, hsv⟩

/-! ## `Tcp.find_for` on an open data row implies `row.ends = ends` -/

private theorem matches_peer_open_iff {Bf Rn : Type}
    (row : conn.Conn Bf Rn) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (ends : conn.Ends) (hends : ends_of net sp dp = ok ends)
    (hopen : IsOpenDataState row.state) :
    ∃ m, matches_peer row net sp dp = ok m ∧
      (m = Match.Connection ↔ row.ends = ends) ∧ m ≠ Match.Listener := by
  unfold matches_peer
  have hlp_e : ends.local_port = dp := by
    unfold ends_of at hends
    cases net <;> simp only [bind_ok] at hends <;> cases ok_inj hends <;> rfl
  have hrp_e : ends.remote_port = sp := by
    unfold ends_of at hends
    cases net <;> simp only [bind_ok] at hends <;> cases ok_inj hends <;> rfl
  cases hst : row.incarnation.state <;>
    try (simp [IsOpenDataState, show row.state = _ from hst] at hopen)
  all_goals
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    by_cases hports : ((row.ends.local_port != dp) || (row.ends.remote_port != sp)) = true
    · simp only [hports, ↓reduceIte]
      refine ⟨.No, rfl, ⟨(fun h => by cases h), fun heq => ?_⟩, (fun h => by cases h)⟩
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hports
      rw [heq, hlp_e, hrp_e] at hports
      rcases hports with h | h <;> exact False.elim (h rfl)
    · simp only [hports, Bool.false_eq_true, ↓reduceIte]
      rw [Bool.not_eq_true] at hports
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hports
      cases hre : row.ends.network with
      | V4 rs rd =>
        cases hne : net with
        | V4 ns nd =>
          simp only [hne, ends_of] at hends; obtain rfl := ok_inj hends
          dsimp only
          by_cases haddr : (decide (rs = nd) && decide (rd = ns)) = true
          · simp only [haddr, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at haddr
            refine ⟨.Connection, rfl, ⟨(fun _ => ?_), (fun _ => rfl)⟩, (fun h => by cases h)⟩
            cases hre_s : row.ends with
            | mk rn rlp rrp =>
              simp only [hre_s] at hre hports
              simp only [hre, hports.1, hports.2, haddr.1, haddr.2]
          · simp only [haddr, Bool.false_eq_true, ↓reduceIte]
            refine ⟨.No, rfl, ⟨(fun h => by cases h), fun heq => ?_⟩, (fun h => by cases h)⟩
            have hn := congrArg conn.Ends.network heq
            rw [hre] at hn; cases hn
            simp at haddr
        | V6 ns nd =>
          simp only [hne, ends_of] at hends; obtain rfl := ok_inj hends
          refine ⟨.No, rfl, ⟨(fun h => by cases h), fun heq => ?_⟩, (fun h => by cases h)⟩
          have hn := congrArg conn.Ends.network heq; rw [hre] at hn; cases hn
      | V6 rs rd =>
        cases hne : net with
        | V4 ns nd =>
          simp only [hne, ends_of] at hends; obtain rfl := ok_inj hends
          refine ⟨.No, rfl, ⟨(fun h => by cases h), fun heq => ?_⟩, (fun h => by cases h)⟩
          have hn := congrArg conn.Ends.network heq; rw [hre] at hn; cases hn
        | V6 ns nd =>
          simp only [hne, ends_of] at hends; obtain rfl := ok_inj hends
          dsimp only
          by_cases haddr : (decide (rs = nd) && decide (rd = ns)) = true
          · simp only [haddr, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at haddr
            refine ⟨.Connection, rfl, ⟨(fun _ => ?_), (fun _ => rfl)⟩, (fun h => by cases h)⟩
            cases hre_s : row.ends with
            | mk rn rlp rrp =>
              simp only [hre_s] at hre hports
              simp only [hre, hports.1, hports.2, haddr.1, haddr.2]
          · simp only [haddr, Bool.false_eq_true, ↓reduceIte]
            refine ⟨.No, rfl, ⟨(fun h => by cases h), fun heq => ?_⟩, (fun h => by cases h)⟩
            have hn := congrArg conn.Ends.network heq
            rw [hre] at hn; cases hn
            simp at haddr

private theorem find_for_loop_some_open {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (t : Rw)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (count : Usize)
    (at_ : Usize) (row : conn.Conn Bf Rn) (ends : conn.Ends)
    (hends : ends_of net sp dp = ok ends)
    (hrow_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row t at_ = ok (some row))
    (hopen : IsOpenDataState row.state) :
    ∀ (fuel : Nat) (listener cur : Usize), count.val - cur.val ≤ fuel →
      (listener ≠ count → listener ≠ at_) →
      Tcp.find_for_loop mem t net sp dp count listener cur = ok (some at_) →
      row.ends = ends
  | 0, listener, cur, hfuel, hne_l, hloop => by
    unfold Tcp.find_for_loop at hloop
    have hge : ¬ (cur < count) := fun hlt => by have : cur.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at hloop
    by_cases hl : listener < count
    · simp only [hl, ↓reduceIte] at hloop
      have heq := Option.some.inj (ok_inj hloop)
      exact absurd heq (hne_l (fun hc => by subst hc; exact Nat.lt_irrefl _ hl))
    · simp only [hl, ↓reduceIte] at hloop; cases ok_inj hloop
  | fuel + 1, listener, cur, hfuel, hne_l, hloop => by
    unfold Tcp.find_for_loop at hloop
    by_cases hlt : cur < count
    · simp only [hlt, ↓reduceIte] at hloop
      obtain ⟨o, ho, hloop⟩ := bind_ok_inv hloop
      cases o with
      | none =>
        obtain ⟨cur1, hcur1, hloop⟩ := bind_ok_inv hloop
        have hcur1v := TcpLayerArrive.add_ok cur 1#usize cur1 hcur1
        exact find_for_loop_some_open mem t net sp dp count at_ row ends hends hrow_at hopen
          fuel listener cur1 (by simp at hcur1v; omega) hne_l hloop
      | some r0 =>
        obtain ⟨m, hm, hloop⟩ := bind_ok_inv hloop
        cases m with
        | Connection =>
          have heq := Option.some.inj (ok_inj hloop)
          subst heq
          rw [hrow_at] at ho
          obtain rfl := Option.some.inj (ok_inj ho)
          obtain ⟨m', hm', hiff, -⟩ := matches_peer_open_iff row net sp dp ends hends hopen
          rw [hm'] at hm; obtain rfl := ok_inj hm
          exact hiff.mp rfl
        | Listener =>
          have hcur_ne : cur ≠ at_ := by
            intro heq; subst heq
            rw [hrow_at] at ho; obtain rfl := Option.some.inj (ok_inj ho)
            obtain ⟨m', hm', -, hneL⟩ := matches_peer_open_iff row net sp dp ends hends hopen
            rw [hm'] at hm; exact hneL (ok_inj hm)
          obtain ⟨listener1, hlist1, hloop⟩ := bind_ok_inv hloop
          obtain ⟨cur1, hcur1, hloop⟩ := bind_ok_inv hloop
          have hcur1v := TcpLayerArrive.add_ok cur 1#usize cur1 hcur1
          have hne_l1 : listener1 ≠ count → listener1 ≠ at_ := by
            by_cases hlc : listener = count
            · simp only [hlc, ↓reduceIte] at hlist1
              obtain rfl := ok_inj hlist1; exact fun _ => hcur_ne
            · simp only [hlc, ↓reduceIte] at hlist1
              obtain rfl := ok_inj hlist1; exact hne_l
          exact find_for_loop_some_open mem t net sp dp count at_ row ends hends hrow_at hopen
            fuel listener1 cur1 (by simp at hcur1v; omega) hne_l1 hloop
        | No =>
          obtain ⟨cur1, hcur1, hloop⟩ := bind_ok_inv hloop
          have hcur1v := TcpLayerArrive.add_ok cur 1#usize cur1 hcur1
          exact find_for_loop_some_open mem t net sp dp count at_ row ends hends hrow_at hopen
            fuel listener cur1 (by simp at hcur1v; omega) hne_l hloop
    · simp only [hlt, ↓reduceIte] at hloop
      by_cases hl : listener < count
      · simp only [hl, ↓reduceIte] at hloop
        have heq := Option.some.inj (ok_inj hloop)
        exact absurd heq (hne_l (fun hc => by subst hc; exact Nat.lt_irrefl _ hl))
      · simp only [hl, ↓reduceIte] at hloop; cases ok_inj hloop

theorem find_for_some_open_ends {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hfind : Tcp.find_for mem s net sp dp = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hopen : IsOpenDataState row.state) :
    ∃ ends, ends_of net sp dp = ok ends ∧ row.ends = ends := by
  obtain ⟨ends, hends, -, -⟩ := ends_of_spec net sp dp
  obtain ⟨n, hcnt, _, hrow_at⟩ := hslot
  unfold Tcp.find_for at hfind
  rw [hcnt, bind_ok] at hfind
  exact ⟨ends, hends, find_for_loop_some_open mem s.rows net sp dp n at_ row ends hends
    hrow_at hopen n.val n 0#usize (by simp) (fun h => absurd rfl h) hfind⟩

/-! ## Fast-path checksum equivalence (`chk = 0#u16` whenever `segment.decode = ok (.Ok decoded)`) -/

private theorem nat_be32_expand (a b c d : Nat) :
    ((a * 256 + b) * 256 + c) * 256 + d =
      a * 16777216 + b * 65536 + c * 256 + d := by omega

private theorem nat_be32_split (a b c d : Nat) :
    a * 16777216 + b * 65536 + c * 256 + d =
      65535 * (a * 256 + b) + (a * 256 + b + (c * 256 + d)) := by omega

private theorem be32_mod_words16 (bytes : Slice U8) (at' : Usize) (k : Nat) (hk : at'.val = k)
    (hlt : k + 4 ≤ bytes.length)
    (w : U32) (hw : be32 bytes at' = ok w) :
    w.val = bytes.val[k]!.val * 16777216 + bytes.val[k + 1]!.val * 65536 +
            bytes.val[k + 2]!.val * 256 + bytes.val[k + 3]!.val ∧
    w.val % 65535 =
      (bytes.val[k]!.val * 256 + bytes.val[k + 1]!.val +
        (bytes.val[k + 2]!.val * 256 + bytes.val[k + 3]!.val)) % 65535 := by
  have hbe : fictionet_proto_tcp.segment.be32 bytes at' = ok w := hw
  obtain ⟨w', hw', hwv⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes at' (by rw [hk]; exact hlt))
  rw [hbe] at hw'; obtain rfl := ok_inj hw'
  rw [hk, nat_be32_expand] at hwv
  refine ⟨hwv, ?_⟩
  rw [hwv, nat_be32_split, Nat.mul_add_mod_self_left]

private theorem pseudo_const_flip (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (ends : conn.Ends) (hends : ends_of net sp dp = ok ends) :
    fictionet_proto_tcp.segment.pseudo_const ends.network =
      fictionet_proto_tcp.segment.pseudo_const net := by
  cases net with
  | V4 s d =>
    unfold ends_of at hends; obtain rfl := ok_inj hends
    unfold fictionet_proto_tcp.segment.pseudo_const
    simp only [lift, bind_ok]
    have hs : (UScalar.cast UScalarTy.U64 s).val < 4294967296 := by
      rw [UScalar.cast_val_eq]; have := s.hBounds; simp at this ⊢; omega
    have hd : (UScalar.cast UScalarTy.U64 d).val < 4294967296 := by
      rw [UScalar.cast_val_eq]; have := d.hBounds; simp at this ⊢; omega
    obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast UScalarTy.U64 d)
      (y := UScalar.cast UScalarTy.U64 s) (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast UScalarTy.U64 s)
      (y := UScalar.cast UScalarTy.U64 d) (by scalar_tac))
    have hab : a = b := UScalar.eq_of_val_eq (by omega)
    rw [ha, hb, hab]
  | V6 s d =>
    unfold ends_of at hends; obtain rfl := ok_inj hends
    unfold fictionet_proto_tcp.segment.pseudo_const
    dsimp only
    obtain ⟨qs, hqs, -, hqsl⟩ := ok_of_spec (TcpSegmentRfc.quads_spec s)
    obtain ⟨qd, hqd, -, hqdl⟩ := ok_of_spec (TcpSegmentRfc.quads_spec d)
    simp only [hqs, hqd, bind_ok]
    obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.add_spec (x := qd) (y := qs) (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.add_spec (x := qs) (y := qd) (by scalar_tac))
    have hab : a = b := UScalar.eq_of_val_eq (by omega)
    rw [ha, hb, hab]

theorem holds_value_zero_of_decode (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded))
    (sum : fictionet_codec.checksum.Internet) (v : U16)
    (hh : CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val))
    (hv : fictionet_codec.checksum.Internet.value sum = ok v) :
    v = 0#u16 := by
  obtain ⟨r_dec, hr_dec, hmatch⟩ := TcpSegmentRfc.decode_rfc net bytes
  rw [hdec] at hr_dec; obtain rfl := ok_inj hr_dec
  have hck_true : 20 ≤ bytes.length ∧
      bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ∧
      TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true := by
    have hsp_ok : ∃ seg, TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = .ok seg := by
      cases net <;>
        (dsimp only [TcpSegmentRfc.netOf, TcpSegmentRfc.tb] at hmatch ⊢;
         cases hsp : TcpProtoSpec.decode _ (bytes.val.map fun b : U8 => UInt8.ofNat b.val) with
         | error _ => rw [hsp] at hmatch; exact False.elim hmatch
         | ok seg => exact ⟨seg, rfl⟩)
    obtain ⟨seg, hsp⟩ := hsp_ok
    unfold TcpProtoSpec.decode at hsp
    have hlen : (TcpSegmentRfc.tb bytes.val).length = bytes.length := by simp [TcpSegmentRfc.tb, Slice.length]
    by_cases h1 : (TcpSegmentRfc.tb bytes.val).length < TcpProtoSpec.fixedHeaderLen
    · simp only [h1, ↓reduceIte] at hsp; cases hsp
    simp only [h1, ↓reduceIte] at hsp
    by_cases h2 : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) < (TcpSegmentRfc.tb bytes.val).length
    · simp only [h2, ↓reduceIte] at hsp; cases hsp
    simp only [h2, ↓reduceIte] at hsp
    by_cases h3 : (TcpProtoSpec.parseHeader (TcpSegmentRfc.tb bytes.val)).dataOffset < 5
    · simp only [h3, ↓reduceIte] at hsp; cases hsp
    simp only [h3, ↓reduceIte] at hsp
    by_cases h4 : (TcpSegmentRfc.tb bytes.val).length < 4 * (TcpProtoSpec.parseHeader (TcpSegmentRfc.tb bytes.val)).dataOffset
    · simp only [h4, ↓reduceIte] at hsp; cases hsp
    simp only [h4, ↓reduceIte] at hsp
    cases hck : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) with
    | false => simp only [hck, Bool.not_false, ↓reduceIte] at hsp; cases hsp
    | true => exact ⟨by simp [TcpProtoSpec.fixedHeaderLen, hlen] at h1; omega, by omega, rfl⟩
  obtain ⟨h20, hmax, hck⟩ := hck_true
  obtain ⟨b, hb, hbeq⟩ := ok_of_spec (TcpSegmentRfc.checksum_ok_spec net bytes h20 hmax)
  have hmx : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ≤ 65535 := by
    cases net <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  unfold fictionet_proto_tcp.segment.checksum_ok at hb
  dsimp only at hb
  obtain ⟨p, hp, hp_mod, hp_ge, hp_wge, -⟩ := ok_of_spec
    (TcpSegmentRfc.pseudo_sum_spec net (Slice.len bytes) (by simp only [Slice.len_val]; omega))
  rw [hp, bind_ok] at hb
  simp only [Slice.len_val] at hp_mod hp_wge
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (CodecMeaning.internet_spec bytes)
  rw [hc, bind_ok] at hb
  simp only [lift, bind_ok] at hb
  obtain ⟨tot, htot, hb⟩ := bind_ok_inv hb
  obtain ⟨st, hst, hb⟩ := bind_ok_inv hb
  obtain ⟨v', hv', hb⟩ := bind_ok_inv hb
  have hbe : b = decide (v' = 0#u16) := (ok_inj hb).symm
  have hnot : (~~~c).val = 65535 - c.val := by
    show (~~~c.bv).toNat = _; rw [BitVec.toNat_not]; rfl
  have hfrom := core.convert.num.FromU64U16.from_val_eq (~~~c)
  have hos : Wire.onesSum bytes.val = Wire.foldCarries (Wire.words16 bytes.val).sum := rfl
  have hos1 := Wire.foldCarries_lt (Wire.words16 bytes.val).sum
  have hic : Wire.internetChecksum bytes.val = 65535 - Wire.onesSum bytes.val := rfl
  have htotv : tot.val = p.val + Wire.foldCarries (Wire.words16 bytes.val).sum := by
    rw [TcpLayerArrive.add_ok _ _ _ htot, hfrom, hnot, hcv, hic, hos]; omega
  have hfc_mod := TcpSegmentRfc.foldCarries_mod65535 (Wire.words16 bytes.val).sum
  have hmod : tot.val % 65535 =
      (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val)).sum % 65535 := by
    rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _), htotv,
      Nat.add_mod, hp_mod, hfc_mod, ← Nat.add_mod]
  have hsum_pos : 0 < (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val)).sum := by
    rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _)]; omega
  have htot_ge : 6 ≤ tot.val := by omega
  obtain ⟨st', hst', hodd', hstv'⟩ := ok_of_spec (CodecMeaning.of_total_spec tot)
  rw [hst] at hst'; obtain rfl := ok_inj hst'
  obtain ⟨v1, hv1, hv1v⟩ := ok_of_spec (CodecMeaning.value_spec st)
  rw [hv'] at hv1; obtain rfl := ok_inj hv1
  obtain ⟨v2, hv2, hv2v⟩ := ok_of_spec (CodecMeaning.value_holds sum _ hh)
  rw [hv] at hv2; obtain rfl := ok_inj hv2
  have hfc_eq : Wire.foldCarries tot.val =
      Wire.foldCarries (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val)).sum :=
    CodecMeaning.foldCarries_congr hmod (by omega)
  have hvv' : v = v' := by
    apply UScalar.eq_of_val_eq
    rw [hv1v, CodecMeaning.pendingSum, hodd', hstv', hfc_eq, hv2v, Wire.internetChecksum, Wire.onesSum]
  rw [hvv']
  have hb_true : b = true := by rw [hbeq]; exact hck
  rw [hbe] at hb_true
  exact of_decide_eq_true hb_true

private theorem sum10_reassoc (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) :
    a0 + (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + a9)))))))) =
      (a0 + a1) + (a2 + a3) + (a4 + a5) + (a6 + a7) + (a8 + a9) := by omega

private theorem sum6_reassoc (a0 a1 a2 a3 a4 a5 : Nat) :
    a0 + (a1 + (a2 + (a3 + (a4 + a5)))) =
      (a0 + a1) + (a2 + a3) + (a4 + a5) := by omega

private theorem words16_take20_mod (l : List U8) (h : 20 ≤ l.length) :
    (Wire.words16 (l.take 20)).sum % 65535 =
      ((l[0]!.val * 256 + l[1]!.val + (l[2]!.val * 256 + l[3]!.val)) +
       (l[4]!.val * 256 + l[5]!.val + (l[6]!.val * 256 + l[7]!.val)) +
       (l[8]!.val * 256 + l[9]!.val + (l[10]!.val * 256 + l[11]!.val)) +
       (l[12]!.val * 256 + l[13]!.val + (l[14]!.val * 256 + l[15]!.val)) +
       (l[16]!.val * 256 + l[17]!.val + (l[18]!.val * 256 + l[19]!.val))) % 65535 := by
  have htl : l.take 20 = [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!, l[8]!, l[9]!,
      l[10]!, l[11]!, l[12]!, l[13]!, l[14]!, l[15]!, l[16]!, l[17]!, l[18]!, l[19]!] := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      have hk20 : k < 20 := by simpa using hk2
      rw [List.getElem_take]
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      all_goals try omega
      all_goals exact (getElem!_pos l _ (by omega)).symm
  rw [htl]
  simp only [Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [sum10_reassoc]

private theorem words16_drop20_take12_mod (l : List U8) (h : 32 ≤ l.length) :
    (Wire.words16 ((l.drop 20).take 12)).sum % 65535 =
      ((l[20]!.val * 256 + l[21]!.val + (l[22]!.val * 256 + l[23]!.val)) +
       (l[24]!.val * 256 + l[25]!.val + (l[26]!.val * 256 + l[27]!.val)) +
       (l[28]!.val * 256 + l[29]!.val + (l[30]!.val * 256 + l[31]!.val))) % 65535 := by
  have htl : (l.drop 20).take 12 = [l[20]!, l[21]!, l[22]!, l[23]!, l[24]!, l[25]!, l[26]!, l[27]!,
      l[28]!, l[29]!, l[30]!, l[31]!] := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      have hk12 : k < 12 := by simpa using hk2
      rw [List.getElem_take, List.getElem_drop]
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      all_goals try omega
      all_goals exact (getElem!_pos l _ (by omega)).symm
  rw [htl]
  simp only [Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [sum6_reassoc]

theorem fast_hdr_total_holds (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (row_tx_base_sum : U64) (pc : U64) (sp dp : U16)
    (w0 seq_w ack_w w3 w4 : U32) (header_len : Usize) (opt_sum hdr_tot : U64)
    (h20 : 20 ≤ bytes.length) (h65 : bytes.length ≤ 65535)
    (hpc : fictionet_proto_tcp.segment.pseudo_const net = ok pc)
    (htxsum : row_tx_base_sum.val = pc.val + dp.val + sp.val)
    (_hw0 : be32 bytes 0#usize = ok w0)
    (hsp : sp.val = bytes.val[0]!.val * 256 + bytes.val[1]!.val)
    (hdp : dp.val = bytes.val[2]!.val * 256 + bytes.val[3]!.val)
    (hseqw : be32 bytes 4#usize = ok seq_w)
    (hackw : be32 bytes 8#usize = ok ack_w)
    (hw3 : be32 bytes 12#usize = ok w3)
    (hw4 : be32 bytes 16#usize = ok w4)
    (hhl_cases : (header_len.val = 20 ∧ opt_sum = 0#u64) ∨
      (header_len.val = 32 ∧ 32 ≤ bytes.length ∧
       ∃ o0 o1 o2 : U32, be32 bytes 20#usize = ok o0 ∧ be32 bytes 24#usize = ok o1 ∧
         be32 bytes 28#usize = ok o2 ∧ opt_sum.val = o0.val + o1.val + o2.val))
    (hhdr_tot : hdr_tot.val = row_tx_base_sum.val + bytes.length + seq_w.val + ack_w.val +
      w3.val + w4.val + opt_sum.val)
    (sum : fictionet_codec.checksum.Internet)
    (hsum : fictionet_codec.checksum.Internet.of_total hdr_tot = ok sum) :
    CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val.take header_len.val) := by
  obtain ⟨-, hsqm⟩ := be32_mod_words16 bytes 4#usize 4 rfl (by omega) seq_w hseqw
  obtain ⟨-, hakm⟩ := be32_mod_words16 bytes 8#usize 8 rfl (by omega) ack_w hackw
  obtain ⟨-, hw3m⟩ := be32_mod_words16 bytes 12#usize 12 rfl (by omega) w3 hw3
  obtain ⟨-, hw4m⟩ := be32_mod_words16 bytes 16#usize 16 rfl (by omega) w4 hw4
  obtain ⟨ps, hps, hps_mod, hps_ge, hps_wge, -⟩ := ok_of_spec
    (TcpSegmentRfc.pseudo_sum_spec net (Slice.len bytes) (by simp only [Slice.len_val]; omega))
  have hps_val : ps.val = pc.val + bytes.length := by
    unfold fictionet_proto_tcp.segment.pseudo_sum at hps
    rw [hpc, bind_ok] at hps; simp only [lift, bind_ok] at hps
    rw [TcpLayerArrive.add_ok _ _ _ hps, TcpLayerArrive.cast_usize_u64, Slice.len_val]
  rw [Slice.len_val] at hps_mod hps_wge
  rw [hps_val] at hps_mod hps_ge
  have h20_mod : (dp.val + sp.val + seq_w.val + ack_w.val + w3.val + w4.val) % 65535 =
      (Wire.words16 (bytes.val.take 20)).sum % 65535 := by
    rw [words16_take20_mod bytes.val h20]
    have hw0_eq : dp.val + sp.val = bytes.val[0]!.val * 256 + bytes.val[1]!.val +
        (bytes.val[2]!.val * 256 + bytes.val[3]!.val) := by omega
    rw [hw0_eq]
    exact TcpLayerSegmentOut.add_mod2
      (TcpLayerSegmentOut.add_mod2
        (TcpLayerSegmentOut.add_mod2
          (TcpLayerSegmentOut.add_mod2 rfl hsqm) hakm) hw3m) hw4m
  have hopt_mod : opt_sum.val % 65535 =
      (Wire.words16 ((bytes.val.drop 20).take (header_len.val - 20))).sum % 65535 := by
    rcases hhl_cases with ⟨h20e, h0⟩ | ⟨h32e, h32l, o0, o1, o2, ho0, ho1, ho2, hosv⟩
    · rw [h20e, h0]; simp [Wire.words16]
    · rw [h32e, show 32 - 20 = 12 by decide, words16_drop20_take12_mod bytes.val h32l, hosv]
      obtain ⟨-, hm0⟩ := be32_mod_words16 bytes 20#usize 20 rfl (by omega) o0 ho0
      obtain ⟨-, hm1⟩ := be32_mod_words16 bytes 24#usize 24 rfl (by omega) o1 ho1
      obtain ⟨-, hm2⟩ := be32_mod_words16 bytes 28#usize 28 rfl (by omega) o2 ho2
      exact TcpLayerSegmentOut.add_mod3 hm0 hm1 hm2
  have htake_split : bytes.val.take header_len.val =
      bytes.val.take 20 ++ (bytes.val.drop 20).take (header_len.val - 20) := by
    rcases hhl_cases with ⟨h20e, _⟩ | ⟨h32e, _, _⟩
    · rw [h20e]; simp
    · rw [h32e]
      conv_lhs => rw [← List.take_append_drop 20 (bytes.val.take 32)]
      rw [List.take_take, List.drop_take]; simp
  have hhl_le : header_len.val ≤ bytes.length := by
    rcases hhl_cases with ⟨h20e, _⟩ | ⟨h32e, h32l, _⟩ <;> omega
  have htake_len : (bytes.val.take header_len.val).length = header_len.val := by
    simp [List.length_take]; omega
  have htot_rearr : hdr_tot.val =
      (pc.val + bytes.length) + (dp.val + sp.val + seq_w.val + ack_w.val + w3.val + w4.val) + opt_sum.val := by
    omega
  have hmod_all : hdr_tot.val % 65535 =
      (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val.take header_len.val)).sum % 65535 := by
    rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _), htake_split,
      Wire.words16_sum_append _ _ (by simp [List.length_take]; have : 20 ≤ bytes.val.length := h20; omega),
      ← Nat.add_assoc, htot_rearr]
    exact TcpLayerSegmentOut.add_mod3 hps_mod h20_mod hopt_mod
  have hpos_all : 0 < (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val.take header_len.val)).sum := by
    rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _)]; omega
  have htot_pos : 0 < hdr_tot.val := by omega
  obtain ⟨t, ht, hth⟩ := ok_of_spec (CodecMeaning.holds_of_total hdr_tot
    (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val.take header_len.val)
    (by rw [List.length_append, htake_len]
        have := TcpSegmentRfc.pseudoBytes_even net bytes.length
        rcases hhl_cases with ⟨h20e, _⟩ | ⟨h32e, _, _⟩ <;> omega)
    (CodecMeaning.foldCarries_congr hmod_all (by omega)))
  rw [hsum] at ht; rw [ok_inj ht]; exact hth

theorem tcpTopRel_clock_step_offered {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let sClk := TcpLayerStepClock.stepped s now
    TcpTopRel mem laws config key sClk (l ++ [.clockTick t]) (h ++ [.offered b]) ∧
    r.At t [.clockTick t] ∧
    OnTime r l [.clockTick t] t t :=
  tcpTopRel_clock_step_core now [.offered b] (by simp [tookBelow]) (by simp [tookAbove])
    (by simp [ups, Calls.Ev.asUp]) (by simp [downs, Calls.Ev.asDown]) hrel

/-! ## `controlOnly` for `Arrived.Untaken` on an open data row -/

theorem controlOnly_of_row_would_owe_reset {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (_hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (_hRows : RowsInv mem laws config key s cs l)
    (_hNB : NotBeforeInv mem laws s cs l)
    (hact : ActiveRowInc mem laws s cs l at_ row inc)
    (hopen : IsOpenDataState row.state)
    (_haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (_hnet : network_of src dst = ok (some net))
    (_hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (_hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded))
    (_hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (_hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hwould : Tcp.row_would_owe_reset mem s at_ seg = ok true) :
    (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  have hf := TcpLayerTopDataTick.row_would_owe_reset_open_data_spec mem s at_ row seg hact.1 hopen
  rw [hf] at hwould; cases ok_inj hwould

#print axioms dg_datagram_spec
#print axioms find_for_some_open_ends
#print axioms holds_value_zero_of_decode
#print axioms fast_hdr_total_holds
#print axioms tcpTopRel_clock_step_offered
#print axioms controlOnly_of_row_would_owe_reset

end TcpLayerTopDataArrivePrep
