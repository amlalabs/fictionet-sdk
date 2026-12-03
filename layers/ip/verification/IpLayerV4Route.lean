import IpLayerV4Base

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

open scoped Classical

/-! ## Echo Reply wire witnesses

`v4::arrive` drops a datagram that carries a source route (`IpLayerSourceRoute`), so
`v4.echo` never reverses one. The witnesses below build Echo Reply bytes: without
options (`direct_echo_reply_witness`) and with a return route
(`route_echo_reply_witness`). -/

def routeHopsBytes (hops : List U32) : List U8 :=
  (hops.map (fun x => (core.num.U32.to_be_bytes x).val)).flatten

theorem routeHopsBytes_len (hops : List U32) : (routeHopsBytes hops).length = hops.length * 4 := by
  induction hops with
  | nil => rfl
  | cons a tl ih =>
    simp only [routeHopsBytes, List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have h4 : (core.num.U32.to_be_bytes a).val.length = 4 := by simp
    change (core.num.U32.to_be_bytes a).val.length + (routeHopsBytes tl).length = (tl.length + 1) * 4
    omega

theorem routeHopsBytes_addrList (hops : List U32) :
    addrList (wire (routeHopsBytes hops)) = hops.map UScalar.bv := by
  induction hops with
  | nil => simp [routeHopsBytes, addrList]
  | cons a tl ih =>
    have ha4 : (wire (core.num.U32.to_be_bytes a).val).length = 4 := by
      rw [u32_to_be_bytes_wire]; simp [natBytes]
    have hcat : wire (routeHopsBytes (a :: tl)) =
        wire (core.num.U32.to_be_bytes a).val ++ wire (routeHopsBytes tl) := by
      simp [routeHopsBytes, wire]
    rw [hcat]
    apply List.ext_getElem
    · unfold addrList
      simp only [List.length_map, List.length_range, List.length_append, ha4, wire_length,
        routeHopsBytes_len, List.length_cons]
      omega
    · intro i hi1 hi2
      cases i with
      | zero =>
        simp only [addrList, List.getElem_map, List.getElem_range, Nat.mul_zero, List.getElem_cons_zero]
        apply BitVec.eq_of_toNat_eq
        rw [UScalar.bv_toNat, BitVec.toNat_ofNat]
        have hlt : be32 (wire (core.num.U32.to_be_bytes a).val ++ wire (routeHopsBytes tl)) 0 < 2 ^ 32 :=
          IpLayerWire.beNat_lt _ _ 4
        rw [Nat.mod_eq_of_lt hlt]
        have hba : ∀ k < 4, byteAt (wire (core.num.U32.to_be_bytes a).val ++ wire (routeHopsBytes tl)) k =
            byteAt (natBytes 4 a.val) k := by
          intro k hk
          rw [byteAt_append_left _ _ k (by omega), u32_to_be_bytes_wire]
        unfold be32 beNat; rw [show List.range 4 = [0, 1, 2, 3] from rfl]
        simp only [List.foldl_cons, List.foldl_nil, hba 0 (by omega), hba 1 (by omega),
          hba 2 (by omega), hba 3 (by omega)]
        have := beNat_natBytes 4 a.val
        unfold beNat at this; rw [show List.range 4 = [0, 1, 2, 3] from rfl] at this
        simp only [List.foldl_cons, List.foldl_nil] at this
        rw [this, show (256 ^ 4 : Nat) = 2 ^ 32 from rfl, Nat.mod_eq_of_lt (u32_lt a)]
      | succ j =>
        simp only [addrList, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
        have hj : j < (addrList (wire (routeHopsBytes tl))).length := by
          rw [ih]; simpa using hi2
        have hjt : j < tl.length := by simp at hi2; omega
        have hget : (addrList (wire (routeHopsBytes tl)))[j]'hj = tl[j].bv := by
          have heq' := congrArg (fun l => l[j]?) ih
          rw [List.getElem?_eq_getElem hj, List.getElem?_map, List.getElem?_eq_getElem hjt] at heq'
          exact Option.some.inj heq'
        have hget_val : (addrList (wire (routeHopsBytes tl)))[j]'hj =
            BitVec.ofNat 32 (be32 (wire (routeHopsBytes tl)) (4 * j)) := by
          simp [addrList]
        trans BitVec.ofNat 32 (be32 (wire (routeHopsBytes tl)) (4 * j))
        swap
        · rw [← hget_val]; exact hget
        apply congrArg (BitVec.ofNat 32); unfold be32 beNat; rw [show List.range 4 = [0, 1, 2, 3] from rfl]
        have hba : ∀ k < 4, byteAt (wire (core.num.U32.to_be_bytes a).val ++ wire (routeHopsBytes tl)) (4 * (j + 1) + k) =
            byteAt (wire (routeHopsBytes tl)) (4 * j + k) := by
          intro k hk
          unfold byteAt; rw [List.getElem?_append_right (by rw [ha4]; omega), ha4, show 4 * (j + 1) + k - 4 = 4 * j + k by omega]
        simp only [List.foldl_cons, List.foldl_nil, hba 0 (by omega), hba 1 (by omega),
          hba 2 (by omega), hba 3 (by omega)]

theorem routeOpts_frame_and_encodes (opt_kind : U8) (hk_sr : opt_kind = 131#u8 ∨ opt_kind = 137#u8)
    (hops : List U32) (hpos : 1 ≤ hops.length) (hle9 : hops.length ≤ 9)
    (z0 z2 z3 z8 c0 c1 : U8) (s dd payload_u8 : List U8)
    (hs : s.length = 4) (hd : dd.length = 4)
    (O : List U8)
    (hO_eq : O = [opt_kind, UScalar.ofNat (3 + hops.length * 4) (by scalar_tac), 4#u8] ++ routeHopsBytes hops ++ [0#u8])
    (h0 : z0.val = 64 + (20 + O.length) / 4)
    (h2 : z2.val * 256 + z3.val = 20 + O.length + payload_u8.length)
    (hc : c0.val * 256 + c1.val =
      Wire.internetChecksum (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 0#u8 0#u8 s dd O)) :
    let H := Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O
    let b := wire H ++ wire payload_u8
    ∃ d, Ipv4Encodes d b ∧ ipv4Meaning b false true = some d ∧
      d.header.ihl.toNat = (20 + O.length) / 4 ∧
      d.header.totalLength.toNat = 20 + O.length + payload_u8.length ∧
      d.header.tos.toNat = 0 ∧ d.header.identification.toNat = 0 ∧
      d.header.df = true ∧ d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0 ∧
      d.header.ttl.toNat = z8.val ∧ d.header.protocol.toNat = 1 ∧
      d.header.src.toNat = beNat (wire s) 0 4 ∧ d.header.dst.toNat = beNat (wire dd) 0 4 ∧
      d.payload = wire payload_u8 ∧
      (if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 (hops.map UScalar.bv)
       else Ipv4Option.strictSourceRoute 4 (hops.map UScalar.bv)) ∈ d.header.options := by
  have hOlen : O.length = 4 + hops.length * 4 := by
    rw [hO_eq]; simp [routeHopsBytes_len]; omega
  have hO_wire : wire O =
      (UInt8.ofBitVec opt_kind.bv) :: (UInt8.ofNat (3 + hops.length * 4)) ::
      ((4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)]) := by
    rw [hO_eq]; simp only [wire, List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    congr 1; congr 1
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have hval : (UScalar.ofNat (ty := .U8) (3 + hops.length * 4) (by scalar_tac)).val = 3 + hops.length * 4 := rfl
    change (UInt8.ofBitVec (UScalar.ofNat (ty := .U8) (3 + hops.length * 4) _).bv).toNat = (UInt8.ofNat (3 + hops.length * 4)).toNat
    rw [UInt8.toNat_ofBitVec, UScalar.bv_toNat, hval, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hk_nat : (UInt8.ofBitVec opt_kind.bv).toNat = opt_kind.val := rfl
  have hlen_nat : (UInt8.ofNat (3 + hops.length * 4) : UInt8).toNat = 3 + hops.length * 4 := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hframe_eq : frameIpv4Options 20 (wire O) =
      { items := [(20, .tlv opt_kind.val (3 + hops.length * 4) ((4 : UInt8) :: wire (routeHopsBytes hops))),
                  (20 + (3 + hops.length * 4), .single 0)],
        error := none, padStart := 20 + (3 + hops.length * 4) + 1, padding := [] } := by
    rw [hO_wire]
    have hne0 : (UInt8.ofBitVec opt_kind.bv).toNat ≠ 0 := by rcases hk_sr with rfl | rfl <;> decide
    have hne1 : (UInt8.ofBitVec opt_kind.bv).toNat ≠ 1 := by rcases hk_sr with rfl | rfl <;> decide
    have hgood : ¬ ((UInt8.ofNat (3 + hops.length * 4) : UInt8).toNat < 2 ∨
        (UInt8.ofNat (3 + hops.length * 4) : UInt8).toNat - 2 >
        ((4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)]).length) := by
      rw [hlen_nat]; simp [wire_length, routeHopsBytes_len]; omega
    rw [Ipv4Options.frame_tlv 20 _ _ _ hne0 hne1 hgood]
    rw [hk_nat, hlen_nat]
    have htake : ((4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)]).take (3 + hops.length * 4 - 2) =
        (4 : UInt8) :: wire (routeHopsBytes hops) := by
      have hlen_l : ((4 : UInt8) :: wire (routeHopsBytes hops)).length = 3 + hops.length * 4 - 2 := by
        simp [wire_length, routeHopsBytes_len]; omega
      rw [show (4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)] =
          ((4 : UInt8) :: wire (routeHopsBytes hops)) ++ [(0 : UInt8)] from rfl]
      rw [← hlen_l, List.take_left]
    have hdrop : ((4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)]).drop (3 + hops.length * 4 - 2) = [(0 : UInt8)] := by
      have hlen_l : ((4 : UInt8) :: wire (routeHopsBytes hops)).length = 3 + hops.length * 4 - 2 := by
        simp [wire_length, routeHopsBytes_len]; omega
      rw [show (4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)] =
          ((4 : UInt8) :: wire (routeHopsBytes hops)) ++ [(0 : UInt8)] from rfl]
      rw [← hlen_l, List.drop_left]
    rw [htake, hdrop, Ipv4Options.frame0 _ _ _ rfl]
  have hwalk_ok : Ipv4Options.walkOk true false 0 (frameIpv4Options 20 (wire O)).items = true := by
    rw [hframe_eq]
    have htlv_ok : ipv4OptionErrors 20 (.tlv opt_kind.val (3 + hops.length * 4)
        ((4 : UInt8) :: wire (routeHopsBytes hops))) true true = [] := by
      unfold ipv4OptionErrors
      rcases hk_sr with rfl | rfl <;>
        simp only [show (131#u8 : U8).val = 131 by rfl, show (137#u8 : U8).val = 137 by rfl,
          show (131 : Nat) ≠ 68 by decide, show (137 : Nat) ≠ 68 by decide,
          show (131 : Nat) = 131 ∨ (131 : Nat) = 137 ∨ (131 : Nat) = 7 by decide,
          show (137 : Nat) = 131 ∨ (137 : Nat) = 137 ∨ (137 : Nat) = 7 by decide,
          show byteAt ((4 : UInt8) :: wire (routeHopsBytes hops)) 0 = 4 from rfl,
          show ¬ (3 + hops.length * 4 < 3) by omega,
          show ¬ ((3 + hops.length * 4 - 3) % 4 ≠ 0) by omega,
          show ¬ ((4 : Nat) < 4) by decide,
          show ¬ ((4 : Nat) ≥ 4 ∧ 4 ≤ 3 + hops.length * 4 ∧ 4 % 4 ≠ 0) by omega,
          show ¬ ((4 : Nat) ≥ 4 ∧ 4 ≤ 3 + hops.length * 4 ∧ 4 + 3 > 3 + hops.length * 4) by omega,
          true_or, or_true, ↓reduceIte, List.append_nil]
    rcases hk_sr with rfl | rfl
    · rw [show (131#u8 : U8).val = 131 from rfl] at htlv_ok ⊢
      simp only [Ipv4Options.walkOk, Ipv4Options.optErr, Ipv4Options.SecBadOpt, Ipv4Options.bitOf,
        Ipv4Options.onceBad, Ipv4Options.bitNum, htlv_ok, Bool.false_and, Bool.or_false,
        show ¬ (131 : Nat) = 130 by decide,
        show ipv4OptionErrors (20 + (3 + hops.length * 4)) (.single 0) true true = [] from rfl,
        false_and, or_false, ↓reduceIte]
      decide
    · rw [show (137#u8 : U8).val = 137 from rfl] at htlv_ok ⊢
      simp only [Ipv4Options.walkOk, Ipv4Options.optErr, Ipv4Options.SecBadOpt, Ipv4Options.bitOf,
        Ipv4Options.onceBad, Ipv4Options.bitNum, htlv_ok, Bool.false_and, Bool.or_false,
        show ¬ (137 : Nat) = 130 by decide,
        show ipv4OptionErrors (20 + (3 + hops.length * 4)) (.single 0) true true = [] from rfl,
        false_and, or_false, ↓reduceIte]
      decide
  obtain ⟨d, henc, htos, hid, _, hdf, hmf, hfo, httl, hpr, hsrc, hdst, hpay⟩ :=
    Ipv4Encode.encodes_of z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O
      (wire payload_u8) true false 0 hs hd (by omega) (by omega) h0
      (by simpa [wire_length] using h2) (by decide) (by omega) (fun h => by cases h)
      hc (by change (frameIpv4Options 20 (wire O)).error = none; rw [hframe_eq])
      (by change ∀ k < (frameIpv4Options 20 (wire O)).padding.length, _; rw [hframe_eq]; intro k hk; simp at hk)
      hwalk_ok
  have hmean_true : ipv4Meaning (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) true = some d := by
    change ipv4Meaning (IpCodecWire.octets _ ++ wire payload_u8) true = some d
    exact henc.2.2.2.2
  have hhl_eq : v4HeaderLen (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) = 20 + O.length := by
    unfold v4HeaderLen v4Ihl
    have hb0 : byteAt (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) 0 = z0.val := by
      simp [Ipv4Encode.hdrList, byteAt, wire]
    rw [hb0, h0]; omega
  have htl_eq : v4TotalLength (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) = 20 + O.length + payload_u8.length := by
    have h1 : v4TotalLength (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) =
        (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8).length := henc.2.1.symm
    rw [h1]
    simp only [List.length_append, wire_length, Ipv4Encode.hdrList, List.length_cons, List.length_nil, hs, hd]
  have hslice_O : slice (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) 20 (20 + O.length - 20) = wire O := by
    unfold slice
    have hpre20 : (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8).drop 20 =
        wire O ++ wire payload_u8 := by
      let pre := [z0, 0#u8, z2, z3, 0#u8, 0#u8, 64#u8, 0#u8, z8, 1#u8, c0, c1] ++ s ++ dd
      have hplen : (wire pre).length = 20 := by simp [pre, wire_length, hs, hd]
      have h1 : wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8 =
          wire pre ++ (wire O ++ wire payload_u8) := by
        simp [pre, Ipv4Encode.hdrList, wire, List.append_assoc]
      rw [h1, ← hplen, List.drop_left]
    rw [hpre20, Nat.add_sub_cancel_left]
    rw [show O.length = (wire O).length from (wire_length O).symm, List.take_left]
  have hint_eq : ∀ sendB : Bool,
      interpretAll (frameIpv4Options 20 (wire O)).items sendB true =
      .ok [(20, if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 (hops.map UScalar.bv)
                else Ipv4Option.strictSourceRoute 4 (hops.map UScalar.bv)),
           (20 + (3 + hops.length * 4), .endOfList)] := by
    intro sendB
    rw [hframe_eq]
    have htlv_ok : ipv4OptionErrors 20 (.tlv opt_kind.val (3 + hops.length * 4)
        ((4 : UInt8) :: wire (routeHopsBytes hops))) sendB true = [] := by
      unfold ipv4OptionErrors
      rcases hk_sr with rfl | rfl <;>
        simp only [show (131#u8 : U8).val = 131 by rfl, show (137#u8 : U8).val = 137 by rfl,
          show (131 : Nat) ≠ 68 by decide, show (137 : Nat) ≠ 68 by decide,
          show (131 : Nat) = 131 ∨ (131 : Nat) = 137 ∨ (131 : Nat) = 7 by decide,
          show (137 : Nat) = 131 ∨ (137 : Nat) = 137 ∨ (137 : Nat) = 7 by decide,
          show byteAt ((4 : UInt8) :: wire (routeHopsBytes hops)) 0 = 4 from rfl,
          show ¬ (3 + hops.length * 4 < 3) by omega,
          show ¬ ((3 + hops.length * 4 - 3) % 4 ≠ 0) by omega,
          show ¬ ((4 : Nat) < 4) by decide,
          show ¬ ((4 : Nat) ≥ 4 ∧ 4 ≤ 3 + hops.length * 4 ∧ 4 % 4 ≠ 0) by omega,
          show ¬ ((4 : Nat) ≥ 4 ∧ 4 ≤ 3 + hops.length * 4 ∧ 4 + 3 > 3 + hops.length * 4) by omega,
          true_or, or_true, ↓reduceIte, List.append_nil]
    have hdec : decodeIpv4Option (.tlv opt_kind.val (3 + hops.length * 4)
        ((4 : UInt8) :: wire (routeHopsBytes hops))) =
        (if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 (hops.map UScalar.bv)
         else Ipv4Option.strictSourceRoute 4 (hops.map UScalar.bv)) := by
      unfold decodeIpv4Option
      rcases hk_sr with rfl | rfl <;>
        simp [routeHopsBytes_addrList, show byteAt ((4 : UInt8) :: wire (routeHopsBytes hops)) 0 = 4 from rfl]
    simp only [interpretAll, interpretIpv4Option, htlv_ok, hdec,
      show ipv4OptionErrors (20 + (3 + hops.length * 4)) (.single 0) sendB true = [] from rfl,
      show decodeIpv4Option (.single 0) = .endOfList from rfl,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hmean_false : ipv4Meaning (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) false true = some d := by
    rw [← hmean_true]
    unfold ipv4Meaning; dsimp only
    rw [hhl_eq, hslice_O, hint_eq false, hint_eq true]
  have hfields_extra : d.header.ihl.toNat = (20 + O.length) / 4 ∧
      d.header.totalLength.toNat = 20 + O.length + payload_u8.length ∧
      (if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 (hops.map UScalar.bv)
       else Ipv4Option.strictSourceRoute 4 (hops.map UScalar.bv)) ∈ d.header.options := by
    unfold ipv4Meaning at hmean_true; dsimp only at hmean_true
    rw [hhl_eq, htl_eq, hslice_O, hint_eq true] at hmean_true
    split at hmean_true
    · injection hmean_true with hd_eq; subst hd_eq
      refine ⟨?_, ?_, List.mem_cons_self⟩
      · simp only [BitVec.toNat_ofNat]
        have : v4Ihl (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) = (20 + O.length) / 4 := by
          unfold v4HeaderLen at hhl_eq; omega
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      · simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := u8_lt z2; have := u8_lt z3; omega)
    · cases hmean_true
  exact ⟨d, henc, hmean_false, hfields_extra.1, hfields_extra.2.1, htos, hid, hdf, hmf, hfo,
    httl, hpr,
    by rw [hsrc]; rfl, by rw [hdst]; rfl, hpay.1, hfields_extra.2.2⟩

/-- Pure ICMPv4 Echo Reply payload bytes (`Icmp4Encodes`). -/
theorem echo_reply_payload_exists (id sq : BitVec 16) (pay : Bytes) :
    ∃ m : List U8, m.length = 8 + pay.length ∧ Icmp4Encodes (.echoReply 0 id sq pay) (wire m) := by
  let raw : List U8 :=
    [0#u8, 0#u8, 0#u8, 0#u8,
     Wire.byte (id.toNat / 256), Wire.byte id.toNat,
     Wire.byte (sq.toNat / 256), Wire.byte sq.toNat] ++
    pay.map (fun b => (⟨b.toBitVec⟩ : U8))
  let csum : Nat := Wire.internetChecksum raw
  let m : List U8 :=
    [0#u8, 0#u8, Wire.byte (csum / 256), Wire.byte csum,
     Wire.byte (id.toNat / 256), Wire.byte id.toNat,
     Wire.byte (sq.toNat / 256), Wire.byte sq.toNat] ++
    pay.map (fun b => (⟨b.toBitVec⟩ : U8))
  refine ⟨m, by dsimp only [m]; simp; omega, ?_⟩
  have hdrop8 : (wire m).drop 8 = pay := by
    let hd8 : List U8 := [0#u8, 0#u8, Wire.byte (csum / 256), Wire.byte csum,
      Wire.byte (id.toNat / 256), Wire.byte id.toNat, Wire.byte (sq.toNat / 256), Wire.byte sq.toNat]
    have hhd_len : (wire hd8).length = 8 := by simp [hd8, wire]
    have h1 : wire m = wire hd8 ++ pay.map (fun b => UInt8.ofBitVec b.toBitVec) := by
      dsimp only [m, hd8]; simp only [wire, List.map_append, List.map_cons, List.map_nil, List.map_map,
        List.cons_append, List.nil_append]; rfl
    rw [h1, ← hhd_len, List.drop_left]
    exact List.map_id pay
  have hlen : (wire m).length = 8 + pay.length := by dsimp only [m]; simp [wire]; omega
  have hb0 : byteAt (wire m) 0 = 0 := rfl
  have hb1 : byteAt (wire m) 1 = 0 := rfl
  have hbe4 : be16 (wire m) 4 = id.toNat := by
    unfold be16 beNat; rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
      show byteAt (wire m) 4 = (Wire.byte (id.toNat / 256)).val from rfl,
      show byteAt (wire m) 5 = (Wire.byte id.toNat).val from rfl, Wire.byte_val]
    have := id.isLt; omega
  have hbe6 : be16 (wire m) 6 = sq.toNat := by
    unfold be16 beNat; rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
      show byteAt (wire m) 6 = (Wire.byte (sq.toNat / 256)).val from rfl,
      show byteAt (wire m) 7 = (Wire.byte sq.toNat).val from rfl, Wire.byte_val]
    have := sq.isLt; omega
  have hraw_eq : overwrite (wire m) 2 [0, 0] = wire raw := by
    simp [overwrite, m, raw, wire]
  have htoW : toWire (wire raw) = raw := by
    change toWire (IpCodecWire.octets raw) = raw
    exact IpCodecWire.toWire_octets raw
  have hwith : withChecksum (wire m) 2 = wire m := by
    unfold withChecksum
    rw [hraw_eq]; dsimp only; rw [htoW]
    have hnat2 : natBytes 2 csum = [UInt8.ofBitVec (Wire.byte (csum / 256)).bv, UInt8.ofBitVec (Wire.byte csum).bv] := by
      have hlt : csum < 65536 := by unfold csum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum raw); omega
      unfold natBytes; rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.map_cons, List.map_nil]
      congr 1
      · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt8.ofNat _).toNat = (UInt8.ofBitVec _).toNat
        simp only [Nat.reduceSub, Nat.pow_one, UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, UScalar.bv_toNat, Wire.byte_val]
        omega
      · congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt8.ofNat _).toNat = (UInt8.ofBitVec _).toNat
        simp only [Nat.reduceSub, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, UScalar.bv_toNat, Wire.byte_val]
        omega
    rw [show Wire.internetChecksum raw = csum from rfl, hnat2]
    simp [overwrite, m, raw, wire]
  have hcv : ChecksumVerifies (wire m) :=
    IcmpWrite.checksum_verifies_of_withChecksum (wire m) 2 rfl (by omega) hwith.symm
  have hmean_er : icmp4Meaning (wire m) = some (.echoReply 0 id sq pay) := by
    unfold icmp4Meaning icmpType icmpCode; dsimp only; rw [hb0, hb1]
    rw [show icmp4MinLength 0 = 8 by decide]
    simp only [show ¬ (wire m).length < 8 by omega, ↓reduceIte, hbe4, hbe6, hdrop8, Option.some.injEq]
    have hid_bv : BitVec.ofNat 16 id.toNat = id := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt id.isLt])
    have hsq_bv : BitVec.ofNat 16 sq.toNat = sq := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sq.isLt])
    rw [hid_bv, hsq_bv]; rfl
  have hunused : ∀ k ∈ icmp4UnusedOctets (icmpType (wire m)) (icmpCode (wire m)), byteAt (wire m) k = 0 := by
    intro k hk
    have : icmp4UnusedOctets (icmpType (wire m)) (icmpCode (wire m)) = [] := by
      unfold icmp4UnusedOctets icmpType icmpCode; rw [hb0, hb1]; rfl
    rw [this] at hk; cases hk
  refine ⟨?_, hmean_er, hwith.symm, hunused, trivial, trivial⟩
  · intro e he
    cases e with
    | truncated =>
      unfold Icmp4HasError icmpType at he; rw [hb0, hlen] at he
      rw [show icmp4MinLength 0 = 8 by decide] at he
      omega
    | badChecksum => exact he.2 hcv
    | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at he; rw [hb0] at he; simp at he
    | undefinedCode => unfold Icmp4HasError icmpType icmpCode icmp4CodeZeroTypes at he; rw [hb0, hb1] at he; simp at he
    | shortQuote => unfold Icmp4HasError icmpType at he; rw [hb0] at he; simp at he

/-- Pure witness `Ipv4Datagram` for a direct ICMPv4 Echo Reply (used when
`hop4For = none`, so `Answer4` takes its `owe = [] ∧ ¬ ∃ hop, FirstHop` branch). -/
theorem direct_echo_reply_witness (from_ to_ : U32) (ttl : U8)
    (id sq : BitVec 16) (pay : Bytes) (htot : 28 + pay.length ≤ 65535) :
    ∃ out b, Ipv4Encodes out b ∧ Ipv4Whole out ∧
      out.header.ihl.toNat = 5 ∧ out.header.totalLength.toNat = 28 + pay.length ∧
      out.header.tos.toNat = 0 ∧ out.header.ttl.toNat = ttl.val ∧
      out.header.protocol.toNat = 1 ∧ out.header.src = from_.bv ∧ out.header.dst = to_.bv ∧
      Icmp4Encodes (.echoReply 0 id sq pay) out.payload := by
  obtain ⟨m, hmlen, hmenc⟩ := echo_reply_payload_exists id sq pay
  let tot : Nat := 28 + pay.length
  let s : List U8 := (core.num.U32.to_be_bytes from_).val
  let dd : List U8 := (core.num.U32.to_be_bytes to_).val
  let H := Ipv4Encode.hdrList 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 0#u8 0#u8 s dd []
  let csum : Nat := Wire.internetChecksum H
  have hcsum_lt : csum < 65536 := by unfold csum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum H); omega
  obtain ⟨d, henc, htos, _, _, _, hmf, hfo, httl, hpr, hsrc, hdst, hpay⟩ :=
    Ipv4Encode.encodes_of 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 (Wire.byte (csum / 256)) (Wire.byte csum) s dd []
      (wire m) true false 0 (by simp [s]) (by simp [dd]) (by simp) (by simp) (by decide)
      (by simp only [Wire.byte_val, wire_length, hmlen, List.length_nil, Nat.add_zero]; dsimp only [tot]; omega)
      (by decide) (by omega) (fun h => by cases h)
      (by simp only [Wire.byte_val]; change (csum / 256) % 256 * 256 + csum % 256 = csum; omega)
      (by simp [frameIpv4Options]) (by intro k hk; simp [frameIpv4Options] at hk)
      (by simp [frameIpv4Options, Ipv4Options.walkOk])
  have hbe_s : beNat (wire s) 0 4 = from_.val := by
    simp only [s, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt from_)
  have hbe_d : beNat (wire dd) 0 4 = to_.val := by
    simp only [dd, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt to_)
  have hmf_f := Ipv4Write.meaning_fields henc.2.2.2.2
  let bout := wire (Ipv4Encode.hdrList 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 (Wire.byte (csum / 256)) (Wire.byte csum) s dd []) ++ wire m
  have hihl5 : d.header.ihl.toNat = 5 := by
    rw [hmf_f.1, BitVec.toNat_ofNat]
    have : v4Ihl bout = 5 := by unfold v4Ihl bout; simp [Ipv4Encode.hdrList, byteAt, wire]; decide
    change v4Ihl bout % 2 ^ 4 = 5
    rw [this]
  have htl_eq : d.header.totalLength.toNat = 28 + pay.length := by
    rw [hmf_f.2.1, BitVec.toNat_ofNat]
    change v4TotalLength bout % 2 ^ 16 = 28 + pay.length
    have h1 : v4TotalLength bout = bout.length := henc.2.1.symm
    have hblen : bout.length = 28 + pay.length := by
      simp only [bout, List.length_append, wire_length, Ipv4Encode.hdrList, List.length_cons, List.length_nil,
        show s.length = 4 by simp [s], show dd.length = 4 by simp [dd], hmlen]
      omega
    rw [h1, hblen]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨d, bout, henc, ⟨hfo, hmf⟩, hihl5, htl_eq, htos, httl, hpr,
    BitVec.eq_of_toNat_eq (by rw [hsrc]; change beNat (wire s) 0 4 = from_.val; exact hbe_s),
    BitVec.eq_of_toNat_eq (by rw [hdst]; change beNat (wire dd) 0 4 = to_.val; exact hbe_d),
    by rw [hpay.1]; exact hmenc⟩

/-- Pure witness `Ipv4Datagram` for a source-routed ICMPv4 Echo Reply (used when
`hop4For = none`). -/
theorem route_echo_reply_witness (from_ : U32) (opt_kind : U8)
    (hk_sr : opt_kind = 131#u8 ∨ opt_kind = 137#u8) (dst : U32) (hops : List U32)
    (hpos : 1 ≤ hops.length) (hle9 : hops.length ≤ 9) (ttl : U8)
    (id sq : BitVec 16) (pay : Bytes) (htot : 20 + (4 + hops.length * 4) + 8 + pay.length ≤ 65535) :
    ∃ out b, Ipv4Encodes out b ∧ Ipv4Whole out ∧
      out.header.ihl.toNat = (20 + (4 + hops.length * 4)) / 4 ∧
      out.header.totalLength.toNat = 20 + (4 + hops.length * 4) + 8 + pay.length ∧
      out.header.tos.toNat = 0 ∧ out.header.ttl.toNat = ttl.val ∧
      out.header.protocol.toNat = 1 ∧ out.header.src = from_.bv ∧ out.header.dst = dst.bv ∧
      Icmp4Encodes (.echoReply 0 id sq pay) out.payload ∧
      (if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 (hops.map UScalar.bv)
       else Ipv4Option.strictSourceRoute 4 (hops.map UScalar.bv)) ∈ out.header.options := by
  obtain ⟨m, hmlen, hmenc⟩ := echo_reply_payload_exists id sq pay
  let O : List U8 := [opt_kind, UScalar.ofNat (3 + hops.length * 4) (by scalar_tac), 4#u8] ++ routeHopsBytes hops ++ [0#u8]
  have hOlen : O.length = 4 + hops.length * 4 := by simp [O, routeHopsBytes_len]; omega
  let tot : Nat := 20 + O.length + (8 + pay.length)
  let s : List U8 := (core.num.U32.to_be_bytes from_).val
  let dd : List U8 := (core.num.U32.to_be_bytes dst).val
  let z0 : U8 := UScalar.ofNat (64 + (20 + O.length) / 4) (by scalar_tac)
  let H := Ipv4Encode.hdrList z0 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 0#u8 0#u8 s dd O
  let csum : Nat := Wire.internetChecksum H
  have hcsum_lt : csum < 65536 := by unfold csum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum H); omega
  obtain ⟨d, henc, _, hihl, htl, htos, _, _, hmf, hfo, httl, hpr, hsrc, hdst, hpay, hopt_mem⟩ :=
    routeOpts_frame_and_encodes opt_kind hk_sr hops hpos hle9 z0 (Wire.byte (tot / 256)) (Wire.byte tot)
      ttl (Wire.byte (csum / 256)) (Wire.byte csum) s dd m (by simp [s]) (by simp [dd]) O rfl
      (by simp [z0]) (by simp only [Wire.byte_val, hmlen]; dsimp only [tot]; omega)
      (by simp only [Wire.byte_val]; change (csum / 256) % 256 * 256 + csum % 256 = csum; omega)
  have hbe_s : beNat (wire s) 0 4 = from_.val := by
    simp only [s, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt from_)
  have hbe_d : beNat (wire dd) 0 4 = dst.val := by
    simp only [dd, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt dst)
  exact ⟨d, _, henc, ⟨hfo, hmf⟩, by rw [hihl, hOlen], by rw [htl, hOlen, hmlen]; omega,
    htos, httl, hpr, BitVec.eq_of_toNat_eq (by rw [hsrc, hbe_s]; rfl),
    BitVec.eq_of_toNat_eq (by rw [hdst, hbe_d]; rfl), by rw [hpay]; exact hmenc, hopt_mem⟩


end IpLayerV4
