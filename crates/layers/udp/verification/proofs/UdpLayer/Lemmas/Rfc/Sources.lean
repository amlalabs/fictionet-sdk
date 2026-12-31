import UdpLayer.Lemmas.Rfc.Find
import UdpLayer.Effect.Group4
import UdpLayer.Effect.Group6
import UdpLayer.Effect.SourceInvalid
import UdpLayer.Effect.Unanswerable
import FictionetInterfaceDatagrams.Groups.DatagramEndpoints_delivery

/-! # Sources and destinations IP hands up

`source_invalid`, `not_single_host` and `unanswerable` against `rfc/udp`'s
`InvalidSource`, `NotSingleHost` and `IcmpErrorForbidden`, on the octets of
core's addresses (`source_invalid_spec`, `group_spec`, `unanswerable_spec`),
and `receives_iff`, the receive ports that take a datagram. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

theorem localOcts_none {o : Option fictionet_core.addresses.Address} (h : localOcts o = none) :
    o = none := by
  rcases o with _ | _ <;> simp_all [localOcts]

theorem tn (b : U8) : (⟨b.bv⟩ : UInt8).toNat = b.val := rfl

theorem ueq (b : U8) (k : UInt8) : ((⟨b.bv⟩ : UInt8) = k) ↔ b.val = k.toNat := by
  rw [← UInt8.toNat_inj, tn]

/-- Four octets of value 255, read as `UInt8`s, are 255 each. -/
theorem all_255 {b0 b1 b2 b3 : U8} (h0 : b0.val = 255) (h1 : b1.val = 255) (h2 : b2.val = 255)
    (h3 : b3.val = 255) :
    (⟨b0.bv⟩ : UInt8) = 255 ∧ (⟨b1.bv⟩ : UInt8) = 255 ∧ (⟨b2.bv⟩ : UInt8) = 255 ∧
      (⟨b3.bv⟩ : UInt8) = 255 :=
  ⟨(ueq b0 255).2 h0, (ueq b1 255).2 h1, (ueq b2 255).2 h2, (ueq b3 255).2 h3⟩

theorem v4_num (x : Std.Array U8 4#usize) (b0 b1 b2 b3 : U8) (h : x.val = [b0, b1, b2, b3]) :
    (core.num.U32.from_be_bytes x).val = b0.val * 16777216 + b1.val * 65536 + b2.val * 256 + b3.val := by
  rw [CodecMeaning.u32_from_be_bytes, h]
  simp [Wire.beNat_cons]
  ring


theorem group4_spec (n : U32) : ∃ b, group4 n = ok b ∧
    (b = true ↔ (n.val / 268435456 = 14 ∨ n.val = 4294967295)) := by
  refine ⟨UdpEffect.isGroup4 n, UdpEffect.group4_eq n, ?_⟩
  simp only [UdpEffect.isGroup4, Bool.or_eq_true, decide_eq_true_eq]
  have e2 : n = core.num.U32.MAX ↔ n.val = 4294967295 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  rw [e2]

theorem shr24 (n : U32) : ∃ z : U32, n >>> 24#i32 = ok z ∧ z.val = n.val / 16777216 := by
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec' (U32.ShiftRight_IScalar_spec n 24#i32 (by decide) (by decide))
  rw [show (24#i32).toNat = 24 from rfl, Nat.shiftRight_eq_div_pow] at hzv
  exact ⟨z, hz, hzv⟩

theorem source_invalid_v4 (x : Std.Array U8 4#usize) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (f : Udp.Host.SourceFacts) (h1 : f.directedBroadcast = UdpEffect.sourceIsBroadcast dg)
    (h2 : f.fromOutside = dg.from_outside) :
    ∃ b, source_invalid (.V4 x) dg = ok b ∧ b = Udp.Host.InvalidSource f (toAddress (.V4 x)) := by
  obtain ⟨o, hx⟩ := v4_list x
  have hn := v4_num x o.b0 o.b1 o.b2 o.b3 hx
  obtain ⟨g, hg, hgv⟩ := group4_spec (core.num.U32.from_be_bytes x)
  obtain ⟨z, hz, hzv⟩ := shr24 (core.num.U32.from_be_bytes x)
  refine ⟨g || UdpEffect.sourceIsBroadcast dg || dg.from_outside && decide (z = 127#u32),
    UdpEffect.source_invalid_of_run (.v4 hg hz), ?_⟩
  have l0 : o.b0.val < 256 := by scalar_tac
  have l1 : o.b1.val < 256 := by scalar_tac
  have l2 : o.b2.val < 256 := by scalar_tac
  have l3 : o.b3.val < 256 := by scalar_tac
  simp only [Udp.Host.InvalidSource, toAddress, Udp.Host.addressInvalidAsSource,
    Udp.Host.Address.groupAddress, Udp.Host.Address.multicast, Udp.Host.Address.limitedBroadcast,
    Udp.Host.Address.loopback, Udp.Host.Address.isV4, hx, List.map_cons, List.map_nil, List.head?_cons,
    List.all_cons, List.all_nil, tn, h1, h2, Bool.true_and]
  rw [Bool.eq_iff_iff]
  have e127 : z = 127#u32 ↔ z.val = 127 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, e127, hzv, hn, hgv]
  simp only [Option.some.injEq, ueq, UInt8.reduceToNat]
  cases UdpEffect.sourceIsBroadcast dg <;> cases dg.from_outside <;> simp <;> omega

theorem beNat_zero_iff : ∀ l : List U8, Wire.beNat l = 0 ↔ ∀ b ∈ l, b.val = 0
  | [] => by simp
  | b :: l => by
    rw [Wire.beNat_cons, List.forall_mem_cons, ← beNat_zero_iff l]
    have : 0 < 256 ^ l.length := by positivity
    constructor
    · intro h
      refine ⟨?_, by omega⟩
      by_contra hb
      have : 1 ≤ b.val := by omega
      have := Nat.mul_le_mul_right (256 ^ l.length) this
      omega
    · rintro ⟨h1, h2⟩; rw [h1, h2]; simp

theorem v6_one (x : Std.Array U8 16#usize) :
    (core.num.U128.from_be_bytes x).val = 1 ↔ x.val = List.replicate 15 0#u8 ++ [1#u8] := by
  rw [CodecMeaning.u128_from_be_bytes]
  have hl : x.val.length = 16 := by simp
  constructor
  · intro h
    have := Wire.beBytes_beNat x.val
    rw [hl, h] at this
    rw [← this]
    rfl
  · intro h; rw [h]; rfl

theorem v6_head (x : Std.Array U8 16#usize) : ∃ b0 rest, x.val = b0 :: rest ∧
    (core.num.U128.from_be_bytes x).val / 2 ^ 120 = b0.val := by
  have hl : x.val.length = 16 := by simp
  obtain ⟨b0, rest, he⟩ : ∃ b0 rest, x.val = b0 :: rest := by
    match x.val, hl with
    | b0 :: rest, _ => exact ⟨b0, rest, rfl⟩
  refine ⟨b0, rest, he, ?_⟩
  have hr : rest.length = 15 := by rw [he] at hl; simpa using hl
  rw [CodecMeaning.u128_from_be_bytes, he, Wire.beNat_cons, hr]
  have := Wire.beNat_lt rest
  rw [hr] at this
  rw [show (2:Nat) ^ 120 = 256 ^ 15 by norm_num]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt this]
  simp

theorem group6_spec (n : U128) : ∃ b, group6 n = ok b ∧ (b = true ↔ n.val / 2 ^ 120 = 255) := by
  refine ⟨UdpEffect.isGroup6 n, UdpEffect.group6_eq n, ?_⟩
  simp only [UdpEffect.isGroup6, decide_eq_true_eq]

theorem shr28 (n : U32) : ∃ z : U32, n >>> 28#i32 = ok z ∧ z.val = n.val / 268435456 := by
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec' (U32.ShiftRight_IScalar_spec n 28#i32 (by decide) (by decide))
  rw [show (28#i32).toNat = 28 from rfl, Nat.shiftRight_eq_div_pow] at hzv
  exact ⟨z, hz, hzv⟩

theorem octs_rep (k : Nat) : octs (List.replicate k 0#u8 ++ [1#u8]) =
    List.replicate k (0 : UInt8) ++ [1] := by
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil]
  rfl

theorem source_invalid_v6 (x : Std.Array U8 16#usize) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (f : Udp.Host.SourceFacts) (h2 : f.fromOutside = dg.from_outside) :
    ∃ b, source_invalid (.V6 x) dg = ok b ∧ b = Udp.Host.InvalidSource f (toAddress (.V6 x)) := by
  obtain ⟨g, hg, hgv⟩ := group6_spec (core.num.U128.from_be_bytes x)
  obtain ⟨b0, rest, hx, hh⟩ := v6_head x
  refine ⟨g || dg.from_outside && decide (core.num.U128.from_be_bytes x = 1#u128),
    UdpEffect.source_invalid_of_run (.v6 hg), ?_⟩
  have e1 : core.num.U128.from_be_bytes x = 1#u128 ↔ (core.num.U128.from_be_bytes x).val = 1 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  have hloop : (octs x.val == List.replicate 15 (0 : UInt8) ++ [1]) =
      decide ((core.num.U128.from_be_bytes x).val = 1) := by
    by_cases h : (core.num.U128.from_be_bytes x).val = 1
    · rw [(v6_one x).1 h, octs_rep, decide_eq_true h]
      exact beq_self_eq_true _
    · rw [decide_eq_false h]
      apply beq_eq_false_iff_ne.mpr
      intro e
      apply h
      apply (v6_one x).2
      rw [← octs_rep] at e
      exact List.map_injective_iff.mpr (by
        intro p q hpq; have := congrArg UInt8.toBitVec hpq; cases p; cases q; simp_all) e
  simp only [Udp.Host.InvalidSource, toAddress, Udp.Host.addressInvalidAsSource,
    Udp.Host.Address.groupAddress, Udp.Host.Address.multicast, Udp.Host.Address.limitedBroadcast,
    Udp.Host.Address.loopback, Udp.Host.Address.isV4, Bool.false_and, Bool.or_false, h2, hloop]
  rw [hx]
  simp only [List.map_cons, List.head?_cons, tn]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, e1, hgv, hh]

theorem nsh_v4 (x : Std.Array U8 4#usize) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (f : Udp.Host.SourceFacts) (h1 : f.directedBroadcast = UdpEffect.sourceIsBroadcast dg) :
    ∃ b, not_single_host (.V4 x) dg = ok b ∧
      (b = true ↔ Udp.Host.NotSingleHost f (toAddress (.V4 x))) := by
  obtain ⟨o, hx⟩ := v4_list x
  have hn := v4_num x o.b0 o.b1 o.b2 o.b3 hx
  obtain ⟨g, hg, hgv⟩ := group4_spec (core.num.U32.from_be_bytes x)
  obtain ⟨z, hz, hzv⟩ := shr24 (core.num.U32.from_be_bytes x)
  obtain ⟨w, hw, hwv⟩ := shr28 (core.num.U32.from_be_bytes x)
  refine ⟨decide (z = 0#u32) || decide (z = 127#u32) || g ||
      UdpEffect.sourceIsBroadcast dg || decide (w = 15#u32),
    UdpEffect.not_single_host_of_run (.v4 hz hg hw), ?_⟩
  have l0 : o.b0.val < 256 := by scalar_tac
  have l1 : o.b1.val < 256 := by scalar_tac
  have l2 : o.b2.val < 256 := by scalar_tac
  have l3 : o.b3.val < 256 := by scalar_tac
  have e0 : z = 0#u32 ↔ z.val = 0 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  have e127 : z = 127#u32 ↔ z.val = 127 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  have e15 : w = 15#u32 ↔ w.val = 15 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  simp only [Udp.Host.NotSingleHost, toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets,
    Udp.Host.Address.multicast, Udp.Host.Address.limitedBroadcast, Udp.Host.Address.loopback,
    Udp.Host.Address.classE, hx, List.map_cons, List.map_nil, List.head?_cons, List.all_cons,
    List.all_nil, tn, h1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    e0, e127, e15, hzv, hwv, hn, hgv, Option.some.injEq, ueq, UInt8.reduceToNat, Bool.and_true]
  cases UdpEffect.sourceIsBroadcast dg <;> simp
  omega

theorem nsh_v6 (x : Std.Array U8 16#usize) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (f : Udp.Host.SourceFacts) (h1 : f.anycast = UdpEffect.sourceIsAnycast dg) :
    ∃ b, not_single_host (.V6 x) dg = ok b ∧
      (b = true ↔ Udp.Host.NotSingleHost f (toAddress (.V6 x))) := by
  obtain ⟨g, hg, hgv⟩ := group6_spec (core.num.U128.from_be_bytes x)
  obtain ⟨b0, rest, hx, hh⟩ := v6_head x
  refine ⟨decide (core.num.U128.from_be_bytes x = 0#u128) || g || UdpEffect.sourceIsAnycast dg,
    UdpEffect.not_single_host_of_run (.v6 hg), ?_⟩
  have e0 : core.num.U128.from_be_bytes x = 0#u128 ↔ (core.num.U128.from_be_bytes x).val = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  have hz : (Udp.Host.Address.zero (toAddress (.V6 x))) = true ↔ (core.num.U128.from_be_bytes x).val = 0 := by
    rw [CodecMeaning.u128_from_be_bytes, beNat_zero_iff]
    simp [Udp.Host.Address.zero, toAddress, Udp.Host.Address.octets]
  have hm : (Udp.Host.Address.multicast (toAddress (.V6 x))) = true ↔
      (core.num.U128.from_be_bytes x).val / 2 ^ 120 = 255 := by
    rw [hh]
    simp [Udp.Host.Address.multicast, toAddress, hx]
  simp only [Udp.Host.NotSingleHost, Bool.or_eq_true, decide_eq_true_eq, e0, hgv, hz, hm, h1]
  simp only [toAddress]
  exact or_assoc

theorem sameIp_src {s d : fictionet_core.addresses.Address} {A : Udp.IpAddrs}
    (h : SameIp s d A) : A.src = addrOcts s := by
  match s, d, A, h with
  | .V4 _, .V4 _, .v4 _ _ _ _, ⟨hs, _⟩ => exact hs.symm
  | .V6 _, .V6 _, .v6 _ _ _ _, ⟨hs, _⟩ => exact hs.symm

theorem toAddress_addrOcts (a : fictionet_core.addresses.Address) :
    (toAddress a).octets = addrOcts a := by
  rcases a with _ | _ <;> rfl

/-- A receive port that stands for a socket takes a datagram exactly when
`find` takes it for that socket: the port, the socket's address against
the specific destination IP hands up, and the remote it filters on against
the datagram's source and Source Port. -/
theorem receives_iff {M P : Type} (ctx : Udp.RecvCtx) (s : Socket M P)
    (sp : Option fictionet_core.addresses.Address)
    (hsd : ctx.specificDestination = sp.map addrOcts)
    (src : fictionet_core.addresses.Address) (sport : U16)
    (p : Udp.Host.ReceivePort) (port : U16) (D : Udp.Delivered) (hDport : D.dstPort = port.val)
    (hDsd : D.specificDestination = ctx.specificDestination)
    (hDsrc : D.addrs.src = addrOcts src) (hDsp : D.srcPort = Udp.replyPort sport.val)
    (hpp : p.port = s.port.val)
    (hpr : p.remote = remoteOf s.remote) (hpa : p.address.map Udp.Host.Address.octets = localOcts s.address)
    (hs0 : s.port ≠ 0#u16) :
    p.Receives D ↔ Takes s port sp src sport := by
  obtain ⟨b, hb, hbv⟩ := takes_spec s.address sp
  obtain ⟨b1, hb1, hb1v⟩ := from_remote_spec s.remote src sport
  have hfrom : p.FromRemote D ↔ b1 = true := by
    rw [hb1v]
    unfold Udp.Host.ReceivePort.FromRemote
    rw [hpr]
    rcases hr : s.remote with _ | ⟨a, pt⟩
    · simp [remoteOf]
    · simp only [remoteOf, Option.map_some, hDsrc, hDsp, toAddress_addrOcts, reduceCtorEq,
        false_or]
      constructor
      · rintro ⟨h1, h2⟩
        unfold Udp.replyPort at h2
        have hz : sport.val ≠ 0 := by
          intro h0; rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at h2; cases h2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hz), Option.some.injEq] at h2
        refine ⟨a, pt, {
          remote := rfl, port := UScalar.eq_of_val_eq h2.symm, port_ne := ?_,
          addr := h1 }⟩
        intro e; exact hz (by rw [e]; rfl)
      · rintro ⟨a', pt', hr'⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr'.remote)
        have h1 := hr'.port
        have h2 := hr'.port_ne
        refine ⟨hr'.addr, ?_⟩
        unfold Udp.replyPort
        have hz : sport.val ≠ 0 := fun e => h2 (UScalar.eq_of_val_eq e)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hz), h1]
  unfold Udp.Host.ReceivePort.Receives Takes
  rw [hfrom, hb, hb1, hpp, hDport, hDsd, hsd]
  simp only [Result.ok.injEq]
  have hport : s.port.val = port.val ↔ s.port = port :=
    ⟨fun h => UScalar.eq_of_val_eq h, fun h => h ▸ rfl⟩
  rw [hport]
  constructor
  · rintro ⟨rfl, ha, hr⟩
    refine ⟨rfl, hs0, hbv.2 ?_, hr⟩
    rcases ha with ha | ha
    · rw [ha] at hpa
      exact Or.inl (localOcts_none hpa.symm)
    · rw [hpa] at ha
      exact Or.inr ha
  · rintro ⟨rfl, -, hbt, hr⟩
    refine ⟨rfl, ?_, hr⟩
    rcases hbv.1 hbt with ha | ha
    · rw [ha] at hpa
      left
      cases h : p.address
      · rfl
      · rw [h] at hpa; simp [localOcts] at hpa
    · right
      rw [hpa, ha]

/-- They are the pair that `rfc/udp` reads. -/
theorem SameIp.ipAddrs {src dst : fictionet_core.addresses.Address} {A : Udp.IpAddrs} (h : SameIp src dst A) :
    Udp.Host.ipAddrs (toAddress src) (toAddress dst) = some A := by
  match src, dst, A, h with
  | .V4 _, .V4 _, .v4 _ _ _ _, ⟨rfl, rfl⟩ => rfl
  | .V6 _, .V6 _, .v6 _ _ _ _, ⟨rfl, rfl⟩ => rfl

theorem srcOf_eq {src dst : fictionet_core.addresses.Address} {A : Udp.IpAddrs}
    (h : SameIp src dst A) : Udp.Host.srcOf A = toAddress src ∧ Udp.Host.dstOf A = toAddress dst := by
  match src, dst, A, h with
  | .V4 _, .V4 _, .v4 _ _ _ _, ⟨hs, hd⟩ => subst hs hd; exact ⟨rfl, rfl⟩
  | .V6 _, .V6 _, .v6 _ _ _ _, ⟨hs, hd⟩ => subst hs hd; exact ⟨rfl, rfl⟩

theorem source_invalid_spec (src dst : fictionet_core.addresses.Address)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (A : Udp.IpAddrs) (hA : SameIp src dst A)
    (f : Udp.Host.SourceFacts) (h1 : f.directedBroadcast = UdpEffect.sourceIsBroadcast dg)
    (h2 : f.fromOutside = dg.from_outside) :
    ∃ b, source_invalid src dg = ok b ∧ b = Udp.Host.InvalidSource f (Udp.Host.srcOf A) := by
  rw [(srcOf_eq hA).1]
  rcases src with x | x
  · exact source_invalid_v4 x dg f h1 h2
  · exact source_invalid_v6 x dg f h2

theorem group_spec (d : fictionet_core.addresses.Address) :
    ∃ g, (match d with
      | .V4 a => do let i ← lift (core.num.U32.from_be_bytes a); group4 i
      | .V6 a => do let i ← lift (core.num.U128.from_be_bytes a); group6 i) = ok g ∧
      g = (toAddress d).groupAddress := by
  rcases d with x | x
  · obtain ⟨o, hx⟩ := v4_list x
    have hn := v4_num x o.b0 o.b1 o.b2 o.b3 hx
    obtain ⟨g, hg, hgv⟩ := group4_spec (core.num.U32.from_be_bytes x)
    refine ⟨g, by simp only [lift, bind_ok, hg], ?_⟩
    have l0 : o.b0.val < 256 := by scalar_tac
    have l1 : o.b1.val < 256 := by scalar_tac
    have l2 : o.b2.val < 256 := by scalar_tac
    have l3 : o.b3.val < 256 := by scalar_tac
    rw [Bool.eq_iff_iff, hgv, hn]
    simp only [toAddress, Udp.Host.Address.groupAddress, Udp.Host.Address.multicast,
      Udp.Host.Address.limitedBroadcast, hx, List.map_cons, List.map_nil, List.head?_cons,
      List.all_cons, List.all_nil, tn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, Bool.and_true]
    omega
  · obtain ⟨g, hg, hgv⟩ := group6_spec (core.num.U128.from_be_bytes x)
    obtain ⟨b0, rest, hx, hh⟩ := v6_head x
    refine ⟨g, by simp only [lift, bind_ok, hg], ?_⟩
    rw [Bool.eq_iff_iff, hgv, hh]
    simp [toAddress, Udp.Host.Address.groupAddress, Udp.Host.Address.multicast,
      Udp.Host.Address.limitedBroadcast, hx]

private def destinationGroup : fictionet_interface_datagrams.DatagramEndpoints → Bool
  | .V4 _ destination => UdpEffect.isGroup4 destination
  | .V6 _ destination => UdpEffect.isGroup6 destination

private def directedDelivery (endpoints : fictionet_interface_datagrams.DatagramEndpoints)
    (directed : Bool) : Bool :=
  match endpoints with
  | .V4 _ _ => directed
  | .V6 _ _ => false

/-- A carrier's typed delivery class subsumes IP destination groups, directed IPv4
broadcasts, and non-unicast link delivery. -/
theorem endpoints_delivery_nonunicast
    (endpoints : fictionet_interface_datagrams.DatagramEndpoints)
    (link : fictionet_interface_packets.LinkCast) (directed : Bool) :
    ∃ delivery, endpoints.delivery link directed = ok delivery ∧
      (!UdpEffect.deliveryIsUnicast delivery) =
        (destinationGroup endpoints || directedDelivery endpoints directed || !UdpEffect.linkIsUnicast link) := by
  cases link with
  | Multicast =>
    exact ⟨.Multicast, rfl, by simp [UdpEffect.deliveryIsUnicast, UdpEffect.linkIsUnicast]⟩
  | Broadcast =>
    exact ⟨.Broadcast, rfl, by simp [UdpEffect.deliveryIsUnicast, UdpEffect.linkIsUnicast]⟩
  | Unicast =>
    cases endpoints with
    | V4 source destination =>
      by_cases hdir : directed = true
      · exact ⟨.Broadcast, by simp [fictionet_interface_datagrams.DatagramEndpoints.delivery, hdir],
          by simp [directedDelivery, hdir, UdpEffect.deliveryIsUnicast, UdpEffect.linkIsUnicast]⟩
      · by_cases hmax : destination = core.num.U32.MAX
        · exact ⟨.Broadcast,
            by simp [fictionet_interface_datagrams.DatagramEndpoints.delivery, hdir, hmax],
            by simp [destinationGroup, UdpEffect.isGroup4, hmax, UdpEffect.deliveryIsUnicast,
              UdpEffect.linkIsUnicast]⟩
        · obtain ⟨top, shifted, asNat⟩ := shr28 destination
          have hg : top = 14#u32 ↔ destination.val / 268435456 = 14 :=
            ⟨fun h => by rw [← asNat, h]; rfl,
              fun h => UScalar.eq_of_val_eq (by rw [asNat]; exact h)⟩
          by_cases hm : top = 14#u32
          · exact ⟨.Multicast,
              by simp [fictionet_interface_datagrams.DatagramEndpoints.delivery, hdir, hmax, shifted, hm],
              by simp [destinationGroup, UdpEffect.isGroup4, hg.mp hm, UdpEffect.deliveryIsUnicast,
                UdpEffect.linkIsUnicast]⟩
          · exact ⟨.Unicast,
              by simp [fictionet_interface_datagrams.DatagramEndpoints.delivery, hdir, hmax, shifted, hm],
              by simp [destinationGroup, directedDelivery, UdpEffect.isGroup4, mt hg.mpr hm, hdir,
                hmax, UdpEffect.deliveryIsUnicast, UdpEffect.linkIsUnicast]⟩
    | V6 source destination =>
      obtain ⟨top, shifted, asNat, -⟩ :=
        Library.ok_of_spec (U128.ShiftRight_IScalar_spec destination 120#i32 (by decide) (by decide))
      rw [show (120#i32).toNat = 120 from rfl, Nat.shiftRight_eq_div_pow] at asNat
      have hg : top = 255#u128 ↔ destination.val / 2 ^ 120 = 255 :=
        ⟨fun h => by rw [← asNat, h]; rfl,
          fun h => UScalar.eq_of_val_eq (by rw [asNat]; exact h)⟩
      by_cases hm : top = 255#u128
      · exact ⟨.Multicast,
          by simp [fictionet_interface_datagrams.DatagramEndpoints.delivery, shifted, hm],
          by
            have group : UdpEffect.isGroup6 destination = true := decide_eq_true (hg.mp hm)
            simp [destinationGroup, group, UdpEffect.deliveryIsUnicast, UdpEffect.linkIsUnicast]⟩
      · exact ⟨.Unicast,
          by simp [fictionet_interface_datagrams.DatagramEndpoints.delivery, shifted, hm],
          by
            have group : UdpEffect.isGroup6 destination = false := decide_eq_false (mt hg.mpr hm)
            simp [destinationGroup, directedDelivery, group, UdpEffect.deliveryIsUnicast,
              UdpEffect.linkIsUnicast]⟩

theorem unanswerable_spec (src dst : fictionet_core.addresses.Address)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (A : Udp.IpAddrs) (hA : SameIp src dst A)
    (a : Udp.Host.Arrival)
    (delivery : (!UdpEffect.deliveryIsUnicast dg.delivery) =
      ((toAddress dst).groupAddress || a.directedBroadcast || a.linkBroadcast))
    (hsdb : a.sourceDirectedBroadcast = UdpEffect.sourceIsBroadcast dg)
    (hany : a.sourceAnycast = UdpEffect.sourceIsAnycast dg) :
    ∃ b, unanswerable src dst dg = ok b ∧ (b = true ↔ Udp.Host.IcmpErrorForbidden a A) := by
  obtain ⟨hs, hd⟩ := srcOf_eq hA
  obtain ⟨g, hg, hgv⟩ := group_spec dst
  have hn : ∃ n, not_single_host src dg = ok n ∧
      (n = true ↔ Udp.Host.NotSingleHost a.sourceFacts (toAddress src)) := by
    rcases src with x | x
    · exact nsh_v4 x dg a.sourceFacts hsdb
    · exact nsh_v6 x dg a.sourceFacts hany
  obtain ⟨n, hn, hnv⟩ := hn
  have hnr := UdpEffect.not_single_host_to_run hn
  refine ⟨((g || (¬ UdpEffect.deliveryIsUnicast dg.delivery)) || n), ?_, ?_⟩
  · rcases dst with y | y
    · simp only [lift, bind_ok] at hg
      exact UdpEffect.unanswerable_of_run (.v4 hg hnr)
    · simp only [lift, bind_ok] at hg
      exact UdpEffect.unanswerable_of_run (.v6 hg hnr)
  · unfold Udp.Host.IcmpErrorForbidden
    rw [hs, hd, ← hnv, show (decide (¬ UdpEffect.deliveryIsUnicast dg.delivery = true)) =
        !UdpEffect.deliveryIsUnicast dg.delivery from by
          cases UdpEffect.deliveryIsUnicast dg.delivery <;> rfl, delivery, hgv]
    simp only [Bool.or_eq_true, or_assoc]
    tauto

end UdpLayerRfc
