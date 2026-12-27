import StackProofs.Top.Glue.PollAnyIpNothingTaken4
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedHelpers
import StackProofs.Top.Glue.PollEntryIpConfiguredReasmWire
import IpLayer.Top.Error4.Send

/-! Evolved IPv4 routing lookup (`ipEvolvedInv_next_hop4_for`,
`ipEvolvedInv_source_for_error4`), static-route ICMPv4 sender (`v4_send_evolved`),
and monotonic clock helper (`tick_and_set_now4_evolved`) directly on `IpEvolvedInv`
with arbitrary live static routes `r4`/`r6`, retained legacy IPv4 owed frames, and
retained legacy IPv4 reassemblies. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

abbrev IpHostEV4 (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section EvolvedV4Routing

variable {R MB : Usize}

theorem ipEvolvedInv_liveAddrs4
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) : liveAddrs4 s = e4 := by
  obtain ⟨s4, hs4, _, ht4⟩ := hinv.addr4
  have : s4 = s.host.v4.to_slice := Result.ok_injective hs4.symm
  subst this; simpa only [Array.val_to_slice, liveAddrs4] using ht4

theorem ipEvolvedInv_next_hop4_for_at
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (src dst : U32) (tos : U8) (now : U64)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ sg : Option U32,
      LongestPrefixRoute4
        (r4.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (sg.map UScalar.bv) ∧
      Host.next_hop4_for_at (StackEffect.Tx.ipMem R MB) s.host src dst tos now =
        ok (hop4WithStatic c e4 (redirOf s.host) sg src dst tos) := by
  obtain ⟨sg, hlpm, hrun⟩ := ip_next_hop4_live_lookup hinv.bounds src dst tos now
    (own_source4_none_taken hinv.cfgEq hinv.routes4Take plain4 hinv.addr4 hinv.addr6 _)
  replace hlpm := longest4_tried hlpm
  rw [hinv.routes4Take] at hlpm
  rw [hinv.cfgEq, ipEvolvedInv_liveAddrs4 hinv] at hrun
  exact ⟨sg, hlpm, hrun⟩

theorem ipEvolvedInv_next_hop4_for
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (src dst : U32) (tos : U8)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ sg : Option U32,
      LongestPrefixRoute4
        (r4.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv s.host.now.val (sg.map UScalar.bv) ∧
      Host.next_hop4_for (StackEffect.Tx.ipMem R MB) s.host src dst tos =
        ok ((hop4WithStatic c e4 (redirOf s.host) sg src dst tos).map
          (fun gateway => .V4 (core.num.U32.to_be_bytes gateway))) := by
  obtain ⟨sg, hlpm, hrun⟩ := ipEvolvedInv_next_hop4_for_at (plain4 := plain4) hinv src dst tos s.host.now
  refine ⟨sg, hlpm, ?_⟩
  unfold Host.next_hop4_for; rw [hrun, bind_ok]
  cases hop4WithStatic c e4 (redirOf s.host) sg src dst tos with
  | none => rfl
  | some _ => simp [addresses.Address.v4, lift]

private theorem source_for_error4_loop_evolved
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {s4 : Slice Cidr4}
    (hs4le : s.host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take s.host.v4_len.val = e4)
    (dst src : U32) (hloc_d : IsLocal4 e4 dst)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∀ (n : Nat) (k : Usize), s.host.v4_len.val - k.val = n →
      ∃ from_,
        v4.source_for_error4_loop (StackEffect.Tx.ipMem R MB)
          s.host.config s.host.v4 s.host.v4_len s.host.v6 s.host.v6_len
          s.host.last4 s.host.last6 s.host.limit s.host.limit4
          s.host.icmp s.host.payload_max s.host.routes4_len s.host.routes6_len s.host.default4 s.host.default6 s.host.now
          s.host.last4_until s.host.last6_until s.host.routes4 s.host.routes6
          s.host.want_wake s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos
          s.host.redirect4_set s.host.redirect4_gw s.host.groups4_len s.host.groups6_len
          s.host.groups4 s.host.groups6 s.host.pmtu6 s.host.path_mtu_entries
          s.host.has_pmtu4 s.host.has_pmtu6 s.host.ident4
          s.host.link_mtu6 s.host.six s.host.acquiring4 s.host.pmtu4
          s.host.address_limits s.host.route_limits dst src s4 k = ok from_ ∧
        IsLocal4 e4 from_ ∧
        (Host.next_hop4_for (StackEffect.Tx.ipMem R MB) s.host from_ src 0#u8 = ok none →
          ∀ e ∈ (s4.val.take s.host.v4_len.val).drop k.val,
            NoHop4Static c e4 r4 (redirOf s.host) s.host.now e.address src 0#u8) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [v4.source_for_error4_loop]
    have hge : ¬ (k < s.host.v4_len) := by show ¬ (k.val < s.host.v4_len.val); omega
    have hnil : (s4.val.take s.host.v4_len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hs4le; omega
    exact ⟨dst, by simp only [hge, ↓reduceIte], hloc_d, fun _ e he => by rw [hnil] at he; cases he⟩
  | succ n ih =>
    intro k hk
    rw [v4.source_for_error4_loop]
    by_cases hlt : k < s.host.v4_len
    · have hklt_v : k.val < s.host.v4_len.val := by scalar_tac
      have hklt_s : k.val < s4.length := by omega
      obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Slice.index_usize_spec s4 k hklt_s)
      have hdrop : (s4.val.take s.host.v4_len.val).drop k.val =
          c1 :: (s4.val.take s.host.v4_len.val).drop (k.val + 1) := by
        have hkl : k.val < (s4.val.take s.host.v4_len.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hs4le; omega
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take, hc1v]
      have hc1_mem : c1 ∈ e4 := by
        rw [← hs4eq]; exact List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self)
      obtain ⟨sg, hlpm, hnh⟩ := ipEvolvedInv_next_hop4_for (plain4 := plain4) hinv c1.address src 0#u8
      cases hhop : hop4WithStatic c e4 (redirOf s.host) sg c1.address src 0#u8 with
      | some y =>
        rw [hhop, Option.map_some] at hnh
        refine ⟨c1.address, ?_, ⟨c1, hc1_mem, rfl⟩, fun hnone => ?_⟩
        · simp only [hlt, ↓reduceIte, hc1, bind_ok]; rw [hnh, bind_ok]; rfl
        · exfalso; cases Result.ok_injective (hnh.symm.trans hnone)
      | none =>
        rw [hhop, Option.map_none] at hnh
        obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        obtain ⟨from_, hrec, hloc_f, hall_rest⟩ := ih k1 (by rw [hk1v]; scalar_tac)
        refine ⟨from_, ?_, hloc_f, fun hnone e he => ?_⟩
        · simp only [hlt, ↓reduceIte, hc1, bind_ok]; rw [hnh, bind_ok]
          simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hk1, bind_ok, hrec]
        · rw [hdrop, List.mem_cons] at he
          rcases he with rfl | htail
          · exact ⟨sg, hlpm, hhop⟩
          · exact hall_rest hnone e (by rw [hk1v]; simpa using htail)
    · have hge : s.host.v4_len.val ≤ k.val := by scalar_tac
      have hnil : (s4.val.take s.host.v4_len.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hs4le; omega
      exact ⟨dst, by simp only [hlt, ↓reduceIte], hloc_d, fun _ e he => by rw [hnil] at he; cases he⟩

theorem ipEvolvedInv_source_for_error4
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (dst src : U32) (hloc_d : IsLocal4 e4 dst)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ from_,
      v4.source_for_error4 (StackEffect.Tx.ipMem R MB) s.host dst src = ok from_ ∧
      IsLocal4 e4 from_ ∧
      (Host.next_hop4_for (StackEffect.Tx.ipMem R MB) s.host from_ src 0#u8 = ok none →
        ∀ e ∈ e4, NoHop4Static c e4 r4 (redirOf s.host) s.host.now e.address src 0#u8) := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨sg, _, hnh⟩ := ipEvolvedInv_next_hop4_for (plain4 := plain4) hinv dst src 0#u8
  cases hhop : hop4WithStatic c e4 (redirOf s.host) sg dst src 0#u8 with
  | some y =>
    rw [hhop, Option.map_some] at hnh
    refine ⟨dst, ?_, hloc_d, fun hnone => ?_⟩
    · unfold v4.source_for_error4; rw [hnh, bind_ok]; rfl
    · exfalso; cases Result.ok_injective (hnh.symm.trans hnone)
  | none =>
    rw [hhop, Option.map_none] at hnh
    obtain ⟨from_, hloop, hloc_f, hall⟩ :=
      source_for_error4_loop_evolved (plain4 := plain4) hinv hs4le hs4eq dst src hloc_d s.host.v4_len.val 0#usize (by simp)
    refine ⟨from_, ?_, hloc_f, fun hnone e he => hall hnone e (by simpa [hs4eq] using he)⟩
    unfold v4.source_for_error4; rw [hnh, bind_ok]
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have hs4' : Array.Insts.CoreConvertAsRefSlice.as_ref s.host.v4 = ok s4 := hs4
    rw [hs4', bind_ok, hloop]

end EvolvedV4Routing

section V4SendEvolved

variable {R MB : Usize}

structure V4SendEvolvedQueued
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (from_ to_ : U32) (data : Slice U8) (x : Icmp4Message)
    (h' : IpHostEV4 R MB) (nh : U32) (f : StackBoundary.Frame) (dg : Ipv4Datagram) : Prop where
  len_le_mtu : 28 + data.length ≤ c.mtu.val
  hop : FirstHop4Static c e4 r4 (redirOf s.host) s.host.now from_ to_ 0#u8 nh
  nextHop_eq : f.nextHop = natBytes 4 nh.val
  carries : Carries4 dg f
  whole : Ipv4Whole dg
  ihl : dg.header.ihl.toNat = 5
  total_length : dg.header.totalLength.toNat = 28 + data.length
  tos : dg.header.tos = 0
  ttl : dg.header.ttl.toNat = c.hop_limit.val
  protocol : dg.header.protocol.toNat = 1
  src : dg.header.src.toNat = from_.val
  dst : dg.header.dst.toNat = to_.val
  encodes : Icmp4Encodes x dg.payload
  frame_len : f.bytes.length = 28 + data.length
  frame_tos : f.tos = 0
  inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ [f] }

structure V4SendEvolvedPost
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (data : Slice U8)
    (x : Icmp4Message) (h' : IpHostEV4 R MB) : Prop where
  run : v4.send (StackEffect.Tx.ipMem R MB) s.host (from_, to_) msg data = ok h'
  same_non_icmp : h' = { s.host with icmp := h'.icmp }
  outcome :
    ((c.mtu.val < 28 + data.length ∨
      (NoHop4Static c e4 r4 (redirOf s.host) s.host.now from_ to_ 0#u8 ∧
        Host.next_hop4_for (StackEffect.Tx.ipMem R MB) s.host from_ to_ 0#u8 = ok none) ∨
      s.host.icmp.len.val = s.host.icmp.count.val) ∧
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q) ∨
    ∃ nh f dg, V4SendEvolvedQueued c e4 e6 r4 r6 g4 g6 s q from_ to_ data x h' nh f dg

/-- Native `v4.send` directly on `IpEvolvedInv` with arbitrary live static routes `r4`/`r6`. -/
theorem v4_send_evolved
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (data : Slice U8)
    (x : Icmp4Message)
    (hmsg_ok : match msg with
      | .V4EchoReply e => x = .echoReply 0 e.identifier.bv e.sequence.bv (wire data.val)
      | .V4DestinationUnreachable code .Unused => (code.val = 2 ∨ code.val = 3) ∧
          x = .destinationUnreachable code.bv none (wire data.val)
      | .V4TimeExceeded code => code.val = 1 ∧ x = .timeExceeded code.bv (wire data.val)
      | _ => False)
    (hquote_ok : match msg with
      | .V4DestinationUnreachable _ _ | .V4TimeExceeded _ =>
          (wire data.val).length ≥ 20 ∧ v4Version (wire data.val) = 4 ∧
          v4Ihl (wire data.val) ≥ 5 ∧ (wire data.val).length ≥ v4HeaderLen (wire data.val)
      | _ => True)
    (hfit_u32 : 28 + data.length ≤ Usize.max)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ h', V4SendEvolvedPost c e4 e6 r4 r6 g4 g6 s q from_ to_ msg data x h' := by
  obtain ⟨mtu_ge, mtu_le⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  obtain ⟨gateway, longest, routed⟩ := ipEvolvedInv_next_hop4_for (plain4 := plain4) hinv from_ to_ 0#u8
  obtain ⟨h', owe, sent⟩ := v4_send_hop hinv.memLaws hinv.cfgEq (by omega) mtu_le hinv.owed hinv.icmpSizeMtu
    hinv.icmpCountHalf from_ to_ msg (.inl rfl) x hmsg_ok hquote_ok hfit_u32 routed
  have inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe } := by
    rw [sent.kept]
    exact hinv.with_owed_push sent.owes sent.count sent.size fun f member => (sent.frame.2 f member).2
  refine ⟨h', sent.run, sent.kept, sent.outcome.imp ?_ ?_⟩
  · rintro ⟨rfl, why⟩
    exact ⟨why.imp_right (.imp_left fun no => ⟨⟨gateway, longest, no⟩, by rw [routed, no]; rfl⟩), by simpa using inv⟩
  · rintro ⟨nh, f, out, rfl, some_, frame⟩
    exact ⟨nh, f, out, {
      len_le_mtu := frame.length_eq ▸ frame.fits
      hop := ⟨gateway, longest, some_⟩
      nextHop_eq := frame.next_hop
      carries := frame.carries.carries (frame.length_eq ▸ frame.fits)
      whole := frame.unfragmented
      ihl := frame.ihl_eq
      total_length := frame.total_length_eq
      tos := BitVec.eq_of_toNat_eq frame.tos_zero
      ttl := frame.ttl_eq
      protocol := frame.protocol_icmp
      src := congrArg BitVec.toNat frame.src_eq
      dst := congrArg BitVec.toNat frame.dst_eq
      encodes := frame.payload_encodes
      frame_len := frame.length_eq
      frame_tos := frame.tos
      inv := inv }⟩

/-- `Host.tick` followed by `if routes4_len != 0 then Host.set_now else ok` on
`IpEvolvedInv` (monotonic for arbitrary `now : U64`). -/
theorem tick_and_set_now4_evolved
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64) :
    ∃ eff h',
      (do
        let (now1, h1) ← Host.tick (StackEffect.Tx.ipMem R MB) s.host now
        if h1.routes4_len != 0#usize then Host.set_now (StackEffect.Tx.ipMem R MB) h1 now1
        else ok h1) = ok h' ∧
      h'.now = eff ∧ eff.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
      eff.val < U64.max ∧ s.host.now.val ≤ eff.val ∧
      h'.limit = s.host.limit ∧ h'.config = s.host.config ∧
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
  obtain ⟨eff, h1, htick⟩ := host_tick_val (StackEffect.Tx.ipMem R MB) s.host now
  have hh1 := htick.host_eq; subst hh1
  have heff_val : eff.val = max (min now.val (U64.max - 1)) s.host.now.val := by
    rw [htick.eff_val]; exact Nat.max_comm _ _
  have heff_ge : s.host.now.val ≤ eff.val := by rw [heff_val]; exact Nat.le_max_right _ _
  have heff_lt : eff.val < U64.max := by have := hinv.nowBelowMax; omega
  have hinv1 := hinv.with_now heff_ge heff_lt
  by_cases hr4 : s.host.routes4_len = 0#usize
  · refine ⟨eff, { s.host with now := eff }, ?_, rfl, heff_val, heff_lt, heff_ge, rfl, rfl, hinv1⟩
    rw [htick.run, bind_ok]; change (if s.host.routes4_len != 0#usize then _ else _) = _; simp [hr4]
  · have hct_eff : callNow eff = eff := by
      apply UScalar.eq_of_val_eq; rw [callNow_val]; omega
    obtain ⟨h2, hset, hnow2, hlim2, _, hinv2⟩ := hinv1.with_set_now eff (by rw [hct_eff])
    refine ⟨eff, h2, ?_, hnow2.trans hct_eff, heff_val, heff_lt, heff_ge, hlim2,
      by rw [hinv2.cfgEq, hinv.cfgEq], hinv2⟩
    rw [htick.run, bind_ok]; change (if s.host.routes4_len != 0#usize then _ else _) = _
    have hne : (s.host.routes4_len != 0#usize) = true := by simpa using hr4
    simp only [hne, ↓reduceIte]; exact hset

end V4SendEvolved

#print axioms ipEvolvedInv_liveAddrs4
#print axioms ipEvolvedInv_next_hop4_for_at
#print axioms ipEvolvedInv_next_hop4_for
#print axioms ipEvolvedInv_source_for_error4
#print axioms v4_send_evolved
#print axioms tick_and_set_now4_evolved

end StackGlue.Poll
