import StackProofs.Top.Glue.PollAnyIpNothingTaken4
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedHelpers
import StackProofs.Top.Glue.PollEntryIpConfiguredReasmWire
import IpLayer.Lemmas.V4.Base.V4Send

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
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) : liveAddrs4 s = e4 := by
  obtain ⟨s4, hs4, _, ht4⟩ := hinv.addr4
  have : s4 = s.host.v4.to_slice := Result.ok_injective hs4.symm
  subst this; simpa only [Array.val_to_slice, liveAddrs4] using ht4

theorem ipEvolvedInv_next_hop4_for_at
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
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
  rw [hinv.routes4Take] at hlpm
  rw [hinv.cfgEq, ipEvolvedInv_liveAddrs4 hinv] at hrun
  exact ⟨sg, hlpm, hrun⟩

theorem ipEvolvedInv_next_hop4_for
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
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
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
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
          s.host.icmp s.host.payload_max s.host.routes4_len s.host.routes6_len s.host.now
          s.host.last4_until s.host.last6_until s.host.routes4 s.host.routes6
          s.host.want_wake s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos
          s.host.redirect4_set s.host.redirect4_gw s.host.groups4_len s.host.groups6_len
          s.host.groups4 s.host.groups6 s.host.pmtu6 s.host.path_mtu_entries
          s.host.has_pmtu4 s.host.has_pmtu6 s.host.ident4 s.host.ident4_wake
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
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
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
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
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
  id : dg.header.identification = 0
  df : dg.header.df = true
  mf : dg.header.mf = false
  offset : dg.header.fragmentOffset = 0
  ttl : dg.header.ttl.toNat = c.hop_limit.val
  protocol : dg.header.protocol.toNat = 1
  src : dg.header.src.toNat = from_.val
  dst : dg.header.dst.toNat = to_.val
  options : dg.header.options = []
  encodes : Icmp4Encodes x dg.payload
  frame_len : f.bytes.length = 28 + data.length
  frame_tos : f.tos = 0
  inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ [f] }

structure V4SendEvolvedPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (data : Slice U8)
    (x : Icmp4Message) (h' : IpHostEV4 R MB) : Prop where
  run : v4.send (StackEffect.Tx.ipMem R MB) s.host (from_, to_) msg data = ok h'
  same_non_icmp : h' = { s.host with icmp := h'.icmp }
  outcome :
    (((c.mtu.val < 28 + data.length ∧ h' = s.host) ∨
      (NoHop4Static c e4 r4 (redirOf s.host) s.host.now from_ to_ 0#u8 ∧
        Host.next_hop4_for (StackEffect.Tx.ipMem R MB) s.host from_ to_ 0#u8 = ok none ∧ h' = s.host) ∨
      s.host.icmp.len.val = s.host.icmp.count.val) ∧
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q) ∨
    ∃ nh f dg, V4SendEvolvedQueued c e4 e6 r4 r6 g4 g6 s q from_ to_ data x h' nh f dg

private theorem listn_toList_inj_ev {n : Nat} {x y : Data.ListN.ListN U8 n}
    (h : x.toList = y.toList) : x = y := by
  induction x with
  | nil => cases y; rfl
  | cons a xs ih =>
    cases y with
    | cons b ys => simp only [Data.ListN.ListN.toList, List.cons.injEq] at h; rw [h.1, ih h.2]

private theorem listn_toList_len_ev {n : Nat} (x : Data.ListN.ListN U8 n) : x.toList.length = n := by
  induction x with | nil => rfl | cons _ _ ih => simp [Data.ListN.ListN.toList, ih]

/-- Native `v4.send` directly on `IpEvolvedInv` with arbitrary live static routes `r4`/`r6`. -/
theorem v4_send_evolved
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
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
      | .V4DestinationUnreachable _ _ | .V4TimeExceeded _ | .V4ParameterProblem _ _ =>
          (wire data.val).length ≥ 20 ∧ v4Version (wire data.val) = 4 ∧
          v4Ihl (wire data.val) ≥ 5 ∧ (wire data.val).length ≥ v4HeaderLen (wire data.val)
      | _ => True)
    (hfit_u32 : 28 + data.length ≤ Usize.max)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ h', V4SendEvolvedPost c e4 e6 r4 r6 g4 g6 s q from_ to_ msg data x h' := by
  have hcfg : s.host.config = c := hinv.cfgEq
  obtain ⟨_, hmtu_hi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hstep_len : v4.HEADER + 8#usize = ok 28#usize := by
    rw [hhdr4]
    obtain ⟨y, hy, hyv⟩ := ok_of_spec (show 20#usize + 8#usize ⦃ y => y.val = 28 ⦄ by step as ⟨y, hy⟩; exact hy)
    rw [hy]; congr 1; exact UScalar.eq_of_val_eq hyv
  obtain ⟨lenU, hadd_len, hlenU_val⟩ := ok_of_spec
    (show 28#usize + Slice.len data ⦃ y => y.val = 28 + data.length ⦄ by
      step as ⟨y, hy⟩; rw [hy]; simp [Slice.len, Slice.length])
  have sb : ∀ {α β : Type} {x : Result α} {a : α} {fn : α → Result β} {r : Result β},
      x = ok a → fn a = r → (do let y ← x; fn y) = r := fun hx hf => by rw [hx, bind_ok, hf]
  by_cases hgt_mtu : lenU > s.host.config.mtu
  · have hbig : c.mtu.val < 28 + data.length := by rw [hcfg] at hgt_mtu; scalar_tac
    refine ⟨s.host, ?_, rfl, Or.inl ⟨Or.inl ⟨hbig, rfl⟩, hinv⟩⟩
    unfold v4.send; refine sb hstep_len (sb hadd_len ?_); simp only [hgt_mtu, ↓reduceIte]
  · have hle_mtu : 28 + data.length ≤ c.mtu.val := by rw [hcfg] at hgt_mtu; scalar_tac
    have hfit_sz : 28 + data.length ≤ s.host.icmp.size.val := Nat.le_trans hle_mtu hinv.icmpSizeMtu
    obtain ⟨sg, hlpm, hhop⟩ := ipEvolvedInv_next_hop4_for (plain4 := plain4) hinv from_ to_ 0#u8
    cases hcase : hop4WithStatic c e4 (redirOf s.host) sg from_ to_ 0#u8 with
    | none =>
      rw [hcase, Option.map_none] at hhop
      refine ⟨s.host, ?_, rfl, Or.inl ⟨Or.inr (Or.inl ⟨⟨sg, hlpm, hcase⟩, hhop, rfl⟩), hinv⟩⟩
      unfold v4.send; refine sb hstep_len (sb hadd_len ?_); simp only [hgt_mtu, ↓reduceIte, hhop, bind_ok]
    | some nh =>
      rw [hcase, Option.map_some] at hhop
      by_cases hfull : s.host.icmp.len.val = s.host.icmp.count.val
      · obtain ⟨back, hslot, hback_eq⟩ :=
          slot_full (StackEffect.Tx.ipMem R MB) s.host.icmp q.owed hinv.owed hinv.icmpCountHalf hfull
        let h' := { s.host with icmp := back none }
        have hinv' : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q :=
          hinv.with_owed_sub (by simpa [h', hback_eq] using hinv.owed)
            (by simp [hback_eq]) (by simp [hback_eq]) (fun _ hf => hf)
        refine ⟨h', ?_, rfl, Or.inl ⟨Or.inr (Or.inr hfull), hinv'⟩⟩
        unfold v4.send; refine sb hstep_len (sb hadd_len ?_); simp only [hgt_mtu, ↓reduceIte, hhop, bind_ok, hslot]; rfl
      · have hlt_c : s.host.icmp.len.val < s.host.icmp.count.val := by have := hinv.owed.len_le; omega
        obtain ⟨place, back, hslotPost⟩ :=
          slot_push (StackEffect.Tx.ipMem R MB) hinv.memLaws s.host.icmp q.owed hinv.owed hinv.icmpCountHalf hlt_c
        have hngt : ¬ (lenU > Slice.len place) := by
          have : (Slice.len place).val = s.host.icmp.size.val := by simpa [Slice.len, Slice.length] using hslotPost.slot_length
          scalar_tac
        have hlen_le_pl : lenU.val ≤ place.length := by rw [hslotPost.slot_length]; simpa [hlenU_val] using hfit_sz
        obtain ⟨out0, back0, hidx0, hwin_out0⟩ := slice_to_mut_ok place { «end» := lenU } (by dsimp only; exact hlen_le_pl)
        have hout0_len : out0.length = 28 + data.length := by simpa [hlenU_val] using hwin_out0.length_eq
        obtain ⟨s_d, back1, hidx1, hwin_s_d⟩ := slice_from_mut_ok out0 { start := 28#usize } (by
          change 28 ≤ out0.length; rw [hout0_len]; omega)
        have hsd_eq_d : s_d.length = data.length := by
          have := hwin_s_d.length_eq; dsimp only at this; rw [hout0_len] at this; change s_d.length = 28 + data.length - 28 at this; omega
        obtain ⟨sd1, hcopy, hsd1_eq⟩ := ok_of_spec (show
            core.slice.Slice.copy_from_slice core.marker.CopyU8 s_d data ⦃ s' => s'.val = data.val ⦄ by
          step as ⟨s', hs'⟩; rw [hs'])
        let out1 := back1 sd1
        have hout1_len : out1.length = 28 + data.length := by
          have : out1.val.length = out0.val.length := by simp [out1, hwin_s_d.back_eq, hsd1_eq, List.length_setSlice!]
          simpa [Slice.length, hout0_len] using this
        have hout1_drop28 : out1.val.drop 28 = data.val := by
          rw [show out1.val = out0.val.setSlice! 28 data.val by simp [out1, hwin_s_d.back_eq, hsd1_eq]]
          have hl0 : out0.val.length = 28 + data.val.length := by simpa [Slice.length] using hout0_len
          rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
        obtain ⟨s2, back2, hidx2, hwin_s2⟩ := slice_from_mut_ok out1 { start := 20#usize } (by
          change 20 ≤ out1.length; rw [hout1_len]; omega)
        have hs2_len_eq : s2.length = 8 + data.length := by
          have := hwin_s2.length_eq; dsimp only at this; rw [hout1_len] at this; change s2.length = 28 + data.length - 20 at this; omega
        have hs2_drop8 : s2.val.drop 8 = data.val := by rw [hwin_s2.val_eq, List.drop_drop]; simpa using hout1_drop28
        have hwf_msg : match ({ checksum := 0#u16, message := msg } : fictionet_proto_ip.icmp.Header).message with
            | .V4DestinationUnreachable _ _ | .V4Redirect _ _ | .V4TimeExceeded _ =>
                let q0 := (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8
                q0.length ≥ 20 ∧ v4Version q0 = 4 ∧ v4Ihl q0 ≥ 5 ∧ q0.length ≥ v4HeaderLen q0
            | .V4ParameterProblem c0 p0 =>
                let q0 := (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8
                (q0.length ≥ 20 ∧ v4Version q0 = 4 ∧ v4Ihl q0 ≥ 5 ∧ q0.length ≥ v4HeaderLen q0) ∨
                (c0.val = 0 ∧ p0.val = 0 ∧ V4BadIhlReportable q0)
            | .V4TimestampRequest _ | .V4TimestampReply _ => s2.length = 20
            | .V4InformationRequest _ | .V4InformationReply _ => s2.length = 8
            | _ => True := by
          have hq_eq : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8 = wire data.val := by
            rw [← List.map_drop, hs2_drop8]; rfl
          cases msg <;> simp only [hq_eq] at hmsg_ok hquote_ok ⊢ <;> trivial
        obtain ⟨⟨r_w, s3⟩, hw_icmp, _⟩ := ok_of_spec (IcmpWrite.write_ok_cases { checksum := 0#u16, message := msg } s2)
        have hr_w_ok : ∃ nw : Usize, r_w = .Ok nw ∧ nw.val = 8 ∧ s3.length = s2.length := by
          cases r_w with
          | Ok nw =>
            obtain ⟨_, _, _, hwr⟩ := IcmpWrite.written _ s2 hw_icmp
            refine ⟨nw, rfl, ?_, hwr.length_eq⟩
            cases msg with
            | V4EchoReply _ => simpa [IcmpWrite.fieldsOf, Wire.beBytes] using hwr.length_eq_fields
            | V4DestinationUnreachable _ mtu =>
              cases mtu with | Unused => simpa [IcmpWrite.fieldsOf, Wire.beBytes] using hwr.length_eq_fields | Mtu _ => simp at hmsg_ok
            | V4TimeExceeded _ => simpa [IcmpWrite.fieldsOf, Wire.beBytes] using hwr.length_eq_fields
            | _ => simp at hmsg_ok
          | Err err =>
            exfalso
            obtain ⟨o', ho'⟩ := v4_icmp_write_ok msg s2 (by omega) (by
              cases msg with
              | V4EchoReply _ => trivial
              | V4DestinationUnreachable _ mtu => cases mtu with | Mtu _ => simp at hmsg_ok | Unused => exact hmsg_ok.1
              | V4TimeExceeded _ => exact hmsg_ok.1
              | _ => simp at hmsg_ok)
            rw [ho'] at hw_icmp; exact absurd (Prod.mk.inj (Result.ok_injective hw_icmp)).1 (fun h => by cases h)
        obtain ⟨nw, rfl, hnw8, hlen3_s2⟩ := hr_w_ok
        have hlen3_eq : s3.length = 8 + data.length := hlen3_s2.trans hs2_len_eq
        obtain ⟨ok_s, s6, hseal, _⟩ := IcmpChecksum.sealed4 s3
        have hws := IcmpWrite.icmp4_write_seal { checksum := 0#u16, message := msg } s2 hwf_msg
        rw [hw_icmp, bind_ok] at hws
        change (do let (ok', o') ← fictionet_proto_ip.icmp.seal4 s3; ok (core.result.Result.Ok (nw, ok'), o')) ⦃ _ ⦄ at hws
        rw [hseal, bind_ok] at hws
        change ok (core.result.Result.Ok (nw, ok_s), s6) ⦃ _ ⦄ at hws; rw [WP.spec_ok] at hws
        obtain ⟨_, hlen6, _, henc_i⟩ := hws
        let out2 := back2 s3
        have hout2_len : out2.length = 28 + data.length := by
          have : out2.val.length = out1.val.length := by simp [out2, hwin_s2.back_eq, List.length_setSlice!]
          simpa [Slice.length, hout1_len] using this
        obtain ⟨s5, back3, hidx3, hwin_s5⟩ := slice_from_mut_ok out2 { start := 20#usize } (by
          change 20 ≤ out2.length; rw [hout2_len]; omega)
        have hs5_is_s3 : s5 = s3 := by
          have hs5_v : s5.val = s3.val := by
            have hs5_eq : s5.val = out2.val.drop 20 := by simpa using hwin_s5.val_eq
            rw [hs5_eq, show out2.val = out1.val.setSlice! 20 s3.val by simp [out2, hwin_s2.back_eq]]
            have h1 : s3.val.length = 8 + data.length := by simpa [Slice.length] using hlen3_eq
            have h2 : out1.val.length = 28 + data.length := by simpa [Slice.length] using hout1_len
            rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
          cases s5 with | mk l5 a5 _ =>
          cases s3 with | mk l3 a3 _ =>
          have hl : l5 = l3 := by rw [← listn_toList_len_ev a5, ← listn_toList_len_ev a3]; exact congrArg List.length hs5_v
          subst hl; have ha : a5 = a3 := listn_toList_inj_ev hs5_v; subst ha; rfl
        rw [← hs5_is_s3] at hseal
        let out3 := back3 s6
        have hout3_len : out3.length = 28 + data.length := by
          have : out3.val.length = out2.val.length := by simp [out3, hwin_s5.back_eq, List.length_setSlice!]
          simpa [Slice.length, hout2_len] using this
        have hout3_drop20 : out3.val.drop 20 = s6.val := by
          rw [show out3.val = out2.val.setSlice! 20 s6.val by simp [out3, hwin_s5.back_eq]]
          have h1 : s6.val.length = 8 + data.length := by simpa [Slice.length] using hlen6.trans hs2_len_eq
          have h2 : out2.val.length = 28 + data.length := by simpa [Slice.length] using hout2_len
          rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
        let og4 : fictionet_proto_ip.ipv4.Outgoing :=
          { tos := 0#u8, identification := 0#u16, dont_fragment := true,
            ttl := c.hop_limit, protocol := 1#u8, source := from_, destination := to_ }
        obtain ⟨out4, dg, hw4, hwr4⟩ := Ipv4Write.header_written out3 og4 (by omega) (by omega)
        have hx_eq : Icmp4Encodes x dg.payload := by
          rw [hwr4.payload_eq, ← wire_eq, ← wire_drop, hout3_drop20]
          have hbv8 : ∀ u : U8, BitVec.ofNat 8 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp)
          have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp)
          have hd8 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8 = wire data.val := by
            rw [← List.map_drop, hs2_drop8]; rfl
          cases msg with
          | V4EchoReply _ => simp only at hmsg_ok; subst hmsg_ok; simpa [wire, hd8, hbv16] using henc_i
          | V4DestinationUnreachable _ mtu =>
            cases mtu with | Unused => obtain ⟨_, rfl⟩ := hmsg_ok; simpa [wire, hd8, hbv8] using henc_i | Mtu _ => simp at hmsg_ok
          | V4TimeExceeded _ => obtain ⟨_, rfl⟩ := hmsg_ok; simpa [wire, hd8, hbv8] using henc_i
          | _ => simp at hmsg_ok
        let place1 := back0 out4
        have hplace1_len : place1.length = s.host.icmp.size.val := by
          have : place1.val.length = place.val.length := by simp [place1, hwin_out0.back_eq, List.length_setSlice!]
          simpa [Slice.length, hslotPost.slot_length] using this
        have hplace1_take : place1.val.take lenU.val = out4.val := by
          rw [show place1.val = place.val.setSlice! 0 out4.val by simp [place1, hwin_out0.back_eq]]
          have hl4 : out4.val.length = lenU.val := by simpa [Slice.length, hlenU_val] using hwr4.length_eq.trans hout3_len
          unfold List.setSlice!
          simp only [Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, hl4, Nat.min_eq_left hlen_le_pl]
          rw [List.take_append_of_le_length (by simp [hl4]), List.take_take, Nat.min_self, List.take_of_length_le (by rw [hl4])]
        obtain ⟨_, _, _, _, _, hpush_fn⟩ := hslotPost.write_back place1 hplace1_len
        obtain ⟨icmp', hpush, howes', hcnt_eq', hsz_eq'⟩ := hpush_fn lenU
          (.V4 (core.num.U32.to_be_bytes nh)) (by simpa [hlenU_val] using hfit_sz)
        let f : StackBoundary.Frame := ⟨natBytes 4 nh.val, wire out4.val, 0⟩
        have hf_eq : (⟨addrOf (.V4 (core.num.U32.to_be_bytes nh)), wire (place1.val.take lenU.val), 0⟩ : StackBoundary.Frame) = f := by
          simp [f, addrOf, u32_to_be_bytes_wire, hplace1_take]
        rw [hf_eq] at howes'
        have hf_len : f.bytes.length = 28 + data.length := by
          dsimp only [f]; rw [wire_length]; exact hwr4.length_eq.trans hout3_len
        have hinv' := hinv.with_owed_push howes' hcnt_eq' hsz_eq' ⟨by omega, rfl⟩
        have hsend_eq : v4.send (StackEffect.Tx.ipMem R MB) s.host (from_, to_) msg data =
            ok { s.host with icmp := icmp' } := by
          have sb : ∀ {α β : Type} {x : Result α} {a : α} {fn : α → Result β} {r : Result β},
              x = ok a → fn a = r → (do let y ← x; fn y) = r := fun hx hf => by rw [hx, bind_ok, hf]
          unfold v4.send
          refine sb hstep_len ?_; refine sb hadd_len ?_
          refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hgt_mtu)) ?_
          refine sb hhop ?_; refine sb hslotPost.run ?_
          refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hngt)) ?_
          refine sb hidx0 ?_; refine sb hidx1 ?_; refine sb hcopy ?_
          refine sb (by rw [hhdr4]; exact hidx2) ?_; refine sb hw_icmp ?_
          refine sb (a := (true, s3)) (by
              change (do let b1 ← (match nw.val with | 8 => ok true | _ => ok false); ok (b1, s3)) = ok (true, s3)
              rw [hnw8]; exact bind_ok true _) ?_
          refine Eq.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)) ?_
          refine sb (by rw [hhdr4]; exact hidx3) ?_; refine sb hseal ?_
          refine sb (by simpa [og4, hcfg, v4.ICMP] using hw4) ?_
          refine Eq.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)) ?_
          exact sb hpush rfl
        refine ⟨{ s.host with icmp := icmp' }, hsend_eq, rfl, Or.inr ⟨nh, f, dg, {
          len_le_mtu := hle_mtu, hop := ⟨sg, hlpm, hcase⟩, nextHop_eq := rfl
          carries := ⟨hwr4.encodes, by dsimp only [f]; rw [hwr4.tos_eq]; rfl⟩
          whole := ⟨hwr4.offset_zero, hwr4.mf_clear⟩
          ihl := hwr4.ihl_eq, total_length := hwr4.total_length_eq.trans hout3_len
          tos := BitVec.eq_of_toNat_eq hwr4.tos_eq
          id := BitVec.eq_of_toNat_eq hwr4.identification_eq, df := hwr4.df_eq
          mf := hwr4.mf_clear, offset := BitVec.eq_of_toNat_eq hwr4.offset_zero, ttl := hwr4.ttl_eq
          protocol := hwr4.protocol_eq, src := hwr4.src_eq, dst := hwr4.dst_eq
          options := hwr4.options_nil, encodes := hx_eq, frame_len := hf_len
          frame_tos := rfl, inv := hinv' }⟩⟩

/-- `Host.tick` followed by `if routes4_len != 0 then Host.set_now else ok` on
`IpEvolvedInv` (monotonic for arbitrary `now : U64`). -/
theorem tick_and_set_now4_evolved
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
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
