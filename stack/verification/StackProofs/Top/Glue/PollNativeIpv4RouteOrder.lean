import StackProofs.Top.Glue.PollNativeIpv4RouteOrderSpec

/-! Selected-row IPv4 first-hop soundness and refusal completeness without
universal broadcast-tie disjointness, ordered ICMPv4 Time Exceeded outcome
classification, and selected-row `.Never .NoRoute` operative header readback. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section OrderedIpv4RouteOrderEffects

variable {R MB : Usize}

private theorem hop4WithStatic_fallback {c : Config} {e4 : List Cidr4}
    {ro : Option (U32 × U32 × U8 × U32)} {selected : Option U32} {src dst nh : U32} {tos : U8}
    (hdir : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false)
    (hmiss : ∀ rs rd rt rg, ro = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos))
    (hhop : hop4WithStatic c e4 ro selected src dst tos = some nh) :
    (match selected with
     | none => if c.gateway4 = 0#u32 then none else gatewayHop4 e4 c.gateway4
     | some gw => gatewayHop4 e4 gw) = some nh := by
  unfold hop4WithStatic at hhop
  simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hhop
  cases ro with
  | none => cases selected <;> exact hhop
  | some q =>
    rcases q with ⟨rs, rd, rt, rg⟩
    simp only [hmiss rs rd rt rg rfl, ↓reduceIte] at hhop
    cases selected <;> exact hhop

theorem orderedFirstHopWithStatic_of_orderedHop4_some
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {paths : HostPaths}
    (hPaths : PathsInv c (redirOf s.host) paths)
    (hRedir : RedirUsable e4 c (redirOf s.host))
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) paths)
    {now : U64} {src dst nh : U32} {tos : U8} {selected : Option U32}
    (hord : OrderedRoute4Match r4 dst.bv now.val selected)
    (hhop : hop4WithStatic c e4 (redirOf s.host) selected src dst tos = some nh) :
    OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now.val
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (natBytes 4 nh.val) := by
  let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
  have hd_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
      direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
    simp only [direct]; exact direct4_indep c e4 e6 g4 g6 _ _
  have hnot_rep : ∀ g, ¬ Replaceable (hostOf c e4 e6 g4 g6) paths false g := by
    intro g hr; unfold Replaceable at hr; rw [hPaths.1] at hr; simp at hr
  cases hdir : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
  | true =>
    unfold hop4WithStatic at hhop; simp only [hdir, ↓reduceIte, Option.some.injEq] at hhop
    subst hhop; exact .onLink (hd_eq.trans hdir)
  | false =>
    have hrem : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
      hd_eq.trans hdir
    rcases noStale with rfl | hns
    · have hsel : selected = none := by
        cases selected with
        | none => rfl
        | some nh' => obtain ⟨_, _, w, _⟩ := hord; have := w.idx_lt; simp at this
      subst hsel
      have hfh : FirstHop (hostOf c e4 e6 g4 g6) paths k (natBytes 4 nh.val) :=
        (firstHop4_iff_hop4For c e4 e6 g4 g6 (redirOf s.host) paths hPaths src dst tos (natBytes 4 nh.val)).mpr
          ⟨nh, hhop, rfl⟩
      have hlift : ∀ hop, FirstHop (hostOf c e4 e6 g4 g6) paths k hop →
          FirstHopWithStatic (hostOf c e4 e6 g4 g6) [] r6 paths now.val k hop := by
        intro hop h
        cases h with
        | onLink here => exact .onLink here
        | cached e rem found usable legal => exact .cached e rem found usable legal
        | byDefault _ rem noEnt listed usable legal =>
          exact .byDefault hop rem noEnt (by simp [LongestPrefixRoute4]) listed usable legal
      exact (orderedFirstHopWithStatic_v4_nil_iff _ _ _ _ _ rfl _).mpr (hlift _ hfh)
    · by_cases hredHit : ∃ rg, redirOf s.host = some (src, dst, tos, rg)
      · obtain ⟨rg, hred⟩ := hredHit
        have hnb := (hRedir src dst tos rg hred).2
        unfold hop4WithStatic at hhop
        simp only [hdir, Bool.false_eq_true, ↓reduceIte, hred, and_self, gatewayHop4, hnb,
          Option.some.injEq] at hhop
        subst hhop
        exact .cached ⟨k, natBytes 4 rg.val⟩ hrem (hPaths.2.2.2 src dst tos rg hred).2
          (hnot_rep _) (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl rg hnb)
      · have hmiss : ∀ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) →
            ¬ (rs = src ∧ rd = dst ∧ rt = tos) := fun rs rd rt rg hr ⟨rfl, rfl, rfl⟩ =>
          hredHit ⟨rg, hr⟩
        have hnoEnt : ∀ e, paths.route k = some e → Replaceable (hostOf c e4 e6 g4 g6) paths false e.gateway := by
          intro e he; rw [route_none_of_noStaleRoute4 hns src dst tos hmiss] at he; cases he
        have hdst_a4 : addr4 k.destination = dst.bv := by dsimp only [k]; rw [addr4_natBytes dst]
        have hfb := hop4WithStatic_fallback hdir hmiss hhop
        cases selected with
        | some gw =>
          simp only [gatewayHop4] at hfb
          cases hbc : bcastHop4 e4 gw with
          | true => simp [hbc] at hfb
          | false =>
            simp only [hbc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfb; subst hfb
            exact .static4 gw rfl hrem hnoEnt (by rw [hdst_a4]; exact hord)
              (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl gw hbc)
        | none =>
          by_cases h0 : c.gateway4 = 0#u32
          · simp [h0] at hfb
          · simp only [h0, ↓reduceIte, gatewayHop4] at hfb
            cases hbc : bcastHop4 e4 c.gateway4 with
            | true => simp [hbc] at hfb
            | false =>
              simp only [hbc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfb; subst hfb
              have hlisted : natBytes 4 c.gateway4.val ∈ defaultGateways (hostOf c e4 e6 g4 g6) false := by
                simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, h0]
              exact .byDefault (natBytes 4 c.gateway4.val) hrem hnoEnt
                (by dsimp only [k]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [addr4_natBytes dst]; exact hord)
                hlisted (hnot_rep _) (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl c.gateway4 hbc)

/-- Negative ordered hop completeness (**ZERO `Routes4NoBcastTie`**): when
`OrderedRoute4Match` selects `selected` and `hop4WithStatic` returns `none`,
no `OrderedFirstHopWithStatic` exists under `r4 = [] ∨ NoStaleRoute4`. -/
theorem not_orderedFirstHopWithStatic_of_orderedHop4_none
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {paths : HostPaths}
    (hPaths : PathsInv c (redirOf s.host) paths)
    (hRedir : RedirUsable e4 c (redirOf s.host))
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) paths)
    {now : U64} {src dst : U32} {tos : U8} {selected : Option U32}
    (hord : OrderedRoute4Match r4 dst.bv now.val selected)
    (hnone : hop4WithStatic c e4 (redirOf s.host) selected src dst tos = none) :
    ¬ ∃ hop, OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now.val
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop := by
  rintro ⟨hop, hfh⟩
  let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
  rcases noStale with rfl | hns
  · have hsel : selected = none := by
      cases selected with
      | none => rfl
      | some nh' => obtain ⟨_, _, w, _⟩ := hord; have := w.idx_lt; simp at this
    subst hsel
    have hfh0 : FirstHop (hostOf c e4 e6 g4 g6) paths k hop := by
      have hfw := hfh.toFirstHopWithStatic
      cases hfw with
      | onLink here => exact .onLink here
      | cached e rem found usable legal => exact .cached e rem found usable legal
      | static4 _ _ _ _ matched => simp [LongestPrefixRoute4] at matched
      | static6 _ hv6 => cases hv6
      | byDefault _ rem noEnt _ listed usable legal => exact .byDefault hop rem noEnt listed usable legal
    exact no_firstHop4_any_tos c e4 e6 g4 g6 (redirOf s.host) paths hPaths hRedir src dst tos
      hnone tos.val ⟨hop, hfh0⟩
  · have hd_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
        direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
      simp only [direct]; exact direct4_indep c e4 e6 g4 g6 _ _
    have hdir_f : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
      cases hd : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
      | false => rfl
      | true => unfold hop4WithStatic at hnone; simp [hd] at hnone
    have hrem : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
      hd_eq.trans hdir_f
    have hmiss : ∀ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) →
        ¬ (rs = src ∧ rd = dst ∧ rt = tos) := by
      intro rs rd rt rg hr ⟨rfl, rfl, rfl⟩
      have hnb := (hRedir rs rd rt rg hr).2
      unfold hop4WithStatic at hnone
      simp [hdir_f, hr, gatewayHop4, hnb] at hnone
    have hfb_none : (match selected with
        | none => if c.gateway4 = 0#u32 then none else gatewayHop4 e4 c.gateway4
        | some gw => gatewayHop4 e4 gw) = none := by
      unfold hop4WithStatic at hnone
      simp only [hdir_f, Bool.false_eq_true, ↓reduceIte] at hnone
      cases hred : redirOf s.host with
      | none => rw [hred] at hnone; exact hnone
      | some q4 =>
        rcases q4 with ⟨rs, rd, rt, rg⟩; rw [hred] at hnone
        simp only [hmiss rs rd rt rg hred, ↓reduceIte] at hnone; exact hnone
    have hdst_a4 : addr4 k.destination = dst.bv := by dsimp only [k]; rw [addr4_natBytes dst]
    cases hfh with
    | onLink here => rw [hrem] at here; cases here
    | static6 _ hv6 => cases hv6
    | cached e _ found _ _ => rw [route_none_of_noStaleRoute4 hns src dst tos hmiss] at found; cases found
    | static4 nh _ _ _ matched legal =>
      rw [hdst_a4] at matched
      have hsel_eq : selected = some nh := hord.unique matched
      subst hsel_eq
      simp only [gatewayHop4] at hfb_none
      have hbc : bcastHop4 e4 nh = true := by
        cases hb : bcastHop4 e4 nh with
        | true => rfl
        | false => simp [hb] at hfb_none
      exact illegal_of_bcastHop4 c e4 e6 g4 g6 k rfl hrem nh hbc legal
    | byDefault _ _ _ noStatic listed _ legal =>
      simp only [Bool.false_eq_true, ↓reduceIte] at noStatic
      rw [addr4_natBytes dst] at noStatic
      have hsel_eq : selected = none := hord.unique noStatic
      subst hsel_eq
      by_cases h0 : c.gateway4 = 0#u32
      · simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, h0] at listed
      · simp only [h0, ↓reduceIte, gatewayHop4] at hfb_none
        have hbc : bcastHop4 e4 c.gateway4 = true := by
          cases hb : bcastHop4 e4 c.gateway4 with
          | true => rfl
          | false => simp [hb] at hfb_none
        have hg_eq : hop = natBytes 4 c.gateway4.val := by
          simpa [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, h0] using listed
        subst hg_eq
        exact illegal_of_bcastHop4 c e4 e6 g4 g6 k rfl hrem c.gateway4 hbc legal

/-- No ordered IPv4 expiry reply exists when every local IPv4 source has no
selected-row hop at exact clock `eff` (**ZERO `Routes4NoBcastTie`**). -/
theorem no_orderedExpire4ReplyOk_of_all_none
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (hHost : st.hostConfig c₀ g4 g6 = hostOf c e4 e6 g4 g6)
    (hR4Eq : st.routes4 = r4) (hR6Eq : st.routes6 = r6)
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    {eff : U64} {srcU : U32} {z : Host.Zero} {selected : Option U32}
    (hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = srcU.bv)
    (hord : OrderedRoute4Match r4 srcU.bv eff.val selected)
    (hall_none : ∀ e ∈ e4, hop4WithStatic c e4 (redirOf s.host) selected e.address srcU 0#u8 = none) :
    ¬ ∃ fs, OrderedExpire4ReplyOk c₀ (st.hostConfig c₀ g4 g6) st.routes4 st.routes6 st.q.paths eff.val z fs := by
  rintro ⟨fs, hne, out, x, herr, hcar, hfw⟩
  obtain ⟨f0, hf0_mem⟩ := List.exists_mem_of_ne_nil fs hne
  have hf0_fh := (hfw f0 hf0_mem).2.2
  have hf0_tos := (hfw f0 hf0_mem).2.1
  have hown : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 out.header.src.toNat) = true := by
    rw [hHost] at herr; exact herr.fields.src_own
  let hsrc_u : U32 := UScalar.ofNat out.header.src.toNat
    (by have := out.header.src.isLt; change out.header.src.toNat ≤ 4294967295; omega)
  obtain ⟨e_src, he_mem, he_addr⟩ := (local4_hostOf_iff c e4 e6 g4 g6 hsrc_u).mp (by simpa [hsrc_u] using hown)
  have hdst_o : out.header.dst = BitVec.ofNat 32 (v4Src z.invoking) := herr.fields.dst_eq
  have hkey_f0 : Whole.key4 f0.bytes = ⟨false, natBytes 4 e_src.address.val, natBytes 4 srcU.val, 0⟩ := by
    have hcar0 : ∃ d, Carries4 d f0 ∧ d.header.src = out.header.src ∧ d.header.dst = out.header.dst := by
      rcases hcar with ⟨f1, rfl, hc1, _⟩ | ⟨_, dgs, hfrag, hlen, hzip⟩
      · simp only [List.mem_singleton] at hf0_mem; subst hf0_mem; exact ⟨out, hc1, rfl, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf0_mem
        have hjl : j < dgs.length := by omega
        have hmem_zip : (dgs[j]'hjl, fs[j]'hj) ∈ dgs.zip fs := by
          have hzlen : j < (dgs.zip fs).length := by simp [List.length_zip, hlen]; omega
          rw [← List.getElem_zip (l := dgs) (l' := fs) (i := j) (h := hzlen)]
          exact List.getElem_mem hzlen
        have hcf := (hzip _ hmem_zip).1
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hsrc_f, hdst_f, _⟩ :=
          hfrag.2.2.2.2.2 j (dgs[j]'hjl) (List.getElem?_eq_getElem hjl)
        exact ⟨dgs[j]'hjl, hcf, hsrc_f, hdst_f⟩
    obtain ⟨d0, hd0_car, hd0_src, hd0_dst⟩ := hcar0
    rw [key4_of_carries4 hd0_car]; unfold Whole.key4Datagram
    have htos_d : d0.header.tos.toNat = 0 := by rw [← hd0_car.2, hf0_tos]
    rw [hd0_src, hd0_dst, htos_d, he_addr, hdst_o, hsrc_bv]; simp [hsrc_u]
  rw [hHost, hR4Eq, hR6Eq, hkey_f0] at hf0_fh
  have hRedirUsable : RedirUsable e4 c (redirOf s.host) := fun rs rd rt rg hr => by
    have hset : s.host.redirect4_set = true := by
      unfold redirOf at hr; cases h1 : s.host.redirect4_set with
      | true => rfl | false => simp [h1] at hr
    have hgw : s.host.redirect4_gw = rg := by
      unfold redirOf at hr; simp [hset] at hr; exact hr.2.2.2
    rw [← hgw]; exact hinv.redirGateway hset
  exact not_orderedFirstHopWithStatic_of_orderedHop4_none hinv.paths hRedirUsable noStale
    hord (hall_none e_src he_mem) ⟨f0.nextHop, hf0_fh⟩

/-- Four-way native IPv4 Time Exceeded send classification under deterministic
ordered routing, separating oversize silence and ring saturation from
selected-row hop refusal and queued reply emission with exact bytes and
ordered first hop. -/
inductive OrderedTimeExceededOutcome
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (from_ to_ : U32) (data : Slice U8) (h' : StackHost R MB) (owe : List StackBoundary.Frame) : Prop where
  | nativeSilence (empty : owe = []) (sameLen : h'.icmp.len = s.host.icmp.len)
      (oversize : c.mtu.val < 28 + data.length)
  | ringFull (empty : owe = []) (sameLen : h'.icmp.len = s.host.icmp.len)
      (full : s.host.icmp.len.val = s.host.icmp.count.val)
  | hopRefused (empty : owe = []) (sameLen : h'.icmp.len = s.host.icmp.len)
      (selected : Option U32)
      (table : routes.lookup4 s.host.routes4.to_slice s.host.routes4_len to_ s.host.now = ok selected)
      (ordered : OrderedRoute4Match r4 to_.bv s.host.now.val selected)
      (noHop : hop4WithStatic c e4 (redirOf s.host) selected from_ to_ 0#u8 = none)
      (noOrderedFirstHop : (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) →
        ¬ ∃ hop, OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val
          ⟨false, natBytes 4 from_.val, natBytes 4 to_.val, 0⟩ hop)
  | queued (selected : Option U32) (nh : U32) (f : StackBoundary.Frame) (out : Ipv4Datagram)
      (single : owe = [f]) (incLen : h'.icmp.len.val = s.host.icmp.len.val + 1)
      (table : routes.lookup4 s.host.routes4.to_slice s.host.routes4_len to_ s.host.now = ok selected)
      (ordered : OrderedRoute4Match r4 to_.bv s.host.now.val selected)
      (hopEq : hop4WithStatic c e4 (redirOf s.host) selected from_ to_ 0#u8 = some nh)
      (orderedFirstHop : (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) →
        OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val
          ⟨false, natBytes 4 from_.val, natBytes 4 to_.val, 0⟩ (natBytes 4 nh.val))
      (frameHop : f.nextHop = natBytes 4 nh.val)
      (frameLen : f.bytes.length = 28 + data.length) (frameTos : f.tos = 0)
      (carries : Carries4 out f) (whole : Ipv4Whole out)
      (srcEq : out.header.src = from_.bv) (dstEq : out.header.dst = to_.bv)
      (encodes : Icmp4Encodes (.timeExceeded 1 (wire data.val)) out.payload)

private theorem icmp_slot_back_keeps
    {q : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)}
    {o : Option (Slice U8)}
    {back : Option (Slice U8) → icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)}
    (h : icmp.Icmp.slot (ipMem R MB) q = ok (o, back)) :
    ∀ x, (back x).len = q.len ∧ (back x).start = q.start ∧ (back x).count = q.count ∧ (back x).queue = q.queue := by
  unfold icmp.Icmp.slot at h
  obtain ⟨at_, _, h⟩ := Library.bind_ok_inv h
  change ite _ _ _ = _ at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    intro _; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    intro _; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem icmp_push_tail_hop
    {q q' : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)}
    {len : Usize} {hop : fictionet_core.addresses.Address}
    (h : icmp.Icmp.push (ipMem R MB) q len hop = ok q')
    (hinc : q'.len.val = q.len.val + 1)
    (hstart : q.start.val < q.count.val) (hlen : q.len.val < q.count.val)
    (hhalf : q.count.val + q.count.val ≤ Usize.max) (hroom : q.count.val ≤ 4) :
    q'.start = q.start ∧ q'.count = q.count ∧
      q'.queue.val[(q.start.val + q.len.val) % q.count.val]? = some ⟨len, hop⟩ := by
  unfold icmp.Icmp.push at h
  obtain ⟨at_, hnext, h⟩ := Library.bind_ok_inv h
  change ite _ _ _ = _ at h
  split at h
  · have := Result.ok_injective h; subst this; omega
  · have hat_eq : at_.val = (q.start.val + q.len.val) % q.count.val := by
      unfold icmp.Icmp.next at hnext
      have hnge : ¬ (q.len ≥ q.count) := by scalar_tac
      simp only [hnge, ↓reduceIte] at hnext
      obtain ⟨sum, hsum, hsumv⟩ := ok_of_spec (Usize.add_spec (x := q.start) (y := q.len) (by omega))
      rw [hsum, bind_ok] at hnext
      by_cases hge : sum ≥ q.count
      · simp only [hge, ↓reduceIte] at hnext
        obtain ⟨diff, hdiff, hdiffv⟩ := ok_of_spec (Usize.sub_spec (x := sum) (y := q.count) (by scalar_tac))
        have hd : diff = at_ := Result.ok_injective (hdiff.symm.trans hnext)
        subst hd
        have hlt2 : q.start.val + q.len.val < q.count.val + q.count.val := by omega
        have hge2 : q.count.val ≤ q.start.val + q.len.val := by scalar_tac
        rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
        omega
      · simp only [hge, ↓reduceIte, ok.injEq] at hnext
        subst hnext
        rw [Nat.mod_eq_of_lt (by scalar_tac)]
        exact hsumv
    obtain ⟨⟨sl, as_mut_back⟩, hmut, h⟩ := Library.bind_ok_inv h
    obtain ⟨sl1, hupd, h⟩ := Library.bind_ok_inv h
    obtain ⟨i1, _, h⟩ := Library.bind_ok_inv h
    have hq' : q' = { q with queue := as_mut_back sl1, len := i1 } := (Result.ok_injective h).symm
    subst hq'
    have hmut_rfl : (ipMem R MB).coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut q.queue =
        ok (q.queue.to_slice, fun s' => Array.from_slice q.queue s') := rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hmut_rfl.symm.trans hmut))
    have hat_lt : at_.val < q.queue.to_slice.length := by
      have hlen4 : q.queue.to_slice.length = 4 := by simp [Slice.length, Array.val_to_slice, q.queue.property]
      have : at_.val < q.count.val := by rw [hat_eq]; exact Nat.mod_lt _ (by omega)
      omega
    obtain ⟨sl1', hupd', hval1⟩ := ok_of_spec
      (Slice.update_spec q.queue.to_slice at_ ⟨len, hop⟩ hat_lt)
    have hsl1 : sl1 = sl1' := Result.ok_injective (hupd.symm.trans hupd')
    subst hsl1
    have hfrom : (Array.from_slice q.queue sl1).val = sl1.val := by
      unfold Array.from_slice
      have hsz : sl1.val.length = (4#usize).val := by
        rw [hval1, Slice.set_val_eq, List.length_set, Array.val_to_slice]; exact q.queue.property
      simp [hsz]
    refine ⟨rfl, rfl, ?_⟩
    show (Array.from_slice q.queue sl1).val[(q.start.val + q.len.val) % q.count.val]? = some ⟨len, hop⟩
    rw [hfrom, hval1, Slice.set_val_eq, ← hat_eq, List.getElem?_set_self (by simpa [Slice.length] using hat_lt)]

/-- Exact ordered classification of native `v4.send` for ICMPv4 Time Exceeded
on `IpNativeEvolvedInv` (ZERO `Routes4NoBcastTie`): distinguishes oversize
silence, ring saturation, selected-row hop refusal, and queued reply frames
while preserving exact bytes and owed-frame count. -/
theorem native_v4_send_time_exceeded_ordered_outcome
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (from_ to_ : U32) (data : Slice U8)
    (hquote_ok : (wire data.val).length ≥ 20 ∧ v4Version (wire data.val) = 4 ∧
      v4Ihl (wire data.val) ≥ 5 ∧ (wire data.val).length ≥ v4HeaderLen (wire data.val))
    (hfit_u32 : 28 + data.length ≤ Usize.max) :
    ∃ h' owe,
      v4.send (ipMem R MB) s.host (from_, to_) (.V4TimeExceeded 1#u8) data = ok h' ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe } ∧
      OrderedTimeExceededOutcome c e4 e6 r4 r6 g4 g6 s q from_ to_ data h' owe := by
  obtain ⟨h', owe, post⟩ := native_v4_send_time_exceeded_spec hinv from_ to_ data hquote_ok hfit_u32
  obtain ⟨selected, tableRun, hord, nhRun⟩ :=
    ipNative_next_hop4_at_ordered_lookup hinv from_ to_ 0#u8 s.host.now
  have hRedirUsable : RedirUsable e4 c (redirOf s.host) := fun rs rd rt rg hr => by
    have hset : s.host.redirect4_set = true := by
      unfold redirOf at hr; cases h1 : s.host.redirect4_set with
      | true => rfl | false => simp [h1] at hr
    have hgw : s.host.redirect4_gw = rg := by
      unfold redirOf at hr; simp [hset] at hr; exact hr.2.2.2
    rw [← hgw]; exact hinv.redirGateway hset
  refine ⟨h', owe, post.run, post.inv, ?_⟩
  rcases post.outcome with ⟨rfl, hbig | hnh_none | hfull⟩ |
    ⟨nh, f, out, rfl, _, hfnh, hflen, hftos, hcar, hwh, _, _, _, hsrc, hdst, henc⟩
  · have hsame : h'.icmp.len = s.host.icmp.len := by
      apply UScalar.eq_of_val_eq
      have h1 := post.inv.owed.frames_len; have h0 := hinv.owed.frames_len
      simp only [List.append_nil] at h1; omega
    exact .nativeSilence rfl hsame hbig
  · have hsame : h'.icmp.len = s.host.icmp.len := by
      apply UScalar.eq_of_val_eq
      have h1 := post.inv.owed.frames_len; have h0 := hinv.owed.frames_len
      simp only [List.append_nil] at h1; omega
    have hhopNone : hop4WithStatic c e4 (redirOf s.host) selected from_ to_ 0#u8 = none :=
      Library.ok_inj (nhRun.symm.trans hnh_none)
    exact .hopRefused rfl hsame selected tableRun hord hhopNone fun noStale =>
      not_orderedFirstHopWithStatic_of_orderedHop4_none hinv.paths hRedirUsable noStale hord hhopNone
  · have hsame : h'.icmp.len = s.host.icmp.len := by
      apply UScalar.eq_of_val_eq
      have h1 := post.inv.owed.frames_len; have h0 := hinv.owed.frames_len
      simp only [List.append_nil] at h1; omega
    exact .ringFull rfl hsame hfull
  · have hinc : h'.icmp.len.val = s.host.icmp.len.val + 1 := by
      have h1 := post.inv.owed.frames_len; have h0 := hinv.owed.frames_len
      simp only [List.length_append, List.length_singleton] at h1; omega
    have hhopSome : hop4WithStatic c e4 (redirOf s.host) selected from_ to_ 0#u8 = some nh := by
      have hsame_hop : Host.next_hop4_for_at (ipMem R MB) s.host from_ to_ 0#u8 s.host.now = ok (some nh) := by
        cases hres : hop4WithStatic c e4 (redirOf s.host) selected from_ to_ 0#u8 with
        | none =>
          exfalso
          have hnhNone : Host.next_hop4_for (ipMem R MB) s.host from_ to_ 0#u8 = ok none := by
            unfold Host.next_hop4_for; rw [nhRun, hres, bind_ok]
          have hrun_check := post.run
          unfold v4.send at hrun_check
          obtain ⟨_, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
          obtain ⟨_, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
          change ite _ _ _ = _ at hrun_check
          split at hrun_check
          · have hh := (Result.ok_injective hrun_check).symm; rw [hh] at hinc; omega
          · rw [hnhNone, bind_ok] at hrun_check
            have hh := (Result.ok_injective hrun_check).symm; rw [hh] at hinc; omega
        | some nh' =>
          have hnh' : Host.next_hop4_for_at (ipMem R MB) s.host from_ to_ 0#u8 s.host.now = ok (some nh') := by
            rw [nhRun, hres]
          have hnh4 : Host.next_hop4_for (ipMem R MB) s.host from_ to_ 0#u8 =
              ok (some (.V4 (core.num.U32.to_be_bytes nh'))) := by
            unfold Host.next_hop4_for; rw [hnh', bind_ok]; simp [(addrOf_v4 nh').1]
          have hlt_c : s.host.icmp.len.val < s.host.icmp.count.val := by
            have := post.inv.owed.len_le; dsimp only at this; rw [post.icmp_count_eq] at this; omega
          have hrun_check := post.run
          unfold v4.send at hrun_check
          obtain ⟨_, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
          obtain ⟨len0, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
          change ite _ _ _ = _ at hrun_check
          split at hrun_check
          · have hh := (Result.ok_injective hrun_check).symm; rw [hh] at hinc; omega
          · rw [hnh4, bind_ok] at hrun_check
            obtain ⟨⟨o1, slot_back⟩, hslot, hrun_check⟩ := Library.bind_ok_inv hrun_check
            have hbk := icmp_slot_back_keeps hslot
            cases o1 with
            | none =>
              have hh := (Result.ok_injective hrun_check).symm
              rw [hh] at hinc; dsimp only at hinc; rw [(hbk none).1] at hinc; omega
            | some place =>
              dsimp only at hrun_check
              change ite _ _ _ = _ at hrun_check
              split at hrun_check
              · have hh := (Result.ok_injective hrun_check).symm
                rw [hh] at hinc; dsimp only at hinc; rw [(hbk (some place)).1] at hinc; omega
              · obtain ⟨⟨_, index_mut_back⟩, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                obtain ⟨⟨_, _⟩, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                obtain ⟨_, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                obtain ⟨⟨_, _⟩, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                obtain ⟨⟨_, _⟩, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                obtain ⟨⟨_, _⟩, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                change ite _ _ _ = _ at hrun_check
                split at hrun_check
                · obtain ⟨⟨_, _⟩, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                  obtain ⟨⟨_, _⟩, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                  obtain ⟨⟨_, out4⟩, _, hrun_check⟩ := Library.bind_ok_inv hrun_check
                  change ite _ _ _ = _ at hrun_check
                  split at hrun_check
                  · obtain ⟨i4, hpush, hret⟩ := Library.bind_ok_inv hrun_check
                    have hh := Result.ok_injective hret
                    subst hh
                    have hbk1 := hbk (some (index_mut_back out4))
                    have hroom4 : s.host.icmp.count.val ≤ 4 := by
                      obtain ⟨ms0, _, hsl0⟩ := hinv.owed.slices
                      have hms0 : s.host.icmp.queue.to_slice = ms0 := Result.ok_injective hsl0.queue_ref
                      have hr0 := hsl0.message_room
                      rw [← hms0] at hr0
                      simpa [Slice.length, Array.val_to_slice, s.host.icmp.queue.property] using hr0
                    obtain ⟨hst4, hcnt4, hslot4⟩ := icmp_push_tail_hop hpush
                      (by dsimp only at hinc; rw [hbk1.1]; exact hinc)
                      (by rw [hbk1.2.1, hbk1.2.2.1]; exact hinv.owed.start_lt)
                      (by rw [hbk1.1, hbk1.2.2.1]; exact hlt_c)
                      (by rw [hbk1.2.2.1]; exact hinv.icmpCountHalf)
                      (by rw [hbk1.2.2.1]; exact hroom4)
                    rw [hbk1.1, hbk1.2.1, hbk1.2.2.1] at hslot4
                    rw [hbk1.2.1] at hst4
                    rw [hbk1.2.2.1] at hcnt4
                    obtain ⟨ms1, bs1, hsl1⟩ := post.inv.owed.slices
                    have hms1 : i4.queue.to_slice = ms1 := Result.ok_injective hsl1.queue_ref
                    subst hms1
                    obtain ⟨m1, hm1, _, hf1⟩ := hsl1.slots q.owed.length (by simp)
                    have hqlen : q.owed.length = s.host.icmp.len.val := hinv.owed.frames_len
                    rw [hqlen, hst4, hcnt4, Array.val_to_slice] at hm1
                    have hm_eq : m1 = ⟨len0, .V4 (core.num.U32.to_be_bytes nh')⟩ :=
                      Option.some.inj (hm1.symm.trans hslot4)
                    have hf_at : (q.owed ++ [f])[q.owed.length]'(by simp) = f := by simp
                    rw [hf_at, hm_eq] at hf1
                    have hnh_bytes : natBytes 4 nh.val = natBytes 4 nh'.val := by
                      have := congrArg StackBoundary.Frame.nextHop hf1
                      simpa [hfnh, frameAt, addrOf, u32_to_be_bytes_wire] using this
                    have hnh_eq : nh = nh' := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) hnh_bytes)
                    subst hnh_eq; exact hnh'
                  · have hh := (Result.ok_injective hrun_check).symm
                    rw [hh] at hinc; dsimp only at hinc; rw [(hbk (some _)).1] at hinc; omega
                · have hh := (Result.ok_injective hrun_check).symm
                  rw [hh] at hinc; dsimp only at hinc; rw [(hbk (some _)).1] at hinc; omega
      exact Library.ok_inj (nhRun.symm.trans hsame_hop)
    exact .queued selected nh f out rfl hinc tableRun hord hhopSome
      (fun noStale => orderedFirstHopWithStatic_of_orderedHop4_some hinv.paths hRedirUsable noStale hord hhopSome)
      hfnh hflen hftos hcar hwh hsrc hdst henc

/-- Selected-row `.Never .NoRoute` operative refusal theorem (**ZERO
`Routes4NoBcastTie`**): given `r4 = [] ∨ NoStaleRoute4`, an IPv4 `.Never .NoRoute`
header decision yields both the exact ordered selection `OrderedRoute4Match` at
exact clock `s.host.now` and the full operative `IpNativeHeaderClause`. -/
theorem ipNativeEvolvedAt_header_noRoute_v4_ordered
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never .NoRoute)) :
    let dst32 := core.num.U32.from_be_bytes da
    ∃ selected : Option U32,
      routes.lookup4 s.host.routes4.to_slice s.host.routes4_len dst32 s.host.now = ok selected ∧
      OrderedRoute4Match r4 dst32.bv s.host.now.val selected ∧
      IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  set dst32 := core.num.U32.from_be_bytes da
  obtain ⟨selected, tableRun, hord⟩ :=
    lookup4_ordered_spec s.host.routes4.to_slice s.host.routes4_len dst32 s.host.now
  have rows : s.host.routes4.to_slice.val.take s.host.routes4_len.val = r4 := by
    simpa only [Array.val_to_slice, liveRoutes4] using atSt.inv.routes4Take
  rw [rows] at hord
  refine ⟨selected, tableRun, hord, ?_⟩
  apply ipNativeEvolvedAt_header_noRoute_v4 atSt destination header
  intro hsome
  rcases noStale with rfl | hns
  · exfalso
    obtain ⟨_, _, hr, _⟩ := hsome
    simp at hr
  · left
    cases hFind : st.q.paths.route (sendKey (sendOf rq [])) with
    | none => rfl
    | some entry =>
      exfalso
      have hMem : entry ∈ st.q.paths.routes := by
        unfold HostPaths.route at hFind; exact List.mem_of_find?_eq_some hFind
      have hEntryKey : entry.key = sendKey (sendOf rq []) := by
        unfold HostPaths.route at hFind; simpa using List.find?_some hFind
      have hIs4 : entry.key.ipv6 = false := by
        rw [hEntryKey]; simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, destination]
      obtain ⟨rs, rd, rt, rg, hRedir, hKeyRed, _⟩ := hns entry hMem hIs4
      obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v4 atSt.inv atSt.aged destination
      have hEqO : o = .Never .NoRoute := Library.ok_inj (post.header_eq.symm.trans header)
      have refused := post.never .NoRoute hEqO
      simp only [ConfiguredHeaderRefusal, destination] at refused
      rcases refused with ⟨bad, _⟩ | ⟨_, sa, hSrcEq, hConf⟩ | ⟨_, bad, _⟩
      · cases bad
      · set src32 := core.num.U32.from_be_bytes sa
        have hSendKey : sendKey (sendOf rq []) =
            ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
          simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hSrcEq, destination,
            RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, src32, dst32,
            ← u32_from_be_bytes_wire]
        rw [hEntryKey, hSendKey] at hKeyRed
        have hrs : rs = src32 :=
          UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (congrArg PathKey.source hKeyRed).symm)
        have hrd : rd = dst32 :=
          UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (congrArg PathKey.destination hKeyRed).symm)
        have hrt : rt = rq.tos := UScalar.eq_of_val_eq (congrArg PathKey.tos hKeyRed).symm
        subst hrs; subst hrd; subst hrt
        have hRedNonBcast : bcastHop4 e4 rg = false := by
          unfold redirOf at hRedir
          split_ifs at hRedir with hSet
          injection hRedir with hProd
          have hRg : s.host.redirect4_gw = rg := congrArg (fun x => x.2.2.2) hProd
          exact hRg ▸ (atSt.inv.redirGateway hSet).2
        obtain ⟨_, _, hNone⟩ := hConf
        unfold hop4WithStatic at hNone
        dsimp only [dst32] at hRedir
        by_cases hDir : direct4 (hostOf c e4 [] [] []) (natBytes 4 src32.val) (natBytes 4 (core.num.U32.from_be_bytes da).val) = true
        · simp [hDir] at hNone
        · have hDirF : direct4 (hostOf c e4 [] [] []) (natBytes 4 src32.val) (natBytes 4 (core.num.U32.from_be_bytes da).val) = false :=
            Bool.eq_false_iff.mpr hDir
          simp [hDirF, hRedir, IpLayerHost.gatewayHop4, hRedNonBcast] at hNone
      · cases bad

end OrderedIpv4RouteOrderEffects

#print axioms orderedFirstHopWithStatic_of_orderedHop4_some
#print axioms not_orderedFirstHopWithStatic_of_orderedHop4_none
#print axioms no_orderedExpire4ReplyOk_of_all_none
#print axioms native_v4_send_time_exceeded_ordered_outcome
#print axioms ipNativeEvolvedAt_header_noRoute_v4_ordered

end StackGlue.Poll
