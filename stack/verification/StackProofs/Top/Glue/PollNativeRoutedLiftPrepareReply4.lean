import StackProofs.Top.Glue.PollNativeRoutedLiftPrepareOrderedHop4

/-! Exact silence and queued-reply witnesses for ordered routed IPv4 expiry. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- If every local IPv4 address has `hop4WithStatic ... = none` at the ordered
winner `sel`, then `OrderedExpire4ReplyOk` is impossible (ZERO `Routes4NoBcastTie`). -/
theorem routed_no_orderedExpire4ReplyOk_of_all_none
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState} {z : Zero} {srcU : U32}
    (hHost : st.hostConfig c₀ g4 g6 = hostOf c e4 e6 g4 g6)
    (hR4Eq : st.routes4 = r4) (hR6Eq : st.routes6 = r6)
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = srcU.bv)
    (hall_none : ∀ e ∈ e4, ∃ sel,
      OrderedRoute4Match r4 srcU.bv s.host.now.val sel ∧
      hop4WithStatic c e4 (redirOf s.host) sel e.address srcU 0#u8 = none) :
    ¬ ∃ fs, OrderedExpire4ReplyOk c₀ (st.hostConfig c₀ g4 g6) st.routes4 st.routes6 st.q.paths s.host.now.val z fs := by
  rw [hHost, hR4Eq, hR6Eq]
  rintro ⟨fs, hne, out, x, herr, hcar, hfw⟩
  obtain ⟨f0, hf0_mem⟩ := List.exists_mem_of_ne_nil fs hne
  have hf0_fh := (hfw f0 hf0_mem).2.2
  have hf0_tos := (hfw f0 hf0_mem).2.1
  have hown : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 out.header.src.toNat) = true :=
    herr.fields.src_own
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
  rw [hkey_f0] at hf0_fh
  obtain ⟨sel, ordered, noneAtSource⟩ := hall_none e_src he_mem
  obtain ⟨nextHop, someAtSource, _⟩ :=
    (routed_orderedFirstHopWithStatic_iff_orderedHop4
      (e6 := e6) (r6 := r6) (g4 := g4) (g6 := g6) (src := e_src.address) (tos := 0#u8)
      hinv.paths hinv.redirUsable hns ordered).mp hf0_fh
  rw [noneAtSource] at someAtSource
  cases someAtSource

/-- Queued ICMPv4 Time Exceeded frame from `v4.send` on `IpNativeRoutedInv`
satisfies `OrderedExpire4ReplyOk` under ONLY `r4 = [] ∨ NoStaleRoute4`. -/
theorem routed_orderedExpire4ReplyOk_of_queued_te
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState} {z : Zero}
    {from_ dstU srcU nh : U32} {sel : Option U32} {f : StackBoundary.Frame} {out : Ipv4Datagram} {quote : Slice U8}
    (hHost : st.hostConfig c₀ g4 g6 = hostOf c e4 e6 g4 g6)
    (hMtu : c.mtu = c₀.mtu) (hR4Eq : st.routes4 = r4) (hR6Eq : st.routes6 = r6)
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (hloc_f : IsLocal4 e4 from_) (hloc_d : IsLocal4 e4 dstU)
    (haddr_z : Addressed4 (hostOf { c with mtu := 1280#usize } e4 e6 g4 g6) z.invoking .unicast)
    (htrust : V4HeaderTrusted z.invoking) (hfo0 : v4FragmentOffset z.invoking = 0) (hmf1 : v4MF z.invoking = true)
    (hlg_f : z.linkGroup = false) (hdst_hdr : destination4 z.header = destination4 z.invoking)
    (hsrc_inv_u : source4 z.invoking = natBytes 4 srcU.val) (hdst_inv_u : destination4 z.invoking = natBytes 4 dstU.val)
    (hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = srcU.bv) (hdst_bv : BitVec.ofNat 32 (v4Dst z.invoking) = dstU.bv)
    (hs24_nz : srcU.val / 2 ^ 24 ≠ 0)
    (hno_icmp_err : v4Protocol z.invoking = 1 → z.invoking.length > v4HeaderLen z.invoking →
      icmp4IsErrorType (byteAt z.invoking (v4HeaderLen z.invoking)) = false)
    (hquote_w_8 : wire quote.val = z.invoking.take (v4HeaderLen z.invoking + 8))
    (hord : OrderedRoute4Match r4 srcU.bv s.host.now.val sel)
    (hhop : hop4WithStatic c e4 (redirOf s.host) sel from_ srcU 0#u8 = some nh)
    (hfnh : f.nextHop = natBytes 4 nh.val) (hftos : f.tos = 0) (hflen_le_mtu : f.bytes.length ≤ c.mtu.val)
    (hcar : Carries4 out f) (hwh : Ipv4Whole out)
    (htos_o : out.header.tos.toNat = 0) (httl_o : out.header.ttl.toNat = c.hop_limit.val)
    (hpr_o : out.header.protocol.toNat = 1) (hsrc_o : out.header.src = from_.bv) (hdst_o : out.header.dst = srcU.bv)
    (hx_o : Icmp4Encodes (.timeExceeded 1 (wire quote.val)) out.payload) :
    OrderedExpire4ReplyOk c₀ (st.hostConfig c₀ g4 g6) st.routes4 st.routes6 st.q.paths s.host.now.val z [f] := by
  let c576 : Config := { c with mtu := 1280#usize }
  have hok576 : ConfigOk c576 e4 e6 g4 g6 := hinv.cfgOk.toConfigOkWithMtu1280
  obtain ⟨hnb_f, hlt14_f, hne0_f, hne127_f⟩ := local4_facts c576 e4 e6 g4 g6 hok576 from_ hloc_f
  obtain ⟨hnb_d, hlt14_d, hne0_d, _⟩ := local4_facts c576 e4 e6 g4 g6 hok576 dstU hloc_d
  have hvs_src : srcU.val / 2 ^ 28 < 14 ∧ srcU.val / 2 ^ 24 ≠ 127 ∧
      srcU ≠ core.num.U32.MAX ∧ ¬ ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = srcU.val := by
    have hv := Addressed4.valid_source haddr_z
    rw [hsrc_inv_u, validSource4_hostOf_iff] at hv
    refine ⟨by omega, by omega, fun e => ?_, fun h => hv (Or.inr (Or.inr h))⟩
    have hv2 := congrArg UScalar.val e
    have hmax32 : core.num.U32.MAX.val = 4294967295 := by simp [core.num.U32.MAX, U32.rMax]
    rw [hmax32] at hv2; exact hv (Or.inl (by omega))
  have hnsupp : ¬ Icmp4ErrorSuppressed false
      (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩ := by
    intro hs
    rcases hs with hforb | ⟨hrot, _⟩
    · rcases hforb with ⟨hp1z, hlenz, herrz⟩ | hbc_d | hmc_d | hlim_d | h0_d | hlb | hfo_ne |
        h0_s | h127_s | hbc_s | hlim_s | hmc_s | hce_s
      · rw [hno_icmp_err hp1z hlenz] at herrz; cases herrz
      · rw [hdst_hdr, hdst_inv_u, broadcastTo4_hostOf_iff] at hbc_d; exact hnb_d hbc_d
      · unfold v4IsMulticast at hmc_d; rw [hdst_bv] at hmc_d; change dstU.val / 2 ^ 28 = 14 at hmc_d; omega
      · unfold v4IsLimitedBroadcast at hlim_d; rw [hdst_bv] at hlim_d; exact hnb_d (Or.inl (by simpa using hlim_d))
      · unfold v4IsThisNetwork at h0_d; rw [hdst_bv] at h0_d; change dstU.val / 2 ^ 24 = 0 at h0_d; omega
      · simp only [hlg_f, Bool.false_eq_true, ↓reduceIte] at hlb; cases hlb
      · exact hfo_ne hfo0
      · unfold v4IsThisNetwork at h0_s; rw [hsrc_bv] at h0_s; exact hs24_nz h0_s
      · unfold v4IsLoopback at h127_s; rw [hsrc_bv] at h127_s; exact hvs_src.2.1 h127_s
      · rw [hsrc_bv, show srcU.bv.toNat = srcU.val from rfl, broadcast4_hostOf_iff] at hbc_s; exact hvs_src.2.2.2 hbc_s
      · unfold v4IsLimitedBroadcast at hlim_s; rw [hsrc_bv] at hlim_s
        exact hvs_src.2.2.1 (UScalar.eq_of_val_eq (by simpa [core.num.U32.MAX, U32.rMax] using hlim_s))
      · unfold v4IsMulticast at hmc_s; rw [hsrc_bv] at hmc_s; change srcU.val / 2 ^ 28 = 14 at hmc_s; omega
      · unfold v4IsClassE at hce_s; rw [hsrc_bv] at hce_s; have h15 : srcU.val / 2 ^ 28 = 15 := hce_s.1; omega
    · cases hrot
  have hndir_dst : ¬ (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast (BitVec.ofNat 32 (v4Dst z.invoking)) := by
    rw [hdst_bv]; show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 dstU.val) = true
    rw [broadcast4_hostOf_iff]; intro h1; exact hnb_d (Or.inr (Or.inr h1))
  have hown_f : (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress out.header.src := by
    rw [hsrc_o]; show (hostOf c e4 e6 g4 g6).local4 (natBytes 4 from_.val) = true
    rw [local4_hostOf_iff]; exact hloc_f
  have hown_src_f : MaySendOwnSourceFields (hostAddresses (hostOf c e4 e6 g4 g6)) out.header.src := {
    own := hown_f
    not_this_network := by unfold v4IsThisNetwork; rw [hsrc_o]; exact hne0_f
    not_limited_broadcast := by unfold v4IsLimitedBroadcast; rw [hsrc_o]; intro e; exact hnb_f (Or.inl (by simpa using e))
    not_directed_broadcast := by
      rw [hsrc_o]; show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 from_.val) = true
      rw [broadcast4_hostOf_iff]; intro h1; exact hnb_f (Or.inr (Or.inr h1))
    not_multicast := by unfold v4IsMulticast; rw [hsrc_o]; change ¬ from_.val / 2 ^ 28 = 14; omega }
  have hmay_send : Ipv4HostMaySend (hostAddresses (hostOf c e4 e6 g4 g6)) false true false out :=
    Ipv4HostMaySendFields.spec {
      ttl_ne := by rw [httl_o]; have := hinv.cfgOk.hop_limit_pos; omega
      source_ok := Or.inl hown_src_f.spec
      dest_not_this_network := by unfold v4IsThisNetwork; rw [hdst_o]; exact hs24_nz
      loopback_off_network := fun _ => ⟨by unfold v4IsLoopback; rw [hsrc_o]; exact hne127_f,
        by unfold v4IsLoopback; rw [hdst_o]; exact hvs_src.2.1⟩
      link_broadcast_ok := fun h => by cases h }
  have herr_resp : Icmp4ErrorResponse (errorContext4 (hostOf c e4 e6 g4 g6) (hostOf c e4 e6 g4 g6).upper4)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩
      .reassemblyTimeout out (.timeExceeded 1 (wire quote.val)) := Icmp4ErrorResponseFields.spec {
    trusted := Or.inl htrust, router_short_total := fun h _ => by cases h
    not_suppressed := hnsupp, dst_not_directed_broadcast := hndir_dst
    src_own := hown_f, may_send := hmay_send, whole := hwh
    encodes := ⟨f.bytes, hcar.1⟩, protocol_icmp := hpr_o
    dst_eq := by dsimp only; rw [hdst_o, hsrc_bv]
    payload_encodes := hx_o, error_for := ⟨hfo0, hmf1, wire quote.val, rfl⟩
    quote := by rw [hquote_w_8]; exact ⟨List.take_prefix _ _, by simp⟩ }
  have hcar_rep : Carries4Reply (min (hostOf c e4 e6 g4 g6).mtu4
      (st.q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out))) out [f] := by
    left; refine ⟨f, rfl, hcar, ?_⟩
    rw [sendLimit_hostOf]
    simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte,
      hostOf, RfcFormIpReading.ipHostOf, min_self]
    exact hflen_le_mtu
  have hkey_f : Whole.key4 f.bytes = ⟨false, natBytes 4 from_.val, natBytes 4 srcU.val, 0⟩ := by
    rw [key4_of_carries4 hcar]; unfold Whole.key4Datagram
    rw [hsrc_o, hdst_o, htos_o]; rfl
  have hofh : OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 st.q.paths s.host.now.val
      (Whole.key4 f.bytes) f.nextHop := by
    rw [hkey_f, hfnh]
    exact (routed_orderedFirstHopWithStatic_iff_orderedHop4 hinv.paths hinv.redirUsable hns hord).mpr ⟨nh, hhop, rfl⟩
  refine ⟨by simp, out, .timeExceeded 1 (wire quote.val), by rw [hHost]; exact herr_resp,
    by rw [hHost]; exact hcar_rep, fun g hg => ?_⟩
  simp only [List.mem_singleton] at hg; subst hg
  exact ⟨by rw [← hMtu]; exact hflen_le_mtu, hftos, by rw [hHost, hR4Eq, hR6Eq]; exact hofh⟩

end StackGlue.Poll
