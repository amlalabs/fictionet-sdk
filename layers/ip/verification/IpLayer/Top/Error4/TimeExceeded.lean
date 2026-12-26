import IpLayer.Lemmas.SpecFields.Icmp4Error
import IpLayer.Lemmas.SpecFields.MaySend
import IpLayer.Lemmas.V4.NoErrorAbout
import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk
import IpLayer.Top.Error4.Whole

/-! The ICMPv4 Time Exceeded about a fragment whose reassembly ended its time, as RFC 792 and
RFC 1122 3.2.2 want it, for any host that has the source and knows the broadcast addresses of
`e4`: the host as it is, and the host that takes the fragment's destination in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- What an IPv4 address must be for an error from it, or about a datagram to it. -/
structure SingleHost4 (e4 : List Cidr4) (a : U32) : Prop where
  narrow : ¬ IsBcast4 e4 a
  low : a.val / 268435456 < 14
  notZero : a.val / 16777216 ≠ 0
  notLoop : a.val / 16777216 ≠ 127

/-- An address the host holds is one. -/
theorem SingleHost4.of_local {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    (valid : ConfigOk c e4 e6 g4 g6) {a : U32} (held : IsLocal4 e4 a) : SingleHost4 e4 a :=
  let ⟨narrow, low, notZero, notLoop⟩ := local4_facts c e4 e6 g4 g6 valid a held
  ⟨narrow, low, notZero, notLoop⟩

theorem timeExceeded4_response {cfg : HostConfig} {e4 : List Cidr4}
    (broadcast : ∀ a : U32, cfg.broadcast4 (natBytes 4 a.val) = true ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = a.val)
    (broadcastTo : ∀ a : U32, broadcastTo4 cfg (natBytes 4 a.val) = true ↔ IsBcast4 e4 a)
    {z : Zero} {from_ dstU srcU : U32} {out : Ipv4Datagram} {quote : Slice U8} {bytes : List UInt8}
    (own : cfg.local4 (natBytes 4 from_.val) = true)
    (fromSingle : SingleHost4 e4 from_) (dstSingle : SingleHost4 e4 dstU)
    (hvs_src : srcU.val / 2 ^ 28 ≠ 14 ∧ srcU.val / 2 ^ 24 ≠ 127 ∧
      srcU ≠ core.num.U32.MAX ∧ ¬ ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = srcU.val)
    (htrust : V4HeaderTrusted z.invoking) (hfo0 : v4FragmentOffset z.invoking = 0) (hmf1 : v4MF z.invoking = true)
    (hlg_f : z.linkGroup = false) (hdst_hdr : destination4 z.header = destination4 z.invoking)
    (hdst_inv_u : destination4 z.invoking = natBytes 4 dstU.val)
    (hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = srcU.bv) (hdst_bv : BitVec.ofNat 32 (v4Dst z.invoking) = dstU.bv)
    (hs24_nz : srcU.val / 2 ^ 24 ≠ 0) (hs28_n15 : srcU.val / 2 ^ 28 ≠ 15)
    (noError : ¬ zeroNoErrorAbout4 z)
    (hquote_w_8 : wire quote.val = z.invoking.take (v4HeaderLen z.invoking + 8))
    (encoded : Ipv4Encodes out bytes) (hwh : Ipv4Whole out) (limit : out.header.ttl.toNat ≠ 0)
    (hpr_o : out.header.protocol.toNat = 1) (hsrc_o : out.header.src = from_.bv) (hdst_o : out.header.dst = srcU.bv)
    (hx_o : Icmp4Encodes (.timeExceeded 1 (wire quote.val)) out.payload) :
    Icmp4ErrorResponse (errorContext4 cfg cfg.upper4)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 cfg (destination4 z.header)⟩
      .reassemblyTimeout out (.timeExceeded 1 (wire quote.val)) := by
  obtain ⟨hnb_f, hlt14_f, hne0_f, hne127_f⟩ := fromSingle
  obtain ⟨hnb_d, hlt14_d, hne0_d, _⟩ := dstSingle
  have hnsupp : ¬ Icmp4ErrorSuppressed false
      (fun a => cfg.broadcast4 (natBytes 4 a.toNat) = true)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 cfg (destination4 z.header)⟩ := by
    intro hs
    rcases hs with hforb | ⟨hrot, _⟩
    · rcases hforb with ⟨hp1z, hlenz, herrz⟩ | hbc_d | hmc_d | hlim_d | h0_d | hlb | hfo_ne |
        h0_s | h127_s | hbc_s | hlim_s | hmc_s | hce_s
      · rw [icmp4NotError_of_not_zeroNoErrorAbout4 noError hp1z hlenz] at herrz; cases herrz
      · rw [hdst_hdr, hdst_inv_u, broadcastTo] at hbc_d; exact hnb_d hbc_d
      · unfold v4IsMulticast at hmc_d; rw [hdst_bv] at hmc_d; change dstU.val / 2 ^ 28 = 14 at hmc_d; omega
      · unfold v4IsLimitedBroadcast at hlim_d; rw [hdst_bv] at hlim_d; exact hnb_d (Or.inl (by simpa using hlim_d))
      · unfold v4IsThisNetwork at h0_d; rw [hdst_bv] at h0_d; change dstU.val / 2 ^ 24 = 0 at h0_d; omega
      · simp only [hlg_f, Bool.false_eq_true, ↓reduceIte] at hlb; cases hlb
      · exact hfo_ne hfo0
      · unfold v4IsThisNetwork at h0_s; rw [hsrc_bv] at h0_s; exact hs24_nz h0_s
      · unfold v4IsLoopback at h127_s; rw [hsrc_bv] at h127_s; exact hvs_src.2.1 h127_s
      · rw [hsrc_bv, show srcU.bv.toNat = srcU.val from rfl, broadcast] at hbc_s; exact hvs_src.2.2.2 hbc_s
      · unfold v4IsLimitedBroadcast at hlim_s; rw [hsrc_bv] at hlim_s
        exact hvs_src.2.2.1 (UScalar.eq_of_val_eq (by simpa [core.num.U32.MAX, U32.rMax] using hlim_s))
      · unfold v4IsMulticast at hmc_s; rw [hsrc_bv] at hmc_s; change srcU.val / 2 ^ 28 = 14 at hmc_s; omega
      · unfold v4IsClassE at hce_s; rw [hsrc_bv] at hce_s; exact hs28_n15 hce_s.1
    · cases hrot
  have hndir_dst : ¬ (hostAddresses cfg).directedBroadcast (BitVec.ofNat 32 (v4Dst z.invoking)) := by
    rw [hdst_bv]; show ¬ cfg.broadcast4 (natBytes 4 dstU.val) = true
    rw [broadcast]; intro h1; exact hnb_d (Or.inr (Or.inr h1))
  have hown_f : (hostAddresses cfg).ownAddress out.header.src := by
    rw [hsrc_o]; exact own
  have hown_src_f : MaySendOwnSourceFields (hostAddresses cfg) out.header.src := {
    own := hown_f
    not_this_network := by unfold v4IsThisNetwork; rw [hsrc_o]; exact hne0_f
    not_limited_broadcast := by unfold v4IsLimitedBroadcast; rw [hsrc_o]; intro e; exact hnb_f (Or.inl (by simpa using e))
    not_directed_broadcast := by
      rw [hsrc_o]; show ¬ cfg.broadcast4 (natBytes 4 from_.val) = true
      rw [broadcast]; intro h1; exact hnb_f (Or.inr (Or.inr h1))
    not_multicast := by unfold v4IsMulticast; rw [hsrc_o]; change ¬ from_.val / 2 ^ 28 = 14; omega }
  have hmay_send : Ipv4HostMaySend (hostAddresses cfg) false true false out :=
    Ipv4HostMaySendFields.spec {
      ttl_ne := limit
      source_ok := Or.inl hown_src_f.spec
      dest_not_this_network := by unfold v4IsThisNetwork; rw [hdst_o]; exact hs24_nz
      loopback_off_network := fun _ => ⟨by unfold v4IsLoopback; rw [hsrc_o]; exact hne127_f,
        by unfold v4IsLoopback; rw [hdst_o]; exact hvs_src.2.1⟩
      link_broadcast_ok := fun h => by cases h }
  exact Icmp4ErrorResponseFields.spec {
    trusted := Or.inl htrust, router_short_total := fun h _ => by cases h
    not_suppressed := hnsupp, dst_not_directed_broadcast := hndir_dst
    src_own := hown_f, may_send := hmay_send, whole := hwh
    encodes := ⟨bytes, encoded⟩, protocol_icmp := hpr_o
    dst_eq := by dsimp only; rw [hdst_o, hsrc_bv]
    payload_encodes := hx_o, error_for := ⟨hfo0, hmf1, wire quote.val, rfl⟩
    quote := by rw [hquote_w_8]; exact ⟨List.take_prefix _ _, by simp⟩ }

/-- The quote native `timed_out` tests: the first `min k 8` octets after the header `hl` of a
first fragment of `hl + k` octets. For an ICMP fragment, `is_icmp_error` of it is
`zeroNoErrorAbout4`. -/
theorem zeroNoErrorAbout4_iff_quote {z : Zero} {q : List UInt8} {hl k n : Nat}
    (hp : v4Protocol z.invoking = 1) (hhl : v4HeaderLen z.invoking = hl)
    (hlen : z.invoking.length = hl + k) (hn : n = min k 8)
    (hq : q = (z.invoking.drop hl).take n) :
    zeroNoErrorAbout4 z ↔ icmp4NoErrorAbout q = true := by
  unfold zeroNoErrorAbout4
  rw [hhl, hq]
  have same : icmp4NoErrorAbout ((z.invoking.drop hl).take n) = icmp4NoErrorAbout (z.invoking.drop hl) := by
    rcases hd : z.invoking.drop hl with _ | ⟨a, t⟩
    · simp
    · have hk : 0 < k := by
        have := congrArg List.length hd; simp only [List.length_drop, List.length_cons] at this; omega
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hm]; simp [icmp4NoErrorAbout, byteAt]
  rw [same]; exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩

end IpLayerTop
