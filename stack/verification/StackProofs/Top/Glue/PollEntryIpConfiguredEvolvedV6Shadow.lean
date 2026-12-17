import IpLayer.Lemmas.V6.Send.V6ReportInnerSpec3
import IpLayer.Top.Join.HostParts

/-! Shadow-host black-box transfer lemmas for `v6.send` and `v6.report`:
both depend on `host` only via `Host.next_hop6`, `v6`/`v6_len`, `icmp`,
`limit`, and `config.hop_limit`, enabling direct transfer from `routes6_len = 0`
specifications to arbitrary live IPv6 static routes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

section V6ShadowBridge

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `v6.send` on `h1` agrees with `v6.send` on `h2` when `next_hop6`, `icmp`, and
`config.hop_limit` agree, updating only `h1.icmp`. -/
private theorem v6_send_shadow_bind
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (to_ from_ : U128) (msg : fictionet_proto_ip.icmp.Message)
    (data : Array (Slice U8) 3#usize) (room : Usize)
    (hnh : Host.next_hop6 mem h1 to_ = Host.next_hop6 mem h2 to_)
    (hicmp : h1.icmp = h2.icmp) (hhl : h1.config.hop_limit = h2.config.hop_limit) :
    v6.send mem h1 (to_, from_) msg data room =
      Std.bind (v6.send mem h2 (to_, from_) msg data room) (fun h' => ok { h1 with icmp := h'.icmp }) := by
  have h1_self : { h1 with icmp := h2.icmp } = h1 := by rw [← hicmp]
  unfold v6.send
  frame_steps [hnh, hicmp, hhl, h1_self]

/-- Shadow-host transfer for `v6.send`: if `v6.send` on `h2` succeeds with `h2'`,
then `v6.send` on `h1` succeeds with `{ h1 with icmp := h2'.icmp }`. -/
theorem v6_send_shadow_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h1 h2 h2' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (to_ from_ : U128) (msg : fictionet_proto_ip.icmp.Message)
    (data : Array (Slice U8) 3#usize) (room : Usize)
    (hnh : Host.next_hop6 mem h1 to_ = Host.next_hop6 mem h2 to_)
    (hicmp : h1.icmp = h2.icmp) (hhl : h1.config.hop_limit = h2.config.hop_limit)
    (hrun : v6.send mem h2 (to_, from_) msg data room = ok h2') :
    v6.send mem h1 (to_, from_) msg data room = ok { h1 with icmp := h2'.icmp } := by
  rw [v6_send_shadow_bind mem h1 h2 to_ from_ msg data room hnh hicmp hhl, hrun, bind_ok]

/-- `v6.Host.own6` depends on `host` only through `v6` and `v6_len`. -/
private theorem own6_shadow_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hv6 : h1.v6 = h2.v6) (hv6l : h1.v6_len = h2.v6_len) (addr : U128) :
    v6.Host.own6 mem h1 addr = v6.Host.own6 mem h2 addr := by
  unfold v6.Host.own6
  rw [hv6, hv6l]

/-- Shadow-host transfer for `v6.report`: if `v6.report` on `h2` succeeds with `h2'`,
then `v6.report` on `h1` succeeds with `{ h1 with icmp := h2'.icmp, limit := h2'.limit }`. -/
theorem v6_report_shadow_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h1 h2 h2' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (inv0 inv1 inv2 : Slice U8) (rep : v6.Report6)
    (hv6 : h1.v6 = h2.v6) (hv6l : h1.v6_len = h2.v6_len)
    (hicmp : h1.icmp = h2.icmp) (hlim : h1.limit = h2.limit)
    (hhl : h1.config.hop_limit = h2.config.hop_limit)
    (hnh : ∀ fixed, fictionet_proto_ip.ipv6.fixed inv0 = ok (some fixed) →
      Host.next_hop6 mem h1 fixed.source = Host.next_hop6 mem h2 fixed.source)
    (hrun : v6.report mem h2 now cast (Array.make 3#usize [inv0, inv1, inv2]) rep = ok h2') :
    v6.report mem h1 now cast (Array.make 3#usize [inv0, inv1, inv2]) rep =
      ok { h1 with icmp := h2'.icmp, limit := h2'.limit } := by
  have hown_eq : ∀ d, v6.Host.own6 mem h1 d = v6.Host.own6 mem h2 d :=
    own6_shadow_eq mem h1 h2 hv6 hv6l
  have hsend_lim : ∀ (to_ from_ : U128) (l : icmp.Limit) (d : Array (Slice U8) 3#usize) (rm : Usize),
      Host.next_hop6 mem h1 to_ = Host.next_hop6 mem h2 to_ →
      v6.send mem { h1 with limit := l } (to_, from_) rep.error d rm =
        Std.bind (v6.send mem { h2 with limit := l } (to_, from_) rep.error d rm)
          (fun h' => ok { h1 with icmp := h'.icmp, limit := h'.limit }) := by
    intro to_ from_ l d rm hnh_to
    have h1l := v6_send_shadow_bind mem { h1 with limit := l } { h2 with limit := l }
      to_ from_ rep.error d rm hnh_to hicmp hhl
    have h2l := v6_send_shadow_bind mem { h2 with limit := l } { h2 with limit := l }
      to_ from_ rep.error d rm rfl rfl rfl
    rw [h1l]
    conv_rhs => rw [h2l]
    simp only [Std.bind_assoc, bind_ok]
  have h1_self : { h1 with icmp := h2.icmp, limit := h2.limit } = h1 := by rw [← hicmp, ← hlim]
  have h1_lim : ∀ l, { h1 with icmp := h2.icmp, limit := l } = { h1 with limit := l } := by
    intro l; rw [← hicmp]
  have hv6_pos : (h1.v6_len > 0#usize) = (h2.v6_len > 0#usize) := by rw [hv6l]
  have hicmp_full : (h1.icmp.len >= h1.icmp.count) = (h2.icmp.len >= h2.icmp.count) := by rw [hicmp]
  have htake : icmp.Limit.take h1.limit now = icmp.Limit.take h2.limit now := by rw [hlim]
  have h_asref : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h1.v6 =
      mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h2.v6 := by rw [hv6]
  obtain ⟨ofix, hfx_ok, _⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C inv0)
  have hmain : v6.report mem h1 now cast (Array.make 3#usize [inv0, inv1, inv2]) rep =
      Std.bind (v6.report mem h2 now cast (Array.make 3#usize [inv0, inv1, inv2]) rep)
        (fun h' => ok { h1 with icmp := h'.icmp, limit := h'.limit }) := by
    unfold v6.report
    rw [show Array.index_usize (Array.make 3#usize [inv0, inv1, inv2]) 0#usize = ok inv0 from rfl,
      bind_ok, bind_ok, hfx_ok, bind_ok, bind_ok]
    cases ofix with
    | none => simp only [bind_ok, h1_self]
    | some fixed =>
      have hnhf : Host.next_hop6 mem h1 fixed.source = Host.next_hop6 mem h2 fixed.source :=
        hnh fixed hfx_ok
      repeat (first
        | with_reducible rfl
        | (simp only [Std.uncurry, Std.bind_assoc, bind_ok, IpLayerTop.ite_bind,
            hown_eq, h_asref, hv6_pos, hicmp_full, htake, hnhf, h1_self, h1_lim])
        | (apply IpLayerTop.bind_congr_fun; intro _)
        | (apply IpLayerTop.ite_same <;> intro _)
        | (with_reducible refine Eq.trans (hsend_lim _ _ _ _ _ hnhf) (IpLayerTop.bind_congr_fun fun _ => rfl))
        | split)
  rw [hmain, hrun, bind_ok]

end V6ShadowBridge

#print axioms v6_send_shadow_eq
#print axioms v6_report_shadow_eq

end StackGlue.Poll
