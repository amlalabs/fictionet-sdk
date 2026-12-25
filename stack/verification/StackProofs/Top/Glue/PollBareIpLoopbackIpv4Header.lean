import StackProofs.Top.Glue.PollBareIpLoopbackUdpPrepare
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Lemmas.Host.IsDirect4
import AddressOctets
import StackProofs.Effect.Tx.PrepareUdpIp

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackDifftest (StackHost)
open StackEffect.Tx (ipMem linkMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private abbrev mem := ipMem R0 MB0
private abbrev octets := core.num.U32.to_be_bytes bareIpLoopbackCidr.address
private abbrev loopAddress := addresses.Address.V4 octets

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem entry_prefix (h : StackHost R0 MB0) (ready : BareIpLoopbackIpv4Ready h) :
    (h.v4.to_slice.val.take h.v4_len.val) = [bareIpLoopbackCidr] := by
  rw [ready.addressCount, Array.val_to_slice]
  have head := ready.address
  cases val : h.v4.val with
  | nil => simp [val] at head
  | cons first rest =>
    rw [val] at head
    have eq : first = bareIpLoopbackCidr := Option.some.inj head
    simp [eq]

private theorem loopback_holds (h : StackHost R0 MB0) (ready : BareIpLoopbackIpv4Ready h) :
    Host.holds4 mem h bareIpLoopbackCidr.address = ok true := by
  have length : h.v4_len.val ≤ h.v4.to_slice.length := by
    rw [ready.addressCount, Slice.length, Array.val_to_slice, h.v4.property]
    decide
  obtain ⟨b, run, checked⟩ := Library.ok_of_spec
    (IpLayerHost.holds4_spec mem h h.v4.to_slice rfl length bareIpLoopbackCidr.address)
  rw [entry_prefix h ready] at checked
  exact run.trans (congrArg ok (by simpa using checked))

theorem bare_ip_loopback_ipv4_route (h : StackHost R0 MB0) (ready : BareIpLoopbackIpv4Ready h) :
    Host.next_hop4_for_at mem h bareIpLoopbackCidr.address bareIpLoopbackCidr.address 0#u8 h.now =
      ok (some bareIpLoopbackCidr.address) := by
  have length : h.v4_len.val ≤ h.v4.to_slice.length := by
    rw [ready.addressCount, Slice.length, Array.val_to_slice, h.v4.property]
    decide
  obtain ⟨b, run, direct⟩ := Library.ok_of_spec
    (IpLayerHost.is_direct4_spec mem h ⟨[], []⟩ [] [] h.v4.to_slice rfl length
      bareIpLoopbackCidr.address bareIpLoopbackCidr.address
      (.of_off mem (by rw [ready.config]; rfl) _))
  have localRoute : b = true := by
    rw [direct, entry_prefix h ready, ready.config]
    decide
  unfold Host.next_hop4_for_at
  simp only [run, localRoute, Std.bind_ok, ↓reduceIte]

private def frameHeader (bytes : U32) : layer.Header (fictionet_interface_packets.Frame U32) :=
  { len := 20#usize
    least := 0#usize
    requested := { next_hop := loopAddress, bytes, tos := 0#u8 } }

/-- On the configured loopback, IP admits the prepared ordinary UDP request
and computes a twenty-byte IPv4 header and the exact device frame length. -/
theorem bare_ip_loopback_ipv4_header (ip : StackEffect.StackIp R0 MB0)
    (ready : BareIpLoopbackIpv4Ready ip.host) (len : Usize) (fits : len.val ≤ 1480) :
    ∃ bytes : U32,
      bytes.val = 20 + len.val ∧
      Host.header_for mem ip.host (bareIpLoopbackUdpHeader len none .Want).requested =
        ok (.Now (frameHeader bytes)) ∧
      (ipLayer R0 MB0).header ip (bareIpLoopbackUdpHeader len none .Want).requested =
        ok (.Now (frameHeader bytes), ip) := by
  let req := (bareIpLoopbackUdpHeader len none .Want).requested
  have payloadValue : req.payload.val = len.val := by
    change (UScalar.cast .U32 len).val = len.val
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  have room : (20#u32 : U32).val + req.payload.val ≤ U32.max := by
    rw [payloadValue]
    scalar_tac
  obtain ⟨bytes, add, value⟩ := Library.ok_of_spec
    (U32.add_spec (x := 20#u32) (y := req.payload) room)
  let header := frameHeader bytes
  have v4Len : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have wireLen : fictionet_interface_datagrams.length v4.HEADER = ok 20#u32 := by
    rw [v4Len]
    unfold fictionet_interface_datagrams.length
    have small : ¬ 20#usize > UScalar.cast .Usize core.num.U32.MAX := by
      change ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < 20
      have top : core.num.U32.MAX.val = 4294967295 := rfl
      rw [UScalar.cast_val_eq, top, Nat.mod_eq_of_lt (by scalar_tac)]
      decide
    simp only [lift, Std.bind_ok, small, ↓reduceIte]
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    decide
  have within : ¬ req.payload > 1480#u32 := by
    change ¬ 1480 < req.payload.val
    rw [payloadValue]
    omega
  have fromRoute : header_to req v4.HEADER 1480#u32 (some loopAddress) = ok (.Now header) := by
    unfold header_to
    simp only [within, ↓reduceIte, wireLen, Std.bind_ok, add]
    rw [v4Len]
    rfl
  have limit : Host.payload_max4 mem ip.host bareIpLoopbackCidr.address = ok 1480#u32 := by
    unfold Host.payload_max4
    simp only [ready.noPmtu, Bool.false_eq_true, ↓reduceIte]
    change ok ip.host.payload_max.1 = _
    exact congrArg ok ready.payloadLimit
  have df : Host.send_df4 mem ip.host req.df_mode bareIpLoopbackCidr.address = ok .Set := by
    rw [IpEffect.send_df4_eq]
    change (if ip.host.has_pmtu4 then _ else _) = _
    rw [ready.noPmtu]
    rfl
  have header4 : Host.header4 mem ip.host req bareIpLoopbackCidr.address bareIpLoopbackCidr.address
      (some loopAddress) = ok (.Now header) :=
    IpEffect.header4_now mem limit fromRoute (.inl df)
  have ttl : IpEffect.ttl4 ip.host req ≠ 0#u8 := by
    change ip.host.config.hop_limit ≠ _
    rw [ready.config]
    decide
  have cacheEmpty : IpEffect.cachedHop4 ip.host.last4 bareIpLoopbackCidr.address = none := by
    rw [ready.lastRoute]
    rfl
  have sourceValue : core.num.U32.from_be_bytes octets = bareIpLoopbackCidr.address :=
    AddressOctets.u32_from_to _
  have nextHop : addresses.Address.v4 bareIpLoopbackCidr.address = ok loopAddress := by
    simp [addresses.Address.v4, lift]
  have hostHeader : Host.header_for mem ip.host req = ok (.Now header) := by
    apply IpEffect.header_for_of_run
    refine .held (s := octets) (d := octets) (top := 192#u32) rfl rfl ttl ?_ (by decide) ?_ ?_
    · rw [sourceValue]
      exact bare_ip_loopback_addr4_first_byte
    · rw [sourceValue]
      exact loopback_holds ip.host ready
    · rw [sourceValue]
      exact .routed bare_ip_loopback_addr4_first_byte (by decide) (by decide)
        (.lookup (.inr cacheEmpty) (bare_ip_loopback_ipv4_route ip.host ready)) (.some nextHop) header4
  refine ⟨bytes, by rw [value, payloadValue]; rfl, hostHeader, ?_⟩
  change (do let send ← Host.header_for mem ip.host req; ok (send, ip)) = _
  exact thenOk hostHeader rfl

/-- The native bare-IP transmit plan selects an exact IP header and frame
extent from the prepared UDP header. -/
theorem bare_ip_loopback_udp_plan (s : Stack R0 MB0) (udp : AppVecUdpState)
    (ready : BareIpLoopbackIpv4Ready s.ip.host) (len : Usize) (fits : len.val ≤ 1480)
    (prepare : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      (StackEffect.StorageSliceVec.vecUdpMemory .Off) udp s.last_now =
      ok (some (bareIpLoopbackUdpHeader len none .Want), { udp with chosen := 0#usize })) :
    ∃ total : Usize, total.val = 20 + len.val ∧
      tx.Stack.prepare_udp_ip (StackEffect.StorageSliceVec.vecUdpMemory .Off) s udp =
        ok (.Emit ⟨20#usize, total, (bareIpLoopbackUdpHeader len none .Want).requested⟩,
          { s with turn := .Second }, { udp with chosen := 0#usize }) := by
  obtain ⟨bytes, _, ipHeader, _⟩ := bare_ip_loopback_ipv4_header s.ip ready len fits
  have support : fictionet_layer_link.Link.supports_family linkMem s.link loopAddress = ok true := by
    rw [LinkEffect.supports_family_eq]
  have txHeader : tx.Stack.tx_ip_header { s with turn := .Second }
      (bareIpLoopbackUdpHeader len none .Want).requested =
      ok (.Now (frameHeader bytes)) := by
    unfold tx.Stack.tx_ip_header
    exact thenOk support (thenOk ipHeader rfl)
  obtain ⟨total, add, exactLen⟩ := Library.ok_of_spec
    (Usize.add_spec (x := 20#usize) (y := len) (by scalar_tac))
  refine ⟨total, exactLen, ?_⟩
  exact (StackEffect.Tx.PrepareUdpIp.emit prepare ((StackEffect.Tx.tx_ip_header_turn _ .Second _).symm.trans txHeader) add).run

#print axioms bare_ip_loopback_ipv4_header
#print axioms bare_ip_loopback_udp_plan

end StackGlue.Poll
