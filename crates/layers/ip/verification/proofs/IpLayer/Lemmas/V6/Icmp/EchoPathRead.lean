import IpLayer.Lemmas.V6.Icmp.ReplyQuote
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Lemmas.Addresses6
import IpLayer.Top.HostReading
import Ipv6Walk.Octets

/-! # The source and destination in a Packet Too Big -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

/-- A reported MTU follows a complete eight-octet ICMP header. -/
theorem packet_too_big_type {m quote : Bytes} {mtu : BitVec 32}
    (read : icmp6Meaning m = some (.packetTooBig mtu quote)) : icmpType m = 2 ∧ 8 ≤ m.length := by
  unfold icmp6Meaning at read
  dsimp only at read
  split_ifs at read <;> cases read <;> grind [icmp6IsKnown]

abbrev held6 (q : Whole.State) (src : Bytes) := q.six.held.any (fun a => src == a.1)

/-- Only the current addresses count, including when the packet was taken in by a route. -/
theorem own6_held {addresses : List Cidr6}
    (view : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = addresses)
    (held : q.six.held = addresses.map IpLayerSend.cidr6Of) (addr : U128) :
    v6.Host.own6 mem host addr = ok (held6 q (natBytes 16 addr.val)) := by
  obtain ⟨s, run, len, same⟩ := view
  obtain ⟨b, reads, eq⟩ := ok_of_spec (own6_spec mem host s run len addr)
  rw [reads, eq, same, held6, held, List.any_map]
  congr 2
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Function.comp_apply, IpLayerSend.cidr6Of, beq_iff_eq]
  exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq
    (natBytes16_inj _ _ (u128_lt _) (u128_lt _) h.symm)⟩

theorem echo_path_read (own : ∀ addr, v6.Host.own6 mem host addr = ok (held6 q (natBytes 16 addr.val)))
    (now : U64) (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8) (mtu : U32)
    (hend : h.end.val ≤ d.length) (hlim : h.end.val = limit6 (wire d.val))
    (long : 8 ≤ (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)).length) :
    let quote := (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)).drop 8
    if localEchoReplyQuote6 (held6 q) quote then
      ∃ dst : U128, (Whole.key6 quote).destination = natBytes 16 dst.val ∧
        v6.echo_path mem host now h at_ d mtu = Host.too_big6 mem host now dst mtu
    else v6.echo_path mem host now h at_ d mtu = ok host := by
  intro quote
  have fits : at_.val + 8 ≤ h.end.val := by
    simp only [slice, List.length_take, ← hlim] at long
    omega
  have add : at_.val + 8 ≤ Usize.max := by scalar_tac
  obtain ⟨at8, add8, val8⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 8#usize) add)
  have val : at8.val = at_.val + 8 := val8
  obtain ⟨sl, take, data, -⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at8, «end» := h.end } d
      (by change at8.val ≤ h.end.val; rw [val]; exact fits) hend)
  dsimp only at data
  have bytes : wire sl.val = quote := by
    rw [data, val]
    simp only [quote, slice, List.slice, ← hlim]
    unfold wire
    rw [List.map_take, List.map_drop, List.drop_take, List.drop_drop]
    congr 1
  obtain ⟨fixed, read, fields⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C sl)
  have bytes' : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) sl.val = quote := bytes
  rw [bytes'] at fields
  unfold v6.echo_path
  change core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) d
    { start := at8, «end» := h.end } = ok sl at take
  simp only [add8, bind_ok, take, read]
  cases fixed with
  | none =>
    have bad : quote.length < 40 ∨ v6Version quote ≠ 6 := by
      rcases fields with ⟨short, -⟩ | ⟨-, wrong⟩
      · exact .inl short
      · exact .inr wrong.2
    have no : localEchoReplyQuote6 (held6 q) quote = false := by
      rcases bad with short | wrong
      · simp [localEchoReplyQuote6, show ¬ 48 ≤ quote.length by omega, show ¬ 56 ≤ quote.length by omega]
      · simp [localEchoReplyQuote6, wrong]
    simp [no]
  | some f =>
    obtain ⟨len, version, plen, nh, -, src, dst⟩ := fields
    have check := quotes_reply sl f (bytes.symm ▸ version) (by rw [bytes, plen]) (by rw [bytes, nh])
    rw [bytes] at check
    have source := own f.source
    rw [src, ← source6_eq quote len] at source
    have both : localEchoReplyQuote6 (held6 q) quote =
        (localEchoReplyQuote6 (fun _ => true) quote && held6 q (source6 quote)) := by
      simp only [localEchoReplyQuote6, Bool.and_true]
      rw [Bool.and_assoc, Bool.and_assoc, Bool.and_comm (held6 q (source6 quote))]
    simp only [check, bind_ok, source, both]
    split_ifs <;> first | rfl | exact ⟨f.destination, (destination6_eq quote len).trans (by rw [dst]), rfl⟩ | grind

end IpLayerV6
