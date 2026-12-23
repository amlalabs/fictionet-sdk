import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollNativeExpireKey
import IpLayer.Lemmas.FrontFitting
import IpLayer.Top.Fragment.FullTable
import IpLayer.Top.Fragment.Refused
import Ipv6Write

/-! An IPv6 fragment of a datagram with no reassembly, when other reassemblies are due. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerReassemble IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- The RFC key of the datagram whose Fragment header stands at `offset` in the packet `p`. -/
abbrev datagramKey6 (p : Bytes) (offset : Nat) : Key := .v6 (source6 p) (destination6 p) (fragId p offset)

/-- It is the RFC key of the packet. -/
theorem keyOf_fragmentKey6 {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize}
    {f : fictionet_proto_ip.ipv6.Fragment} (long : 40 ≤ p.length)
    (source : header.source.val = v6Src (wire p.val)) (destination : header.destination.val = v6Dst (wire p.val))
    (read : fictionet_proto_ip.ipv6.fragment_at p offset = ok (some f)) :
    keyOf (fragmentKey6 header f) =
      Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) offset.val) := by
  obtain ⟨_, again, _, _, _, _, id⟩ : ∃ r, fictionet_proto_ip.ipv6.fragment_at p offset = ok r ∧ r = some f ∧
      offset.val + 8 ≤ p.length ∧ True ∧ True ∧ f.identification.val = be32 ((wire p.val).drop offset.val) 4 := by
    obtain ⟨r, run, post⟩ := ok_of_spec (Ipv6Write.ipv6_fragment_read p offset)
    cases ok_injective (run.symm.trans read)
    exact ⟨_, run, rfl, post.1, trivial, trivial, post.2.2.2.2⟩
  have id_ : f.identification.val = fragId (wire p.val) offset.val := by
    rw [id]; unfold fragId be32 beNat byteAt
    simp [List.range_succ, List.getElem?_drop, Nat.add_assoc]
  have long_ : 40 ≤ (wire p.val).length := by simpa [wire_length] using long
  unfold keyOf; dsimp only [fragmentKey6]
  rw [source6_eq _ long_, destination6_eq _ long_, source, destination, id_]

/-- A fragment that `v6.gather` drops before it ends any reassembly: it carries no data, its Fragment header
is past octet 128 of the packet, or its data reaches past what a slot holds
(EMTU_R less the 40-octet header for a configuration without a concrete arena). -/
def DroppedFirst6 (cfg : HostConfig) (q : Whole.State) (p : Bytes) (position : Nat) : Prop :=
  (piece6 p (limit6 p) position).bytes = [] ∨ 128 < position ∨
    q.reassembly_data4.getD (cfg.emtu6 - 40) < (piece6 p (limit6 p) position).finish

/-- What `v6.gather` has checked of a fragment it keeps: nothing drops it first (`DroppedFirst6`), and its
datagram has a reassembly or a slot is free. -/
structure Kept6 (cfg : HostConfig) (q : Whole.State) (p : Bytes) (position : Nat) : Prop where
  first : ¬ DroppedFirst6 cfg q p position
  place : (∃ r, (datagramKey6 p position, r) ∈ q.reasm) ∨ q.reasm.length < q.slots

/-- The packet is no whole IPv6 fragment addressed to this host: it has an error, is for another host, its
headers do not end at a Fragment header, or one of them breaks the limits on options. -/
def NoFragment6 (cfg : HostConfig) (p : Bytes) : Prop :=
  (∃ err, Ipv6HasError (protocolConfig6 cfg) p err) ∨ ¬ Addressed6 cfg p ∨
    (∀ position, (ipv6Walk (protocolConfig6 cfg) p).result ≠ .ok (.fragmentData position)) ∨
    ipv6OptionLimitAt Ipv6Walk.C 8 p ≠ none

/-- A packet that does not decode. -/
theorem NoFragment6.of_refusal {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {p : Bytes} {refusal : fictionet_proto_ip.ipv6.Error}
    (raw : match refusal with
      | .OptionLimit q => ipv6OptionLimitAt Ipv6Walk.C 8 p = some q.val
      | _ => match Ipv6Walk.spec6 refusal with | some err => Ipv6HasError Ipv6Walk.C p err | none => False) :
    NoFragment6 (hostOf c e4 e6 g4 g6) p := by
  cases refusal with
  | OptionLimit q => exact .inr (.inr (.inr (by rw [raw]; simp)))
  | IpsecMalformed _ _ => exact .inr (.inr (.inl (no_fragment_of_malformed c e4 e6 g4 g6 raw)))
  | _ => exact .inl ⟨_, (ipv6HasError_hostOf c e4 e6 g4 g6 p _).mpr (.inl ⟨raw, nofun⟩)⟩

/-- The same, of the data and the first octet that `v6.gather` reads. -/
theorem droppedFirst6_iff_read {cfg : HostConfig} {q : Whole.State} {room : Usize} {p : Bytes} {position : Nat}
    {data : Slice U8} {start : Usize}
    (holds : q.reassembly_data4 = some room.val)
    (piece : wire data.val = slice p (position + 8) (limit6 p - (position + 8)))
    (first : start.val = 8 * fragOffset p position) :
    DroppedFirst6 cfg q p position ↔ data.length = 0 ∨ 128 < position ∨ room.val < start.val + data.length := by
  have size : (slice p (position + 8) (limit6 p - (position + 8))).length = data.length := by
    rw [← piece, wire_length]
  simp only [DroppedFirst6, ← List.length_eq_zero_iff, holds, Option.getD_some, piece6, Fragment.finish, size, ← first]

/-- The rule names each reason of `DroppedFirst6`. -/
theorem DroppedFirst6.fragDrop6 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {cfg : HostConfig} {q : Whole.State} {room : Nat} {p : Bytes} {position : Nat} (holds : q.reassembly_data4 = some room)
    (wide : 1280 ≤ c.mtu.val → 1460 ≤ room) (after_header : 40 ≤ position) (why : DroppedFirst6 cfg q p position) :
    FragDrop6 (hostOf c e4 e6 g4 g6) IpLayerHost.ipChoices p position :=
  fragDrop6_of_read after_header wide rfl rfl (why.imp (congrArg List.length) (Or.imp_right fun long => by
    simpa only [holds, Option.getD_some, Fragment.finish] using long))

/-- A fragment discarded for a reason the rule names takes no step but its receipt. -/
theorem recv6_dropped {cfg : HostConfig} {q : Whole.State} {p : Bytes} {group : Bool} {position field : Nat}
    (walk : walkFrom cfg p (limit6 p) (byteAt p 6) 40 6 true = .fragment position field)
    (why : FragDrop6 cfg IpLayerHost.ipChoices p position) :
    Whole.Step cfg IpLayerHost.ipChoices q (.recv6 p group .none) q :=
  recv6_silent (fun _ _ upper => by have none_ := upper.2.2; rw [walk] at none_; cases none_)
    fun _ ⟨_, _, ⟨_, same⟩, _⟩ => by rw [walk] at same; cases same; exact why

/-- Nor does a packet for another host. -/
theorem recv6_not_ours {cfg : HostConfig} {q : Whole.State} {p : Bytes} {group : Bool} (foreign : ¬ Addressed6 cfg p) :
    Whole.Step cfg IpLayerHost.ipChoices q (.recv6 p group .none) q :=
  recv6_silent (fun _ _ upper => absurd upper.2.1 foreign) fun _ input => absurd input.2.1 foreign

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- When the expiry before the fragment is the expiry of all that is due, the fragment is dropped
before it, or is gathered as it is once those reassemblies have ended. -/
theorem v6_gather_after_expire {now eff : U64} (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (fits : offset.val + 8 ≤ header.end.val) (inside : header.end.val ≤ p.length)
    (stop : header.end.val = limit6 (wire p.val))
    {cfg : HostConfig} {q : Whole.State} (holds : q.reassembly_data4 = some s.reasm.data_max.val)
    (clock : (if now > s.host.now then now else s.host.now) = eff)
    (clock1 : (if now > s1.host.now then now else s1.host.now) = eff)
    (room : s1.reasm.data_max = s.reasm.data_max)
    (ends : ∀ f, fictionet_proto_ip.ipv6.fragment_at p offset = ok (some f) →
      Ip.expire_key mem s (fragmentKey6 header f) eff = ok s1 ∧
      Ip.expire_key mem s1 (fragmentKey6 header f) eff = ok s1) :
    (DroppedFirst6 cfg q (wire p.val) offset.val ∧
        v6.gather mem s now cast p header offset = ok (.Done, s)) ∨
      ∀ after, v6.gather mem s1 now cast p header offset = ok after →
        v6.gather mem s now cast p header offset = ok after := by
  obtain ⟨found, read, post⟩ := ok_of_spec (Ipv6Write.ipv6_fragment_read p offset)
  cases found with
  | none => exact absurd (show p.length < offset.val + 8 from post) (by omega)
  | some f =>
    obtain ⟨first, again⟩ := ends f read
    have packet : p.length ≤ Usize.max := by scalar_tac
    have offset_ : f.offset.val = fragOffset (wire p.val) offset.val := by
      rw [post.2.2.1]; unfold fragOffset be16 beNat byteAt
      simp [IpLayerWire.wire, List.range_succ, List.getElem?_drop, Nat.add_assoc]
    obtain ⟨start, start_run, start_val⟩ := ok_of_spec
      (UScalar.mul_spec (x := UScalar.cast .Usize f.offset) (y := 8#usize) (by
        rw [U16.cast_Usize_val_eq]; scalar_tac))
    obtain ⟨from_, from_run, from_val⟩ := ok_of_spec (Usize.add_spec (x := offset) (y := 8#usize) (by
      show offset.val + 8 ≤ _; omega))
    change from_.val = offset.val + 8 at from_val
    obtain ⟨data, data_run, data_val, _⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := from_, «end» := header.end } p
        (by show from_.val ≤ header.end.val; omega) inside)
    have reads : FragmentReads6 p header offset f start from_ data := ⟨read, start_run, from_run, data_run⟩
    by_cases why : data.length = 0 ∨ 128 < offset.val ∨ s.reasm.data_max.val < start.val + data.length
    · refine .inl ⟨(droppedFirst6_iff_read holds ?_ ?_).2 why, v6_gather_drop now reads why⟩
      · rw [data_val, ← stop]; dsimp only; rw [from_val]; unfold slice List.slice; simp [wire_take, wire_drop]
      · rw [start_val, U16.cast_Usize_val_eq, offset_]; exact Nat.mul_comm _ 8
    · refine .inr fun after run => ?_
      rw [v6_gather_ended reads (by omega) (by omega) (by omega) clock clock1 room first again]; exact run

#print axioms keyOf_fragmentKey6
#print axioms droppedFirst6_iff_read
#print axioms v6_gather_after_expire

end StackGlue.Poll
