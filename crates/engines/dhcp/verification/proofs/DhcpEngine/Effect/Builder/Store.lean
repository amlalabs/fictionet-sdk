import Millis
import FictionetEngineDhcp.Groups.setup_Settings_store
import FictionetEngineDhcp.Groups.setup_identifier
import FictionetEngineDhcp.Groups.setup_address
import DhcpEngine.Effect.Builder.Write

/-! # What the client keeps of a program's settings

`Copied` says what `setup.Settings.store` leaves of the settings the RFC
speaks of: each is in the client's configuration as the program gave it, a
list in the span the configuration names. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- 'htype' of a hardware address (RFC 2131 section 2). -/
def kindOf : Hardware → U8
  | .Ethernet _ => 1#u8
  | .Other kind _ => kind

/-- The octets of a hardware address. -/
def octetsOf : Hardware → List U8
  | .Ethernet address => address.val
  | .Other _ address => address.val

/-- A client identifier, and what the configuration has of it. -/
def HeldId (vals : List U8) : ClientId → Identifier → Prop
  | .Absent, id => id = .Absent
  | .Hardware, id => id = .Hardware
  | .Octets x, id => ∃ s, id = .Octets s ∧ Held x.val s vals

/-- The settings are in `cfg` and its lists `vals`. -/
structure Copied (s : setup.Settings) (waits : setup.Waits) (cfg : ClientConfig) (vals : List U8) :
    Prop where
  htype : cfg.htype = kindOf s.hardware
  hlen : cfg.hlen.val = (octetsOf s.hardware).length
  hardware : DhcpEngineSend.hwOf cfg = octetsOf s.hardware
  client_id : HeldId vals s.client_id cfg.client_id
  request_list : HeldMaybe vals s.request_list cfg.prl
  vendor_class : HeldMaybe vals s.vendor_class cfg.vendor_class
  requested_lease : cfg.requested_lease = waits.requested_lease
  known_server : cfg.known_server = s.known_server
  message_bytes : cfg.maximum_size = s.message_bytes
  bound_lease_least : cfg.lease_seconds_min = waits.lease_s

/-- The first octets of 'chaddr' written over. -/
private theorem chaddr_ok {n : Usize} {part : Slice U8} {back : Slice U8 → Array U8 16#usize}
    {src out : Slice U8}
    (open_ : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) (Array.repeat 16#usize 0#u8)
      { «end» := n } = ok (part, back))
    (copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 part src = ok out) :
    src.val.length = n.val ∧ n.val ≤ 16 ∧ (back out).val.take n.val = src.val := by
  unfold core.slice.Slice.copy_from_slice at copy
  split at copy
  case isFalse => simp at copy
  next even =>
  obtain rfl := ok_inj copy
  unfold core.array.Array.index_mut at open_
  obtain ⟨⟨a, b⟩, inner, open_⟩ := bind_eq_ok.mp open_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj open_)
  simp only [core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at inner
  split at inner
  · next le =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj inner)
    have le : n.val ≤ 16 := by simpa using le
    have size : src.val.length = n.val := by
      have := congrArg UScalar.val even
      simpa [List.slice, le] using this.symm
    refine ⟨size, le, ?_⟩
    dsimp only
    rw [Array.from_slice_val _ _ (by simp)]
    simp [List.setSlice!, ← size, Nat.min_eq_left (size ▸ le)]
  · simp at inner

theorem address_ok {hardware : Hardware} {htype hlen : U8} {chaddr : Array U8 16#usize}
    (run : setup.address hardware = ok (htype, hlen, chaddr)) :
    htype = kindOf hardware ∧ hlen.val = (octetsOf hardware).length ∧
      chaddr.val.take hlen.val = octetsOf hardware := by
  unfold setup.address at run
  cases hardware with
  | Ethernet address =>
    obtain ⟨⟨part, back⟩, open_, run⟩ := bind_eq_ok.mp run
    simp only [uncurry_apply_pair, lift, bind_ok] at run
    obtain ⟨out, copy, run⟩ := bind_eq_ok.mp run
    simp only [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    obtain ⟨size, -, same⟩ := chaddr_ok open_ copy
    exact ⟨rfl, by simp [octetsOf], by simpa [octetsOf] using same⟩
  | Other kind address =>
    obtain ⟨⟨part, back⟩, open_, run⟩ := bind_eq_ok.mp run
    simp only [uncurry_apply_pair, lift, bind_ok] at run
    obtain ⟨out, copy, run⟩ := bind_eq_ok.mp run
    simp only [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    obtain ⟨size, le, same⟩ := chaddr_ok open_ copy
    have cast : (UScalar.cast .U8 (Slice.len address)).val = address.val.length := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by simp; omega)
    exact ⟨rfl, cast, by rw [cast]; exact same⟩

theorem identifier_ok {id : ClientId} {v w : Slice U8} {next : Usize} {out : Identifier}
    (run : setup.identifier id v = ok ((out, next), w)) :
    Keeps 0 v w ∧ ∀ z, Keeps next.val w z → HeldId z.val id out := by
  unfold setup.identifier at run
  cases id with
  | Absent | Hardware =>
    simp only [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := run
    exact ⟨.refl _ _, fun _ _ => rfl⟩
  | Octets x =>
    obtain ⟨⟨⟨s, n⟩, u⟩, write, run⟩ := bind_eq_ok.mp run
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := run
    exact ⟨(write_ok write).keeps, fun z later => ⟨s, rfl, (write_ok write).held z later⟩⟩

/-- `setup.Settings.store`. -/
theorem store_ok {opened : fictionet_core.Time} {s : setup.Settings} {waits : setup.Waits} {v w : Slice U8}
    {rows out : Slice server.config.Span} {cfg : ClientConfig}
    (run : setup.Settings.store s opened waits v rows = ok (cfg, w, out)) :
    cfg.opened_ms.val = opened.micros.val / 1000 ∧ Copied s waits cfg w.val ∧ w.val.length = v.val.length := by
  unfold setup.Settings.store at run
  obtain ⟨⟨htype, hlen, chaddr⟩, address, run⟩ := bind_eq_ok.mp run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨⟨id, a⟩, v1⟩, w1, run⟩ := bind_eq_ok.mp run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨⟨prl, a1⟩, v2⟩, w2, run⟩ := bind_eq_ok.mp run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨⟨vendor, a2⟩, v3⟩, w3, run⟩ := bind_eq_ok.mp run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨⟨servers, a3⟩, v4⟩, w4, run⟩ := bind_eq_ok.mp run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨⟨required, a4⟩, v5⟩, w5, run⟩ := bind_eq_ok.mp run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨⟨defaults, a5⟩, v6⟩, w6, run⟩ := bind_eq_ok.mp run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨rows1, v7⟩, w7, run⟩ := bind_eq_ok.mp run
  obtain ⟨ms, read, value⟩ := Machines.as_millis_spec opened
  simp only [uncurry_apply_pair, read, bind_ok, ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl, rfl⟩ := run
  obtain ⟨kind, size, octets⟩ := address_ok address
  obtain ⟨k1, id⟩ := identifier_ok w1
  obtain ⟨k2, n2, prl⟩ := write_maybe_ok w2
  obtain ⟨k3, n3, vendor⟩ := write_maybe_ok w3
  obtain ⟨k4, n4⟩ := write_addresses_ok w4
  have k5 := write_ok w5
  obtain ⟨k6, n6⟩ := write_codes_ok w6
  have from3 := k4.trans (k5.keeps.trans (k6.trans (write_each_ok _ rfl w7) n6) k5.after) n4
  have from2 := k3.trans from3 n3
  have from1 := k2.trans from2 n2
  exact ⟨value, {
    htype := kind
    hlen := size
    hardware := octets
    client_id := id _ from1
    request_list := prl _ from2
    vendor_class := vendor _ from3
    requested_lease := rfl
    known_server := rfl
    message_bytes := rfl
    bound_lease_least := rfl }, from1.1.trans k1.1⟩

end DhcpEffect
