import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngineConfig

/-! # Where the responder sends a UDP reply, against `rfc/dns`

* `udp_reply_rfc`: `responder::udp::udp_reply` gives, for a query from `remote`
  to `local`, reply endpoints that meet `Dns.UdpReplyAddressing` (RFC 2181 4.1,
  4.2) with the server's own addresses as the addresses it may send from: to
  the query's source, from the address and port the query was sent to. It
  gives no reply exactly when the query came from a group address (IPv4
  multicast 224.0.0.0/4, RFC 5771; the limited broadcast 255.255.255.255,
  RFC 919; IPv6 multicast ff00::/8, RFC 4291 2.7) or was sent to an address
  that is not one of the server's. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderUdp

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

-- The spec's view of an endpoint and of an address: the address's four or
-- sixteen octets, and the port. Macros, so the accepted statement names only
-- the spec and the translation.
local macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))

local macro "addrOf(" a:term ")" : term =>
  `(((($a).addr.val.take (if ($a).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) :
    Dns.Bytes))

local macro "ownOf(" s:term ")" : term =>
  `((($s).val.map (fun a : Address => addrOf(a)) : List Dns.Bytes))

-- A group address, in the spec's octets: IPv6 multicast ff00::/8 (RFC 4291
-- 2.7), IPv4 multicast 224.0.0.0/4 (RFC 5771) or the IPv4 limited broadcast
-- 255.255.255.255 (RFC 919).
local macro "groupOf(" a:term ")" : term =>
  `(((($a).length = 16 ∧ ($a).head? = some 0xff) ∨
    (($a).length = 4 ∧
      ((∃ b : UInt8, ($a).head? = some b ∧ 224 ≤ b ∧ b ≤ 239) ∨ $a = [0xff, 0xff, 0xff, 0xff]))))

private theorem usize_succ (a : Std.Usize) (h : a.val + 1 ≤ Usize.max) :
    ∃ z : Std.Usize, a + 1#usize = ok z ∧ z.val = a.val + 1 := by
  have hs := UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac)
  revert hs
  cases a + 1#usize <;> simp_all

private theorem index_ok (addresses : Slice Address) (at_ : Std.Usize)
    (h : at_.val < addresses.val.length) :
    Slice.index_usize addresses at_ = ok (addresses.val[at_.val]'h) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

theorem is_of_spec (a : Address) (e : Endpoint) :
    ∃ r, Address.is_of a e = ok r ∧ (r = true ↔ addrOf(a) = epOf(e).addr) := by
  obtain ⟨r, hr, hiff, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc
    { addr := a.addr, wide := a.wide, port := 0#u16 } e
  exact ⟨r, by simp [Address.is_of, hr], hiff⟩

theorem own_loop_spec (e : Endpoint) (addresses : Slice Address) :
    ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = addresses.val.length →
      ∃ b, responder.udp.own_loop e addresses at_ = ok b ∧
        (b = true ↔ ∃ (i : Nat) (hi : i < addresses.val.length), at_.val ≤ i ∧
          addrOf(addresses.val[i]'hi) = epOf(e).addr) := by
  intro k
  induction k with
  | zero =>
    intro at_ hk
    have hge : ¬ (at_ < Slice.len addresses) := by scalar_tac
    refine ⟨false, by unfold responder.udp.own_loop; simp [hge], ?_⟩
    constructor
    · intro h; cases h
    · rintro ⟨i, hi, h1, _⟩; omega
  | succ k ih =>
    intro at_ hk
    have hlt : at_ < Slice.len addresses := by scalar_tac
    have hltv : at_.val < addresses.val.length := by omega
    obtain ⟨b, hb, hbiff⟩ := is_of_spec (addresses.val[at_.val]'hltv) e
    cases b with
    | true =>
      refine ⟨true, ?_, fun _ => ⟨at_.val, hltv, le_refl _, hbiff.mp rfl⟩, fun _ => rfl⟩
      unfold responder.udp.own_loop
      simp [hlt, index_ok addresses at_ hltv, hb]
    | false =>
      have hmax : at_.val + 1 ≤ Usize.max := by
        have := addresses.property; scalar_tac
      obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ hmax
      obtain ⟨r, hr, hiff⟩ := ih at1 (by omega)
      refine ⟨r, ?_, ?_⟩
      · unfold responder.udp.own_loop
        simp [hlt, index_ok addresses at_ hltv, hb, hat1, hr]
      · rw [hiff]
        constructor
        · rintro ⟨i, hi, h1, heq⟩
          exact ⟨i, hi, by omega, heq⟩
        · rintro ⟨i, hi, h1, heq⟩
          by_cases hia : i = at_.val
          · subst hia; exact absurd (hbiff.mpr heq) (by decide)
          · exact ⟨i, hi, by omega, heq⟩

private theorem byte_eq_255 (x : BitVec 8) : (⟨x⟩ : UInt8) = 255 ↔ x = 255#8 := by
  revert x; decide

private theorem multicast_bits (x : BitVec 8) :
    x &&& 240#8 = 224#8 ↔ (224 : UInt8) ≤ ⟨x⟩ ∧ (⟨x⟩ : UInt8) ≤ 239 := by
  revert x; decide

private theorem broadcast_bits (x0 x1 x2 x3 : BitVec 8) :
    x0 &&& x1 &&& x2 &&& x3 = 255#8 ↔
      (⟨x0⟩ : UInt8) = 255 ∧ (⟨x1⟩ : UInt8) = 255 ∧ (⟨x2⟩ : UInt8) = 255 ∧ (⟨x3⟩ : UInt8) = 255 := by
  have h : (255#8 : BitVec 8) = BitVec.allOnes 8 := rfl
  simp only [byte_eq_255, h, BitVec.and_eq_allOnes_iff, and_assoc]

/-- `group` holds exactly for a group address. -/
theorem group_spec (e : Endpoint) :
    ∃ b, responder.udp.group e = ok b ∧ (b = true ↔ groupOf(epOf(e).addr)) := by
  rcases e with ⟨addr, wide, port⟩
  have hlen := addr.property
  simp only [responder.udp.group, Array.index_usize, lift, Array.getElem?_Usize_eq]
  generalize addr.val = v at hlen ⊢
  match v, hlen with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    have h240 : (240#u8).bv = 240#8 := rfl
    have h224 : (224#u8).bv = 224#8 := rfl
    have h255 : (255#u8).bv = 255#8 := rfl
    rcases a0 with ⟨x0⟩; rcases a1 with ⟨x1⟩; rcases a2 with ⟨x2⟩; rcases a3 with ⟨x3⟩
    cases wide
    · simp
      simp only [UScalar.eq_equiv_bv_eq, UScalar.bv_and, h240, h224, h255]
      exact Iff.or (multicast_bits x0) (broadcast_bits x0 x1 x2 x3)
    · simp
      simp only [UScalar.eq_equiv_bv_eq, h255]
      exact (byte_eq_255 x0).symm

/-- RFC 2181 4.1 and 4.2: the reply to a UDP query from `remote` to `local`
goes to `remote`, from `local`'s address and port. With the server's addresses
as the addresses it may send from, the endpoints meet `Dns.UdpReplyAddressing`.
There is no reply exactly when `remote` is a group address or `local`'s
address is not one the server holds. -/
theorem udp_reply_rfc (local_ remote : Endpoint) (addresses : Slice Address) :
    ∃ res, responder.udp.udp_reply local_ remote addresses = ok res ∧
      (∀ rep, res = some rep →
        Dns.UdpReplyAddressing (fun a => a ∈ ownOf(addresses)) ownOf(addresses)
          epOf(remote) epOf(local_) epOf(rep.local) epOf(rep.remote)) ∧
      (res = none ↔ groupOf(epOf(remote).addr) ∨ epOf(local_).addr ∉ ownOf(addresses)) := by
  obtain ⟨g, hg, hgiff⟩ := group_spec remote
  cases g with
  | true =>
    refine ⟨none, ?_, fun _ h => (by cases h), fun _ => Or.inl (hgiff.mp rfl), fun _ => rfl⟩
    simp [responder.udp.udp_reply, hg]
  | false =>
    have hng : ¬ groupOf(epOf(remote).addr) := fun h => absurd (hgiff.mpr h) (by decide)
    obtain ⟨b, hb, hbiff⟩ := own_loop_spec local_ addresses addresses.val.length 0#usize (by simp)
    have hown : b = true ↔ epOf(local_).addr ∈ ownOf(addresses) := by
      rw [hbiff, List.mem_map]
      constructor
      · rintro ⟨i, hi, -, heq⟩
        exact ⟨addresses.val[i]'hi, List.getElem_mem hi, heq⟩
      · rintro ⟨a, ha, heq⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        exact ⟨i, hi, Nat.zero_le _, heq⟩
    cases b with
    | true =>
      refine ⟨some { «local» := local_, remote }, ?_, ?_, ?_⟩
      · simp [responder.udp.udp_reply, responder.udp.own, hg, hb]
      · intro rep hrep
        cases hrep
        exact ⟨rfl, hown.mp rfl, Or.inl rfl, rfl⟩
      · constructor
        · intro h; cases h
        · rintro (h | h)
          · exact absurd h hng
          · exact absurd (hown.mp rfl) h
    | false =>
      refine ⟨none, ?_, fun _ h => (by cases h), fun _ => Or.inr ?_, fun _ => rfl⟩
      · simp [responder.udp.udp_reply, responder.udp.own, hg, hb]
      · intro hm; exact absurd (hown.mpr hm) (by decide)

end DnsResponderUdp
