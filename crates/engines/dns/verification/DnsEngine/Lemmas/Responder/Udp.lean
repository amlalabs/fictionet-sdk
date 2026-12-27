import FictionetEngineDns
import DnsEngine.Record.Clause.Reply
import Dns.Facts.ProtoSpec
import Dns.Spec.Run
import DnsEngine.Lemmas.Resolver.Endpoint
import DnsEngine.Lemmas.Resolver.UsablePort
import DnsEngine.Effect.Dns.New
import DnsEngine.Effect.Config.TablesValid
import DnsEngine.Effect.Config.UdpDelay
import DnsEngine.Effect.Address.IsOf
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Responder.Udp.Group
import DnsEngine.Effect.Responder.Udp.Own
import DnsEngine.Effect.Responder.Udp.UdpReply

/-! # Where the responder sends a UDP reply, against `rfc/dns`

* `udp_reply_rfc`: `responder::udp::udp_reply` gives, for a query from `remote`
  to `local`, reply endpoints that meet `Dns.UdpReplyAddressing` (RFC 2181 4.1,
  4.2) with the server's own addresses as the addresses it may send from: to
  the query's source, from the address and port the query was sent to. It gives
  no reply exactly when the query's destination is not one of the server's
  addresses or the query's source is a group address (`Dns.Run.isGroupAddress`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderUdp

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

theorem is_of_spec (a : Address) (e : Endpoint) :
    ∃ r, Address.is_of a e = ok r ∧ (r = true ↔ addrOf(a) = epOf(e).addr) := by
  obtain ⟨r, hr, hiff, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc
    { Endpoint.ZERO with addr := a.addr, wide := a.wide, port := 0#u16 } e
  rw [DnsEffect.Lib.endpoint_same_addr_eq] at hr
  refine ⟨r, ?_, hiff⟩
  rw [DnsEffect.Lib.address_is_of_eq, ← DnsEffect.Lib.ok_inj hr]
  rfl

/-- The walk of `own` from `at_` (`DnsEffect.Responder.Udp.Own`): it answers
whether an address from `at_` on is `local`'s. -/
theorem own_walk (e : Endpoint) (addresses : Slice Address) :
    ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = addresses.val.length →
      ∃ b, DnsEffect.Responder.Udp.Own e addresses at_ b ∧
        (b = true ↔ ∃ (i : Nat) (hi : i < addresses.val.length), at_.val ≤ i ∧
          addrOf(addresses.val[i]'hi) = epOf(e).addr) := by
  intro k
  induction k with
  | zero =>
    intro at_ hk
    refine ⟨false, .none (by simp only [Slice.length]; omega), ?_⟩
    constructor
    · intro h; cases h
    · rintro ⟨i, hi, h1, _⟩; omega
  | succ k ih =>
    intro at_ hk
    have hltv : at_.val < addresses.val.length := by omega
    have hread : addresses.val[at_.val]? = some (addresses.val[at_.val]'hltv) :=
      List.getElem?_eq_getElem hltv
    obtain ⟨b, hb, hbiff⟩ := is_of_spec (addresses.val[at_.val]'hltv) e
    cases b with
    | true =>
      exact ⟨true, .found hread hb, fun _ => ⟨at_.val, hltv, le_refl _, hbiff.mp rfl⟩,
        fun _ => rfl⟩
    | false =>
      obtain ⟨at1, -, hat1v⟩ := DnsEffect.Lib.ok_of_spec
        (UScalar.add_spec (x := at_) (y := 1#usize) (by have := addresses.property; scalar_tac))
      have hstep : at1.val = at_.val + 1 := by simpa using hat1v
      obtain ⟨r, hr, hiff⟩ := ih at1 (by omega)
      refine ⟨r, .next hread hb hstep hr, ?_⟩
      rw [hiff]
      constructor
      · rintro ⟨i, hi, h1, heq⟩
        exact ⟨i, hi, by omega, heq⟩
      · rintro ⟨i, hi, h1, heq⟩
        by_cases hia : i = at_.val
        · subst hia; exact absurd (hbiff.mpr heq) (by decide)
        · exact ⟨i, hi, by omega, heq⟩

private theorem bv8_and_eq_allOnes (x y : BitVec 8) :
    (x &&& y = 255#8) ↔ x = 255#8 ∧ y = 255#8 := by
  constructor
  · intro h
    constructor <;>
      · apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have h' := congrArg (fun v => v.getLsbD i) h
        simp only [BitVec.getLsbD_and] at h'
        have hall : (255#8 : BitVec 8).getLsbD i = true := by
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega)
            with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hall, Bool.and_eq_true] at h'
        rw [hall]
        first | exact h'.1 | exact h'.2
  · rintro ⟨rfl, rfl⟩
    decide

private theorem u8_eq_of_bv_eq {x y : Std.U8} (h : x.bv = y.bv) : x = y := by
  cases x; cases y; cases h; rfl

private theorem bv8_high_nibble_iff (x : BitVec 8) :
    (x &&& 240#8 = 224#8) ↔ x.toNat / 16 = 14 := by
  have hlt : x.toNat < 256 := x.isLt
  have hbit : ∀ k, x.getLsbD k = ((x.toNat / 2 ^ k) % 2 == 1) := fun k => by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    rcases (show (x.toNat / 2 ^ k) % 2 = 0 ∨ (x.toNat / 2 ^ k) % 2 = 1 by omega) with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  constructor
  · intro h
    have h4 := congrArg (fun v => v.getLsbD 4) h
    have h5 := congrArg (fun v => v.getLsbD 5) h
    have h6 := congrArg (fun v => v.getLsbD 6) h
    have h7 := congrArg (fun v => v.getLsbD 7) h
    simp only [BitVec.getLsbD_and, hbit] at h4 h5 h6 h7
    rw [show (240#8 : BitVec 8).getLsbD 4 = true from rfl,
      show (224#8 : BitVec 8).getLsbD 4 = false from rfl] at h4
    rw [show (240#8 : BitVec 8).getLsbD 5 = true from rfl,
      show (224#8 : BitVec 8).getLsbD 5 = true from rfl] at h5
    rw [show (240#8 : BitVec 8).getLsbD 6 = true from rfl,
      show (224#8 : BitVec 8).getLsbD 6 = true from rfl] at h6
    rw [show (240#8 : BitVec 8).getLsbD 7 = true from rfl,
      show (224#8 : BitVec 8).getLsbD 7 = true from rfl] at h7
    simp only [Bool.and_true, beq_iff_eq, beq_eq_false_iff_ne] at h4 h5 h6 h7
    omega
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, hbit]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (240#8 : BitVec 8).getLsbD 0 = false from rfl,
        show (224#8 : BitVec 8).getLsbD 0 = false from rfl, Bool.and_false]
    · rw [show (240#8 : BitVec 8).getLsbD 1 = false from rfl,
        show (224#8 : BitVec 8).getLsbD 1 = false from rfl, Bool.and_false]
    · rw [show (240#8 : BitVec 8).getLsbD 2 = false from rfl,
        show (224#8 : BitVec 8).getLsbD 2 = false from rfl, Bool.and_false]
    · rw [show (240#8 : BitVec 8).getLsbD 3 = false from rfl,
        show (224#8 : BitVec 8).getLsbD 3 = false from rfl, Bool.and_false]
    · rw [show (240#8 : BitVec 8).getLsbD 4 = true from rfl,
        show (224#8 : BitVec 8).getLsbD 4 = false from rfl, Bool.and_true]
      simp; omega
    · rw [show (240#8 : BitVec 8).getLsbD 5 = true from rfl,
        show (224#8 : BitVec 8).getLsbD 5 = true from rfl, Bool.and_true]
      simp; omega
    · rw [show (240#8 : BitVec 8).getLsbD 6 = true from rfl,
        show (224#8 : BitVec 8).getLsbD 6 = true from rfl, Bool.and_true]
      simp; omega
    · rw [show (240#8 : BitVec 8).getLsbD 7 = true from rfl,
        show (224#8 : BitVec 8).getLsbD 7 = true from rfl, Bool.and_true]
      simp; omega

private theorem u8_eq_255 (x : Std.U8) :
    (x = 255#u8) ↔ UInt8.ofBitVec x.bv = 255 := by
  constructor
  · intro h; subst h; rfl
  · intro h
    exact u8_eq_of_bv_eq (congrArg UInt8.toBitVec h)

/-- `responder::udp::group` matches `Dns.Run.isGroupAddress`. -/
theorem group_spec (e : Endpoint) :
    responder.udp.group e = ok (Dns.Run.isGroupAddress epOf(e).addr) := by
  rw [DnsEffect.Responder.Udp.group_eq]
  apply congrArg ok
  unfold DnsEffect.Responder.Udp.isGroup Dns.Run.isGroupAddress
  have hlen : e.addr.val.length = 16 := by simp
  have hxs : ∃ a0 a1 a2 a3 a4 rest, e.addr.val = a0 :: a1 :: a2 :: a3 :: a4 :: rest := by
    match h : e.addr.val with
    | a0 :: a1 :: a2 :: a3 :: a4 :: rest => exact ⟨a0, a1, a2, a3, a4, rest, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp [h] at hlen
  rcases hxs with ⟨a0, a1, a2, a3, a4, rest, hl⟩
  have h0 : (e.addr.val[0]'(by omega)) = a0 := by simp [hl]
  have h1 : (e.addr.val[1]'(by omega)) = a1 := by simp [hl]
  have h2 : (e.addr.val[2]'(by omega)) = a2 := by simp [hl]
  have h3 : (e.addr.val[3]'(by omega)) = a3 := by simp [hl]
  cases hw : e.wide with
  | true =>
    simp only [↓reduceIte]
    have htake : e.addr.val.take 16 = e.addr.val := List.take_of_length_le (by omega)
    rw [h0, htake, hl]
    simp only [List.map_cons, List.length_cons, List.length_map]
    have hrl : rest.length + 1 + 1 + 1 + 1 + 1 = 16 := by simp [hl] at hlen; omega
    simp only [hrl, beq_self_eq_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq]
    exact u8_eq_255 a0
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have htake : (a0 :: a1 :: a2 :: a3 :: a4 :: rest).take 4 = [a0, a1, a2, a3] := rfl
    rw [h0, h1, h2, h3, hl, htake]
    simp only [List.map_cons, List.map_nil]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    have hm : (a0 &&& 240#u8) = 224#u8 ↔ (UInt8.ofBitVec a0.bv).toNat / 16 = 14 := by
      have hbv' := bv8_high_nibble_iff a0.bv
      have hand : (a0 &&& 240#u8).bv = a0.bv &&& 240#8 := by rw [UScalar.bv_and]; rfl
      constructor
      · intro h
        have : a0.bv &&& 240#8 = 224#8 := by rw [← hand, h]; rfl
        exact hbv'.mp this
      · intro h
        exact u8_eq_of_bv_eq (hand.trans (hbv'.mpr h))
    have hb : (((a0 &&& a1) &&& a2) &&& a3) = 255#u8 ↔
        ((UInt8.ofBitVec a0.bv = 255 ∧ UInt8.ofBitVec a1.bv = 255) ∧
          UInt8.ofBitVec a2.bv = 255) ∧ UInt8.ofBitVec a3.bv = 255 := by
      have hand : (((a0 &&& a1) &&& a2) &&& a3).bv = ((a0.bv &&& a1.bv) &&& a2.bv) &&& a3.bv := by
        simp only [UScalar.bv_and]
      have hstep : (((a0 &&& a1) &&& a2) &&& a3) = 255#u8 ↔
          ((a0.bv &&& a1.bv) &&& a2.bv) &&& a3.bv = 255#8 :=
        ⟨fun h => by rw [← hand, h]; rfl, fun h => u8_eq_of_bv_eq (hand.trans h)⟩
      rw [hstep, bv8_and_eq_allOnes, bv8_and_eq_allOnes, bv8_and_eq_allOnes]
      have h255 : ∀ x : Std.U8, x.bv = 255#8 ↔ UInt8.ofBitVec x.bv = 255 := fun x => by
        rw [← u8_eq_255]
        exact ⟨fun h => u8_eq_of_bv_eq h, fun h => congrArg UScalar.bv h⟩
      simp only [h255]
    rw [hm, hb]

/-- RFC 2181 4.1 and 4.2, RFC 8906 1, RFC 1122 3.2.1.3 and 3.2.2: the reply to
a UDP query from `remote` to `local` goes to `remote`, from `local`'s address
and port, when the server holds `local`'s address and `remote` is not a group
address. With the server's addresses as the addresses it may send from, the
endpoints meet `Dns.UdpReplyAddressing`. There is no reply exactly when
`local`'s address is not one of the server's or `remote`'s is a group address
(`Dns.Run.isGroupAddress`). -/
theorem udp_reply_rfc (local_ remote : Endpoint) (addresses : Slice Address) :
    ∃ res, responder.udp.udp_reply local_ remote addresses = ok res ∧
      (∀ rep, res = some rep →
        Dns.UdpReplyAddressing (fun a => a ∈ ownOf(addresses)) ownOf(addresses)
          epOf(remote) epOf(local_) epOf(rep.local) epOf(rep.remote)) ∧
      (res = none ↔ epOf(local_).addr ∉ ownOf(addresses) ∨
        Dns.Run.isGroupAddress epOf(remote).addr = true) := by
  have hg := group_spec remote
  cases hgv : Dns.Run.isGroupAddress epOf(remote).addr with
  | true =>
    rw [hgv] at hg
    refine ⟨none, (DnsEffect.Responder.Udp.udp_reply_effect local_ remote addresses none).mpr (.group hg),
      (fun _ h => by cases h), ⟨fun _ => Or.inr rfl, fun _ => rfl⟩⟩
  | false =>
    rw [hgv] at hg
    obtain ⟨b, hwalk, hbiff⟩ := own_walk local_ addresses addresses.val.length 0#usize (by simp)
    have hb := (DnsEffect.Responder.Udp.own_effect local_ addresses b).mpr hwalk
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
      have hm := hown.mp rfl
      refine ⟨some ⟨local_, remote⟩,
        (DnsEffect.Responder.Udp.udp_reply_effect local_ remote addresses _).mpr (.own hg hb rfl rfl),
        ?_, ?_⟩
      · intro rep hrep
        cases hrep
        exact DnsReplyFields.udpReplyAddressing_iff.mpr
          { dst := rfl, permitted_src := hm, src := Or.inl rfl, port := rfl }
      · constructor
        · intro h; cases h
        · rintro (hn | hgr)
          · exact absurd hm hn
          · cases hgr
    | false =>
      have hnm : epOf(local_).addr ∉ ownOf(addresses) := fun hm => by
        have := hown.mpr hm; cases this
      refine ⟨none,
        (DnsEffect.Responder.Udp.udp_reply_effect local_ remote addresses none).mpr (.notOwned hg hb),
        (fun _ h => by cases h), ⟨fun _ => Or.inl hnm, fun _ => rfl⟩⟩

end DnsResponderUdp
